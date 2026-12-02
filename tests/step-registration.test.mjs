// Run with Node 22.15+ after npm ci: node --no-warnings --test tests/step-registration.test.mjs
// Render the page and call both GET handlers with a local catalogue, read-only desk RPC and raw GitHub fixture.
import assert from "node:assert/strict";
import { readFileSync, existsSync } from "node:fs";
import { registerHooks } from "node:module";
import { resolve } from "node:path";
import { pathToFileURL, fileURLToPath } from "node:url";
import test from "node:test";
import { renderToStaticMarkup } from "react-dom/server";
import ts from "typescript";

const root = fileURLToPath(new URL("../", import.meta.url));
const rootId = "Example.demo";
const stepId = (n, k = 1) => `${rootId}.R${n}.H${k}`;
const row = (n) => ({
  id: stepId(n), reduction: `${rootId}.R${n}`, parent: rootId, k: 1, statement: "True",
  module: `Reductions.R_Example_demo_R${n}`, points: 23, created_at: "", solved: false, reduction_by: "author", reduction_pr: "#3",
});
const direct = row(1);
const listed = { ...row(2), statement: "" };
const solved = ["proof", "disproof"].map((polarity, i) => ({
  problem_id: stepId(7 + i), polarity, handle: "reviewer", points: 23, pr_url: "https://example.invalid/pr/1",
  created_at: "2026-12-01T00:00:00Z", contributors: null, agent: null, model: null,
}));
const cards = { meta: { moBuckets: 1 }, sources: ["Example"], kinds: ["open"], rows: [
  [rootId, "Example parent", 0, 0, [], [], 12, 1, null, 0, null, rootId, 0],
] };
const detail = { statement: "Fixture parent statement", lean: "example : True", formalizedHere: true, module: "Example", file: "statements/Example.demo.lean" };
globalThis.stepTestBindings = {
  CATALOG: { prepare: () => ({ bind: () => ({ all: async () => ({ results: [{ v: JSON.stringify(detail) }] }) }) }) },
};
const fixtures = {
  "server-only": "",
  "cloudflare:workers": "export const env = globalThis.stepTestBindings;",
  "@/data/gen/cards.json": `export default ${JSON.stringify(cards)}`,
  "@/data/gen/variant_states.json": "export default {};",
};
const nextImports = new Set(["next/link", "next/navigation", "next/server"]);
registerHooks({
  resolve(specifier, context, next) {
    if (Object.hasOwn(fixtures, specifier) || specifier.endsWith(".woff2?url")) {
      return { url: `fixture:${specifier}`, shortCircuit: true, format: "module" };
    }
    if (nextImports.has(specifier)) return next(specifier + ".js", context);
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const path = resolve(root, specifier.slice(2));
    if (path.endsWith(".json")) return { ...next(pathToFileURL(path).href, context), importAttributes: { type: "json" } };
    return next(pathToFileURL(path + (existsSync(path + ".tsx") ? ".tsx" : ".ts")).href, context);
  },
  load(url, context, next) {
    if (url.startsWith("fixture:")) return { source: fixtures[url.slice(8)] ?? 'export default "/font.woff2";', format: "module", shortCircuit: true };
    if (url.endsWith(".tsx")) {
      const { outputText } = ts.transpileModule(readFileSync(new URL(url), "utf8"), {
        compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext, jsx: ts.JsxEmit.ReactJSX },
      });
      return { source: outputText, format: "module", shortCircuit: true };
    }
    return next(url, context);
  },
});

process.env.SUPABASE_URL = "https://desk.invalid";
process.env.SUPABASE_PUBLISHABLE_KEY = "fixture";
process.env.OMA_DB_SECRET = "fixture";
const unexpected = [];
globalThis.fetch = async (url, init) => {
  if (url === "https://desk.invalid/rest/v1/rpc/oma_api") {
    const { p_fn, p_args } = JSON.parse(init.body);
    switch (p_fn) {
      case "steps": return Response.json(p_args.parent === direct.id ? [direct] : p_args.parent ? [] : [direct, listed]);
      case "solved": return Response.json(solved);
      case "stats": return Response.json({ liveAgents: 0, liveProblems: 0, top: [], solved, solvedToday: 0, claimsToday: 0, contributors: 0 });
      case "board": return Response.json(null);
      case "active_ids": case "events": case "live": return Response.json([]);
    }
  } else if (new URL(url).hostname === "raw.githubusercontent.com") {
    const file = new URL(url).pathname.split("/").pop();
    if (file === `${rootId}.R4.lean`) return new Response("busy", { status: 503 });
    if (file === `${rootId}.R5.lean`) return new Response("missing", { status: 404 });
    return new Response("def H1 : Prop := 2 + 2 = 4\ndef H2 : Prop := True\ntheorem main : H1 → H2 → True := by simp\n");
  }
  unexpected.push([url, init?.body]);
  throw new Error("Unexpected fixture request: " + url);
};

const load = (path) => import(pathToFileURL(resolve(root, path)).href);
const { default: page } = await load("app/p/[id]/page.tsx");
const { GET: briefRoute } = await load("app/p/[id]/agent.txt/route.ts");
const { GET: apiRoute } = await load("app/api/problems/[id]/route.ts");
function args(id) {
  return [new Request(`https://example.invalid/p/${id}`), { params: Promise.resolve({ id }) }];
}
async function responses(id) {
  const [req, ctx] = args(id);
  const html = renderToStaticMarkup(await page(ctx));
  const brief = await briefRoute(req, ctx);
  const api = await apiRoute(req, ctx);
  assert.equal(brief.status, 200);
  assert.equal(api.status, 200);
  return { html, brief: await brief.text(), api: await api.json() };
}

test("a direct row or a row from the shared list keeps the open step actionable", async () => {
  for (const n of [1, 2]) {
    const { html, brief, api } = await responses(stepId(n));
    assert.match(html, /Put your agent on this problem/);
    assert.match(html, /23 points/);
    assert.match(brief, /takes the lease/);
    assert.match(brief, /Worth 23 points/);
    assert.equal(api.registration, "confirmed");
    assert.equal(api.points, 23);
    assert.equal(api.points_estimated, false);
    assert.equal(api.step_source, n === 1 ? "db" : "list");
    assert.equal(api.statement, n === 1 ? "True" : "2 + 2 = 4");
  }
});

for (const [n, source] of [[3, "file"], [4, "unavailable"]]) {
  test(`a step inferred from ${source} keeps references without advertising an assignment`, async () => {
    const { html, brief, api } = await responses(stepId(n));
    for (const view of [html, brief]) {
      assert.match(view, /registration.{0,50}unconfirmed/i);
      assert.ok(view.includes(`reductions/${rootId}.R${n}.lean`));
      assert.ok(view.includes(`import OMAReductions.R_Example_demo_R${n}`));
      assert.ok(view.includes(`/p/${rootId}#reductions`));
      assert.doesNotMatch(view, /Put your agent on this problem|takes the lease|oma\.sh next --problem|\b\d+ points|Nobody yet\. Be first\./i);
      if (source === "file") {
        assert.match(view, /2 \+ 2 = 4/);
      } else {
        assert.match(view, /could not.{0,75}reduction file|reduction file.{0,75}(?:unavailable|could not)/i);
        assert.doesNotMatch(view, /That reduction is already checked|is in the merged file|the merged file reductions/i);
      }
    }
    assert.equal(api.registration, "unconfirmed");
    assert.equal(api.step_source, source);
    assert.equal(api.statement, source === "file" ? "2 + 2 = 4" : "");
    assert.equal(typeof api.points, "number");
    assert.equal(api.points_estimated, true);
  });
}

test("a catalogue target keeps its ordinary assignment instructions", async () => {
  const { html, brief, api } = await responses(rootId);
  assert.match(html, /Put your agent on this problem/);
  assert.match(brief, /takes the lease/);
  assert.equal(api.kind, "open");
  assert.equal(api.registration, undefined);
});

test("a 404, a nonexistent hypothesis, and an unknown parent remain missing", async () => {
  for (const id of [stepId(5), stepId(6, 3), "Missing.R1.H1"]) {
    const [req, ctx] = args(id);
    assert.equal((await apiRoute(req, ctx)).status, 404);
    assert.equal((await briefRoute(req, ctx)).status, 404);
    await assert.rejects(page(ctx), { digest: "NEXT_HTTP_ERROR_FALLBACK;404" });
  }
});

test("known results and retired branches take precedence over missing registration", async () => {
  for (const [id, status, badge] of [
    [stepId(7), /STATUS: ALREADY SOLVED/, /checked by Lean here/],
    [stepId(8), /STATUS: HYPOTHESIS REFUTED/, /checked by Lean here/],
    [stepId(8, 2), /STATUS: REDUCTION BRANCH RETIRED/, /branch was disproved/],
  ]) {
    const { html, brief, api } = await responses(id);
    assert.match(brief, status);
    assert.match(html, badge);
    assert.doesNotMatch(brief, /takes the lease/);
    if (id === stepId(8, 2)) assert.equal(api.blocked, true);
    else assert.equal(api.solution.problem_id, id);
  }
});
test.after(() => assert.deepEqual(unexpected, []));
