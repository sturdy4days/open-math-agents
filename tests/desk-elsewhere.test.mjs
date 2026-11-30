// End-to-end route tests for app/api/desk/note and app/api/desk/next:
// 1) solved-elsewhere only blocks open/unformalized problems with external URLs (never known, warmup, steps, or own-repo URLs)
// 2) notes over 4,000 characters return HTTP 400 note_too_long instead of silently truncating.
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

const state = {
  reported: {},
  reportCalls: [],
  noteCalls: [],
  leaseProblem: "Open.p",
};
globalThis.__elsewhereStub = state;

const STUBS = {
  "@/lib/catalog": `
    const P = (id, kind) => ({ id, decl: id, title: id, kind, source: "test", difficulty: 30, fields: [], fame: 1 });
    export const PROBLEMS = [
      P("Open.p", "open"),
      P("OpenOwn.p", "open"),
      P("Known.p", "known"),
      P("Warmup.p", "warmup"),
      P("Unform.p", "unformalized"),
    ];
    export const getProblem = (id) => PROBLEMS.find((p) => p.id === id);
    export const getFull = async (id) => ({ ...getProblem(id), statement: "", lean: "", module: "", file: "", line: 0, ref: "" });
    export const skeleton = () => "", proofPath = (p) => "proofs/" + p.id + ".lean", statementSkeleton = () => "";`,
  "@/data/elsewhere_cleared.json": `export default { entries: {} };`,
  "@/lib/db": `
    const step = (id, parent) => ({ id, parent, reduction: parent + ".R1", k: 1, statement: "True", module: "", points: 5,
      created_at: "", solved: false, reduction_pr: "#1", reduction_by: "x" });
    export const deskOnline = true, deskDown = () => false, hashIp = () => "h";
    export const getElsewhereReports = async () => globalThis.__elsewhereStub.reported;
    export const reportElsewhere = async (problem, url) => {
      globalThis.__elsewhereStub.reportCalls.push({ problem, url });
      globalThis.__elsewhereStub.reported[problem] = { url, at: "2026-11-30T00:00:00Z" };
    };
    export const addNote = async (lease, note) => {
      globalThis.__elsewhereStub.noteCalls.push({ lease, note });
      return { ok: true, problem: globalThis.__elsewhereStub.leaseProblem };
    };
    export const getLiveMap = async () => new Map();
    export const getStats = async () => ({ solved: [] });
    export const getSteps = async (id) => [step("Open.p.R1.H1", "Open.p")].filter((s) => !id || s.id === id);`,
  "@/lib/team": `
    export class BoardOff extends Error {}
    export const boardOp = async () => { throw new BoardOff(); };
    export const claimTeam = async () => ({ lease: "00000000-0000-0000-0000-000000000001", boardOn: false });
    export const deadEnds = async () => [];`,
  "@/lib/desk": `
    export const json = (b, status = 200) => new Response(JSON.stringify(b), { status });
    export const clientIp = () => "1.1.1.1";
    export const guarded = (h) => h;
    export const UUID = /^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/i;`,
  "@/lib/points": `export const points = () => 10, utilityOf = () => 1;`,
  "@/lib/site": `export const SITE = "https://example.invalid", REPO = "example/test";`,
  "@/lib/collab": `export const teamFields = () => ({});`,
  "@/content/event.json": `export default { title: "ended", start: "2000-01-01T00:00:00Z", end: "2000-01-02T00:00:00Z", problems: [] };`,
  "@/lib/event": `export const guideFor = () => null, inEvent = () => false, isEventStep = () => false, valueOnly = () => false, routeAll = false;`,
  "@/lib/pendingprs": `export const getPending = async () => new Map(), pendingError = (id) => ({ error: "proof_pending", id });`,
  "@/lib/outcome": `export const statementUnderReview = () => false;`,
  "@/lib/deskoffline": `
    export const OFFLINE_LEASE = /^offline-/;
    export const notStored = (offline, kind) => ({ ok: true, stored: false, offline, kind });
    export const countHandout = async () => {}, dbDown = () => false, DEGRADED_NEXT = {}, offlineLease = () => "x", offlineScores = async (m) => m;`,
};

registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const result = next(new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { source: STUBS[url.slice(5)], format: "module", shortCircuit: true };
    return next(url, context);
  },
});

const { MAX_NOTE_LENGTH } = await import("../lib/elsewhere.ts");
const { POST: postNote } = await import("../app/api/desk/note/route.ts");
const { GET: getNext } = await import("../app/api/desk/next/route.ts");

const LEASE = "11111111-1111-1111-1111-111111111111";
const sendNote = async (problem, body) => {
  state.leaseProblem = problem;
  const r = await postNote(new Request(`https://example.invalid/api/desk/note?lease=${LEASE}`, { method: "POST", body }));
  return { status: r.status, body: await r.json() };
};
const askNext = async (q) => {
  const r = await getNext(new Request(`https://example.invalid/api/desk/next?handle=agent-1&${q}`));
  return { status: r.status, body: await r.json() };
};

test("note route rejects notes over 4,000 characters instead of silently truncating", async () => {
  state.noteCalls.length = 0;
  const over = "x".repeat(MAX_NOTE_LENGTH + 1);
  const res = await sendNote("Open.p", over);
  assert.equal(res.status, 400);
  assert.equal(res.body.error, "note_too_long");
  assert.equal(res.body.length, MAX_NOTE_LENGTH + 1);
  assert.equal(res.body.max, MAX_NOTE_LENGTH);
  assert.equal(state.noteCalls.length, 0);

  const exact = "y".repeat(MAX_NOTE_LENGTH);
  const ok = await sendNote("Open.p", exact);
  assert.equal(ok.status, 200);
  assert.equal(state.noteCalls.length, 1);
});

test("note route only records solved-elsewhere for open/unformalized external URLs", async () => {
  state.reported = {};
  state.reportCalls.length = 0;

  for (const [problem, url, expectedIgnore] of [
    ["Known.p", "https://arxiv.org/abs/2401.00001", "known_problem"],
    ["Warmup.p", "https://arxiv.org/abs/2401.00002", "known_problem"],
    ["Open.p.R1.H1", "https://arxiv.org/abs/2401.00003", "step"],
    ["OpenOwn.p", "https://github.com/lefttosolve2/open-math-agents/pull/999", "own_repo"],
  ]) {
    const res = await sendNote(problem, `SOLVED ELSEWHERE: ${url}\nPublished proof.`);
    assert.equal(res.status, 200);
    assert.equal(res.body.elsewhere_ignored, expectedIgnore);
  }
  assert.equal(state.reportCalls.length, 0);

  const valid = await sendNote("Open.p", "SOLVED ELSEWHERE: https://arxiv.org/abs/2501.12345\nExact theorem.");
  assert.equal(valid.status, 200);
  assert.equal(valid.body.elsewhere_ignored, undefined);
  assert.deepEqual(state.reportCalls, [{ problem: "Open.p", url: "https://arxiv.org/abs/2501.12345" }]);
});

test("next route ignores legacy invalid solved-elsewhere entries in KV while still blocking open problems", async () => {
  state.reported = {
    "Open.p": { url: "https://arxiv.org/abs/2501.12345", at: "2026-11-30T00:00:00Z" },
    "OpenOwn.p": { url: "https://github.com/someone/open-math-agents/pull/12", at: "2026-11-30T00:00:00Z" },
    "Known.p": { url: "https://arxiv.org/abs/2401.00001", at: "2026-11-30T00:00:00Z" },
    "Warmup.p": { url: "https://arxiv.org/abs/2401.00002", at: "2026-11-30T00:00:00Z" },
    "Open.p.R1.H1": { url: "https://arxiv.org/abs/2401.00003", at: "2026-11-30T00:00:00Z" },
  };
  const openBlocked = await askNext("problem=Open.p");
  assert.equal(openBlocked.status, 409);
  assert.equal(openBlocked.body.error, "reported_solved_elsewhere");

  for (const q of ["problem=Known.p", "problem=Warmup.p", "problem=OpenOwn.p", "problem=Open.p.R1.H1"]) {
    const res = await askNext(q);
    assert.equal(res.status, 200, `${q} should remain claimable, got ${JSON.stringify(res)}`);
  }
});
