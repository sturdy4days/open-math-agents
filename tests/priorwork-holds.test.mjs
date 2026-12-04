import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

registerHooks({
  resolve(specifier, context, next) {
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const url = new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href;
    const result = next(url, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
});

const { activePriorReport, heldPriorReport } = await import("../lib/priorwork.ts");
const { EV } = await import("../lib/event.ts");
const { default: cleared } = await import("../data/elsewhere_cleared.json", { with: { type: "json" } });
const parent = "mo-462360";
const first = parent + ".R1.H1";
const second = parent + ".R1.H2";
const rootEvidence = { url: "https://example.org/counterexample", at: "2026-11-30" };
const stepEvidence = { url: "https://example.org/published-proof", at: "2026-12-03" };

test("the parent and individual hypotheses retain their own evidence", () => {
  const reports = { [parent]: rootEvidence, [second]: stepEvidence };
  assert.deepEqual(heldPriorReport(parent, reports), rootEvidence);
  assert.deepEqual(heldPriorReport(second, reports), stepEvidence);
  assert.equal(heldPriorReport(first, reports), undefined);
  assert.equal(heldPriorReport(parent, { [second]: stepEvidence }), undefined);
  assert.equal(heldPriorReport(second, {}), undefined);
});

test("a report cleared by review stops holding the target while raw history remains", () => {
  const [id] = Object.keys(cleared.entries);
  assert.ok(id);
  const reported = { [id]: rootEvidence };
  assert.equal(activePriorReport(id, reported), undefined);
  assert.equal(heldPriorReport(id, reported), undefined);
  assert.equal(reported[id], rootEvidence);
});

test("a live event exempts its catalogue problem, while a reported step remains held", (t) => {
  t.mock.method(Date, "now", () => Date.parse(EV.start));
  const id = EV.problems[0], step = id + ".R1.H2";
  const reports = { [id]: rootEvidence, [step]: stepEvidence };
  assert.deepEqual(activePriorReport(id, reports), rootEvidence);
  assert.equal(heldPriorReport(id, reports), undefined);
  assert.deepEqual(heldPriorReport(step, reports), stepEvidence);
});
