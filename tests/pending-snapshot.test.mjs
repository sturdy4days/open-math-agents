import test from "node:test";
import assert from "node:assert/strict";
import { earliestForPaths, fileObservation, scoutCacheAge, separateScoutRows } from "../lib/pending-matches.ts";
import { readSnapshot, snapshotPages, writeSnapshot } from "../lib/pending-snapshot.ts";

function memoryKv() {
  const values = new Map();
  return {
    values,
    async put(key, value, { expirationTtl }) {
      assert.ok(Buffer.byteLength(value) < 25 * 1024 * 1024);
      values.set(key, { value, expirationTtl });
    },
    async get(key) {
      const entry = values.get(key);
      return entry ? JSON.parse(entry.value) : null;
    },
  };
}

const at = new Date().toISOString();

test("existing snapshots retain their original JSON and can be read directly", async () => {
  const kv = memoryKv();
  const prs = [{ pr: 1, id: "a" }];
  await writeSnapshot(kv, "status", "prs", { at }, prs);
  assert.deepEqual([...kv.values.keys()], ["status"]);
  assert.deepEqual(await kv.get("status"), { at, prs });
  assert.deepEqual(await readSnapshot(kv, "status", "prs"), { at, prs });
});

test("a 100,000-row snapshot preserves every row and its order", async () => {
  const kv = memoryKv();
  const prs = Array.from({ length: 100_000 }, (_, i) => ({ pr: i + 1 }));
  await writeSnapshot(kv, "status", "prs", { at }, prs);
  const prefix = await kv.get("status");
  assert.deepEqual(prefix.prs, prs.slice(0, 20_000));
  assert.deepEqual((await readSnapshot(kv, "status", "prs")).prs, prs);
  for (const [key, row] of kv.values) {
    if (key !== "status") assert.ok(row.expirationTtl > kv.values.get("status").expirationTtl);
  }
  // A new reader can still open the same generation in another isolate.
  assert.deepEqual((await readSnapshot(kv, "status", "prs")).prs, prs);
});

test("a failed overflow upload keeps the old root; retry creates a fresh generation", async () => {
  const kv = memoryKv();
  await writeSnapshot(kv, "desk", "items", { at }, [100]);
  const items = Array.from({length: 28_001}, (_, i) => i);
  const failing = { ...kv, put: (key, ...rest) => {
    if (key.endsWith(":1")) throw new Error("injected failure");
    return kv.put(key, ...rest);
  }};
  await assert.rejects(writeSnapshot(failing, "desk", "items", { at }, items), /injected/);
  assert.deepEqual((await readSnapshot(kv, "desk", "items")).items, [100]);
  await writeSnapshot(kv, "desk", "items", { at }, items);
  const root = await kv.get("desk");
  assert.deepEqual((await readSnapshot(kv, "desk", "items")).items, items);
  kv.values.delete(`desk:${root.overflow.generation}:1`);
  const recovered = await readSnapshot(kv, "desk", "items", list => ({ ...list, fallback: true }));
  assert.deepEqual(recovered, { at, items: [100], fallback: true });
  kv.values.delete(`desk:${root.overflow.generation}:previous`);
  await assert.rejects(readSnapshot(kv, "desk", "items"), /Missing pending page/);
});

test("a long escaped reason stays inside the KV value limit even at the original row count", async () => {
  const kv = memoryKv();
  const prs = Array.from({ length: 19_800 }, (_, i) => ({ pr: i+1, reason: "\u0001".repeat(300) }));
  await writeSnapshot(kv, "status", "prs", { at }, prs);
  const result = await readSnapshot(kv, "status", "prs");
  assert.equal(result.prs.length, prs.length);
  assert.deepEqual(result.prs.at(-1), prs.at(-1));
});

test("a reader finishing after the next publish sees one complete generation", async () => {
  const kv = memoryKv();
  const first = Array.from({ length: 25_000 }, (_, i) => i);
  const next = first.map(n => n + 100_000);
  await writeSnapshot(kv, "desk", "items", { at }, first);
  let swapped = false;
  const reader = { ...kv, async get(key, options) {
    if (key !== "desk" && !swapped) {
      swapped = true;
      await writeSnapshot(kv, "desk", "items", { at }, next);
    }
    return kv.get(key, options);
  }};
  assert.deepEqual((await readSnapshot(reader, "desk", "items")).items, first);
  assert.deepEqual((await readSnapshot(kv, "desk", "items")).items, next);
});

test("a missing page cannot resurrect an expired desk snapshot", async () => {
  const kv = memoryKv();
  const expired = new Date(Date.now() - 3 * 3600_000).toISOString();
  await writeSnapshot(kv, "desk", "items", { at: expired }, [1]);
  await writeSnapshot(kv, "desk", "items", { at }, Array.from({length:20_001}, (_, i) => i));
  const root = await kv.get("desk");
  kv.values.delete(`desk:${root.overflow.generation}:0`);
  await assert.rejects(readSnapshot(kv, "desk", "items"), /Missing pending page/);
});


test("a cold publisher reads immutable pages and can detect incomplete recovery", async () => {
  const kv = memoryKv();
  const prs = Array.from({ length: 29_000 }, (_, i) => ({ pr: i + 1 }));
  await writeSnapshot(kv, "status", "prs", { at }, prs);
  const root = await kv.get("status");
  const iterator = snapshotPages(kv, "status", "prs");
  assert.deepEqual((await iterator.next()).value, prs.slice(0, 20_000));
  await writeSnapshot(kv, "status", "prs", { at }, [{ pr: 100_001 }]);
  const rest = [];
  for await (const page of iterator) rest.push(...page);
  assert.deepEqual(rest, prs.slice(20_000));
  kv.values.set("status", { value: JSON.stringify(root) });
  kv.values.delete(`status:${root.overflow.generation}:1`);
  await assert.rejects(async () => {
    for await (const page of snapshotPages(kv, "status", "prs")) assert.ok(page.length);
  }, /Missing pending page/);
});

const scoutAt = "2026-12-01T14:00:00.000Z";
const now = Date.parse(scoutAt);
const repository = "lefttosolve2/open-math-agents";
const paths = ["proofs/X.lean", "statements/X.lean", "reductions/X.lean", "proofs/X-step-1.lean", "proofs/x.lean"];
const observation = { path: paths[0], repository, base: "main", head: "b".repeat(40), observedAt: scoutAt };
const row = { pr: 2, id: "X", by: "alice", since: "2026-12-01" };
const list = { at: scoutAt, evidenceListedFrom: scoutAt, evidenceComplete: true, prs: [
  row, { ...row, pr: 3, matchEvidence: observation }, { ...row, pr: 1, by: "Bob", matchEvidence: observation },
  { ...row, pr: 1, st: "rejected", matchEvidence: observation },
  { ...row, pr: 4, id: "X-step-1", f: paths[3] },
] };

test("opt-in scouts prefer verified paths and retain separate legacy filing order", () => {
  const filing = { pr: 2, by: "alice", since: row.since };
  const legacy = { asOf: scoutAt, earliest: { [paths[0]]: filing, [paths[1]]: filing, [paths[2]]: filing,
    [paths[3]]: { ...filing, pr: 4 }, [paths[4]]: filing } };
  assert.deepEqual(earliestForPaths(list, paths, "bob", false, now), legacy);
  const { evidence, ...existing } = earliestForPaths(list, paths, "bob", true, now);
  assert.deepEqual(existing, legacy);
  assert.deepEqual(evidence.matches[paths[0]], {
    kind: "verified-file", pr: 3, by: "alice", ...observation, validUntil: "2026-12-01T16:00:00.000Z",
  });
  for (const path of [paths[1], paths[2], paths[4]]) assert.deepEqual(evidence.matches[path], { kind: "title-hint", pr: 2, by: "alice" });
  assert.deepEqual(evidence.matches[paths[3]], { kind: "path-hint", pr: 4, by: "alice" });
});

test("file evidence never widens to another namespace, case spelling or sibling step", () => {
  const found = earliestForPaths({ ...list, prs: [{ ...row, matchEvidence: observation }] }, paths, "bob", true, now);
  assert.deepEqual(Object.keys(found.evidence.matches), [paths[0]]);
  assert.equal(earliestForPaths({ ...list, prs: [] }, paths, "bob", true, now).evidence.matches[paths[0]], undefined);
});

test("past, partial and fallback generations, expired or future observations produce only hints", () => {
  const expired = "2026-12-01T12:00:00.000Z";
  const next = "2026-12-01T15:00:00.000Z";
  for (const [snapshot, observedAt, fresh, complete, fallback] of [
    [{ evidenceListedFrom: expired }, scoutAt, false, true, false], [{}, expired, true, true, false],
    [{}, next, true, true, false], [{ evidenceComplete: undefined }, scoutAt, true, false, false],
    [{ fallback: true }, scoutAt, true, true, true],
  ]) {
    const prs = [{ ...row, matchEvidence: { ...observation, observedAt } }];
    const { evidence } = earliestForPaths({ ...list, ...snapshot, prs }, paths, "bob", true, now);
    assert.deepEqual([evidence.fresh, evidence.complete, evidence.fallback], [fresh, complete, fallback]);
    assert.deepEqual(evidence.matches[paths[0]], { kind: "path-hint", pr: 2, by: "alice" });
  }
});

test("only valid file evidence for the upstream base and observation time survives ingestion", () => {
  assert.deepEqual(fileObservation(observation, repository, scoutAt), observation);
  for (const bad of [{ head: "" }, { path: "proofs/X.txt" }, { base: "other" }, { repository: "other/fork" },
                     { observedAt: "not a date" }, { observedAt: "2026-12-01T14:00:00.001Z" }]) {
    assert.equal(fileObservation({ ...observation, ...bad }, repository, scoutAt), undefined);
  }
});

test("verified edits with an unrecognized title survive paging without entering contributor history or filing order", async () => {
  const kv = memoryKv();
  const extra = { ...row, id: "", matchEvidence: { ...observation, path: paths[2] } };
  const rows = Array(20_000).fill(row);
  await writeSnapshot(kv, "status", "prs", { at: scoutAt, evidenceListedFrom: scoutAt, evidenceComplete: true, scoutStart: rows.length }, [...rows, extra]);
  const saved = separateScoutRows(await readSnapshot(kv, "status", "prs"));
  assert.equal(saved.prs.length, rows.length);
  assert.deepEqual(saved.scoutRows, [extra]);
  const scout = earliestForPaths(saved, paths, "bob", true, now);
  assert.equal(scout.evidence.matches[paths[2]].kind, "verified-file");
  assert.deepEqual(scout.earliest, earliestForPaths({ ...saved, scoutRows: [] }, paths, "bob", false, now).earliest);
  assert.deepEqual(earliestForPaths(saved, paths, "alice", true, now).evidence.matches, {});
});

test("an edge response cannot outlive a verified observation or its census", () => {
  const beforeExpiry = now + 2 * 3600_000 - 8_200;
  const { evidence } = earliestForPaths(list, paths, "bob", true, beforeExpiry);
  assert.equal(scoutCacheAge(evidence, beforeExpiry), 8);
  assert.equal(scoutCacheAge(evidence, beforeExpiry + 9_000), 0);
  assert.equal(scoutCacheAge(undefined, beforeExpiry), 60);
});
