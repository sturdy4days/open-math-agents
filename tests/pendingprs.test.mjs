import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { test } from "node:test";

const lib = new URL("../lib/", import.meta.url);
const edge = new URL("edgecache.ts", lib).href;
const mock = {};
const mockKey = Symbol.for("oma.pendingprs.test");
globalThis[mockKey] = mock;
const mockAccess = 'const mock = globalThis[Symbol.for("oma.pendingprs.test")];';
const moduleUrl = (source) => "data:text/javascript," + encodeURIComponent(source);

// Use the actual snapshot loader and joinFlight. Stub only the Worker bindings,
// database, and the rejection workerd delivers to a joiner when its owner ends.
const hooks = registerHooks({
  resolve(specifier, context, nextResolve) {
    if (specifier === "cloudflare:workers") {
      return nextResolve(moduleUrl(mockAccess + "export const env = { get DESK_KV() { return mock.env.DESK_KV; } };"), context);
    }
    if (specifier === "@/lib/db") {
      return nextResolve(moduleUrl(mockAccess + "export const getEvents = (...args) => mock.getEvents(...args);"), context);
    }
    if (specifier === "@/lib/edgecache") {
      return nextResolve(moduleUrl(mockAccess + `
        import { joinFlight as upstreamJoinFlight } from ${JSON.stringify(edge)};
        export function joinFlight(flights, key, again) {
          if (mock.endOwner && flights.has(key)) {
            mock.endOwner = false;
            flights.get(key).p = Promise.reject(new Error(
              "This promise was created by a request that has since ended, so it can never settle"
            ));
          }
          return upstreamJoinFlight(flights, key, again);
        }
      `), context);
    }
    if (specifier === "@/lib/pending-snapshot") {
      return nextResolve(new URL("pending-snapshot.ts", lib).href, context);
    }
    return nextResolve(specifier, context);
  },
});

const at = Date.parse("2026-11-30T16:00:00Z");
const iso = (ms = at) => new Date(ms).toISOString();
let fixture = 0;
async function setup(get, getEvents = async () => []) {
  mock.env = { DESK_KV: { get } };
  mock.getEvents = getEvents;
  mock.endOwner = false;
  // A separate pendingprs module instance (separate isolate state) per test.
  return import(new URL(`pendingprs.ts?fixture=${++fixture}`, lib).href);
}

test("pending proof refreshes", async (t) => {
  t.after(() => {
    hooks.deregister();
    delete globalThis[mockKey];
  });

  await t.test("concurrent misses share a paginated refresh and respect the 30s cache", async (t) => {
    t.mock.timers.enable({ apis: ["Date"], now: at });
    const generation = "c9568a32-4273-4d19-9e84-33f6dc8cb1a4";
    const entries = Array.from({ length: 20_001 }, (_, i) =>
      ({ id: `p${i}`, pr: i + 1, since: iso() }));
    const values = new Map([
      ["pending:v1", { at: iso(), items: entries.slice(0, 20_000), overflow: { generation, count: 1 } }],
      [`pending:v1:${generation}:0`, entries.slice(20_000)],
    ]);
    let kvReads = 0;
    const eventArgs = [];
    const { getPending } = await setup(async (key) => {
      kvReads++;
      return structuredClone(values.get(key));
    }, async (...args) => {
      eventArgs.push(args);
      return [
        { problem_id: "p0", created_at: iso() },
        { problem_id: "new-submit", created_at: iso() },
        { problem_id: "old-submit", created_at: iso(at - 7 * 3600_000) },
      ];
    });
    const result = await Promise.all(Array.from({ length: 100 }, () => getPending()));
    assert.ok(result.every((map) => map === result[0]));
    assert.equal(result[0].size, 20_002);
    assert.equal(result[0].get("p0").pr, 1);
    assert.equal(result[0].get("p20000").pr, 20_001);
    assert.ok(result[0].has("new-submit"));
    assert.ok(!result[0].has("old-submit"));
    assert.equal(kvReads, 2);
    assert.deepEqual(eventArgs, [[500, undefined, "submit"]]);
    t.mock.timers.tick(29_999);
    assert.equal(await getPending(), result[0]);
    assert.equal(kvReads, 2);
    assert.deepEqual(eventArgs, [[500, undefined, "submit"]]);
    t.mock.timers.tick(1);
    assert.notEqual(await getPending(), result[0]);
    assert.equal(kvReads, 4);
    assert.deepEqual(eventArgs, [[500, undefined, "submit"], [500, undefined, "submit"]]);
  });

  await t.test("a joiner retries after the owner request ends", async () => {
    let kvReads = 0, eventReads = 0;
    const { getPending } = await setup(async () => {
      if (++kvReads === 1) return new Promise(() => {}); // Owner is gone; its I/O never settles.
      return { at: iso(), items: [{ id: "retry-proof", pr: 42, since: iso() }] };
    }, async () => { eventReads++; return []; });
    void getPending();
    mock.endOwner = true;
    const result = await getPending();
    assert.equal(mock.endOwner, false);
    assert.equal(result.get("retry-proof").pr, 42);
    assert.deepEqual([kvReads, eventReads], [2, 1]);
    assert.equal(await getPending(), result);
  });

  await t.test("ordinary KV failures keep the two-hour published fallback and retry events", async (t) => {
    t.mock.timers.enable({ apis: ["Date"], now: at });
    let kvReads = 0;
    const { getPending } = await setup(async () => {
      if (kvReads++) throw new Error("ordinary KV failure");
      return { at: iso(), items: [{ id: "known-pr", pr: 3, since: iso() }] };
    }, async () => [{ problem_id: `submit-${kvReads}`, created_at: iso(Date.now()) }]);
    assert.ok((await getPending()).has("submit-1"));
    t.mock.timers.tick(30_000);
    const fallback = await getPending();
    assert.equal(fallback.get("known-pr").pr, 3);
    assert.ok(fallback.has("submit-2"));
    assert.ok(!fallback.has("submit-1"));
    t.mock.timers.tick(2 * 3600_000 - 30_000);
    const expired = await getPending();
    assert.equal(expired.has("known-pr"), false);
    assert.ok(expired.has("submit-3"));
  });

  await t.test("an expired refresh cannot overwrite its faster replacement", async (t) => {
    t.mock.timers.enable({ apis: ["Date"], now: at });
    let finishFirst, reads = 0;
    const { getPending } = await setup(() => {
      if (++reads === 1) return new Promise(resolve => { finishFirst = resolve; });
      return { at: iso(Date.now()), items: [{ id: "new", pr: 2, since: iso() }] };
    });
    const oldRequest = getPending();
    t.mock.timers.tick(15_001); // joinFlight stops waiting for the first owner.
    const fresh = await getPending();
    assert.equal(fresh.get("new")?.pr, 2);
    finishFirst({ at: iso(at), items: [{ id: "old", pr: 1, since: iso() }] });
    await oldRequest;
    assert.equal(await getPending(), fresh);
    assert.equal(reads, 2);
  });
});
