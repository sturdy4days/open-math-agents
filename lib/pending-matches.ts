import type { PrList, PublishedPr } from "./submissions";

export const SUBMISSION_PATH_RE = /^(proofs|reductions|statements)\/[A-Za-z0-9_.'-]{1,200}\.lean$/;
export const OPEN_LIST_MAX_AGE = 7_200_000;

export type FileObservation = { path: string; head: string; repository: string; base: string; observedAt: string };

export function fileObservation(value: unknown, repository: string, at: string): FileObservation | undefined {
  if (!value || typeof value !== "object") return;
  const e = value as Partial<FileObservation>;
  if (typeof e.path !== "string" || !SUBMISSION_PATH_RE.test(e.path) ||
      typeof e.head !== "string" || !/^[0-9a-f]{40}$/.test(e.head) || e.repository !== repository ||
      e.base !== "main" || typeof e.observedAt !== "string" || !(Date.parse(e.observedAt) <= Date.parse(at))) return;
  return { path: e.path, head: e.head, repository, base: e.base, observedAt: new Date(e.observedAt).toISOString() };
}

/** The publisher appends observations without a filing ID after the ordinary rows in the same paged snapshot. */
export function separateScoutRows(list: PrList): PrList {
  if (list.scoutStart === undefined) return list;
  return { ...list, prs: list.prs.slice(0, list.scoutStart), scoutRows: list.prs.slice(list.scoutStart) };
}

type Hint = { kind: "title-hint" | "path-hint"; pr: number; by: string };
type ScoutMatch = Hint | ({ kind: "verified-file"; pr: number; by: string; validUntil: string } & FileObservation);
const strength = { "title-hint": 0, "path-hint": 1, "verified-file": 2 };

/** Filing order continues to use the merger's original file / title rule. Scouts can separately choose
 * the strongest available observation for each exact path, even if an earlier PR has only a title. */
export function earliestForPaths(list: PrList, paths: string[], by: string, includeEvidence: boolean, now = Date.now()) {
  const byPath = new Set(paths), byId = new Map<string, string[]>();
  for (const x of byPath) {
    const id = x.slice(x.indexOf("/") + 1, -5).toLowerCase();
    byId.set(id, [...(byId.get(id) ?? []), x]);
  }
  const earliest: Record<string, { pr: number; by: string; since: string }> = {};
  const matches: Record<string, ScoutMatch> = {};
  const listedFrom = list.evidenceListedFrom ?? list.listedFrom ?? list.at;
  const at = Date.parse(listedFrom);
  const expires = at + OPEN_LIST_MAX_AGE;
  const fresh = at <= now && now < expires;
  const complete = list.evidenceComplete === true, fallback = list.fallback === true;
  function record(path: string, candidate: ScoutMatch) {
    const old = matches[path];
    if (!old || strength[candidate.kind] > strength[old.kind] || (candidate.kind === old.kind && candidate.pr < old.pr)) {
      matches[path] = candidate;
    }
  }
  function observedFile(p: PublishedPr, e: FileObservation) {
    if (!byPath.has(e.path)) return;
    const observed = Date.parse(e.observedAt), validUntil = Math.min(expires, observed + OPEN_LIST_MAX_AGE);
    if (!fallback && complete && fresh && observed <= now && now < validUntil) {
      record(e.path, { kind: "verified-file", pr: p.pr, by: p.by, ...e, validUntil: new Date(validUntil).toISOString() });
    } else {
      record(e.path, { kind: "path-hint", pr: p.pr, by: p.by });
    }
  }
  for (const p of list.prs) {
    if (p.st === "rejected" || (p.by ?? "").toLowerCase() === by) continue;
    const hits = typeof p.f === "string" ? (byPath.has(p.f) ? [p.f] : []) : (byId.get(String(p.id).toLowerCase()) ?? []);
    for (const x of hits) {
      if (!earliest[x] || p.pr < earliest[x].pr) earliest[x] = { pr: p.pr, by: p.by, since: p.since };
    }
    if (!includeEvidence) continue;
    if (p.matchEvidence) {
      observedFile(p, p.matchEvidence);
    } else {
      for (const x of hits) record(x, { kind: p.f ? "path-hint" : "title-hint", pr: p.pr, by: p.by });
    }
  }
  if (includeEvidence) {
    for (const p of list.scoutRows ?? []) {
      if (p.matchEvidence && p.by.toLowerCase() !== by) observedFile(p, p.matchEvidence);
    }
  }
  return {
    asOf: list.at, ...(list.listedFrom ? { listedFrom: list.listedFrom } : {}), earliest,
    ...(includeEvidence ? { evidence: { listedFrom, fresh, complete, fallback, matches } } : {}),
  };
}

/** An edge response must expire before any of its fresh observations does. */
export function scoutCacheAge(evidence: ReturnType<typeof earliestForPaths>["evidence"], now = Date.now()) {
  if (!evidence) return 60;
  let until = now + 60_000;
  if (evidence.fresh) until = Math.min(until, Date.parse(evidence.listedFrom) + OPEN_LIST_MAX_AGE);
  for (const match of Object.values(evidence.matches)) {
    if (match.kind === "verified-file") until = Math.min(until, Date.parse(match.validUntil));
  }
  return Math.max(0, Math.floor((until - now) / 1000));
}
