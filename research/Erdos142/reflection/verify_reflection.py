"""Replay the centered upper-bound certificate and the two attaining examples."""
from collections import Counter
from gzip import decompress
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CENTERED = 160792332159714406194927315347488239
OFF_CENTER = 155433619512346326993097853606551287


def progressions(half):
    for step in range(1, half // 2 + 1):
        for start in range(-half, half - 4 * step + 1):
            yield tuple(start + i * step for i in range(5))


def folded_edges(half):
    """Fold every forbidden progression by absolute value and remove the fixed centre."""
    masks = {
        sum(1 << (i - 1) for i in {abs(x) for x in row} if i)
        for row in progressions(half)
    }
    minimal = []
    for edge in sorted(masks, key=lambda v: (v.bit_count(), v)):
        if not any(edge & sub == sub for sub in minimal):
            minimal.append(edge)
    return minimal


def centered_upper_bound():
    # A 63-point symmetric set containing 0 would contain 31 complete pairs,
    # so at most 58 - 31 = 27 positive distances can be omitted.
    half, budget = 58, 27
    edges = folded_edges(half)
    proof = decompress((ROOT / "center-bound.tree.gz").read_bytes())
    cursor = 0
    totals = Counter()

    def byte():
        nonlocal cursor
        value = proof[cursor]
        cursor += 1
        return value

    def check(present, missing):
        assert not present & missing
        forced, conflict = 0, False
        for edge in edges:
            if edge & missing:
                continue
            rest = edge & ~present
            if not rest:
                conflict = True
                break
            if not rest & (rest - 1):
                forced |= rest
        missing |= forced
        op = byte()
        if op == 0:
            assert conflict or missing.bit_count() > budget
            totals["immediate"] += 1
            return
        assert not conflict and missing.bit_count() <= budget
        if op == 1:
            # Every listed progression must still lose a site. Pairwise
            # disjoint residual supports require distinct additional omissions.
            length = byte()
            assert missing.bit_count() + length > budget
            covered = 0
            for _ in range(length):
                index = byte() + 256 * byte()
                edge = edges[index]
                rest = edge & ~present
                assert not edge & missing and rest and not rest & covered
                covered |= rest
            totals["packing"] += 1
            return
        position = op - 2
        assert 0 <= position < half
        bit = 1 << position
        assert not bit & (present | missing)
        totals["split"] += 1
        check(present | bit, missing)
        check(present, missing | bit)

    check(0, 0)
    assert cursor == len(proof)
    print("Centered upper bound", dict(totals))


def check_witness(word, size, center):
    assert word.bit_length() <= 117 and word.bit_count() == size
    assert bool((word >> 58) & 1) == center
    assert all((word >> i) & 1 == (word >> (116-i)) & 1 for i in range(117))
    for row in progressions(58):
        assert not all((word >> (x + 58)) & 1 for x in row)


if __name__ == "__main__":
    check_witness(CENTERED, 61, True)
    check_witness(OFF_CENTER, 68, False)
    centered_upper_bound()
