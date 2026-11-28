"""Replay the unconditional exponent-11 factor, pair, counting and conditional assertions."""
from charged_leaves11 import upper, TARGET
from joint11 import search


def run(required=(), absent=()):
    return search(500, 10000, 8, set(required), set(absent), 1)


if __name__ == '__main__':
    for p in (5, 11):
        assert upper((p,)) < TARGET
    total, compulsory, minima = run()
    assert total == 3549 and compulsory == {5, 11}
    assert [minima[t] for t in (31, 53, 71, 127, 191)] == [4, 5, 6, 7, 8]
    for missing in ((19, 23), (19, 31), (23, 31)):
        assert run((5, 11), missing)[0] == 0
    for absent, necessary in [(19, {23, 31, 43, 47, 61}), (23, {19, 31}), (31, {19, 23, 37})]:
        survivors, common, _ = run((5, 11), (absent,))
        assert survivors and necessary <= common
    print('All exponent-11 assertions reproduced.')
