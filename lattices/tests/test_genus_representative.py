"""
Regression test for genus_representative.representative.
Run: sage -python tests/test_genus_representative.py   (from lattices/)

For every genus of rank 3-8, signature (n,0) or (n-1,1), |det| <= 24, even or
odd, each method must return a Gram matrix whose genus is the given symbol.
"auto" is tested in each case of the split: nothing splits off, an odd W =
I_{a,b}, an even W = U^j + E8^i, all of G is W (unimodular genera), and a
content c > 1 (the scaled grid below; c = 3 * I_3 used to fail, see
lasVegas.reduceGenus). Rank goes up to 18 at det 1-4 so that E8 and U both occur.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from sage.all import ZZ
from sage.quadratic_forms.genera.genus import Genus

import genus as g
from genus_representative import representative, split_unimodular


def check(s, method):
    M = representative(s, method=method)
    assert M.base_ring() == ZZ and M.is_symmetric(), (g.create_genus_label(s), method)
    assert Genus(M) == s, f"{method}: wrong genus for {g.create_genus_label(s)}"


def run():
    cases = {"no split": 0, "odd W": 0, "even W": 0, "all split": 0, "content > 1": 0}
    n = 0
    grid = [(rank, d) for rank in range(3, 9) for d in range(1, 25)]
    grid += [(rank, d) for rank in range(9, 19) for d in range(1, 5)]
    for rank, d in grid:
        for n_minus in (0, 1):
            if True:
                det = d if n_minus % 2 == 0 else -d
                for s in g.all_genus_symbols(rank - n_minus, n_minus, det, only_even=False):
                    c, W, H = split_unimodular(s)
                    if W is None:
                        cases["no split"] += 1
                    else:
                        cases["odd W" if any(W[i, i] % 2 for i in range(W.nrows())) else "even W"] += 1
                        cases["all split"] += H is None
                    cases["content > 1"] += c > 1
                    for method in ("auto", "hanke", "dh"):
                        check(s, method)
                    n += 1
    # genera with content c > 1: scale a grid of small genera by 2 and 3
    for rank in (3, 4, 5):
        for d in (1, 2, 3, 5):
            for s in g.all_genus_symbols(rank, 0, d, only_even=False):
                for c in (2, 3):
                    t = Genus(c * s.representative())
                    assert split_unimodular(t)[0] == c
                    cases["content > 1"] += 1
                    check(t, "auto")
                    n += 1
    for k in cases:
        assert cases[k] > 0, f"no case with {k}"
    print(f"PASS: {n} genera, {cases}")


if __name__ == "__main__":
    run()
