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
import genus_representative as gr
from genus_representative import representative, split_unimodular, same_genus
import sage.modules.free_quadratic_module_integer_symmetric as fqm

SAGE_MAXIMAL_OVERLATTICE = fqm.FreeQuadraticModule_integer_symmetric.maximal_overlattice


def check(s, method):
    M = representative(s, method=method, strict=True)
    # Hanke's patch must not outlive the call (genus.py:857-862).
    assert fqm.FreeQuadraticModule_integer_symmetric.maximal_overlattice is SAGE_MAXIMAL_OVERLATTICE
    assert M.base_ring() == ZZ and M.is_symmetric(), (g.create_genus_label(s), method)
    assert same_genus(Genus(M), s), f"{method}: wrong genus for {g.create_genus_label(s)}"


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
    # genera with content c > 1: scale a grid of small genera by c, including
    # contents with two prime factors
    for rank in (3, 4, 5):
        for d in (1, 2, 3, 5):
            for s in g.all_genus_symbols(rank, 0, d, only_even=False):
                for c in (2, 3, 6, 15):
                    t = Genus(c * s.representative())
                    assert t.signature_pair() == s.signature_pair()
                    assert split_unimodular(t)[0] == c
                    cases["content > 1"] += 1
                    check(t, "auto")
                    n += 1
    for k in cases:
        assert cases[k] > 0, f"no case with {k}"
    check_signature()
    check_fallback()
    print(f"PASS: {n} genera, {cases}")


def check_signature():
    """same_genus tells apart genera that Sage's == confuses (E8 and -E8), and the
    split returns the right signature for unimodular even genera of both signs."""
    from sage.all import matrix, CartanMatrix
    E8 = matrix(ZZ, 8, 8, CartanMatrix(["E", 8]).list())
    assert Genus(E8) == Genus(-E8) and not same_genus(Genus(E8), Genus(-E8))
    for G in (Genus(E8), Genus(-E8), Genus(E8.block_sum(-E8))):
        check(G, "auto")


def check_fallback():
    """A split result outside the genus is caught: strict raises, otherwise a warning
    and a correct representative computed without the split."""
    import warnings
    s = g.all_genus_symbols(5, 0, 12, only_even=False)[0]
    good = gr._representative
    gr._representative = lambda G, method: 2 * good(G, method)  # wrong genus
    try:
        try:
            representative(s, strict=True)
            raise AssertionError("strict did not raise")
        except gr.GenusCheckError:
            pass
        with warnings.catch_warnings(record=True) as w:
            warnings.simplefilter("always")
            M = representative(s)
        ours = [x for x in w if "not in the genus" in str(x.message)]
        assert len(ours) == 1 and same_genus(Genus(M), s)
    finally:
        gr._representative = good


if __name__ == "__main__":
    run()
