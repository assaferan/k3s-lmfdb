"""
Print one integral lattice in every genus of a given rank, signature and determinant.

This is the algorithm of "Efficient enumeration of quadratic lattices"
(arXiv:2601.18990) on its own, without the rest of the pipeline. It needs only Sage;
Magma is not used.

Examples (from lattices/):

  sage -python representatives.py --rank 4 --det 12
  sage -python representatives.py --rank 5 --nminus 1 --det 16 --odd
  sage -python representatives.py --rank 8 --det 1 --method dh

--method hanke (default) is the algorithm of the paper: Sage's representative()
(Brandhorst, following Kirschmer) with the maximal overlattice computed by Hanke's
algorithm (hanke_full.py). 'sage' is Sage's own representative(), and 'dh' is
Dubey-Holenstein (lasVegas.py). Every output is checked: the genus of the printed
Gram matrix must equal the requested genus symbol.
"""
import argparse
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--rank", type=int, required=True)
    ap.add_argument("--nminus", type=int, default=0, help="number of negative eigenvalues (default 0)")
    ap.add_argument("--det", type=int, required=True, help="absolute value of the determinant")
    ap.add_argument("--odd", action="store_true", help="include odd lattices (default: even only)")
    ap.add_argument("--method", choices=("hanke", "sage", "dh"), default="hanke")
    args = ap.parse_args()

    from sage.quadratic_forms.genera.genus import Genus
    import genus as g

    if args.method == "hanke":
        from hanke_full import install_fast_maximal_overlattice
        install_fast_maximal_overlattice()
    if args.method == "dh":
        import lasVegas
        rep = lasVegas.dubeyHolensteinLatticeRepresentative
    else:
        rep = lambda s: s.representative()

    n_plus = args.rank - args.nminus
    det = args.det if args.nminus % 2 == 0 else -args.det
    t0 = time.perf_counter()
    syms = g.all_genus_symbols(n_plus, args.nminus, det, only_even=not args.odd)
    print(f"# {len(syms)} genera of signature ({n_plus},{args.nminus}), determinant {det}, "
          f"{'all' if args.odd else 'even'} lattices; method {args.method}")
    for s in syms:
        M = rep(s)
        assert Genus(M) == s, f"wrong genus for {g.create_genus_label(s)}"
        print(g.create_genus_label(s))
        print(M)
        print()
    print(f"# done in {time.perf_counter() - t0:.2f}s")


if __name__ == "__main__":
    main()
