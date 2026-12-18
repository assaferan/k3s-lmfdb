"""
Round-trip test: genus_symbol_from_label(create_genus_label(s)) == s.
Run: sage -python tests/test_genus_label_roundtrip.py   (from lattices/)

Every signature (n_plus >= n_minus) of rank 1-6 and |det| <= 48, plus a few
determinants of rank 8-16. Covers the two ways the decoder had drifted from the
encoder: field 2 is n_plus, not n_plus - n_minus (indefinite genera), and
Jordan-rank fields exist only for primes p with p^2 | det (any genus where some
p || det). The Magma port (create_label.m) documents the same two corrections.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import genus as g


def run():
    grid = [(r, d) for r in range(1, 7) for d in range(1, 49)]
    grid += [(r, d) for r in (8, 12, 16) for d in (1, 2, 12, 27, 64, 225)]
    n = 0
    for rank, d in grid:
        for n_minus in range(rank // 2 + 1):
            det = d if n_minus % 2 == 0 else -d
            for s in g.all_genus_symbols(rank - n_minus, n_minus, det, only_even=False):
                label = g.create_genus_label(s)
                assert g.genus_symbol_from_label(label) == s, label
                n += 1
    print(f"PASS: {n} labels")


if __name__ == "__main__":
    run()
