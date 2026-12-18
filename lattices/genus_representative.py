"""
One integral lattice in a given genus: the best of the methods we have.

    from genus_representative import representative
    M = representative(G)                 # method="auto"
    M = representative(G, method="dh")    # force one method

Methods
-------
sage   Sage's GenusSymbol_global_ring.representative() (Brandhorst, following
       Kirschmer, Algorithm 3.5.6): rational representative, maximal overlattice,
       local modifications.
hanke  The same, with the maximal overlattice computed by Hanke's algorithm
       (hanke_full.maximal_overlattice_2).
dh     Dubey-Holenstein (lasVegas.dubeyHolensteinLatticeRepresentative).
auto   Scale by the content and split off the unimodular diagonal part
       <1,...,1> that the local symbols allow, then run choose_method() on the
       genus that is left, and put the pieces back together.

The split: if G = c * (<1>^k + G') as genera (lasVegas.reduceGenus and
lasVegas.removeTrivialTerms, by Benny Wang, decide the largest such k from the
genus symbol), then c * (I_k + M') is in G for any M' in G'. The rank of G' is
often far below that of G (median 3 for odd genera at rank 10, |det| <= 64), and
every method's cost grows with the rank.

choose_method() is set from the timings in lattices/bench/ (see its docstring).
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

METHODS = ("auto", "hanke", "sage", "dh")

_hanke_installed = False


def _install_hanke():
    global _hanke_installed
    if not _hanke_installed:
        from hanke_full import install_fast_maximal_overlattice
        install_fast_maximal_overlattice()
        _hanke_installed = True


def split_unimodular(G):
    """
    Return (c, k, H) with G = c * (<1>^k + H) as genera, k as large as the local
    symbols allow (k <= n_plus). H is None when k is the whole rank.
    """
    import lasVegas
    reduced, c = lasVegas.reduceGenus(G)
    H = lasVegas.removeTrivialTerms(reduced)
    k = G.dimension() - H.dimension()
    return c, k, (H if H.dimension() > 0 else None)


def choose_method(H):
    """
    The method to run on H, the genus left after the split.

    Set from lattices/bench/results/sage10.10_*: Hanke wins on even genera at
    every rank measured, and on odd genera the two are close only when nothing
    split off; see the paper's Section "Implementation and experiments".
    """
    return "hanke"


def _run(method, G):
    if method == "dh":
        import lasVegas
        return lasVegas.dubeyHolensteinLatticeRepresentative(G)
    if method == "hanke":
        _install_hanke()
    # "sage" relies on representative() not having been patched in this process;
    # do not mix "sage" with "hanke" in one process if you are timing them.
    return G.representative()


def representative(G, method="auto"):
    """A Gram matrix over ZZ of a lattice in the genus G (a Sage GenusSymbol_global_ring)."""
    from sage.all import ZZ
    if method not in METHODS:
        raise ValueError(f"method must be one of {METHODS}")
    # dh returns a matrix over QQ with integral entries; callers want ZZ.
    return _representative(G, method).change_ring(ZZ)


def _representative(G, method):
    if method != "auto":
        return _run(method, G)
    from sage.all import ZZ, identity_matrix, block_diagonal_matrix
    c, k, H = split_unimodular(G)
    if H is None:
        return c * identity_matrix(ZZ, k)
    if k == 0 and c == 1:
        return _run(choose_method(G), G)
    M = _run(choose_method(H), H)
    if k == 0:
        return c * M
    return c * block_diagonal_matrix(identity_matrix(ZZ, k), M)
