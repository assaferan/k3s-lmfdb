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
import contextlib
import sys
import warnings

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

METHODS = ("auto", "hanke", "sage", "dh")



def same_genus(A, B):
    """A == B as genera, signatures included.

    Sage's GenusSymbol_global_ring.__eq__ compares only the local symbols, so for
    instance Genus(E8) == Genus(-E8) is True; the signature has to be compared too."""
    return A == B and A.signature_pair() == B.signature_pair()


class GenusCheckError(RuntimeError):
    """The split produced a matrix outside the input genus (raised only with strict=True)."""


@contextlib.contextmanager
def _hanke_overlattice():
    """Use Hanke's maximal overlattice inside the block only.

    install_fast_maximal_overlattice monkey-patches a Sage class for the whole process,
    and genus.py is imported by code that wants Sage's own method, so the previous method
    is put back afterwards. If a caller had already installed the patch, the previous
    method is the patched one, and it stays installed."""
    import sage.modules.free_quadratic_module_integer_symmetric as fqm
    from hanke_full import install_fast_maximal_overlattice
    cls = fqm.FreeQuadraticModule_integer_symmetric
    previous = install_fast_maximal_overlattice()
    try:
        yield
    finally:
        cls.maximal_overlattice = previous


def _constituent0(G, p):
    """The scale-1 Jordan constituent of G at p, as a symbol tuple, or None."""
    for c in G.local_symbol(p).symbol_tuple_list():
        if c[0] == 0:
            return c
    return None


def _unimodular_genus(a, b, odd):
    """Genus symbol of I_{a,b} (odd) or II_{a,b} (even, a = b mod 8)."""
    from sage.quadratic_forms.genera.genus import GenusSymbol_global_ring, Genus_Symbol_p_adic_ring
    d = a + b
    # Sage's 2-adic tuples are [scale, rank, unit part of det mod 8, type, oddity]
    det = (-1) ** b % 8
    sym = [[0, d, det, 1, (a - b) % 8]] if odd else [[0, d, det, 0, 0]]
    return GenusSymbol_global_ring((a, b), [Genus_Symbol_p_adic_ring(2, sym)])


def unimodular_gram(a, b, odd):
    """A Gram matrix of I_{a,b} = <1>^a + <-1>^b, or of II_{a,b} = U^min(a,b) + E8^(+-k)."""
    from sage.all import ZZ, matrix, diagonal_matrix, block_diagonal_matrix, CartanMatrix
    if odd:
        return diagonal_matrix(ZZ, [1] * a + [-1] * b)
    U = matrix(ZZ, 2, 2, [0, 1, 1, 0])
    E8 = matrix(ZZ, 8, 8, CartanMatrix(["E", 8]).list())
    m = min(a, b)
    blocks = [U] * m + [E8 if a > b else -E8] * (abs(a - b) // 8)
    return block_diagonal_matrix(blocks, subdivide=False) if blocks else matrix(ZZ, 0, 0)


def _complements(G, a, b, odd):
    """Genera H with I_{a,b} + H = G (odd) or II_{a,b} + H = G (even), or [].
    Only the scale-1 constituents change: at odd p its dimension drops by a+b and its
    sign by ((-1)^b / p); at 2 its dimension drops by a+b and, for odd W, its oddity by
    a-b. When the dimension left at 2 is even and W is odd, the complement may be of
    either type, so both are tried. Each candidate is kept only if Sage confirms that
    W + H is G, so correctness does not rest on this case analysis."""
    from sage.all import ZZ, kronecker
    from sage.quadratic_forms.genera.genus import GenusSymbol_global_ring, Genus_Symbol_p_adic_ring, is_2_adic_genus
    d = a + b
    W = _unimodular_genus(a, b, odd)
    primes = ZZ(2 * G.determinant()).prime_divisors()
    base = {}
    for p in primes:
        base[p] = [list(c) for c in G.local_symbol(p).symbol_tuple_list()]
    options_at_2 = []
    c2 = _constituent0(G, 2)
    m2 = c2[1] - d
    if m2 == 0:
        options_at_2 = [None]
    else:
        types = (1, 0) if (odd and m2 % 2 == 0) else ((c2[3],) if not odd else (1,))
        for t in types:
            odd_c = (c2[4] - (a - b)) % 8 if odd else c2[4]
            if t == 0 and odd_c != 0:
                continue
            # Unit part of det mod 8. Its class mod squares, (2/det), is forced (det W =
            # +-1 does not change it), but genus.py writes only the class (3 for both 3
            # and 5), while Sage's existence check for rank 1 wants the exact unit; so try
            # both units in the class and keep those for which the constituent exists.
            cls = (1, 7) if c2[2] % 8 in (1, 7) else (3, 5)
            for det in cls:
                cand = [0, m2, det, t, odd_c if t == 1 else 0]
                if is_2_adic_genus([cand]):
                    options_at_2.append(cand)
    out = []
    for c2new in options_at_2:
        local = []
        ok = True
        for p in primes:
            sym = [c for c in base[p] if c[0] != 0]
            c0 = _constituent0(G, p)
            if p == 2:
                if c2new is not None:
                    sym = [c2new] + sym
            else:
                m = c0[1] - d
                sign = c0[2] * kronecker((-1) ** b, p)
                if m < 0 or (m == 0 and sign != 1):
                    ok = False
                    break
                if m > 0:
                    sym = [[0, m, sign]] + sym
            if p != 2 and all(c[0] == 0 for c in sym):
                continue  # p no longer divides 2 det
            local.append(Genus_Symbol_p_adic_ring(p, sym))
        if not ok or c2new is None and any(len(l.symbol_tuple_list()) == 0 for l in local):
            continue
        n_plus, n_minus = G.signature_pair()
        try:
            H = GenusSymbol_global_ring((n_plus - a, n_minus - b), local)
        except Exception:
            continue
        # H exists: its only new constituents (scale 1, at each p) satisfy the existence
        # conditions of Conway-Sloane Ch. 15 (31) (checked above for p = 2; at odd p a
        # dimension-0 constituent needs sign +); the determinant conditions and the oddity
        # formula hold for H because they hold for G and for the unimodular W.
        if same_genus(W.direct_sum(H), G):
            out.append(H)
    return out


def split_unimodular(G):
    """
    Return (c, W, H) with G = c * (W + H) as genera: c is the content of G, W the Gram
    matrix of an explicit unimodular lattice (I_{a,b} if G/c is odd, U^j + E8^i if it is
    even) of the largest rank for which such H exists, and H the genus that is left
    (None if W is everything).
    """
    import lasVegas
    from sage.all import ZZ
    reduced, c = lasVegas.reduceGenus(G)
    n = reduced.dimension()
    n_plus, n_minus = reduced.signature_pair()
    odd = _constituent0(reduced, 2)[3] == 1
    primes = ZZ(2 * reduced.determinant()).prime_divisors()
    dmax = min(_constituent0(reduced, p)[1] for p in primes)
    if dmax == n:  # G/c is unimodular: is it I_{a,b} or II_{a,b} itself?
        if same_genus(_unimodular_genus(n_plus, n_minus, odd), reduced):
            return c, unimodular_gram(n_plus, n_minus, odd), None
        dmax = n - 1
    for d in range(dmax, 0, -1):
        for b in range(max(0, d - n_plus), min(d, n_minus) + 1):
            a = d - b
            if not odd and (a - b) % 8 != 0:
                continue
            for H in _complements(reduced, a, b, odd):
                return c, unimodular_gram(a, b, odd), (H if H.dimension() > 0 else None)
    return c, None, reduced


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
        with _hanke_overlattice():
            return G.representative()
    # "sage" is Sage's own method unless the caller installed the patch themselves.
    return G.representative()


def representative(G, method="auto", strict=False):
    """A Gram matrix over ZZ of a lattice in the genus G (a Sage GenusSymbol_global_ring).

    With method "auto" the matrix assembled from the split is checked to lie in G, as
    Sage's representative() checks its own output. If the check fails, a warning is
    issued and the representative is recomputed without the split; with strict=True,
    GenusCheckError is raised instead (the tests use this, so a fallback cannot hide a
    bug). strict has no effect for the other methods, which do not split."""
    from sage.all import ZZ
    from sage.quadratic_forms.genera.genus import Genus
    if method not in METHODS:
        raise ValueError(f"method must be one of {METHODS}")
    # dh returns a matrix over QQ with integral entries; callers want ZZ.
    M = _representative(G, method).change_ring(ZZ)
    if method == "auto" and not same_genus(Genus(M), G):
        msg = f"split representative is not in the genus {G}"
        if strict:
            raise GenusCheckError(msg)
        warnings.warn(msg + "; recomputing without the split")
        M = _run("hanke", G).change_ring(ZZ)
    return M


def _representative(G, method):
    if method != "auto":
        return _run(method, G)
    from sage.all import block_diagonal_matrix
    c, W, H = split_unimodular(G)
    if W is None:
        return c * _run(choose_method(H), H) if c != 1 else _run(choose_method(G), G)
    if H is None:
        return c * W
    return c * block_diagonal_matrix(W, _run(choose_method(H), H), subdivide=False)
