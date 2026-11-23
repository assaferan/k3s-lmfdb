// Theta series of positive definite lattices by gluing mutually orthogonal blocks
// A_t of L: theta_L is the sum over the glue group H (the image of L in the product
// of the P_t/A_t, P_t the projection of L) of products of coset theta series, each of
// which enumerates a lattice of rank <= BlockRank instead of L (see ThetaSeriesGlued).

declare verbose ThetaGlue, 1;

// Coset theta series of X + r for norms <= N, as q^off * sum_k counts[k+1] q^k:
// the coset is in the dual of X, so its norms are all off = |r|^2 mod 1.  The norm
// range is cut into slices of boundedly many vectors, so memory stays bounded.
function coset_theta(X, r, N, slices)
    R := Matrix(Rationals(), 1, Rank(X), Eltseq(r));
    off := FractionalPart((R * ChangeRing(GramMatrix(X), Rationals()) * Transpose(R))[1, 1]);
    counts := [0 : i in [0..N]];
    lo := 0;
    started := false;
    for j in [1..slices] do
        hi := (j eq slices) select N else Floor(N * (j / slices)^(2 / Rank(X)));
        if hi le lo and j lt slices then continue; end if;
        // [lo, hi] closed, so skip the endpoint shared with a slice already counted
        // (not by slice number: an empty first slice is skipped and counts nothing)
        M := Multiset([c[2] : c in CloseVectors(X, -r, lo, hi)]);
        for nm in MultisetToSet(M) do
            if started and nm eq lo then continue; end if;
            counts[Integers() ! (nm - off) + 1] +:= Multiplicity(M, nm);
        end for;
        started := true;
        lo := hi;
    end for;
    return off, counts;
end function;

// The blocks of ThetaSeriesGlued: the Gram matrix G of an LLL-reduced basis of L,
// and the bases of the blocks as rows of coordinates in that basis.
function glue_blocks(L, BlockRank)
    Z := Integers();
    n := Rank(L);
    // Reduce the Gram matrix alone, not L: LLL(L) reuses whatever basis earlier calls
    // on L (Minimum, Determinant, ThetaSeries) left behind, seed-dependently, and the
    // glue group of KAPPA14.1 at block rank 4 ranged over 9216 to 8609280 classes.
    G := ChangeRing(LLLGram(ChangeRing(GramMatrix(L), Z)), Z);
    // Balanced block ranks r_1, ..., r_m <= BlockRank (at least two blocks).
    // Block t is the orthogonal complement of e_1..e_{s_(t-1)} inside the span
    // of e_1..e_{s_t}, s_t = r_1 + ... + r_t, so the blocks are mutually
    // orthogonal and their sum has finite index in L.
    m := Max(2, Ceiling(n / BlockRank));
    sizes := [n div m + (i le n mod m select 1 else 0) : i in [1..m]];
    cum := [&+sizes[1..t] : t in [1..m]];
    blocks := [* *];
    for t in [1..m] do
        st := cum[t]; sp := t eq 1 select 0 else cum[t - 1];
        if sp eq 0 then
            K := IdentityMatrix(Z, st);
        else
            K := BasisMatrix(Kernel(Submatrix(G, 1, 1, st, sp)));   // x in Z^st with x G e_j = 0, j <= sp
        end if;
        Append(~blocks, HorizontalJoin(K, ZeroMatrix(Z, Nrows(K), n - st)));
    end for;
    assert [Nrows(B) : B in blocks] eq sizes;
    return G, blocks, sizes;
end function;

intrinsic ThetaGlueClasses(L::Lat : BlockRank := 3) -> RngIntElt, SeqEnum
{The number of glue classes ThetaSeriesGlued(L, N : BlockRank := BlockRank) sums a
product of coset series over: the index in L of the sum of its blocks.  Also, for
each block X, the triple <rank, determinant, [P_X : X]>, where P_X is the projection
of L to X, so [P_X : X] cosets of X get a coset series.  Neither depends on N.}
    require Rank(L) ge 2 : "L must have rank at least 2";
    require forall{x : x in Eltseq(GramMatrix(L)) | IsIntegral(x)} : "L must be integral";
    Z := Integers(); Q := Rationals();
    G, blocks := glue_blocks(L, BlockRank);
    stats := [];
    for B in blocks do
        Gb := ChangeRing(B * G * Transpose(B), Q);
        pr := ChangeRing(G * Transpose(B), Q) * Gb^-1;   // L's basis projected, X-coordinates
        d := LCM([Denominator(x) : x in Eltseq(pr)]);
        H := HermiteForm(ChangeRing(d * pr, Z));
        bas := Matrix([r : r in Rows(H) | not IsZero(r)]);
        Append(~stats, <Nrows(Gb), Z ! Determinant(Gb), Z ! (d^Nrows(Gb) / Abs(Determinant(bas)))>);
    end for;
    ok, idx := IsSquare(&*[t[2] : t in stats] div Determinant(G));
    assert ok;
    return idx, stats;
end intrinsic;

intrinsic ThetaSeriesGlued(L::Lat, N::RngIntElt : MaxVectorsPerCall := 10^6, BlockRank := 3) -> RngSerPowElt
{The theta series, the sum of q^(x.x) over x in L, of the positive definite integral
lattice L to absolute precision N + 1, the same series as ThetaSeries(L, N).
It is computed by gluing the coset theta series of mutually orthogonal
sublattices of rank at most BlockRank, so it enumerates about N^(BlockRank/2)
vectors per coset instead of the N^(n/2) that ThetaSeries enumerates.  The
default BlockRank 3 was fastest on ranks 6-12 at N = 149 (rank 12: about 0.1 s
per lattice; 2 makes the glue group and the denominators too large).
MaxVectorsPerCall bounds the vectors held in memory at once.}
    require IsPositiveDefinite(GramMatrix(L)) : "L must be positive definite";
    require BlockRank ge 1 : "BlockRank must be positive";
    Z := Integers(); Q := Rationals();
    G0 := GramMatrix(L);
    require forall{x : x in Eltseq(G0) | IsIntegral(x)} : "L must be integral";
    n := Rank(L);
    PS<q> := PowerSeriesRing(Z);
    if n le 1 or N le 0 then
        return PS ! Eltseq(ThetaSeries(L, N)) + O(q^(N + 1));
    end if;
    G, blocks, sizes := glue_blocks(L, BlockRank);
    m := #blocks;
    // per block: Gram, projection coordinates of L's basis, P_X basis and class map
    function projection_data(pr)
        d := LCM([Denominator(x) : x in Eltseq(pr)]);
        H := HermiteForm(ChangeRing(d * pr, Z));
        bas := (1 / d) * ChangeRing(Matrix([r : r in Rows(H) | not IsZero(r)]), Q);
        inv := bas^-1;                                   // X-coordinates -> P_X coordinates
        F := FreeAbelianGroup(Nrows(bas));
        Qt, pi := quo<F | [F ! Eltseq(ChangeRing(r, Z)) : r in Rows(inv)]>;
        cls := func<v | pi(F ! Eltseq(ChangeRing(v * inv, Z)))>;
        return bas, Qt, pi, cls;
    end function;
    GX := [* *]; PR := [* *]; BAS := [* *]; QT := []; PI := [* *]; CLS := [* *];
    for B in blocks do
        Gb := ChangeRing(B * G * Transpose(B), Q);
        pr := ChangeRing(G * Transpose(B), Q) * Gb^-1;
        bas, Qt, pi, cls := projection_data(pr);
        Append(~GX, Gb); Append(~PR, pr); Append(~BAS, bas);
        Append(~QT, Qt); Append(~PI, pi); Append(~CLS, cls);
    end for;
    // H = image of L in the sum of the P_X/X, generated by the images of L's basis
    D, inj, proj := DirectSum(QT);
    H := sub<D | [&+[inj[t](CLS[t](PR[t][i])) : t in [1..m]] : i in [1..n]]>;
    // slices per coset call, from the volume estimate of the vector count
    function nslices(Gb)
        r := Nrows(Gb);
        vol := Pi(RealField(10))^(r / 2) / Gamma(RealField(10) ! (r / 2 + 1));
        est := vol * N^(r / 2) / Sqrt(RealField(10) ! Determinant(Gb));
        return Max(1, Ceiling(est / MaxVectorsPerCall));
    end function;
    // Products are taken in q with integral exponents: the fractional offsets of
    // a glued tuple sum to an integer (x in L has integral norm), which shifts
    // the product.  So the degree is N, whatever the denominators of the P_t.
    S<t> := PowerSeriesRing(Z, N + 1);
    XL := [* LatticeWithGram(ChangeRing(GX[b], Z)) : b in [1..m] *];
    SL := [nslices(GX[b]) : b in [1..m]];
    TH := [AssociativeArray() : b in [1..m]];
    OFF := [AssociativeArray() : b in [1..m]];
    tot := S ! 0;
    for h in H do
        prod := S ! 1; shift := 0;
        for b in [1..m] do
            c := proj[b](D ! h);
            if not IsDefined(TH[b], c) then
                r := RSpace(Q, sizes[b]) ! (Vector(Q, Eltseq(c @@ PI[b])) * BAS[b]);
                off, counts := coset_theta(XL[b], r, N, SL[b]);
                TH[b][c] := (S ! counts) + O(t^(N + 1));
                OFF[b][c] := off;
            end if;
            prod *:= TH[b][c];
            shift +:= OFF[b][c];
        end for;
        shift := Z ! shift;                    // integral: the offsets of L's vectors
        if shift le N then tot +:= t^shift * prod; end if;
    end for;
    vprintf ThetaGlue, 1 : "rank %o = %o, %o glue classes, coset thetas %o\n",
        n, sizes, #H, [#Keys(T) : T in TH];
    return PS ! [Coefficient(tot, k) : k in [0..N]] + O(q^(N + 1));
end intrinsic;

intrinsic ThetaGlueBlockRank(L::Lat) -> RngIntElt
{The block rank ThetaSeriesFast may glue L with, or 0 when it always calls
ThetaSeries: for rank below 6 or a lattice that is not integral.  From rank 14 on
it is 4: with blocks of rank 3 the glue group is far larger (on the 99
representatives of 16.16.9.01.61, median 18183 classes against 440 with blocks of
rank 4).}
    if Rank(L) ge 6 and forall{x : x in Eltseq(GramMatrix(L)) | IsIntegral(x)} then
        // 40 representatives of 16.16.9.01.61 and their duals to N = 149, capped at
        // 30 s each: 421 s and 72 of 80 finished with blocks of rank 3, 93 s and 79
        // with rank 4; the same series where both finished.
        return (Rank(L) ge 14) select 4 else 3;
    end if;
    return 0;
end intrinsic;

intrinsic ThetaSeriesCosts(L::Lat, N::RngIntElt : GlueCostScale := 1) -> FldReElt, FldReElt, RngIntElt
{Predicted seconds for ThetaSeries(L, N) and for ThetaSeriesGlued(L, N) at the block
rank ThetaGlueBlockRank(L), and the number of glue classes at that block rank; the
second is -1 and the third 0 when that is 0.  ThetaSeries is charged
per vector of norm at most N, at a rate growing with the rank, the glued series per
glue class and block and per vector its coset series enumerate (volume estimates);
GlueCostScale scales the latter.}
    R := RealField(10);
    vol := func<r, det | Pi(R)^(r / 2) / Gamma(R ! (r / 2 + 1)) * (R ! Max(N, 0))^(r / 2) / Sqrt(R ! det)>;
    // max(5, n - 4) * 10^-9 s per vector at rank n: on 139 runs of ThetaSeries of 0.2-34 s
    // at rank 7-16, N = 15-149, measured/predicted has median 0.95, range 0.70-1.56.
    enum := Max(5, Rank(L) - 4) * 10^-9 * vol(Rank(L), Determinant(L));
    br := ThetaGlueBlockRank(L);
    if br eq 0 then return enum, R ! -1, 0; end if;
    // In-sample on the 201 runs of ThetaSeriesGlued(L, 149) of 0.2-30 s it was fitted on (rank
    // 7-16, blocks of rank 3 and 4): median prediction/time 1.04, under 0.5 for 3.  At most
    // 76230 classes there, so larger glue groups are extrapolated.
    classes, stats := ThetaGlueClasses(L : BlockRank := br);
    cosetvecs := &+[t[3] * vol(t[1], t[2]) : t in stats];
    return enum, (R ! GlueCostScale) * (7 * 10^-5 * #stats * classes + 7 * 10^-7 * cosetvecs), classes;
end intrinsic;

intrinsic ThetaSeriesFast(L::Lat, N::RngIntElt) -> RngSerPowElt
{The theta series of the positive definite lattice L to absolute precision N + 1,
the same series as ThetaSeries(L, N): by ThetaSeriesGlued when ThetaSeriesCosts
predicts it is cheaper and the glue group has at most 76230 classes, the largest
the prediction was fitted on; this needs rank at least 6 and L integral (rank 7 at
N = 149: ThetaSeries 0.3 s, ThetaSeriesGlued 0.01 s per lattice; ThetaSeries cannot
reach N = 149 at rank 10-12 at all).  By ThetaSeries otherwise.}
    // Not when the glue group is large: a rank 7 lattice of det 443^2 has over 770000
    // glue classes (over 60 s glued) where ThetaSeries takes under 0.01 s.  Beyond the
    // fitted range the prediction is unchecked, and this has no time limit (HashLat).
    enum, glued, classes := ThetaSeriesCosts(L, N);
    if glued ge 0 and glued lt enum and classes le 76230 then
        return ThetaSeriesGlued(L, N : BlockRank := ThetaGlueBlockRank(L));
    end if;
    return ThetaSeries(L, N);
end intrinsic;
