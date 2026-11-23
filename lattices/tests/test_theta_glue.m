// ThetaSeriesGlued must return exactly ThetaSeries(L, N): same coefficients,
// same absolute precision, so Eltseq gives the same stored sequence.
AttachSpec("lattices.spec");
load "tests/assertions.m";

procedure() // forcing magma to read the full input before forking (ThetaSeriesIncremental)
results := NewResults();

Z := Integers();
same := function(L, N)
    a := ThetaSeriesGlued(L, N);
    b := ThetaSeries(L, N);
    return Eltseq(a) eq Eltseq(b) and AbsolutePrecision(a) eq AbsolutePrecision(b);
end function;

// root lattices, unimodular lattices, odd and even, ranks 2-8
for name in ["A2", "A5", "D4", "D6", "E6", "E7", "E8", "A3A1"] do
    AssertTrue(~results, same(LatticeWithGram(CartanMatrix(name)), 24), "glued theta of " cat name);
end for;
for n in [2, 3, 7] do
    AssertTrue(~results, same(StandardLattice(n), 24), Sprintf("glued theta of Z^%o", n));
end for;
// a non-diagonal odd lattice whose halves have nontrivial glue
L := LatticeWithGram(Matrix(Z, 3, 3, [2,1,0, 1,3,1, 0,1,5]));
AssertTrue(~results, same(L, 40), "glued theta of a rank-3 det-23 lattice");
// a scrambled basis must not matter
E8 := LatticeWithGram(CartanMatrix("E8"));
U := Matrix(Z, 8, 8, [1,2,0,0,0,0,0,1, 0,1,3,0,0,0,0,0, 0,0,1,1,0,0,0,0, 0,0,0,1,0,0,0,0,
                       0,0,0,0,1,2,0,0, 0,0,0,0,0,1,0,0, 0,0,0,0,0,0,1,1, 0,0,0,0,0,0,0,1]);
AssertTrue(~results, same(LatticeWithGram(U * GramMatrix(E8) * Transpose(U)), 24), "glued theta of scrambled E8");
// an odd rank-10 lattice (I + J with one diagonal entry raised) and its rescaled dual
G := Matrix(Z, 10, 10, [2,1,1,1,1,1,1,1,1,1, 1,2,1,1,1,1,1,1,1,1, 1,1,2,1,1,1,1,1,1,1,
    1,1,1,2,1,1,1,1,1,1, 1,1,1,1,2,1,1,1,1,1, 1,1,1,1,1,2,1,1,1,1, 1,1,1,1,1,1,2,1,1,1,
    1,1,1,1,1,1,1,2,1,1, 1,1,1,1,1,1,1,1,2,1, 1,1,1,1,1,1,1,1,1,3]);
L := LatticeWithGram(G);
AssertTrue(~results, same(L, 30), "glued theta of a rank-10 lattice");
AssertTrue(~results, same(Dual(L), 30), "glued theta of its rescaled dual");
// every block size must give the same series
for b in [2, 3, 4, 5, 9] do
    AssertTrue(~results, Eltseq(ThetaSeriesGlued(L, 30 : BlockRank := b)) eq Eltseq(ThetaSeries(L, 30)),
        Sprintf("glued theta of the rank-10 lattice with BlockRank %o", b));
end for;
// slicing the norm range must not change the answer
a := ThetaSeriesGlued(L, 30 : MaxVectorsPerCall := 50);
AssertTrue(~results, Eltseq(a) eq Eltseq(ThetaSeries(L, 30)), "glued theta with many slices");
// with one or two vectors per call the first slice can be empty; the norm-0 vector
// must still be counted (E8 gave 200, 0, 2070 instead of 1, 0, 240)
for name in ["E8", "D4", "A3"], mv in [1, 2] do
    M := LatticeWithGram(CartanMatrix(name));
    AssertTrue(~results, Eltseq(ThetaSeriesGlued(M, 30 : MaxVectorsPerCall := mv)) eq Eltseq(ThetaSeries(M, 30)),
        Sprintf("glued theta of %o with MaxVectorsPerCall %o", name, mv));
end for;
// ThetaSeriesFast dispatches: glued from rank 6, ThetaSeries below or when not integral
for M in [LatticeWithGram(CartanMatrix("A4")), E8, Dual(E8 : Rescale := false), Dual(LatticeWithGram(CartanMatrix("D6")) : Rescale := false)] do
    AssertTrue(~results, Eltseq(ThetaSeriesFast(M, 20)) eq Eltseq(ThetaSeries(M, 20)),
        Sprintf("ThetaSeriesFast, rank %o, det %o", Rank(M), Determinant(M)));
end for;

// from rank 14 on the glued series uses blocks of rank 4: an odd rank-15 lattice
// (I + J, rescaled dual too) and an even rank-16 one (E8 + D8)
G := IdentityMatrix(Z, 15) + Matrix(Z, 15, 15, [1 : i in [1..225]]);
G[15, 15] +:= 2;
for M in [LatticeWithGram(G), Dual(LatticeWithGram(G)),
          LatticeWithGram(DiagonalJoin(CartanMatrix("E8"), CartanMatrix("D8")))] do
    AssertEqual(~results, ThetaGlueBlockRank(M), 4, Sprintf("block rank 4 at rank %o", Rank(M)));
    AssertTrue(~results, Eltseq(ThetaSeriesGlued(M, 12 : BlockRank := ThetaGlueBlockRank(M)))
        eq Eltseq(ThetaSeries(M, 12)), Sprintf("glued theta, rank %o, det %o", Rank(M), Determinant(M)));
    AssertTrue(~results, Eltseq(ThetaSeriesFast(M, 12)) eq Eltseq(ThetaSeries(M, 12)),
        Sprintf("ThetaSeriesFast, rank %o, det %o", Rank(M), Determinant(M)));
end for;
AssertEqual(~results, ThetaGlueBlockRank(LatticeWithGram(IdentityMatrix(Z, 13))), 3, "block rank 3 at rank 13");

// main's ThetaSeriesIncremental (7f06c1a) as FillGenus runs it: each step gets the whole budget
// plus TimeoutCall's 1 s, as its charged time read 0.  Returns the precision it stores, whether
// a step it finished came within 0.5 s of its limit, and the steps it finished.  Run on the same
// machine, so the checks below do not depend on its speed.
main_incremental := function(L, target_prec, timeout)
    best_prec := 0; close := false; done := [];
    prec := Maximum(16, Minimum(L) + 4);
    while prec le target_prec do
        current_prec := Minimum(prec, target_prec);
        t0 := Realtime();
        success := TimeoutCall(timeout, ThetaSeries, <L, current_prec - 1>, 1);
        if not success then break; end if;
        close := close or Realtime(t0) gt timeout + 0.5;
        best_prec := current_prec;
        Append(~done, current_prec);
        if current_prec ge target_prec then break; end if;
        prec *:= 2;
    end while;
    return best_prec, close, done;
end function;
// at least main's precision, unless main finished a step within timing noise of its limit
at_least_main := function(L, target_prec, timeout, prec)
    mp, close := main_incremental(L, target_prec, timeout);
    return prec ge mp or close, mp, close;
end function;
// at least main's precision, and, when the glued step did not finish (no key target_prec),
// every doubling step main's loop finished was finished too; unless main finished a step
// within timing noise of its limit
doubled_as_main := function(L, target_prec, timeout, prec, el)
    mp, close, done := main_incremental(L, target_prec, timeout);
    ok := prec ge mp and (target_prec in Keys(el) or forall{p : p in done | p in Keys(el)});
    return ok or close, mp, done;
end function;

// ThetaSeriesIncremental must reach its target, not stop at the last power-of-two step
// below it (it used to stop at 128 for a target of 150)
th, prec := ThetaSeriesIncremental(E8, 150, 120);
AssertEqual(~results, prec, 150, "ThetaSeriesIncremental reaches precision 150");
AssertTrue(~results, th eq Eltseq(ThetaSeries(E8, 149)), "and returns the right coefficients");

// A large glue group must not be glued (a rank-7 lattice of det 443^2 has over 770000
// glue classes, over 60 s glued, against under 0.01 s for ThetaSeries).  A single glued step that
// timed out stored precision 0 here; main's doubling reaches 150.
L := LatticeWithGram(Matrix(Z, 7, 7, [15,3,-4,-6,-7,1,-3, 3,14,-3,5,5,-1,-1, -4,-3,11,-2,-4,2,9,
    -6,5,-2,11,13,-3,-7, -7,5,-4,13,18,-8,-12, 1,-1,2,-3,-8,15,8, -3,-1,9,-7,-12,8,18]));
th, prec, el := ThetaSeriesIncremental(L, 150, 10);
AssertEqual(~results, prec, 150, "large glue group: ThetaSeriesIncremental reaches 150");
AssertTrue(~results, 16 in Keys(el), "large glue group: by doubling ThetaSeries, not gluing");
AssertTrue(~results, th eq Eltseq(ThetaSeries(L, 149)), "large glue group: right coefficients");
AssertTrue(~results, Eltseq(ThetaSeriesFast(L, 149)) eq th, "large glue group: ThetaSeriesFast");
// Dual(BW16), scrambled: main stores precision 16 (ThetaSeries to 15 takes 0.6 s), a
// single glued step timed out and stored 0.
SetSeed(3);
B := Lattice(LatticeDatabase(), "LAMBDA16");
T := RandomSLnZ(16, 30, 12);
B := Dual(LatticeWithGram(T * GramMatrix(B) * Transpose(T)));
_, prec := ThetaSeriesIncremental(B, 150, 8);
ok, mp := at_least_main(B, 150, 8, prec);
AssertTrue(~results, ok, Sprintf("Dual(BW16): precision %o, at least main's %o", prec, mp));
// If the glued step does not finish, doubling takes over: force it (GlueCostScale 0) where it
// cannot finish in the budget.
th, prec, el := ThetaSeriesIncremental(L, 150, 3 : GlueCostScale := 0);
ok, mp := doubled_as_main(L, 150, 3, prec, el);
AssertTrue(~results, ok and 16 in Keys(el),
    Sprintf("timed-out glued step: doubling still reaches %o, at least main's %o", prec, mp));

// FillGenus charges glued steps that time out to a glue budget per genus (the 4th value is
// what to charge).  With none left, no glued step is tried; with 2 s, it gets 2 s, not the
// 10 s its doubling step gets; and once that is spent, the next series tries none.
t0 := Realtime();
th, prec, el, lost := ThetaSeriesIncremental(L, 150, 10 : GlueCostScale := 0, GlueBudget := 0);
AssertTrue(~results, lost eq 0 and prec eq 150 and Realtime(t0) lt 5,
    Sprintf("glue budget 0: no glued step (%o s charged, precision %o)", lost, prec));
glue_budget := 2;
th, prec, el, lost := ThetaSeriesIncremental(L, 150, 10 : GlueCostScale := 0, GlueBudget := Max(0, glue_budget));
glue_budget -:= lost;
AssertTrue(~results, lost ge 1 and lost lt 5 and prec eq 150,
    Sprintf("glue budget 2: the glued step gets 2 s (%o s charged, precision %o)", lost, prec));
th, prec, el, lost := ThetaSeriesIncremental(L, 150, 10 : GlueCostScale := 0, GlueBudget := Max(0, glue_budget));
AssertTrue(~results, lost eq 0 and prec eq 150,
    Sprintf("glue budget spent: no further glued step (%o s charged, precision %o)", lost, prec));
// A glued series has a time at the target only; at lower precisions it costs at most that,
// so a genus mixing glued and doubled representatives must not price them at Infinity.
A := AssociativeArray(); A[16] := 0.5; A[32] := 1.0;
G := AssociativeArray(); G[150] := 0.25;
agg := AggregateThetaElapsed([A, G]);
AssertTrue(~results, Keys(agg) eq {16, 32, 150} and agg[16] eq 0.5 and agg[32] eq 1.0
    and agg[150] cmpeq Infinity(), "theta costs of a genus mixing glued and doubled series");

// A glued step that does not finish must not cost the first doubling step:
// 16.16.16.101.1ce.26, scrambled, has ThetaSeries to 15 in about 1.3 s and over 60000 glue
// classes (blocks of rank 3 or 4).  Forced glued (GlueCostScale 0) at budget 4, a glued
// step that took the whole budget stored 0; main stores 16.
L := LatticeWithGram(Matrix(Z, 16, 16, [
    1256,23,12,-984,44,-484,44,2936,44,941,-10739,189,66,122,-112,-178,
    23,2,1,-16,0,0,0,32,0,17,-179,2,0,1,-2,-2,
    12,1,2,-7,0,0,0,16,0,9,-94,3,1,1,-1,-1,
    -984,-16,-7,778,-36,396,-36,-2344,-36,-739,8461,-148,-54,-97,88,142,
    44,0,0,-36,4,-33,3,134,3,34,-406,14,4,8,-4,-8,
    -484,0,0,396,-33,508,-33,-1473,-45,-374,4466,-146,-44,-84,44,88,
    44,0,0,-36,3,-33,4,134,3,34,-406,14,4,8,-4,-8,
    2936,32,16,-2344,134,-1473,134,8206,134,2196,-26076,516,200,340,-264,-496,
    44,0,0,-36,3,-45,3,134,4,34,-406,14,4,8,-4,-8,
    941,17,9,-739,34,-374,34,2196,34,708,-8066,150,51,95,-84,-133,
    -10739,-179,-94,8461,-406,4466,-406,-26076,-406,-8066,92708,-1717,-611,-1103,960,1579,
    189,2,3,-148,14,-146,14,516,14,150,-1717,154,17,77,-17,-30,
    66,0,1,-54,4,-44,4,200,4,51,-611,17,8,10,-6,-12,
    122,1,1,-97,8,-84,8,340,8,95,-1103,77,10,40,-11,-20,
    -112,-2,-1,88,-4,44,-4,-264,-4,-84,960,-17,-6,-11,10,16,
    -178,-2,-1,142,-8,88,-8,-496,-8,-133,1579,-30,-12,-20,16,30]));
th, prec, el := ThetaSeriesIncremental(L, 150, 4 : GlueCostScale := 0);
ok, mp, close := at_least_main(L, 150, 4, prec);
AssertTrue(~results, ok, Sprintf("glued step beside the first doubling step: precision %o, at least main's %o", prec, mp));
AssertTrue(~results, 16 in Keys(el) or mp eq 0 or close,
    "glued step beside the first doubling step: ThetaSeries to 16 ran where main's did");

// Nor a later one: KAPPA14.1 in a basis whose glue group has over 4 million classes (blocks of
// rank 3 or 4), so the glued step cannot finish, while ThetaSeries to 31 takes about 5 s.
// Forced glued at budget 10, a glued step that left time for ThetaSeries to 16 only stored 16;
// main stores 32.
L := LatticeWithGram(Matrix(Z, 14, 14, [
    4,0,-1,1,1,0,2,1,-1,0,1,1,0,1,
    0,4,2,-2,0,2,1,1,0,0,-1,0,-1,2,
    -1,2,4,-2,-2,0,-1,0,2,1,-1,2,-1,2,
    1,-2,-2,4,2,0,1,-2,-2,0,1,-1,-1,-2,
    1,0,-2,2,4,0,2,-1,-2,-2,-1,-2,-1,-2,
    0,2,0,0,0,4,0,0,-1,1,0,-1,0,1,
    2,1,-1,1,2,0,4,1,-2,0,1,0,0,0,
    1,1,0,-2,-1,0,1,4,1,0,1,1,2,2,
    -1,0,2,-2,-2,-1,-2,1,4,1,0,2,1,2,
    0,0,1,0,-2,1,0,0,1,4,1,1,1,2,
    1,-1,-1,1,-1,0,1,1,0,1,4,1,1,1,
    1,0,2,-1,-2,-1,0,1,2,1,1,4,1,2,
    0,-1,-1,-1,-1,0,0,2,1,1,1,1,4,1,
    1,2,2,-2,-2,1,0,2,2,2,1,2,1,4]));
th, prec, el := ThetaSeriesIncremental(L, 150, 10 : GlueCostScale := 0);
ok, mp, done := doubled_as_main(L, 150, 10, prec, el);
AssertTrue(~results, ok, Sprintf("KAPPA14.1, glued step timed out: precision %o and steps %o, main's %o and %o",
    prec, Sort(SetToSequence(Keys(el))), mp, done));

// Without a glued step in play, a doubling step must be tried as on main, not skipped on a
// prediction: on the dual of (SL(2,5) Y SL(2,3)).C2 (rank 12, glued predicted far slower),
// ThetaSeries to 127 takes about 2.3 s, inside main's 4 s at budget 3; a skip stored 64.
L := LLL(Dual(Lattice(LatticeDatabase(), "(SL(2,5) Y SL(2,3)).C2")));
_, prec := ThetaSeriesIncremental(L, 150, 3);
ok, mp := at_least_main(L, 150, 3, prec);
AssertTrue(~results, ok, Sprintf("dual of (SL(2,5) Y SL(2,3)).C2, budget 3: precision %o, at least main's %o", prec, mp));

Report(~results, "test_theta_glue");
end procedure();
