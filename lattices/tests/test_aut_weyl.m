// AutomorphismGroupWeyl (aut_weyl.m) and the AutomorphismGroupFaster path that
// uses it: on each lattice, in a scrambled basis, the group must preserve the
// Gram matrix and have the order of Magma's AutomorphismGroup.  The cases cover
// norm-2 roots only (simply laced), norm-1 and norm-2 roots together (Z^n, type
// B), a lattice without roots (Magma fallback), decomposable lattices, and an
// indecomposable lattice whose root system does not span it.
AttachSpec("lattices.spec");
load "tests/assertions.m";
results := NewResults();
SetSeed(1);

cartan := func<s | LatticeWithGram(CartanMatrix(s))>;
function scramble(L)
    U := RandomSLnZ(Rank(L), 3, 6);
    return LatticeWithGram(U * GramMatrix(L) * Transpose(U));
end function;

// A2 scaled by 2 has minimum 4, so no roots.
rootless := LatticeWithGram(Matrix(Integers(), 2, 2, [4, 2, 2, 4]));
// indecomposable, det 11, two pairs of roots that do not span it
odd4 := LatticeWithGram(Matrix(Integers(), 4, 4, [2,1,0,1, 1,2,0,0, 0,0,2,1, 1,0,1,3]));

cases := [* <"E8", cartan("E8")>, <"D4+A2", DirectSum(cartan("D4"), cartan("A2"))>,
            <"Z^5", StandardLattice(5)>, <"Z^2+A3", DirectSum(StandardLattice(2), cartan("A3"))>,
            <"E7+E7", DirectSum(cartan("E7"), cartan("E7"))>, <"rootless", rootless>,
            <"odd4", odd4> *];

for c in cases do
    name := c[1]; L := scramble(c[2]); g := GramMatrix(L);
    n := #AutomorphismGroup(LatticeWithGram(g));
    W := AutomorphismGroupWeyl(LatticeWithGram(g));
    AssertTrue(~results, forall{x : x in Generators(W) | x * g * Transpose(x) eq g},
               name cat ": AutomorphismGroupWeyl preserves the Gram matrix");
    AssertEqual(~results, #W, n, name cat ": AutomorphismGroupWeyl order");
    F := AutomorphismGroupFaster(LatticeWithGram(g));
    AssertTrue(~results, forall{x : x in Generators(F) | x * g * Transpose(x) eq g},
               name cat ": AutomorphismGroupFaster preserves the Gram matrix");
    AssertEqual(~results, #F, n, name cat ": AutomorphismGroupFaster order");
    // the order is the order of the generated group, not just the stored value
    AssertEqual(~results, #sub<GL(Rank(L), Integers()) | Generators(W)>, n,
                name cat ": AutomorphismGroupWeyl generators generate the full group");
end for;

// IsIsometricWeyl: scrambled copies are isometric; E8+E8 and the even
// unimodular D16+ both have 480 roots but are not isometric; Z^4 + A2 against
// D4 + Z^2 has the same rank but not the same roots; a rootless pair.
// D16+ = D16 + Z h, h = (1/2, ..., 1/2), inside Q^16 with the standard form
Q := Rationals();
B := [Vector(Q, [j eq i select 1 else (j eq i+1 select -1 else 0) : j in [1..16]]) : i in [1..15]]
     cat [Vector(Q, [j ge 15 select 1 else 0 : j in [1..16]]), Vector(Q, [1/2 : j in [1..16]])];
M := Matrix(B); Hm := ChangeRing(HermiteForm(Matrix(Integers(), 2 * M)), Q) / 2;
Bas := Matrix([Hm[i] : i in [1..16]]);
D16p := LatticeWithGram(ChangeRing(LLLGram(Bas * Transpose(Bas)), Integers()));
AssertTrue(~results, Determinant(D16p) eq 1 and IsEven(D16p) and #ShortVectors(D16p, 2) eq 240, "D16+ is even unimodular with 480 roots");
E8E8 := DirectSum(cartan("E8"), cartan("E8"));
pairs := [* <"E8+E8 vs scrambled", E8E8, scramble(E8E8), true>,
            <"D4+A2 vs scrambled", DirectSum(cartan("D4"), cartan("A2")),
                scramble(DirectSum(cartan("D4"), cartan("A2"))), true>,
            <"odd4 vs scrambled", odd4, scramble(odd4), true>,
            <"rootless vs scrambled", rootless, scramble(rootless), true>,
            <"E8+E8 vs D16+ (480 roots each)", E8E8, D16p, false>,
            <"Z^4+A2 vs D4+Z^2", DirectSum(StandardLattice(4), cartan("A2")),
                DirectSum(cartan("D4"), StandardLattice(2)), false>,
            // Z^k split off first
            <"Z^15+[3] vs scrambled", DirectSum(StandardLattice(15), LatticeWithGram(Matrix(Integers(), 1, 1, [3]))),
                scramble(DirectSum(StandardLattice(15), LatticeWithGram(Matrix(Integers(), 1, 1, [3])))), true>,
            <"Z^16 vs scrambled", StandardLattice(16), scramble(StandardLattice(16)), true>,
            <"Z^3+E8 vs scrambled", DirectSum(StandardLattice(3), cartan("E8")),
                scramble(DirectSum(StandardLattice(3), cartan("E8"))), true>,
            <"Z^3+E8 vs Z^3+D8 (other Z^k part)", DirectSum(StandardLattice(3), cartan("E8")),
                DirectSum(StandardLattice(3), cartan("D8")), false>,
            <"Z^2+A2 vs Z^1+[1,0;0,3] (k differs)", DirectSum(StandardLattice(2), cartan("A2")),
                DirectSum(StandardLattice(1), LatticeWithGram(Matrix(Integers(), 3, 3, [2,1,0, 1,2,0, 0,0,3]))), false>,
            <"odd4+Z^2 vs scrambled", DirectSum(odd4, StandardLattice(2)), scramble(DirectSum(odd4, StandardLattice(2))), true> *];
for c in pairs do
    AssertEqual(~results, IsIsometricWeyl(c[2], c[3]), c[4], "IsIsometricWeyl: " cat c[1]);
end for;

// IsIsometricWeyl refuses a non-integral, indefinite or semidefinite Gram
// matrix instead of failing deep inside weyl_forms.  Each bad lattice is tried
// as L1 and as L2, so dropping any one of the four checks fails a case.
function refusal(L1, L2)
    msg := "";
    try
        _ := IsIsometricWeyl(L1, L2);
    catch e
        msg := e`Object;
    end try;
    // Magma wraps long error messages, so compare with the whitespace removed
    return "musthaveintegral,positivedefiniteGrammatrices" in &cat Split(msg, " \n");
end function;
// A2 scaled by 1/2, whose norm-1 vectors do not split off; CheckPositive := false
// lets Lat hold diag(1, -1), and diag(1, 0) otherwise aborts in the kernel.
bad := [* <"a non-integral", LatticeWithGram(Matrix(Rationals(), 2, 2, [1, 1/2, 1/2, 1]))>,
          <"an indefinite", LatticeWithGram(DiagonalMatrix(Integers(), [1, -1]) : CheckPositive := false)>,
          <"a semidefinite", LatticeWithGram(DiagonalMatrix(Integers(), [1, 0]) : CheckPositive := false)> *];
for b in bad do
    AssertTrue(~results, refusal(b[2], StandardLattice(2)),
               "IsIsometricWeyl refuses " cat b[1] cat " Gram matrix as L1");
    AssertTrue(~results, refusal(StandardLattice(2), b[2]),
               "IsIsometricWeyl refuses " cat b[1] cat " Gram matrix as L2");
end for;

// A basis other than the identity: weyl_forms once mixed L- and ambient
// coordinates, so this returned false, and degree > rank raised an error.
LB := LatticeWithBasis(Matrix(Integers(), 2, 2, [1, 1, 0, 1]), Matrix(Integers(), 2, 2, [1, 0, 0, 2]));
AssertEqual(~results, IsIsometricWeyl(LB, LatticeWithGram(GramMatrix(LB))), true,
            "IsIsometricWeyl: non-identity basis vs its Gram matrix");
LD := sub<StandardLattice(3) | [1, 0, 0], [0, 1, 1]>;
AssertEqual(~results, IsIsometricWeyl(LD, LatticeWithGram(GramMatrix(LD))), true,
            "IsIsometricWeyl: degree 3, rank 2 vs its Gram matrix");
AssertEqual(~results, IsIsometricWeyl(LD, StandardLattice(2)), false,
            "IsIsometricWeyl: degree 3, rank 2 vs Z^2");

// Rank 0 is isometric only to rank 0, as for IsIsometric; ranks are compared
// before the roots, which agree for Z^2 and Z^2 + rootless.
L0 := sub<StandardLattice(2) | >;
AssertEqual(~results, IsIsometricWeyl(L0, sub<StandardLattice(3) | >), true,
            "IsIsometricWeyl: rank 0 vs rank 0");
AssertEqual(~results, IsIsometricWeyl(L0, rootless), false, "IsIsometricWeyl: rank 0 vs rootless");
AssertEqual(~results, IsIsometricWeyl(StandardLattice(2), DirectSum(StandardLattice(2), rootless)), false,
            "IsIsometricWeyl: Z^2 vs Z^2+rootless (same k and roots, other rank)");

Report(~results, "test_aut_weyl");
