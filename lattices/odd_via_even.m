// The genus of an odd lattice L of even determinant through its even sublattice
// L0, which has index 2 and is walked at p = 2 instead of p = 3: the classes of
// the genus of L are the pairs (M, Aut(M)-orbit of v), M a class of the genus of
// L0 and v of order 2 in M^#/M with v.v odd and M + Zv in the genus of L.

// One lattice per class of the genus of L among the overlattices M + Zv of M,
// with the order of the automorphism group of each.  M is the even sublattice of
// N = M + Zv, so every isometry of N preserves M, and Aut(N) is the stabiliser in
// Aut(M) of the class of v in M^#/M: #Aut(N) = #Aut(M) / (size of its orbit).
function odd_overlattices(M, GL)
    D := Dual(M : Rescale := false);
    A, q := D / M;
    cands := [a : a in A | Order(a) eq 2];
    vs := [a @@ q : a in cands];
    odd := [i : i in [1 .. #vs] | IsIntegral(Norm(vs[i])) and IsOdd(Integers() ! Norm(vs[i]))];
    if #odd eq 0 then return [], []; end if;
    // M has the standard basis of its ambient space, so Aut(M) acts on ambient
    // coordinates, and hence on D and on A.
    G := AutomorphismGroupFaster(M);
    gens := [ChangeRing(Matrix(g), Rationals()) : g in Generators(G)];
    seen := { A | };
    out := [];
    auts := [];
    for i in odd do
        if cands[i] in seen then continue; end if;
        orb := { cands[i] };
        todo := [ cands[i] ];
        while #todo gt 0 do
            a := todo[#todo];
            Prune(~todo);
            v := ChangeRing(Vector(Eltseq(a @@ q)), Rationals());
            for g in gens do
                b := q(D ! (v * g));
                if b notin orb then
                    Include(~orb, b);
                    Append(~todo, b);
                end if;
            end for;
        end while;
        seen join:= orb;
        N := sub<D | [D ! b : b in Basis(M)] cat [vs[i]]>;
        N := LatticeWithGram(ChangeRing(GramMatrix(N), Integers()));
        if Genus(N) eq GL then
            Append(~out, N);
            Append(~auts, #G div #orb);
        end if;
    end for;
    return out, auts;
end function;

intrinsic GenusRepresentativesOddViaEven(L::Lat : even_reps := []) -> SeqEnum, BoolElt
{Representatives of the classes of the genus of the odd positive definite lattice L
of rank at least 3, from the classes of the genus of its even sublattice (computed
with GenusRepresentativesFaster, i.e. walked at p = 2, unless given as even_reps).
The second value is true when the representatives account for the whole mass of the
genus.  N = M + Zv has M as its even sublattice, so an isometry N -> N' maps M onto
M' and v onto v': distinct pairs (M, orbit of v) give distinct classes, and no
isometry tests are needed.  The p = 3 walk this replaces orbits Aut(L) on the
(3^n - 1)/2 lines of L/3L, 21.5 million at rank 16, 60-90 s per lattice expanded.}
    require IsPositiveDefinite(GramMatrix(L)) : "L must be positive definite";
    require not IsEven(L) : "L must be odd";
    // At rank 2 the even sublattice has even determinant and its walk never ends.
    require Rank(L) ge 3 : "L must have rank at least 3";
    if #even_reps eq 0 then
        L0 := LatticeWithGram(GramMatrix(EvenSublattice(L)));
        even_reps := [x : x in GenusRepresentativesFaster(L0)];
    end if;
    GL := Genus(L);
    reps := [];
    auts := [];
    for M in even_reps do
        M1 := LatticeWithGram(GramMatrix(M));
        // The walk leaves each representative's automorphism group on it, as
        // matrices on its basis; M1 has the same Gram matrix, so the same group.
        if assigned M`AutomorphismGroup then
            M1`AutomorphismGroup := M`AutomorphismGroup;
        end if;
        R, a := odd_overlattices(M1, GL);
        reps cat:= R;
        auts cat:= a;
    end for;
    m := &+[Rationals() | 1 / a : a in auts];
    return reps, m eq Mass(L);
end intrinsic;
