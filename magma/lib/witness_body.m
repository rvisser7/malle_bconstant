// =====================================================================
// witness_body.m  --  verify witness fields for lower bounds on b_W
// =====================================================================
//
// Requires (load first): an orbits.m and a fullcheck.m for one ordering
// (for EvaluatePairs), and certificates/shared.m (for KernelResidues).
// Load this LAST, exactly like driver.m.  See data/witnesses/README.md.
//
// A witness is a polynomial f whose splitting field K~ has Galois group G.
// Let F = K~ cap Q(mu_d) and N0 = Gal(K~/F).  Then K~ is a proper solution,
// WITH EXACT INTERSECTION, of the pair (pi, phi) with Ker(pi) = N0 and phi
// cutting out F.  So b_W >= b(pi, phi), unconditionally on the certificates.
//
// Everything is computed on the Galois group G that GaloisGroup returns, as
// a permutation group on the roots of f.  It is conjugate in S_n to
// TransitiveGroup(n, k), and b(pi, phi) is invariant under that conjugation
// (cycle types are preserved), so nothing needs transporting.
//
// IDENTIFYING phi.  F, hence N0 and the residues fixing F, is determined
// exactly.  The identification Gal(F/Q) = G/N0 is narrowed with Frobenius
// cycle types: for a prime l not dividing d * disc(f), phi(l mod d) must lie
// in pi(c) for some class c of G whose cycle type is the factorisation
// pattern of f mod l.  The true pair always passes, so eliminating pairs that
// fail is sound.  Cycle types do not distinguish g from g^-1, so phi and
// (inversion on B) . phi always survive together; the reported bound is the
// minimum of b over the survivors, which is valid whichever one is true.
//
// QUOTIENT / ALTERNATE-REPRESENTATION WITNESSES.  When a polynomial does not
// realise the target nTk permutation representation directly, it is treated as
// a witness for a QUOTIENT G/M, including M = 1.  Thus a field with the same
// ABSTRACT Galois group in a different transitive representation can still be
// a full witness for nTk.  For M > 1, M must be peelable by a chain of
// admissible split-tower layers (nilpotent and complemented, odd with the
// mu(K) condition and complemented, or GAR), each taken in the quotient by
// the previous ones.  Any proper
// G/M-solution then lifts to a proper G-solution (see split_tower.m).  Each
// layer must moreover keep the intersection with Q(mu_d) unchanged: it lies
// in the derived subgroup of the current quotient (then every abelian
// subextension of the lift already lies in the field below), or it is
// complemented and nilpotent (then a lift with the same intersection exists,
// by a pullback argument).  Other M are skipped.  See WitnessQuotientKernelOK
// and VerifyResidualWitness below.

WitnessStrip := function(s)
    out := "";
    for k := 1 to #s do
        ch := s[k];
        if ch ne " " and ch ne "\t" and ch ne "\r" then out cat:= ch; end if;
    end for;
    return out;
end function;

// Parse the coefficient-vector syntax accepted by witnesses.txt.  Keep this
// deliberately tiny: witness files are data, not executable Magma input.
WitnessParseCoeffs := function(s)
    t := WitnessStrip(s);
    if #t lt 2 or t[1] ne "[" or t[#t] ne "]" then
        error "polynomial coefficients must have the form [c0,c1,...,cn]";
    end if;
    if #t eq 2 then return []; end if;
    body := Substring(t, 2, #t - 2);
    pieces := Split(body, ",");
    if #pieces eq 0 then return []; end if;
    coeffs := [];
    for u in pieces do
        if #u eq 0 then error "empty polynomial coefficient"; end if;
        Append(~coeffs, StringToInteger(u));
    end for;
    return coeffs;
end function;

// Canonical representation written to verified_*.txt.  run_parallel.py uses
// this to detect a stale verification file after witnesses.txt is edited.
WitnessCoeffString := function(coeffs)
    out := "[";
    for i := 1 to #coeffs do
        if i gt 1 then out cat:= ","; end if;
        out cat:= Sprint(Integers() ! coeffs[i]);
    end for;
    return out cat "]";
end function;

// A COMPOSITUM witness is written as two coefficient vectors joined by "*":
// [c0,...,cn]*[e0,...,em].  The first defines a field L, the second a field
// F inside Q(mu_d); the witness field is L.F (see VerifyCompositumWitness).
// Returns the sequence of coefficient sequences (one entry for an ordinary
// witness).
WitnessParseFactors := function(s)
    t := WitnessStrip(s);
    pieces := Split(t, "*");
    if #pieces eq 0 then error "empty polynomial field"; end if;
    if t[#t] eq "*" or t[1] eq "*" or Position(t, "**") gt 0 then
        error "empty factor in a compositum witness";
    end if;
    return [ WitnessParseCoeffs(u) : u in pieces ];
end function;

// Canonical form of WitnessParseFactors output; equals WitnessCoeffString
// for an ordinary witness.
WitnessFactorsString := function(factors)
    out := "";
    for i := 1 to #factors do
        if i gt 1 then out cat:= "*"; end if;
        out cat:= WitnessCoeffString(factors[i]);
    end for;
    return out;
end function;

// GaloisGroup(f) may use conditional steps.  A witness is intended to be a
// rigorous arithmetic certificate, so insist that Magma proves those steps.
WitnessProvenGaloisGroup := function(f)
    G, roots, S := GaloisGroup(f);
    if not GaloisProof(f, S) then
        error "Magma could not prove the computed Galois group (GaloisProof failed)";
    end if;
    return G, roots, S;
end function;

// Cycle type of a permutation, as a sorted sequence of cycle lengths
// including fixed points.
WitnessCycleType := function(g)
    n := Degree(Parent(g));
    ct := [];
    for c in CycleStructure(g) do
        ct cat:= [ c[1] : j in [1..c[2]] ];
    end for;
    pad := n - &+([0] cat ct);          // in case fixed points are omitted
    ct cat:= [ 1 : j in [1..pad] ];
    return Sort(ct);
end function;

// Cycle type of g restricted to B, a union of orbits of <g> (in practice an
// orbit of the group, i.e. the roots of one factor).  Sorted cycle lengths.
WitnessCycleTypeOn := function(g, B)
    seen := {};
    ct := [];
    for i in B do
        if i in seen then continue; end if;
        j := i;
        len := 0;
        repeat
            Include(~seen, j);
            j := j^g;
            len +:= 1;
        until j eq i;
        Append(~ct, len);
    end for;
    return Sort(ct);
end function;

// Factorisation pattern of f mod l, l not dividing disc(f) * lc(f).  This is
// the cycle type of Frobenius at l acting on the roots of f.
WitnessFrobeniusCycleType := function(f, l)
    fl := PolynomialRing(GF(l)) ! f;
    ct := [];
    for t in Factorization(fl) do
        ct cat:= [ Degree(t[1]) : j in [1..t[2]] ];
    end for;
    return Sort(ct);
end function;

// Number field from a GaloisSubgroup polynomial, made monic over Q.
WitnessFieldFromPoly := function(g)
    gQ := PolynomialRing(Rationals()) ! g;
    gQ := gQ / LeadingCoefficient(gQ);
    return NumberField(gQ);
end function;

// Returns N0 = Gal(K~/F) for F = K~ cap Q(mu_d), and the set of residues
// u mod d with sigma_u trivial on F.
//
// F is the compositum of the fields K~^N, N normal containing [G,G], that
// lie in Q(mu_d), so N0 is the intersection of those N.  Only N with G/N a
// possible quotient of (Z/dZ)^* need testing: #(G/N) divides #C and
// Exp(G/N) divides Exp(C).
WitnessCyclotomicPart := function(G, S, d)
    units := [ u : u in [1..d-1] | Gcd(u, d) eq 1 ];
    if #units le 1 then
        return G, Set(units);                       // Q(mu_d) = Q
    end if;

    Kd := NumberField(CyclotomicPolynomial(d));     // Kd.1 = zeta_d
    C := MultiplicativeGroup(Integers(d));
    nC := #C;
    eC := Exponent(C);

    AbG, q := AbelianQuotient(G);
    try
        subs := Subgroups(AbG : IndexLimit := nC);
    catch err
        subs := Subgroups(AbG);
    end try;

    N0 := G;
    for R in subs do
        Sb := R`subgroup;
        m := #AbG div #Sb;
        if m eq 1 or nC mod m ne 0 then continue; end if;
        if eC mod Exponent(quo< AbG | Sb >) ne 0 then continue; end if;
        N := Sb @@ q;
        if N0 subset N then continue; end if;       // K~^N already inside F
        g := GaloisSubgroup(S, N);
        if Degree(g) ne m or not IsIrreducible(g) then
            error Sprintf("GaloisSubgroup returned a polynomial of degree %o "
                          cat "(irreducible: %o) for a subgroup of index %o",
                          Degree(g), IsIrreducible(g), m);
        end if;
        if IsSubfield(WitnessFieldFromPoly(g), Kd) then
            N0 := N0 meet N;
        end if;
    end for;

    if N0 eq G then
        return G, Set(units);
    end if;

    m0 := Index(G, N0);
    g0 := GaloisSubgroup(S, N0);
    F0 := WitnessFieldFromPoly(g0);
    ok, emb := IsSubfield(F0, Kd);
    if not ok then
        error "compositum of cyclotomic subfields is not cyclotomic -- bug";
    end if;
    alpha := emb(F0.1);
    c := Eltseq(alpha);
    z := Kd.1;
    res := { u : u in units |
             &+[ c[i] * z^(u*(i-1)) : i in [1..#c] ] eq alpha };
    if #res * m0 ne #units then
        error Sprintf("residues fixing F: found %o, expected phi(d)/[F:Q] = %o",
                      #res, #units div m0);
    end if;
    return N0, res;
end function;

// Verify one full witness after its proven Galois group has already been
// computed.  This fast path is used when the polynomial realises exactly the
// target transitive representation.  Returns
//   b       lower bound for b_W proven by this field
//   identification_exact  true if every surviving identification gives the same b
//   bM, bT  recomputed from the field's own Galois group
//   nsurv   number of surviving pairs
//   msg     a short description
VerifyWitnessDirectCore := function(label, f, G, S : MaxPrimes := 300)
    parts := Split(label, "T");
    if #parts ne 2 then error "bad label " cat label; end if;
    n := StringToInteger(parts[1]);
    k := StringToInteger(parts[2]);

    k1, n1 := TransitiveGroupIdentification(G);
    if n1 ne n or k1 ne k then
        error Sprintf("Galois group is %oT%o, not %o", n1, k1, label);
    end if;

    d, a, nS, nP, bM, bT, ev := EvaluatePairs(G);
    N0, res := WitnessCyclotomicPart(G, S, d);

    if N0 eq G then
        return bM, true, bM, bT, 1,
               Sprintf("K~ cap Q(mu_%o) = Q: witnesses only the trivial pair", d);
    end if;

    cands := [ item : item in ev |
               Kernel(item[2]`pi) eq N0 and KernelResidues(item[2], d) eq res ];
    if #cands eq 0 then
        // Phase 1 drops pairs whose kernel has no element of minimal
        // exponent: such fields are counted with a smaller power of X.
        return 0, true, bM, bT, 0,
               Sprintf("[F:Q] = %o, but Ker(pi) has no minimal element", Index(G, N0));
    end if;

    cls := Classes(G);
    types := [ WitnessCycleType(c[3]) : c in cls ];
    disc := Discriminant(f);
    lc := LeadingCoefficient(f);
    surv := cands;
    l := 2;
    tested := 0;
    while #surv gt 1 and #{ x[3] : x in surv } gt 1 and tested lt MaxPrimes do
        l := NextPrime(l);
        if d mod l eq 0 or disc mod l eq 0 or lc mod l eq 0 then continue; end if;
        tested +:= 1;
        T := WitnessFrobeniusCycleType(f, l);
        idx := [ i : i in [1..#cls] | types[i] eq T ];
        if #idx eq 0 then
            error Sprintf("no class of G has the cycle type of f mod %o -- bug", l);
        end if;
        surv := [ x : x in surv |
                  x[2]`phi((Integers(d) ! l) @@ x[2]`f)
                      in { x[2]`pi(cls[i][3]) : i in idx } ];
    end while;
    if #surv eq 0 then
        error "no pair is consistent with the Frobenius data -- convention bug?";
    end if;

    bvals := { x[3] : x in surv };
    return Min(bvals), #bvals eq 1, bM, bT, #surv,
           Sprintf("[F:Q] = %o, %o of %o identifications survive %o primes",
                   Index(G, N0), #surv, #cands, tested);
end function;

// Historical direct API, kept for tests and interactive use.
VerifyWitness := function(label, coeffs : MaxPrimes := 300)
    parts := Split(label, "T");
    if #parts ne 2 then error "bad label " cat label; end if;
    n := StringToInteger(parts[1]);

    f := Polynomial(Integers(), coeffs);
    if Degree(f) ne n then
        error Sprintf("polynomial has degree %o, label says %o", Degree(f), n);
    end if;
    if not IsIrreducible(f) then error "polynomial is reducible"; end if;

    G, _, S := WitnessProvenGaloisGroup(f);
    return VerifyWitnessDirectCore(label, f, G, S : MaxPrimes := MaxPrimes);
end function;

// ---------------------------------------------------------------------
// Quotient / alternate-representation witnesses
// ---------------------------------------------------------------------

// All automorphisms of Gam, by closure over the generators of
// AutomorphismGroup(Gam).  Elements are GrpAutoElt, applied as a(x).
// Cap only guards against runaway memory: 24T1585 (the quotient used for
// 30T3045) already has 24,576 automorphisms.
WitnessAutList := function(Gam : Cap := 200000)
    A := AutomorphismGroup(Gam);
    gg := [ Gam.i : i in [1..Ngens(Gam)] ];
    key := func< a | [ a(x) : x in gg ] >;
    gensA := [ A.i : i in [1..Ngens(A)] ];
    e := Id(A);
    seen := { key(e) };
    list := [ e ];
    frontier := [ e ];
    while #frontier gt 0 do
        new := [];
        for a in frontier do
            for g in gensA do
                b := a * g;
                k := key(b);
                if not (k in seen) then
                    Include(~seen, k);
                    Append(~list, b);
                    Append(~new, b);
                    if #list gt Cap then
                        error Sprintf("more than %o automorphisms; raise Cap", Cap);
                    end if;
                end if;
            end for;
        end for;
        frontier := new;
    end while;
    return list;
end function;

// One automorphism from each coset of Inn(Gam) in Aut(Gam).
//
// The quotient-witness search only needs these.  If aut' = c . aut with c
// inner, then alpha' = iso . aut' is alpha followed by an inner automorphism
// of G/M.  N0g is normal in Gam (it contains [Gam,Gam]), so alpha' gives the
// same kernel N, and conjugation disappears under every pi, because each pi
// has abelian image and kernel N, which contains M.  So the Frobenius test,
// the twisted pairs and hence b are the same for aut and aut'.  The same
// argument applies to the twisting automorphisms beta.
//
// Cosets are found by marking, for each new representative a, the images
// [ a(x)^y : x in gens ] for all y in Gam.  This takes #Out * #Gam steps.
WitnessAutReps := function(Gam, auts)
    gg := [ Gam.i : i in [1..Ngens(Gam)] ];
    elts := [ y : y in Gam ];
    seen := {};
    reps := [];
    for a in auts do
        k := [ a(x) : x in gg ];
        if k in seen then continue; end if;
        Append(~reps, a);
        for y in elts do
            Include(~seen, [ z^y : z in k ]);
        end for;
    end for;
    return reps;
end function;

// One automorphism of Gam for each image of Aut(Gam) in Aut(Gam^ab).
//
// This is all the quotient-witness search needs (Dec 2026 witness review),
// and it is coarser than "modulo inner automorphisms".  Every quantity the
// search computes from an automorphism aut depends only on the automorphism
// that aut induces on Gam^ab = Gam/[Gam,Gam]:
//   * the realised kernel N = q^-1(iso(aut(N0g))): N0g contains [Gam,Gam]
//     (Gam/N0g = Gal(F/Q) is abelian), so aut(N0g) is the preimage of the
//     image of N0g/[Gam,Gam] under the induced map;
//   * the Frobenius test pi(iso(aut(c)) @@ q) and the twisted pairs
//     (WitnessTwistPair): every pi has abelian image and kernel containing M,
//     so pi o q^-1 o iso factors through Gam^ab.
// If beta acts trivially on Gam^ab then beta(g) g^-1 lies in [Gam,Gam] for
// every g, so all of the above agree for aut and aut . beta.  Only induced
// maps that actually come from Aut(Gam) are used: the image is enumerated by
// closure from the images of the generators of AutomorphismGroup(Gam),
// keeping one automorphism of Gam (a product of generators) for each image.
// The image lives in Aut(Gam^ab), which is small, so there is no need to list
// Aut(Gam) itself (24,576 elements for 24T1585).
WitnessAutRepsAb := function(Gam : Cap := 1000000)
    A := AutomorphismGroup(Gam);
    Ab, qab := AbelianQuotient(Gam);
    if Ngens(Ab) eq 0 then return [ Id(A) ]; end if;
    xs := [ Ab.i @@ qab : i in [1..Ngens(Ab)] ];
    key := func< a | [ qab(a(x)) : x in xs ] >;
    gensA := [ A.i : i in [1..Ngens(A)] ];
    e := Id(A);
    seen := { key(e) };
    list := [ e ];
    frontier := [ e ];
    while #frontier gt 0 do
        new := [];
        for a in frontier do
            for g in gensA do
                b := a * g;
                k := key(b);
                if not (k in seen) then
                    Include(~seen, k);
                    Append(~list, b);
                    Append(~new, b);
                    if #list gt Cap then
                        error Sprintf("more than %o automorphisms of Gam^ab; raise Cap", Cap);
                    end if;
                end if;
            end for;
        end for;
        frontier := new;
    end while;
    return list;
end function;

// alpha = iso . aut : Gam -> Gam -> G/M.  A plain function rather than a
// func<> closure, so that nothing depends on how loop variables are captured.
WitnessAlpha := function(iso, aut, x)
    return iso(aut(x));
end function;

// One admissible split-tower layer: L normal in G, and a GAR layer, or
// complemented and nilpotent [NSW 9.6.10], or complemented of odd order with
// the mu(K) condition [NSW 9.5.8] -- exactly the layers split_tower.m peels.
// The third return value says whether the layer is complemented AND
// nilpotent (see WitnessQuotientKernelOK for why that matters).
WitnessSingleLayer := function(G, L)
    if IsGARLayer(L) then return true, Sprintf("GAR(%o)", #L), false; end if;
    if LayerAllowed(G, L) and IsSplitKernel(G, L) then
        if IsNilpotent(L) then return true, Sprintf("nilp(%o)", #L), true; end if;
        return true, Sprintf("odd(%o)", #L), false;
    end if;
    return false, "", false;
end function;

// Is there a chain 1 = M_0 < M_1 < ... < M_r = M of normal subgroups of G
// such that each M_i / M_(i-1) is an admissible layer of G / M_(i-1)?  Then
// a proper G/M-solution climbs back to a proper G-solution one layer at a
// time, exactly as in the split tower.
//
// Each layer must ALSO keep the intersection with Q(mu_d) unchanged (see
// WitnessQuotientKernelOK): it lies in the derived subgroup of G/M_(i-1),
// or it is complemented and nilpotent.
//
// The search is phrased in the ORIGINAL group, with K the cumulative subgroup
// already peeled off.  As in split_tower.m, the memo stores the largest
// remaining depth at which a K has been expanded, so reaching K later by a
// shorter chain can still expose a witness tower.  The third return value says
// whether a negative answer was exhaustive (true) or hit the depth limit
// (false).
WitnessTowerReachesFrom := function(G0, Mtarget, K, depth, seen)
    if K eq Mtarget then return true, "", seen, true; end if;
    if depth le 0 then return false, "", seen, false; end if;

    if #K eq 1 then
        GK := G0;
        qK := IdentityHomomorphism(G0);
        targetK := Mtarget;
    else
        okq, GK, qK := TryQuo(G0, K);
        if not okq then return false, "", seen, false; end if;   // see TryQuo
        targetK := Mtarget @ qK;
    end if;

    Ls := [ R`subgroup : R in NormalSubgroups(GK)
            | #R`subgroup gt 1 and R`subgroup subset targetK ];
    Sort(~Ls, func< X, Y | #Y - #X >);

    DGK := DerivedSubgroup(GK);
    complete := true;
    anyAdmissible := false;
    for L in Ls do
        ok, why, splitNilp := WitnessSingleLayer(GK, L);
        if not ok then continue; end if;
        if not (L subset DGK) then
            // Outside the derived subgroup only a split nilpotent layer keeps
            // the intersection exact (pullback, see WitnessQuotientKernelOK).
            if not splitNilp then continue; end if;
            why cat:= "[not in derived subgroup: pullback]";
        end if;
        anyAdmissible := true;

        K1 := L @@ qK;
        if K1 eq Mtarget then return true, why, seen, true; end if;

        nextDepth := depth - 1;
        if TowerSeenDepth(seen, K1) ge nextDepth then continue; end if;
        seen := TowerRecordDepth(seen, K1, nextDepth);
        ok2, why2, seen, childComplete := $$(
            G0, Mtarget, K1, nextDepth, seen
        );
        if ok2 then return true, why cat ", " cat why2, seen, true; end if;
        if not childComplete then complete := false; end if;
    end for;

    if not anyAdmissible then return false, "", seen, true; end if;
    return false, "", seen, complete;
end function;

WitnessTowerReaches := function(G, M : Depth := 16)
    triv := sub< G | Id(G) >;
    ok, why, seen, complete := WitnessTowerReachesFrom(
        G, M, triv, Depth, [* <triv, Depth> *]
    );
    return ok, why, complete;
end function;

// May a proper G/M-solution be lifted to a proper G-solution with the same
// intersection with Q(mu_d)?  M must be reachable by admissible tower
// layers 1 = M_0 < ... < M_r = M, and each lifting step through
// L = M_i/M_(i-1), a normal subgroup of G_i := G/M_(i-1), must keep the
// intersection with C = Q(mu_d).  Two reasons are accepted:
//
//  (a) L <= [G_i, G_i].  Then G_i and G_i/L have the same abelianisation,
//      so every abelian subextension of the lifted field already lies in the
//      field below, and so does its intersection with C.  (Before Dec 2026
//      the verifier required M <= [G,G], which gives (a) for every layer.)
//
//  (b) L complemented and nilpotent (Dec 2026 witness review, Prop. 7).
//      Let E0/Q be the G_i/L-field, F = E0 cap C, D = Gal(E0.C/Q), and
//      r : D ->> G_i/L restriction.  The fibre product Gt = G_i x_{G_i/L} D
//      maps onto D with kernel L x 1 = L, and the complement of L in G_i
//      gives a section, so this embedding problem over E0.C has a solution;
//      its kernel is nilpotent, so it has a PROPER solution E with
//      Gal(E/Q) = Gt [NSW08, Thm (9.6.10), as in split_tower.m].  The
//      projection Gt -> G_i is onto (r is) and cuts out a G_i-field K
//      containing E0, lifting it.  The two projection kernels meet
//      trivially, so K.(E0.C) = E, i.e. K.C = E, and
//          [K cap C : Q] = |G_i| [C:Q] / |Gt| = |G_i| [C:Q] / (|L| |D|)
//                        = [E0:Q] [C:Q] / [E0.C:Q] = [F:Q].
//      As F <= K cap C, K cap C = F.
//
// Odd-order and GAR layers outside the derived subgroup are not accepted:
// a GAR layer is perfect, so it always satisfies (a); an odd layer would need
// the mu(K) condition of (9.5.8) for the larger field E0.C.
WitnessQuotientKernelOK := function(G, M)
    if #M eq 1 then return true, "M = 1"; end if;
    ok, why, complete := WitnessTowerReaches(G, M);
    if ok then return true, "tower layers " cat why; end if;
    if complete then
        return false, "not reachable by admissible tower layers";
    end if;
    return false, "not found by the depth-limited admissible tower search";
end function;

// Twisting the identification.  If beta in Aut(Gam) maps N0g = Gal(K~/F)
// to itself, then the witness used through alpha o beta realises the SAME
// kernel N = q^-1(alpha(N0g)), and its phi is iota_beta o phi_alpha, where
// iota_beta = alpha beta alpha^-1 on G/N.  Given a candidate pair s for
// alpha, return the candidate in cands equal to iota_beta o s (or false).
// alpha = iso o aut, so alpha^-1(y) = autInv(y @@ iso).
WitnessTwistPair := function(s, cands, iso, aut, autInv, bta, q)
    E := s[2];
    U := E`C;
    imgs := [];
    for u in Generators(U) do
        x := E`phi(u) @@ E`pi;                          // x in G with pi(x) = phi(u)
        y := q(x);                                      // in G/M
        z := iso(aut(bta(autInv(y @@ iso))));           // alpha beta alpha^-1
        Append(~imgs, < E`f(u), z @@ q >);
    end for;
    for t in cands do
        T := t[2];
        if forall{ im : im in imgs | T`pi(im[2]) eq T`phi(im[1] @@ T`f) } then
            return t;
        end if;
    end for;
    return false;
end function;

// Verify a quotient witness: f defines a field whose Galois group Gam is a
// quotient G/M of G = TransitiveGroup(n, k), with M = 1 allowed.  Same
// returns as VerifyWitness.
//
// Every isomorphism alpha : Gam -> G/M gives a genuine proper G/M-solution
// rho_alpha, so each alpha (and each admissible M) proves its own bound; the
// result is the maximum over them.  For a fixed alpha the realised kernel is
// N = q^-1(alpha(N0)), and phi is narrowed with Frobenius cycle types in Gam,
// transported by alpha, exactly as in VerifyWitness.
//
// Cycle types cannot tell a Frobenius from its inverse, so for B of exponent
// > 2 the survivors typically come in twins {phi, iota o phi}.  The plain
// bound for alpha is the minimum of b over the survivors.  It is sharpened
// soundly by twisting: for beta in Aut(Gam) fixing N0g, alpha o beta realises
// the same kernel and the pair iota_beta o phi_alpha (WitnessTwistPair), so
// whichever survivor s is the true phi_alpha, the value max_beta b(iota_beta
// o s) is attained by a genuine G-solution.  The bound for alpha is therefore
// min over survivors s of max over beta of b(iota_beta o s).  (For 26T34,
// inversion on the C3 factor of Gam = C3 x Q8 swaps phi and its inverse,
// whose b are 3 and 7.)
//
// Optional parameters, used by VerifyCompositumWitness:
//   Factors, Blocks -- f is the product of Factors[i], whose roots are the
//       points Blocks[i] of Gam; Frobenius is then matched factor by factor;
//   Compositum -- < G1, S1, G2, S2, N0g >: Gam = G1 x G2 is the group of L.F
//       and N0g = G1 x 1.  The cyclotomic part is then not recomputed from
//       Gam (there is no GaloisData for it) but checked factor by factor:
//       L cap Q(mu_d) = Q and F inside Q(mu_d), so that L.F cap Q(mu_d) = F.
VerifyQuotientWitnessCore := function(label, f, Gam, S : MaxPrimes := 300,
                                      Factors := false, Blocks := false,
                                      Compositum := false)
    if Type(Factors) eq BoolElt then
        fs := [ f ];
        blocks := [ [1..Degree(Gam)] ];
    else
        fs := Factors;
        blocks := Blocks;
    end if;
    parts := Split(label, "T");
    if #parts ne 2 then error "bad label " cat label; end if;
    n := StringToInteger(parts[1]);
    k := StringToInteger(parts[2]);
    G := TransitiveGroup(n, k);

    if #G mod #Gam ne 0 then
        error Sprintf("Galois group has order %o, which does not divide #G = %o", #Gam, #G);
    end if;

    t0 := Cputime();
    d, a, nS, nP, bM, bT, ev := EvaluatePairs(G);
    printf "    [time] %o: EvaluatePairs %os\n", label, Cputime(t0);
    t0 := Cputime();
    if Type(Compositum) eq BoolElt then
        N0g, res := WitnessCyclotomicPart(Gam, S, d);
    else
        // L cap Q(mu_d) = Q and F <= Q(mu_d) give Gal(L.F) = G1 x G2 and
        // L.F cap Q(mu_d) = F (the review's direct-product proposition).
        L1 := WitnessCyclotomicPart(Compositum[1], Compositum[2], d);
        if L1 ne Compositum[1] then
            error Sprintf("compositum: the first field meets Q(mu_%o) in a field "
                          cat "of degree %o, not Q", d, Index(Compositum[1], L1));
        end if;
        L2, res := WitnessCyclotomicPart(Compositum[3], Compositum[4], d);
        if #L2 ne 1 then
            error Sprintf("compositum: the second field is not inside Q(mu_%o)", d);
        end if;
        N0g := Compositum[5];
    end if;
    printf "    [time] %o: cyclotomic part %os\n", label, Cputime(t0);

    // Kernel and residues of every pair, computed once: they depend on
    // neither M nor the automorphism.  (They used to be recomputed for every
    // automorphism of Gam.)
    t0 := Cputime();
    evK := [ Kernel(item[2]`pi) : item in ev ];
    evR := [ KernelResidues(item[2], d) : item in ev ];

    // Automorphisms of Gam up to those acting trivially on Gam^ab (see
    // WitnessAutRepsAb), and those that fix N0g.  Also independent of M.
    auts := WitnessAutRepsAb(Gam);
    stab := [ bta : bta in auts
              | sub< Gam | [ bta(x) : x in Generators(N0g) ] > eq N0g ];
    printf "    [time] %o: kernels and %o automorphisms mod those trivial on Gam^ab (%o fix N0) %os\n",
           label, #auts, #stab, Cputime(t0);
    t0 := Cputime();

    // Do NOT return early when F = Q.  We must first prove that Gal(f) really
    // occurs as an admissible quotient G/M; otherwise an unrelated group of
    // order dividing #G could be (incorrectly) accepted as a residual witness.

    // Frobenius data in Gam, collected once.  For a compositum the cycle
    // type is matched on the roots of each factor separately.
    clsG := Classes(Gam);
    types := [ [ WitnessCycleTypeOn(c[3], B) : B in blocks ] : c in clsG ];
    disc := Discriminant(f);
    if disc eq 0 then error "polynomial is not squarefree"; end if;
    lc := LeadingCoefficient(f);
    frob := [];
    l := 2;
    while #frob lt MaxPrimes do
        l := NextPrime(l);
        if d mod l eq 0 or disc mod l eq 0 or lc mod l eq 0 then continue; end if;
        T := [ WitnessFrobeniusCycleType(g, l) : g in fs ];
        idx := [ i : i in [1..#clsG] | types[i] eq T ];
        if #idx eq 0 then
            error Sprintf("no class of Gal(f) has the cycle type of f mod %o -- bug", l);
        end if;
        Append(~frob, < l, idx >);
    end while;

    best := -1; bestExact := true; bestSurv := 0; bestWhy := "";
    tried := 0;
    for R in NormalSubgroups(G) do
        M := R`subgroup;
        if #M * #Gam ne #G then continue; end if;
        ok, whyM := WitnessQuotientKernelOK(G, M);
        if not ok then continue; end if;
        okq, Q, q := TryQuo(G, M);
        if not okq then continue; end if;      // G/M not representable: skip
        isIso, iso := IsIsomorphic(Gam, Q);
        if not isIso then continue; end if;
        tried +:= 1;

        for aut in auts do
            N := sub< Q | [ WitnessAlpha(iso, aut, x) : x in Generators(N0g) ] > @@ q;
            cands := [ ev[j] : j in [1..#ev] |
                       evR[j] eq res and #evK[j] eq #N and evK[j] eq N ];
            if #cands eq 0 then continue; end if;   // kernel has no minimal element

            surv := cands;
            for fr in frob do
                if #surv le 1 or #{ s[3] : s in surv } le 1 then break; end if;
                l := fr[1];
                surv := [ s : s in surv |
                          s[2]`phi((Integers(d) ! l) @@ s[2]`f)
                              in { s[2]`pi(WitnessAlpha(iso, aut, clsG[i][3]) @@ q)
                                   : i in fr[2] } ];
            end for;
            if #surv eq 0 then
                error "no pair is consistent with the Frobenius data -- convention bug?";
            end if;
            autInv := aut^-1;
            bvals := {};
            for s0 in surv do
                bt := s0[3];
                for bta in stab do
                    tw := WitnessTwistPair(s0, cands, iso, aut, autInv, bta, q);
                    if Type(tw) ne BoolElt and tw[3] gt bt then bt := tw[3]; end if;
                end for;
                Include(~bvals, bt);
            end for;
            if Min(bvals) gt best then
                best := Min(bvals);
                bestExact := #bvals eq 1;
                bestSurv := #surv;
                bestWhy := Sprintf("via G/M with #M = %o (%o), [F:Q] = %o",
                                   #M, whyM, Index(Gam, N0g));
            end if;
        end for;
    end for;

    printf "    [time] %o: quotient search (%o quotients) %os\n", label, tried, Cputime(t0);

    if tried eq 0 then
        error Sprintf("no admissible normal M of %o with G/M isomorphic to Gal(f) (order %o)",
                      label, #Gam);
    end if;
    if best lt 0 then
        return 0, true, bM, bT, 0, "every realised kernel misses the minimal elements";
    end if;
    return best, bestExact, bM, bT, bestSurv, "residual witness " cat bestWhy;

end function;

// Historical residual API, kept for tests and interactive use.
VerifyResidualWitness := function(label, coeffs : MaxPrimes := 300)
    f := Polynomial(Integers(), coeffs);
    if not IsIrreducible(f) then error "polynomial is reducible"; end if;
    Gam, _, S := WitnessProvenGaloisGroup(f);
    return VerifyQuotientWitnessCore(label, f, Gam, S : MaxPrimes := MaxPrimes);
end function;

// Verify a COMPOSITUM witness L.F, given as factors = [ c1, c2 ]: c1 defines
// a field L, c2 a field F inside Q(mu_d) (d of the target, for this
// ordering).
//
// Proposition (direct products).  Let C = Q(mu_d).  If L/Q has Galois closure
// with group J and L~ cap C = Q, and F <= C has group B, then
// Gal(L~F/Q) = J x B by restriction, and L~F cap C = F.  (Restriction
// identifies Gal(L~C/Q) with J x Gal(C/Q); L~F is the fixed field of
// 1 x Gal(C/F); an element of C fixed by it lies in F.)  When J is perfect,
// L~ cap C = Q is automatic.
//
// So the field L.F, with Gal = G1 x G2 acting on the roots of c1 and of c2,
// and N0 = Gal(L~F/F) = G1 x 1, goes through the usual quotient verification
// (VerifyQuotientWitnessCore), with no Galois group of the product of degree
// deg(c1) * deg(c2) to prove.  The hypotheses L~ cap C = Q and F <= C are
// checked there, once d is known.  Galois, if given, is [ <G1, S1>, <G2, S2> ].
VerifyCompositumWitness := function(label, factors : MaxPrimes := 300, Galois := false)
    if #factors ne 2 then
        error Sprintf("a compositum witness has two factors, not %o", #factors);
    end if;
    f1 := Polynomial(Integers(), factors[1]);
    f2 := Polynomial(Integers(), factors[2]);
    if Degree(f1) lt 1 or Degree(f2) lt 1 then error "constant factor in a compositum"; end if;
    if Type(Galois) eq BoolElt then
        gal := [* *];
        for g in [f1, f2] do
            if not IsIrreducible(g) then error "compositum factor is reducible"; end if;
            Gx, _, Sx := WitnessProvenGaloisGroup(g);
            Append(~gal, < Gx, Sx >);
        end for;
    else
        gal := Galois;
    end if;
    G1 := gal[1][1]; S1 := gal[1][2];
    G2 := gal[2][1]; S2 := gal[2][2];
    n1 := Degree(G1);
    n2 := Degree(G2);
    if n1 ne Degree(f1) or n2 ne Degree(f2) then
        error "Galois group degree differs from the polynomial degree -- bug";
    end if;

    // G1 x G2 on the n1 + n2 roots: points 1..n1 are the roots of c1, as in
    // G1, and n1+1..n1+n2 those of c2, as in G2.
    n := n1 + n2;
    Sn := Sym(n);
    gens1 := [ Sn ! ([ i^g : i in [1..n1] ] cat [ n1 + i : i in [1..n2] ])
               : g in Generators(G1) ];
    gens2 := [ Sn ! ([ i : i in [1..n1] ] cat [ n1 + i^h : i in [1..n2] ])
               : h in Generators(G2) ];
    Gam := sub< Sn | gens1 cat gens2 >;
    N0g := sub< Gam | gens1 >;
    if #Gam ne #G1 * #G2 or #N0g ne #G1 then
        error "direct product construction failed -- bug";
    end if;

    b, exact, bM, bT, nsurv, why := VerifyQuotientWitnessCore(label, f1 * f2, Gam, false :
        MaxPrimes := MaxPrimes, Factors := [ f1, f2 ],
        Blocks := [ [1..n1], [n1+1..n] ], Compositum := < G1, S1, G2, S2, N0g >);
    return b, exact, bM, bT, nsurv,
           Sprintf("compositum (#Gal(L) = %o, [F:Q] = %o), %o", #G1, #G2, why);
end function;

// Unified production verifier.  A full witness is just the M = 1 case of a
// quotient witness, but the direct path is much faster when the polynomial
// already realises the target nTk permutation representation.  Otherwise we
// fall back to the abstract quotient search, EVEN WHEN Degree(f) = n.  This
// lets a field for a different transitive representation of the same abstract
// group witness the target representation as well.
//
// Galois, if given, is <Gam, S> from WitnessProvenGaloisGroup(f) for this
// same polynomial, so that a polynomial offered for several labels has its
// Galois group computed and proven only once.
VerifyAnyWitness := function(label, coeffs : MaxPrimes := 300, Galois := false)
    parts := Split(label, "T");
    if #parts ne 2 then error "bad label " cat label; end if;
    n := StringToInteger(parts[1]);
    k := StringToInteger(parts[2]);

    f := Polynomial(Integers(), coeffs);
    if Type(Galois) eq BoolElt then
        if not IsIrreducible(f) then error "polynomial is reducible"; end if;
        t0 := Cputime();
        Gam, _, S := WitnessProvenGaloisGroup(f);
        printf "    [time] %o: Galois group and proof %os\n", label, Cputime(t0);
    else
        Gam := Galois[1];
        S := Galois[2];
    end if;

    sameRep := false;
    if Degree(f) eq n then
        try
            k1, n1 := TransitiveGroupIdentification(Gam);
            sameRep := n1 eq n and k1 eq k;
        catch err
            // If this permutation representation has no transitive-library
            // identification, the abstract quotient path below is still valid.
            sameRep := false;
        end try;
    end if;
    if sameRep then
        // Do not put the direct verification itself inside the try/catch: a
        // genuine arithmetic/programming error there must be reported, not
        // silently converted into an abstract-quotient fallback.
        b, exact, bM, bT, nsurv, why := VerifyWitnessDirectCore(label, f, Gam, S :
                                                                MaxPrimes := MaxPrimes);
        if exact then return b, exact, bM, bT, nsurv, why; end if;
        // The direct path takes the minimum over the surviving
        // identifications without twisting.  The quotient path with M = 1
        // twists by Aut(Gam) and can only do better, so try it as well.
        b2 := -1;
        try
            b2, exact2, bM2, bT2, nsurv2, why2 := VerifyQuotientWitnessCore(label, f, Gam, S :
                                                                MaxPrimes := MaxPrimes);
        catch err
            b2 := -1;           // keep the direct result
        end try;
        if b2 gt b then
            return b2, exact2, bM2, bT2, nsurv2, why2 cat " (direct path gave " cat Sprint(b) cat ")";
        end if;
        return b, exact, bM, bT, nsurv, why;
    end if;

    return VerifyQuotientWitnessCore(label, f, Gam, S : MaxPrimes := MaxPrimes);
end function;

// Format of verified_*.txt.  2 added the verifier and evidence columns and
// the polynomial on ERROR rows.
WitnessFormatVersion := 2;

// A fingerprint of the code that produced a verification: ordering, Magma
// version, a checksum (POSIX cksum) of every library file and both entry
// scripts, and the file format.  It is written on every row, so rows
// verified by older code stay recognisable (scripts/witnesses.py reports
// them).  Must be called with magma/ as the working directory, which the
// entry scripts need anyway (they load "lib/...").  If the checksum cannot
// be taken, the fingerprint says "unknown" rather than guessing.
WitnessVerifierFingerprint := function(orderingName)
    sum := "unknown";
    try
        out := Pipe("LC_ALL=C; export LC_ALL; cat lib/*.m lib/*/*.m "
                    cat "verify_witnesses_disc.m verify_witnesses_prp.m "
                    cat "2>/dev/null | cksum", "");
        parts := Split(out, " \t\n");
        if #parts ge 2 and parts[2] ne "0" then
            sum := parts[1] cat "." cat parts[2];
        end if;
    catch err
        sum := "unknown";
    end try;
    mv := "magma";
    try
        v1, v2, v3 := GetVersion();
        mv := Sprintf("magma%o.%o-%o", v1, v2, v3);
    catch err
        mv := "magma";
    end try;
    return Sprintf("%o:%o:cksum%o:fmt%o", orderingName, mv, sum, WitnessFormatVersion);
end function;

// Process a witness file.  VerifyAnyWitness chooses the direct fast path or
// the abstract quotient/M=1 path automatically; polynomial degree is not used
// as a correctness criterion.  orderingName is "disc" or "prp"; rows marked
// "both" are processed by either.
// Verify every witness offered for this ordering and (re)write outfile.
//
// Output, one row per candidate (label, polynomial) offered for the ordering:
//
//     # verifier <fingerprint of this run>
//     label|b_witness|identification_exact|b_M|b_T|survivors|source|poly|verifier|evidence
//     label|ERROR|message|poly
//
// verifier is the fingerprint of the run that verified the row (see
// WitnessVerifierFingerprint) and evidence the verifier's own description of
// the proof (quotient, tower layers, [F:Q], survivors).
//
// Incremental by default: rows already in outfile are reused when the same
// (label, canonical polynomial) is still offered in infile, so only new or
// edited witnesses are verified.  Cached rows get the source column of the
// current infile line but keep their own verifier column; ERROR rows are
// never cached (they are retried); rows whose witness was removed from infile
// disappear.
//
//   Force        -- ignore the cache and verify everything;
//   RefreshStale -- re-verify cached rows whose verifier fingerprint differs
//                   from this run's (rows from older code, or from before
//                   fingerprints existed).  Without it they are reused, and
//                   only reported;
//   Recheck      -- set of labels to verify again even if cached.
//
// The new file is written to outfile.partial and renamed over outfile only
// after every candidate has been processed, so an interrupted run (a crash,
// a memory kill, a bad input line) leaves the previous outfile untouched.
VerifyWitnessFile := procedure(infile, outfile, orderingName :
                               MaxPrimes := 300, Force := false,
                               RefreshStale := false, Recheck := {})
    // Read the candidates and the old results before writing anything.
    lines := Split(Read(infile), "\n");
    fp := WitnessVerifierFingerprint(orderingName);
    printf "verifier fingerprint %o\n", fp;

    cache := AssociativeArray();
    if not Force then
        old := "";
        try
            old := Read(outfile);
        catch err
            old := "";      // no previous results
        end try;
        for ln in Split(old, "\n") do
            if #WitnessStrip(ln) eq 0 or WitnessStrip(ln)[1] eq "#" then continue; end if;
            f := [ WitnessStrip(x) : x in Split(ln, "|") ];
            if #f ge 8 and f[1] ne "label" and f[2] ne "ERROR" then
                rowfp := "none";
                if #f ge 9 then rowfp := f[9]; end if;
                ev := "-";
                if #f ge 10 then
                    ev := Split(ln, "|")[10];          // keep its spaces
                end if;
                cache[f[1] cat "|" cat f[8]] := < f, rowfp, ev >;
            end if;
        end for;
    end if;
    reused := 0;
    reusedStale := 0;
    verified := 0;
    nerr := 0;
    galCache := AssociativeArray();     // polynomial -> <Gam, S>

    // Use a raw IO channel rather than Write(filename, object).  The latter
    // goes through Magma's output pretty-printer and may wrap long rows with
    // backslash-newline continuations, which breaks line-oriented consumers.
    tmp := outfile cat ".partial";
    outio := Open(tmp, "w");
    Write(outio, Sprintf("# verifier %o\n", fp));
    Write(outio,
          "label|b_witness|identification_exact|b_M|b_T|survivors|source|poly|verifier|evidence\n");
    for ln in lines do
        s := WitnessStrip(ln);
        if #s eq 0 or s[1] eq "#" or (#s ge 6 and Substring(s, 1, 6) eq "label|") then
            continue;
        end if;
        fields := Split(ln, "|");
        if #fields lt 4 then
            printf "  skipping malformed line: %o\n", ln;
            continue;
        end if;
        label := WitnessStrip(fields[1]);
        ord   := WitnessStrip(fields[2]);
        if ord ne "both" and ord ne orderingName then continue; end if;
        source := WitnessStrip(fields[4]);
        polystr := CleanForField(WitnessStrip(fields[3]));   // until parsed

        failed := false;
        msg := "";
        try
            factors := WitnessParseFactors(fields[3]);
            polystr := WitnessFactorsString(factors);
        catch err
            failed := true;
            msg := CleanForField(Sprint(err`Object));
        end try;

        if not failed then
            key := label cat "|" cat polystr;
            if IsDefined(cache, key) and not (label in Recheck) and
               (cache[key][2] eq fp or not RefreshStale) then
                c := cache[key];
                f := c[1];
                Write(outio, Sprintf("%o|%o|%o|%o|%o|%o|%o|%o|%o|%o\n",
                                     f[1], f[2], f[3], f[4], f[5], f[6], source, f[8],
                                     c[2], c[3]));
                reused +:= 1;
                if c[2] ne fp then reusedStale +:= 1; end if;
                continue;
            end if;
            try
                if #factors gt 2 then
                    error "a compositum witness has two factors";
                end if;
                gals := [* *];
                for coeffs in factors do
                    ckey := WitnessCoeffString(coeffs);
                    if not IsDefined(galCache, ckey) then
                        fpol := Polynomial(Integers(), coeffs);
                        if not IsIrreducible(fpol) then error "polynomial is reducible"; end if;
                        t0 := Cputime();
                        Gam0, _, S0 := WitnessProvenGaloisGroup(fpol);
                        printf "    [time] %o: Galois group and proof %os\n", label, Cputime(t0);
                        galCache[ckey] := < Gam0, S0 >;
                    end if;
                    Append(~gals, galCache[ckey]);
                end for;
                if #factors eq 1 then
                    b, exact, bM, bT, nsurv, why := VerifyAnyWitness(
                        label, factors[1] : MaxPrimes := MaxPrimes, Galois := gals[1]
                    );
                else
                    b, exact, bM, bT, nsurv, why := VerifyCompositumWitness(
                        label, factors : MaxPrimes := MaxPrimes, Galois := gals
                    );
                end if;
            catch err
                failed := true;
                msg := CleanForField(Sprint(err`Object));
            end try;
        end if;

        verified +:= 1;
        if failed then
            if #WitnessStrip(msg) eq 0 then msg := "error"; end if;
            Write(outio, Sprintf("%o|ERROR|%o|%o\n", label, msg, polystr));
            printf "  %o: ERROR %o\n", label, msg;
            nerr +:= 1;
            continue;
        end if;
        ev := CleanForField(why);
        if #WitnessStrip(ev) eq 0 then ev := "-"; end if;
        Write(outio, Sprintf("%o|%o|%o|%o|%o|%o|%o|%o|%o|%o\n", label, b,
                              exact select 1 else 0, bM, bT, nsurv, source,
                              polystr, fp, ev));
        printf "  %o (%o): b_witness = %o%o, b_M = %o, b_T = %o; %o\n",
               label, source, b, exact select "" else " (conservative)",
               bM, bT, why;
    end for;
    delete outio;

    // Publish only now: the previous outfile is replaced in one step.
    ret := System(Sprintf("mv -f '%o' '%o'", tmp, outfile));
    if ret ne 0 then
        error Sprintf("could not move %o to %o (exit code %o); the old file is unchanged",
                      tmp, outfile, ret);
    end if;
    printf "%o witnesses verified (%o errors), %o reused from %o", verified, nerr,
           reused, outfile;
    if reusedStale gt 0 then
        printf " -- %o of them verified by other code (rerun with refresh_stale:=1)",
               reusedStale;
    end if;
    printf "\n";
end procedure;
