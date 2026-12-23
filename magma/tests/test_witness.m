// =====================================================================
// tests/test_witness.m  --  witness-field verification (disc ordering)
// =====================================================================
//
//     magma -b tests/test_witness.m      (run from magma/)
//
// Small fields whose answers are known by hand:
//
//   x^6 - 2x^3 + 4   6T5 = C3 wr C2 (Kluners).  Its roots are cube roots of
//                    1 +- sqrt(-3), so K~ contains Q(sqrt -3) = Q(mu_3), and
//                    d = 3 for disc.  It witnesses b_W >= 2 = b_T.
//   x^3 - 2          3T2 = S3.  Disc d = 2, so Q(mu_d) = Q: only the
//                    trivial pair, b_witness = b_M = 1.
//   x^3 - 2 as 3T1   wrong label: must be reported as an error.
//
// With slow:=1, also two RESIDUAL witnesses (degree-16 fields for
// G/O_5(G), see data/witnesses/README.md), each expected to give b_T:
//
//   20T397  Q16 field,  Gal(K/Q(sqrt5)) = C8   ->  b_witness = 2
//   20T396  QD16 field, Gal(K/Q(sqrt5)) = D8   ->  b_witness = 2

load "lib/records.m";
load "lib/splitting.m";
load "lib/split_tower.m";
load "lib/local_tame.m";
load "lib/wild_prop.m";
load "lib/local_verdict.m";
load "lib/certificates/shared.m";
load "lib/certificates/structural.m";
load "lib/certificates/central.m";
load "lib/certificates/q8.m";
load "lib/certify.m";
load "lib/embedding_problems.m";
load "lib/class_orbits.m";
load "lib/disc/orbits.m";
load "lib/bw_phase2.m";
load "lib/disc/fullcheck.m";
load "lib/driver.m";
load "lib/witness_body.m";

failures := 0;

b, exact, bM, bT, ns, why := VerifyWitness("6T5", [4,0,0,-2,0,0,1]);
printf "  6T5  x^6-2x^3+4: b=%o exact=%o b_M=%o b_T=%o (%o)\n", b, exact, bM, bT, why;
if <b, exact, bM, bT> ne <2, true, 1, 2> then failures +:= 1; end if;

b, exact, bM, bT, ns, why := VerifyWitness("3T2", [-2,0,0,1]);
printf "  3T2  x^3-2:       b=%o exact=%o b_M=%o b_T=%o (%o)\n", b, exact, bM, bT, why;
if <b, exact, bM, bT> ne <1, true, 1, 1> then failures +:= 1; end if;

raised := false;
try
    _ := VerifyWitness("3T1", [-2,0,0,1]);
catch err
    raised := true;
end try;
printf "  3T1  x^3-2 (wrong label): error raised = %o\n", raised;
if not raised then failures +:= 1; end if;


// Production verifier accepts the same field through a different transitive
// representation of the SAME ABSTRACT group (M = 1).  Find a degree-6
// transitive copy of S3 dynamically so the test does not hard-code the T-id.
s3six := 0;
for kk := 1 to NumberOfTransitiveGroups(6) do
    if IsIsomorphic(TransitiveGroup(6, kk), Sym(3)) then
        s3six := kk;
        break;
    end if;
end for;
if s3six eq 0 then
    print "  no degree-6 transitive S3 found -- unexpected";
    failures +:= 1;
else
    lab6 := Sprintf("6T%o", s3six);
    b, exact, bM, bT, ns, why := VerifyAnyWitness(lab6, [-2,0,0,1]);
    printf "  %o from cubic S3 field (alternate representation): b=%o b_M=%o b_T=%o (%o)\n",
           lab6, b, bM, bT, why;
    if b lt 0 or b gt bT or bM gt bT then failures +:= 1; end if;
end if;

// A verified witness can be injected before Phase 2.  6T5 has b_witness=b_T=2,
// so no certificate search is needed and the result records exact-intersection
// provenance from the witness rather than the standing b_M assumption.
Rw := FullCheck(TransitiveGroup(6, 5) : KnownLower := 2, KnownBM := 1, KnownBT := 2);
printf "  KnownLower fast path: BW=[%o,%o], exact lower=%o, assumption=%o\n",
       Rw`BW_lower_split, Rw`BW_upper_local, Rw`BW_lower_exact,
       Rw`lower_uses_bM_assumption;
if <Rw`BW_lower_split, Rw`BW_upper_local, Rw`BW_lower_exact,
    Rw`lower_uses_bM_assumption> ne <2,2,2,false> then
    failures +:= 1;
end if;

// witnesses.txt is data, not executable Magma.
parsed := WitnessParseCoeffs(" [4, 0, 0, -2, 0, 0, 1] ");
printf "  coefficient parser: %o\n", parsed;
if parsed ne [4,0,0,-2,0,0,1] then failures +:= 1; end if;

badparse := false;
try
    _ := WitnessParseCoeffs("[1,1+1,1]");
catch err
    badparse := true;
end try;
printf "  executable coefficient input rejected = %o\n", badparse;
if not badparse then failures +:= 1; end if;

// Regression for the residual F = Q path.  x^3-x-1 has Galois group S3 and
// does not contain Q(mu_3).  Its order divides #A4, but S3 is not a quotient
// of A4.  It must therefore be rejected, not accepted early as a trivial-pair
// residual witness for 4T4 = A4.
badresidual := false;
try
    _ := VerifyResidualWitness("4T4", [-1,-1,0,1]);
catch err
    badresidual := true;
end try;
printf "  unrelated residual group with F=Q rejected = %o\n", badresidual;
if not badresidual then failures +:= 1; end if;

// Automorphisms through Gam^ab: WitnessAutRepsAb must reach every induced
// map on Gam^ab that the full list (mod inner) reaches, once each.
for id in [ <16, 4>, <32, 17>, <24, 12>, <24, 3> ] do
    Hp := SmallGroup(id[1], id[2]);
    Gp := CosetImage(Hp, sub< Hp | Id(Hp) >);     // regular permutation group
    Ab, qab := AbelianQuotient(Gp);
    xs := [ Ab.i @@ qab : i in [1..Ngens(Ab)] ];
    keyf := func< a | [ qab(a(x)) : x in xs ] >;
    old := { keyf(a) : a in WitnessAutReps(Gp, WitnessAutList(Gp)) };
    newl := WitnessAutRepsAb(Gp);
    new := { keyf(a) : a in newl };
    printf "  Aut via Gam^ab, order %o: %o maps (%o reps mod inner before)\n",
           #Gp, #newl, #WitnessAutReps(Gp, WitnessAutList(Gp));
    if new ne old or #newl ne #new then failures +:= 1; end if;
end for;

// Split nilpotent layer outside [G,G].  6T5 = C3 wr C2, d = 3.  Its
// diagonal C3 is central, complemented and NOT inside [G,G], and the
// quotient is S3.  x^3-2 has group S3 and contains Q(sqrt -3) = Q(mu_3), so
// through G -> S3 it realises the C2 pair with F = Q(sqrt -3), b = 2 = b_T
// (the same value as the 6T5 witness x^6-2x^3+4 above).  Before Dec 2026
// this witness was rejected because M was not inside [G,G].
b, exact, bM, bT, ns, why := VerifyResidualWitness("6T5", [-2,0,0,1]);
printf "  6T5 from x^3-2 (M outside [G,G]): b=%o exact=%o b_M=%o b_T=%o (%o)\n",
       b, exact, bM, bT, why;
if <b, exact, bM, bT> ne <2, true, 1, 2> then failures +:= 1; end if;

// Compositum witnesses: [c1]*[c2], L.F with F inside Q(mu_d).
fac := WitnessParseFactors(" [16,20,0,0,0,1] * [3,0,1] ");
printf "  compositum parser: %o -> %o\n", fac, WitnessFactorsString(fac);
if fac ne [[16,20,0,0,0,1],[3,0,1]] or
   WitnessFactorsString(fac) ne "[16,20,0,0,0,1]*[3,0,1]" then
    failures +:= 1;
end if;
if WitnessFactorsString(WitnessParseFactors("[4,0,0,-2,0,0,1]")) ne "[4,0,0,-2,0,0,1]" then
    failures +:= 1;
end if;
badparse := false;
try
    _ := WitnessParseFactors("[1,1]**[3,0,1]");
catch err
    badparse := true;
end try;
if not badparse then failures +:= 1; end if;

// 10T11 = A5 x C2, d = 6 (disc).  L = x^5+20x+16 (A5, perfect), F = Q(sqrt -3).
// The compositum path must agree with the ordinary verification of the
// same field L.F, given by a degree-10 polynomial (PARI polcompositum,
// polredbest).
b1, e1, bM1, bT1, ns1, why1 := VerifyCompositumWitness("10T11", [[16,20,0,0,0,1],[3,0,1]]);
b2, e2, bM2, bT2, ns2, why2 := VerifyAnyWitness("10T11",
                                   [784,-1680,2480,-1280,260,-228,140,-20,5,-5,1]);
printf "  10T11 compositum: b=%o b_M=%o b_T=%o (%o)\n", b1, bM1, bT1, why1;
printf "  10T11 same field, degree 10: b=%o b_M=%o b_T=%o (%o)\n", b2, bM2, bT2, why2;
if <b1, bM1, bT1> ne <b2, bM2, bT2> or b1 lt bM1 or b1 gt bT1 then failures +:= 1; end if;

// x^3-2 contains Q(sqrt -3), so L cap Q(mu_6) != Q: must be rejected.
raised := false;
try
    _ := VerifyCompositumWitness("10T11", [[-2,0,0,1],[3,0,1]]);
catch err
    raised := true;
end try;
printf "  compositum with L meeting Q(mu_d) rejected = %o\n", raised;
if not raised then failures +:= 1; end if;

// Q(sqrt 5) is not inside Q(mu_6): must be rejected.
raised := false;
try
    _ := VerifyCompositumWitness("10T11", [[16,20,0,0,0,1],[-5,0,1]]);
catch err
    raised := true;
end try;
printf "  compositum with F outside Q(mu_d) rejected = %o\n", raised;
if not raised then failures +:= 1; end if;

if assigned slow then
    for c in [
        < "20T397", [111045689000000,-171736784000000,95714448000000,-18991071640000,
                     -1939992521000,1253116572000,-76821581400,-26955558320,3083021051,
                     283142072,-42555092,-1642576,281220,5424,-872,-8,1], 2 >,
        < "20T396", [15625,0,-37500,0,40500,0,-23000,0,8075,0,-1800,0,260,0,-20,0,1], 2 >,
        // B cyclic of order > 2: cycle types leave the survivors {psi o phi :
        // psi in Aut(B)}, whose b differ (26T34: 3 and 7).  The twist
        // refinement (WitnessTwistPair) must lift the bound to b_T.
        < "26T34", [3251,-5216,-1317115,9874648,1824351,-80762123,-38515465,153960992,116421234,-89493850,-92050825,21547604,34484035,-1684592,-7333212,-198969,953584,50324,-77260,-3874,3773,121,-99,-1,1], 7 >,
        < "34T34", [1,0,18,0,35,0,358,0,14315,0,62901,0,52752,0,15335,0,12751,0,12156,0,3775,0,-764,0,-475,0,137,0,103,0,18,0,1], 9 >
    ] do
        b, exact, bM, bT, ns, why := VerifyResidualWitness(c[1], c[2]);
        printf "  %o residual: b=%o exact=%o b_M=%o b_T=%o (%o)\n", c[1], b, exact, bM, bT, why;
        if b ne c[3] or bT ne c[3] then failures +:= 1; end if;
    end for;
    // 35T248: G/O_5(G) = C4 x 14T33, witness L.Q(zeta5) with L of degree 14.
    b, exact, bM, bT, ns, why := VerifyCompositumWitness("35T248",
        [[-8,8,-8,116,-220,348,-306,203,-49,-21,45,-27,13,-3,1], [1,1,1,1,1]]);
    printf "  35T248 compositum: b=%o exact=%o b_M=%o b_T=%o (%o)\n", b, exact, bM, bT, why;
    if <b, bM, bT> ne <2, 1, 2> then failures +:= 1; end if;
else
    print "  (skipping the residual witnesses: slow; run with slow:=1)";
end if;

printf "test_witness: %o failures\n", failures;
assert failures eq 0;
print "test_witness: PASS";
quit;
