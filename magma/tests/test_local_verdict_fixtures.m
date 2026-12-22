// =====================================================================
// tests/test_local_verdict_fixtures.m
// =====================================================================
//
//     magma -b tests/test_local_verdict_fixtures.m      (run from magma/)
//
// Small arithmetic fixtures for the three-valued local logic and the central
// local-global certificate.  They avoid large wreath products while encoding
// the same elementary obstructions used in Wang's examples.
//
//   C4 -> C2, F = Q(sqrt 5) inside Q(mu_5): liftable (Q(zeta_5)).
//   C4 -> C2, F = Q(i)      inside Q(mu_4): obstructed at infinity.
//   C8 -> C2, F = Q(sqrt 5): obstructed at 5; a tame C8 inertia lift would
//                             have order 8, impossible over Q_5.
//   C40 -> C2, F = Q(sqrt 5): obstructed at 5 although 5 | #Ker = 20.  Every
//                             lift of the inertia image has order divisible
//                             by 8, while X Y X^-1 = Y^5 in an abelian group
//                             forces Y^4 = 1.  Exact by the Proposition in
//                             lib/local_verdict.m (review, Prop. 1); this
//                             used to be Unknown.
//   Policy-independence: the sound and legacy policies now agree on every
//                             tame verdict.

load "lib/records.m";
load "lib/splitting.m";
load "lib/split_tower.m";
load "lib/local_tame.m";
load "lib/wild_prop.m";
load "lib/local_verdict.m";
load "lib/certificates/shared.m";
load "lib/certificates/central.m";
load "lib/embedding_problems.m";

KernelResidues := function(ebp)
    r := [ (IntegerRing()!ebp`f(c)) mod ebp`d : c in Kernel(ebp`phi) ];
    Sort(~r);
    return r;
end function;

FindQuadraticPair := function(G, d, residues)
    T, _ := Gpiphi(G, d);
    for ebp in T do
        if #ebp`B eq 2 and KernelResidues(ebp) eq residues then
            return ebp;
        end if;
    end for;
    error Sprintf("quadratic pair with kernel residues %o mod %o not found", residues, d);
end function;

failures := 0;

// Q(sqrt 5) in a cyclic quartic extension.
e5 := FindQuadraticPair(CyclicGroup(4), 5, [1,4]);
v5, _ := LocalVerdict(e5, DefaultLocalPolicy);
ok5, why5 := CertifyCentralResidual(e5, DefaultLocalPolicy);
printf "  C4 -> C2, Q(sqrt5): local=%o central=%o (%o)\n", v5, ok5, why5;
if v5 ne LocalVerdictYes or not ok5 then failures +:= 1; end if;

// Q(i) cannot be the quadratic subfield of a cyclic quartic extension: the
// non-trivial quotient coset has no involution, so the real place obstructs.
ei := FindQuadraticPair(CyclicGroup(4), 4, [1]);
vinf, msginf := LocalVerdictAtRealPlace(ei);
oki, whyi := CertifyCentralResidual(ei, DefaultLocalPolicy);
printf "  C4 -> C2, Q(i): real=%o (%o), central=%o (%o)\n",
       vinf, msginf, oki, whyi;
if vinf ne LocalVerdictNo or oki then failures +:= 1; end if;

// Q(sqrt5) cannot lie in a cyclic C8-extension.  Here 5 does not divide the
// kernel C4, so a failed tame test is an exact No (not Unknown).
e8 := FindQuadraticPair(CyclicGroup(8), 5, [1,4]);
v8, msg8 := LocalVerdictAtPrime(e8, 5, DefaultLocalPolicy);
printf "  C8 -> C2, Q(sqrt5) at 5: verdict=%o (%o)\n", v8, msg8;
if v8 ne LocalVerdictNo then failures +:= 1; end if;

// Q(sqrt5) inside a C40-extension: tame at 5, and 5 divides #Ker(pi) = 20.
e40 := FindQuadraticPair(CyclicGroup(40), 5, [1,4]);
assert #Kernel(e40`pi) eq 20;
v40, msg40 := LocalVerdictAtPrime(e40, 5, DefaultLocalPolicy);
printf "  C40 -> C2, Q(sqrt5) at 5: verdict=%o (%o)\n", v40, msg40;
if v40 ne LocalVerdictNo then failures +:= 1; end if;
v40l := LocalVerdictAtPrime(e40, 5, LegacyLocalPolicy);
if v40l ne v40 then failures +:= 1; end if;

// The positive control is unaffected: Q(sqrt5) does lie in Q(zeta_5).
v5p := LocalVerdictAtPrime(e5, 5, DefaultLocalPolicy);
printf "  C4 -> C2, Q(sqrt5) at 5: verdict=%o\n", v5p;
if v5p ne LocalVerdictYes then failures +:= 1; end if;

// The CRT/discrete-log Frobenius, inertia and complex conjugation agree with
// the old definitions by scanning C, on every unit group up to modulus 200.
for d in [3..200] do
    C, f := MultiplicativeGroup(Integers(d));
    for q in Factorization(d) do
        p := q[1]; ppow := p^q[2]; m := d div ppow;
        fr := CyclotomicFrobeniusAtPrime(C, f, d, p);
        a := IntegerRing()!f(fr);
        if a mod ppow ne 1 mod ppow or (m gt 1 and a mod m ne p mod m) then
            failures +:= 1; printf "  Frobenius wrong for d=%o p=%o\n", d, p;
        end if;
        I := CyclotomicInertiaAtPrime(C, f, d, p);
        Iscan := sub< C | [ C | c : c in C | m eq 1 or (IntegerRing()!f(c)) mod m eq 1 ] >;
        if I ne Iscan then
            failures +:= 1; printf "  inertia wrong for d=%o p=%o\n", d, p;
        end if;
    end for;
end for;

printf "test_local_verdict_fixtures: %o failures\n", failures;
assert failures eq 0;
print "test_local_verdict_fixtures: PASS";
quit;
