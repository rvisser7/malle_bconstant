// =====================================================================
// tests/test_abstract_prp.m
// =====================================================================
//
//     magma -b tests/test_abstract_prp.m          (run from magma/)
//     magma -b slow:=1 tests/test_abstract_prp.m
//
// compute_prp_abstract.m computes the prp b-constants of SmallGroup(n, i)
// from its regular permutation representation (SmallGroupForPrp in
// lib/driver.m), on the grounds that in the prp ordering they depend only on
// the abstract group. This checks that against compute_prp.m: for every
// transitive group of degree <= 8 (<= 10 with slow:=1) and order <= 2000,
// b_M and b_T must be the same for TransitiveGroup(n, k) and for its
// SmallGroup, and the two b_W brackets must overlap. Brackets that overlap
// but differ are reported. It also reads a representation file as written
// by run_parallel.py --lmfdb-perms / --lmfdb-pc, and compares pc groups
// (as --lmfdb-pc uses them) with the regular representation.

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
load "lib/prp/orbits.m";
load "lib/bw_phase2.m";
load "lib/prp/fullcheck.m";
load "lib/driver.m";

maxDegree := assigned slow select 10 else 8;
failures := 0; differ := 0; checked := 0;
for n := 2 to maxDegree do
    for k := 1 to NumberOfTransitiveGroups(n) do
        G := TransitiveGroup(n, k);
        if #G gt 2000 or not CanIdentifyGroup(#G) then continue; end if;
        id := IdentifyGroup(G);
        H := SmallGroupForPrp(id[1], id[2]);
        assert Type(H) eq GrpPerm and IsTransitive(H) and #H eq #G;
        assert IdentifyGroup(H) eq id;
        R := FullCheck(G);
        S := FullCheck(H);
        checked +:= 1;
        if R`b_M ne S`b_M or R`b_T ne S`b_T
           or Max(R`BW_lower_split, S`BW_lower_split)
              gt Min(R`BW_upper_local, S`BW_upper_local) then
            printf "  FAIL %oT%o = %o.%o: transitive b_M=%o b_T=%o BW=[%o,%o]\n",
                   n, k, id[1], id[2], R`b_M, R`b_T, R`BW_lower_split,
                   R`BW_upper_local;
            printf "      abstract b_M=%o b_T=%o BW=[%o,%o]\n",
                   S`b_M, S`b_T, S`BW_lower_split, S`BW_upper_local;
            failures +:= 1;
        elif R`BW_lower_split ne S`BW_lower_split
             or R`BW_upper_local ne S`BW_upper_local then
            printf "  note %oT%o = %o.%o: BW=[%o,%o] transitive, [%o,%o] abstract\n",
                   n, k, id[1], id[2], R`BW_lower_split, R`BW_upper_local,
                   S`BW_lower_split, S`BW_upper_local;
            differ +:= 1;
        end if;
    end for;
end for;
printf "test_abstract_prp: %o groups checked, %o failures, %o different brackets\n",
       checked, failures, differ;

// run_parallel.py --lmfdb-perms / --lmfdb-pc hand Magma the LMFDB's
// representations in a file. The line for 2888.m is decoded from the
// LMFDB's generator ranks. The other lines are small, also intransitive,
// representations of SmallGroup(6, 1) = S3, SmallGroup(6, 2) = C6 and
// SmallGroup(4, 2) = C2^2, checked against the regular representation.
permfile := "test_abstract_prp_perm.tmp";
SetColumns(0);
Write(permfile, "1000000000013|38|" cat
    "4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,1,2,3,33,32,31,30,29,28,27,26,25,24,23,22,21,20,38,37,36,35,34;" cat
    "20,35,31,27,23,38,34,30,26,22,37,33,29,25,21,36,32,28,24,19,5,10,15,1,6,11,16,2,7,12,17,3,8,13,18,4,9,14\n" cat
    "1|3|1,3,2;2,3,1\n" cat
    "2|5|2,1,4,5,3\n" cat
    "3|4|2,1,3,4;1,2,4,3\n" cat
    "1000000000001|pc|8,-2,-11,-2,-3,-3,-3,-3,-3,16,2642,66,2819,10564,38021,133062,456199\n"
    : Overwrite := true);
reps := ReadPermReps(permfile);
assert #Keys(reps) eq 5;
G := PermRepForPrp(2888, reps[10^12 + 13]);
assert Degree(G) eq 38 and #G eq 2888;
// 10692.a from the LMFDB's pc presentation ("PC" "pres")
G := PermRepForPrp(10692, reps[10^12 + 1]);
assert Type(G) eq GrpPC and #G eq 10692;
if assigned slow then
    _, P := MinimalDegreePermutationRepresentation(G);
    R := FullCheck(G);
    S := FullCheck(P);
    checked +:= 1;
    if R`b_M ne S`b_M or R`b_T ne S`b_T
       or Max(R`BW_lower_split, S`BW_lower_split)
          gt Min(R`BW_upper_local, S`BW_upper_local) then
        printf "  FAIL 10692.a: pc group b_M=%o b_T=%o BW=[%o,%o], degree-%o perm group b_M=%o b_T=%o BW=[%o,%o]\n",
               R`b_M, R`b_T, R`BW_lower_split, R`BW_upper_local, Degree(P),
               S`b_M, S`b_T, S`BW_lower_split, S`BW_upper_local;
        failures +:= 1;
    end if;
end if;
for t in [ <1, 6, 1>, <2, 6, 2>, <3, 4, 2> ] do
    P := PermRepForPrp(t[2], reps[t[1]]);
    assert IdentifyGroup(P) eq <t[2], t[3]>;
    R := FullCheck(P);
    S := FullCheck(SmallGroupForPrp(t[2], t[3]));
    checked +:= 1;
    if R`b_M ne S`b_M or R`b_T ne S`b_T
       or Max(R`BW_lower_split, S`BW_lower_split)
          gt Min(R`BW_upper_local, S`BW_upper_local) then
        printf "  FAIL degree-%o representation of %o.%o: b_M=%o b_T=%o BW=[%o,%o], regular b_M=%o b_T=%o BW=[%o,%o]\n",
               Degree(P), t[2], t[3], R`b_M, R`b_T, R`BW_lower_split, R`BW_upper_local,
               S`b_M, S`b_T, S`BW_lower_split, S`BW_upper_local;
        failures +:= 1;
    end if;
end for;
try
    _ := PermRepForPrp(12, reps[1]);
    printf "  FAIL PermRepForPrp accepted a representation of the wrong order\n";
    failures +:= 1;
catch e
    ;
end try;

// --lmfdb-pc hands Magma pc groups, which it computes with directly. Compare
// that with the regular permutation representation for every solvable group
// of order <= 48 (<= 96 with slow:=1): SmallGroup(n, i) is then a GrpPC.
maxOrder := assigned slow select 96 else 48;
for n := 2 to maxOrder do
    for i := 1 to NumberOfSmallGroups(n) do
        G := SmallGroup(n, i);
        if Type(G) ne GrpPC then continue; end if;
        R := FullCheck(G);
        S := FullCheck(SmallGroupForPrp(n, i));
        checked +:= 1;
        if R`b_M ne S`b_M or R`b_T ne S`b_T
           or Max(R`BW_lower_split, S`BW_lower_split)
              gt Min(R`BW_upper_local, S`BW_upper_local) then
            printf "  FAIL %o.%o: pc group b_M=%o b_T=%o BW=[%o,%o], regular b_M=%o b_T=%o BW=[%o,%o]\n",
                   n, i, R`b_M, R`b_T, R`BW_lower_split, R`BW_upper_local,
                   S`b_M, S`b_T, S`BW_lower_split, S`BW_upper_local;
            failures +:= 1;
        end if;
    end for;
end for;
printf "test_abstract_prp: %o groups checked in all, %o failures\n", checked, failures;

assert failures eq 0;
print "test_abstract_prp: PASS";
quit;
