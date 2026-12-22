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
// but differ are reported.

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
assert failures eq 0;
print "test_abstract_prp: PASS";
quit;
