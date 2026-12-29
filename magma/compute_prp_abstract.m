// =====================================================================
// Entry point: prp b-constants of abstract groups SmallGroup(n, i)
// =====================================================================
//
// The same library, in the same load order, as compute_prp.m. The only
// difference is that n is a group ORDER and the indices are SmallGroup ids,
// so the groups are SmallGroup(n, i), with labels n.i as in
// data/abstract/data.txt. That is sound for the prp ordering only, where the
// b-constants depend on the abstract group alone (see SmallGroupForPrp in
// lib/driver.m). The output format is that of compute_prp.m, so
// run_parallel.py --abstract reuses its chunking and merging.
//
// `load` resolves paths relative to the current directory, so run this from
// the magma/ directory (run_parallel.py sets cwd for you):
//
//     magma -b n:=96 idxfile:=idx.txt outfile:=out.txt compute_prp_abstract.m
//
// Groups from the LMFDB data (run_parallel.py --lmfdb-perms / --lmfdb-pc),
// including those that are not in the small groups database (labels such as
// 2888.m), come with a permutation representation or a pc presentation in
// permfile:=path (see ReadPermReps in lib/driver.m).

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
load "lib/prp/orbits.m";        // <-- ordering-dependent
load "lib/bw_phase2.m";
load "lib/prp/fullcheck.m";     // <-- ordering-dependent
load "lib/driver.m";

// ---------------------------------------------------------------------
// Command line, as in compute_prp.m: kept at TOP LEVEL.
// ---------------------------------------------------------------------
if assigned n then
    n_int := StringToInteger(n);
    if assigned memlimit then SetMemoryLimit(StringToInteger(memlimit)); end if;
    if assigned outfile then out := outfile; else out := Sprintf("bconst_abstract_results_%o.txt", n_int); end if;
    if assigned idxfile then
        raw := Read(idxfile);
        indices := [ StringToInteger(t) : t in Split(raw, " ,\n\t\r") | t ne "" ];
    else
        indices := [1 .. NumberOfSmallGroups(n_int)];
    end if;
    p1only := false;
    if assigned phase1only then p1only := phase1only eq "1"; end if;
    reps := AssociativeArray(Integers());
    if assigned permfile then reps := ReadPermReps(permfile); end if;
    ComputeIndices(n_int, indices, out : Phase1Only := p1only, SmallGroups := true,
                   PermReps := reps);
else
    print "Error: no order. Use: magma -b n:=<order> [idxfile:=path] [outfile:=path] [permfile:=path] [memlimit:=bytes] [phase1only:=1] compute_prp_abstract.m";
end if;
quit;
