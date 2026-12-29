// =====================================================================
// Machine-readable driver
// =====================================================================
//
// Shared by compute_disc.m, compute_prp.m and compute_prp_abstract.m. Reads
// a list of transitive group indices (or SmallGroup ids) and writes one pipe-delimited line per group, which
// run_parallel.py parses.
//
// This is the committed replacement for the driver that run_prp.py used to
// generate on the fly by text-slicing the source at the marker
// "EvaluateDegreeBWBounds :=" into compute_prp.m / compute_disc_gen.m.
// Those generated files no longer need to exist.
//
// Requires (load first): an orbits.m and a fullcheck.m for one ordering
//
// The command-line block lives at the bottom of each entry point, at TOP
// LEVEL rather than inside a procedure -- `assigned` does not behave the
// same way on command-line variables from inside a procedure body.
//
// Command line, via one of the entry points:
//     magma -b n:=<degree> [idxfile:=<path>] [outfile:=<path>] [knownlowerfile:=<path>] compute_disc.m
//
//     idxfile : whitespace- or comma-separated group indices to compute.
//               If omitted, every transitive group of degree n is done.
//     outfile : results file; defaults to bconst_results_<degree>.txt
//     knownlowerfile : optional verified witness hints index|b|b_M|b_T.

// One line per group, written as soon as that group finishes, so that a
// chunk killed by a timeout still leaves every finished group on disk
// (run_parallel.py now reads partial output files):
//
//     index|b_M|b_T|BW_lower_split|BW_upper_local|seconds
//     index|ERROR|message
//
// As soon as Phase 1 (b_M, b_T) is done, a provisional line
//
//     index|b_M|b_T|b_M|b_T|seconds|phase1
//
// is written first, so b_T is on disk even if Phase 2 later runs out of
// time. [b_M, b_T] is the trivial bracket for b_W. The final line, if
// Phase 2 finishes, comes later and supersedes it. With Phase1Only (CLI
// phase1only:=1) Phase 2 is skipped and only the provisional line is written.
//
// A Magma error in one group is caught and recorded instead of abandoning
// the rest of the chunk.

CleanForField := function(s)
    out := "";
    for k := 1 to Minimum(#s, 300) do
        ch := s[k];
        if ch eq "|" or ch eq "\n" then out cat:= " ";
        else out cat:= ch; end if;
    end for;
    return out;
end function;


// Optional verified-witness hints, one line per group:
//
//     index|b_witness|b_M|b_T
//
// They are checked against Phase 1 inside FullCheck before they are allowed
// to prune Phase 2.  Keeping the format tiny makes this safe to generate from
// run_parallel.py and easy to inspect by hand.
ReadKnownLowers := function(path)
    rows := [* *];
    for ln in Split(Read(path), "\n") do
        if #ln eq 0 then continue; end if;
        fields := Split(ln, "|");
        if #fields ne 4 then
            error "bad known-lower row: " cat ln;
        end if;
        Append(~rows, < StringToInteger(fields[1]), StringToInteger(fields[2]),
                         StringToInteger(fields[3]), StringToInteger(fields[4]) >);
    end for;
    return rows;
end function;

KnownLowerForIndex := function(rows, i)
    if Type(rows) eq BoolElt then return false, 0, -1, -1; end if;
    for r in rows do
        if r[1] eq i then return true, r[2], r[3], r[4]; end if;
    end for;
    return false, 0, -1, -1;
end function;

// Abstract groups, for the prp ordering only. There every non-identity
// element has index 1, and the pairs, the twisted action and liftability
// never use a permutation action, so the b-constants depend only on the
// abstract group. SmallGroup(n, i) comes back as a pc-group when it is
// soluble; it is replaced by its regular permutation representation
// (transitive, of degree n <= 2000), so the rest of the library gets the kind
// of group it was written for. A permutation group that is already
// transitive is kept as it is.
SmallGroupForPrp := function(n, i)
    G := SmallGroup(n, i);
    if Type(G) eq GrpPerm and IsTransitive(G) then return G; end if;
    P := CosetImage(G, sub< G | >);
    assert #P eq n and IsTransitive(P);
    return P;
end function;

// Representations from the LMFDB, written by run_parallel.py --abstract
// --lmfdb-perms / --lmfdb-pc. One line per group, either a permutation
// representation or the integers of a pc presentation (the LMFDB's
// representations["PC"]["pres"], as read by PCGroup):
//
//     index|degree|images of generator 1;images of generator 2;...
//     index|pc|q1,q2,q3,...
//
// where the index is the SmallGroup id for a label n.i and 10^12 + k for a
// label such as 2888.m (whose suffix is the k-th of a, ..., z, aa, ab, ...).
ReadPermReps := function(path)
    A := AssociativeArray(Integers());
    for ln in Split(Read(path), "\n") do
        if #ln eq 0 then continue; end if;
        fields := Split(ln, "|");
        if #fields ne 3 then error "bad representation line: " cat ln; end if;
        if fields[2] eq "pc" then
            // degree 0 marks a pc presentation
            A[StringToInteger(fields[1])] := < 0,
                [ StringToInteger(x) : x in Split(fields[3], ",") ] >;
        else
            A[StringToInteger(fields[1])] := < StringToInteger(fields[2]),
                [ [ StringToInteger(x) : x in Split(g, ",") ] : g in Split(fields[3], ";") ] >;
        end if;
    end for;
    return A;
end function;

// The group of order n given by R = < degree, images of the generators >,
// or by R = < 0, pc presentation > (a GrpPC, used as it is). A permutation
// group need not be transitive: the prp b-constants depend only on the
// abstract group. ("rep" is a reserved word in Magma.)
PermRepForPrp := function(n, R)
    if R[1] eq 0 then
        G := PCGroup(R[2]);
        kind := "pc presentation";
    else
        S := Sym(R[1]);
        G := sub< S | [ S ! g : g in R[2] ] >;
        kind := "permutation representation";
    end if;
    if #G ne n then
        error Sprintf("the %o has order %o, not %o", kind, #G, n);
    end if;
    return G;
end function;

// SmallGroups := true reads n as a group ORDER and each index as a
// SmallGroup id, so the group is SmallGroup(n, i) and its label is n.i.
// Only for the prp ordering (compute_prp_abstract.m). A group with an entry
// in PermReps (see ReadPermReps) is built from that representation instead.
ComputeIndices := procedure(n, indices, outfile : KnownLowers := false,
                             Phase1Only := false, SmallGroups := false,
                             PermReps := AssociativeArray(Integers()))
    sep := SmallGroups select "." else "T";
    Write(outfile, "index|b_M|b_T|BW_lower_split|BW_upper_local|seconds" : Overwrite := true);
    for i in indices do
        t0 := Cputime();
        failed := false;
        finished := false;
        msg := "";
        try
            if IsDefined(PermReps, i) then
                G := PermRepForPrp(n, PermReps[i]);
            elif SmallGroups then
                G := SmallGroupForPrp(n, i);
            else
                G := TransitiveGroup(n, i);
            end if;
            d, a, nSmin, nPairs, bM, bT, evaluated_pairs := EvaluatePairs(G);
            Write(outfile, Sprintf("%o|%o|%o|%o|%o|%o|phase1", i, bM, bT, bM, bT,
                                   Round(Cputime(t0))));
            printf "  %o%o%o: b_M=%o b_T=%o (Phase 1, %os)\n",
                   n, sep, i, bM, bT, Round(Cputime(t0));
            if not Phase1Only then
                P1 := < d, a, nSmin, nPairs, bM, bT, evaluated_pairs >;
                hasKnown, knownLower, knownBM, knownBT := KnownLowerForIndex(KnownLowers, i);
                if hasKnown then
                    R := FullCheck(G : KnownLower := knownLower, KnownBM := knownBM,
                                       KnownBT := knownBT, Phase1 := P1);
                else
                    R := FullCheck(G : Phase1 := P1);
                end if;
                finished := true;
            end if;
        catch err
            failed := true;
            msg := CleanForField(Sprint(err`Object));
        end try;

        if failed then
            Write(outfile, Sprintf("%o|ERROR|%o", i, msg));
            printf "  %o%o%o: ERROR %o\n", n, sep, i, msg;
            continue;
        end if;
        if not finished then continue; end if;

        secs := Round(Cputime(t0));
        Write(outfile, Sprintf("%o|%o|%o|%o|%o|%o", i, R`b_M, R`b_T,
                               R`BW_lower_split, R`BW_upper_local, secs));
        printf "  %o%o%o: b_M=%o b_T=%o BW=[%o,%o] (%os)\n",
               n, sep, i, R`b_M, R`b_T, R`BW_lower_split, R`BW_upper_local, secs;
    end for;
end procedure;
