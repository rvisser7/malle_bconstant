// =====================================================================
// Small group labels N.i of transitive groups, via IdentifyGroup
// =====================================================================
//
// Called by scripts/fill_abstract_data.py:
//
//     magma -b n:=12 idxfile:=idx.txt identify_groups.m
//
// idxfile lists the indices i of the groups TransitiveGroup(n, i) to identify,
// in increasing order. For each one in the range of data/abstract/data.txt
// (order at most 2000, but not both above 500 and divisible by 128), prints a
// line  i|N.k  where the group is SmallGroup(N, k).  Prints "done" at the end,
// since Magma exits with code 0 even after an error.

if assigned n and assigned idxfile then
    n_int := StringToInteger(n);
    indices := [ StringToInteger(t) : t in Split(Read(idxfile), " ,\n\t\r") | t ne "" ];
    for i in indices do
        G := TransitiveGroup(n_int, i);
        o := #G;
        // The database lists the groups of each degree by increasing order.
        if o gt 2000 then break; end if;
        if o le 500 or o mod 128 ne 0 then
            id := IdentifyGroup(G);
            printf "%o|%o.%o\n", i, id[1], id[2];
        end if;
    end for;
    print "done";
else
    print "Error: use  magma -b n:=<degree> idxfile:=<path> identify_groups.m";
end if;
quit;
