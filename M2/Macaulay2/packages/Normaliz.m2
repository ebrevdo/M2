-- -*- coding: utf-8 -*-

-*
Copyright 2009, 2010 Winfried Bruns and Gesa Kaempf.
Copyright 2011, 2012, 2015, 2016 Christof Soeger

You may redistribute this file under the terms of the GNU General Public
License as published by the Free Software Foundation, either version 2 of
the License, or any later version.
*-

newPackage(
           "Normaliz",
           Version=>"2.6",
           Date=>"February 4, 2023",
           Authors=>{{Name=> "Gesa Kaempf"},
                    {Name=> "Christof Soeger"}},
           Headline=>"interface to Normaliz in Macaulay2",
           Keywords => {"Interfaces"},
           DebuggingMode => false,
	   Certification => {
		"journal name" => "The Journal of Software for Algebra and Geometry: Macaulay2",
		"journal URI" => "https://msp.org/jsag/",
		"article title" => "A Macaulay2 interface for Normaliz",
		"acceptance date" => "2010-08-08",
		"published article URI" => "https://msp.org/jsag/2010/2-1/p04.xhtml",
		"published article DOI" => "10.2140/jsag.2010.2.15",
		"published code URI" => "https://msp.org/jsag/2010/2-1/jsag-v2-n1-x04-code.zip",
		"release at publication" => "d814bd64858da074bc73c626d27ff5494dfb7d4f",
		"version at publication" => "2.0",
		"volume number" => "2",
		"volume URI" => "https://msp.org/jsag/2010/2-1/"
		}
)

export {
    "rmNmzFiles",
    "writeNmzData", "readNmzData", "readMultipleNmzData",
    "normaliz", "setNmzOption", "showNmzOptions",
    "normalToricRing", "intclToricRing", "ehrhartRing", "intclMonIdeal",
    "torusInvariants", "finiteDiagInvariants", "diagInvariants", "RationalCone",
    "allComputations", "grading",
    "intersectionValRings", "intersectionValRingIdeals",
    "MonomialSubalgebra",  "createMonomialSubalgebra",
    "getNumInvs"
    }

exportMutable { "nmzVersion", "nmzDataPath", "nmzFilename", "nmzNumberThreads" }

----------------------------------------------------------------------
-- new classes
----------------------------------------------------------------------

RationalCone = new Type of HashTable
RationalCone.synonym = "rational cone"

MonomialSubalgebra = new Type of HashTable
MonomialSubalgebra.synonym = "monomial subalgebra"
--MonomialSubalgebra.GlobalAssignHook = globalAssignFunction
--MonomialSubalgebra.GlobalReleaseHook = globalReleaseFunction
MonomialSubalgebra#AfterPrint = S -> (class S, " of ", ring S)
MonomialSubalgebra#Print = S -> (coefficientRing ring S, "[", demark_", " apply(gens S, toString), "]")

monomialSubalgebra = (L, R) -> new MonomialSubalgebra from {
    symbol ring       => R,
    symbol generators => L,
    symbol cache      => new CacheTable
    }

createMonomialSubalgebra = method()
createMonomialSubalgebra List := L -> (
    if #L == 0 then error "createMonomialSubalgebra: expected a nonempty list of monomials";
    if not uniform L then error "createMonomialSubalgebra: monomials must be elements of the same ring";
    R := class first L;
    if not isPolynomialRing R or not all(L, m -> size m == 1 and leadCoefficient m == 1) then
        error "createMonomialSubalgebra: expected monomials with coefficient one in a polynomial ring";
    monomialSubalgebra(L, R))

vars MonomialSubalgebra := R -> matrix(ring R, {R.generators})
numgens MonomialSubalgebra := R -> #R.generators
gens MonomialSubalgebra := opts -> R -> R.generators
ring MonomialSubalgebra := R -> R.ring

----------------------------------------------------------------------
-- initialising some values
----------------------------------------------------------------------

nmzDataPath="";
nmzFilename="";    -- Set by the user, if empty, then we use a temporary file
nmzNumberThreads=1;
nmzFile="";        -- Internal name of the data files
nmzVersion="";     -- normaliz
nmzMinExecVersion="2.11"; -- minimal normaliz version

-- FIXME: not thread-safe
-- Each option has a name, an enabled flag and a command line switch.
nmzOptions = new MutableList from {
    new MutableList from {"supp",       false, "-s"},
    new MutableList from {"triang",     false, "-tT"},
    new MutableList from {"volume",     false, "-v"},
    new MutableList from {"hvect",      false, "-p"},
    new MutableList from {"height1",    false, "-1"},
    new MutableList from {"normal",     false, "-n"},
    new MutableList from {"normal_l",   false, "-N"},
    new MutableList from {"hilb",       false, "-h"},
    new MutableList from {"dual",       false, "-d"},
    new MutableList from {"control",    false, "-c"},
    new MutableList from {"allf",       false, "-a"},
    new MutableList from {"errorcheck", false, "-e"},
    new MutableList from {"bigint",     false, "-B"},
    new MutableList from {"threads",    false, "-x"}
    }

----------------------------------------------------------------------
--  filenames and paths
----------------------------------------------------------------------

retainedNmzFile = () -> (
    if nmzDataPath == "" or first nmzFilename == "/" then nmzFilename
    else concatenate(nmzDataPath, if last nmzDataPath != "/" then "/", nmzFilename))

-- Explicit readers and writers use the retained project selected by the user.
checkNmzFile = caller -> (
    if nmzFilename != "" then nmzFile = retainedNmzFile();
    if nmzFile == "" then error(caller | ": No filename specified.");
    nmzFile)

findNmzProgram = memoize(name -> (
    if not member(name, {"normaliz", "norm64", "normbig"}) then
        error "nmzVersion must be one of the following: normaliz normbig norm64";
    findProgram(name, name | " --help", Verbose => debugLevel > 0,
        MinimumVersion => (nmzMinExecVersion, name | " --version | head -1 | cut -d' ' -f 2"))))

getNmzProgram = () -> findNmzProgram if nmzVersion == "" then "normaliz" else nmzVersion

-- Only retire Normaliz files. Other files with the same basename belong to the user.
nmzMatrixSuffixes = {"gen", "egn", "esp", "tri", "typ", "ht1", "ext", "tgn", "lat", "mod", "msp", "ogn"}
nmzFileSuffixes = nmzMatrixSuffixes | {"in", "out", "inv", "sup", "cst", "dec"}

removeNmzProject = project -> scan(nmzFileSuffixes, suffix -> (
    file := project | "." | suffix;
    if fileExists file then removeFile file))

rmNmzFiles = () -> (
    removeNmzProject checkNmzFile "rmNmzFiles";
    nmzFilename = "")

----------------------------------------------------------------------
--  parsing normaliz output (not exported)
----------------------------------------------------------------------

-- eliminates whitespaces and -, and transforms the next letter to upper case if possible
elimWhitespaces = s -> (
    tmp := "";
    while match("[ -]", s) do (
	l := regex("[ -]", s);
	pos := l#0#0;
	tmp = tmp | substring(0, pos, s);
	if pos + 1 < #s then tmp = tmp | toUpper s#(pos+1);
	s = substring(pos+2, s));
    tmp | s)


----------------------------------------------------------------------
-- input and output to/from normaliz
----------------------------------------------------------------------

-- writes the given data in a normaliz input file
doWriteNmzData = (program, project, matrices) -> (
    constraints := select(matrices, p -> p#1 != "grading");
    if #constraints > 0 and all(constraints, p ->
        member(p#1, {"equations", "congruences"}) and numRows p#0 == 0) then (
        dimensions := unique apply(constraints, p ->
            if p#1 == "equations" then numColumns p#0 else numColumns p#0 - 1);
        if #dimensions != 1 or first dimensions < 0 then
            error "Normaliz: empty constraint matrices must specify a common ambient dimension";
        -- A congruence modulo one conveys the dimension even when it is zero.
        matrices = append(matrices, (matrix {toList(first dimensions : 0) | {1}}, "congruences")));
    outf := project | ".in" << "";
    try scan(matrices, p -> (
	sgr := p#0;
	nmzMode := p#1;
	outf << numRows sgr << endl;
	outf << numColumns sgr << endl;
	--
	for i from 0 to numRows sgr - 1 do (
	    s := "";
	    for j from 0 to numColumns sgr - 1
	    do s = s | toString(sgr_(i,j)) | " ";
	    outf << s << endl;
	    );
	-- Until version 3.9.4, input type normal_toric_ideal was called lattice_ideal
	if program#"version" < "3.10" and nmzMode == "normal_toric_ideal" then nmzMode = "lattice_ideal";
	outf << nmzMode << endl)) except err do (
        outf << close;
        error err);
    outf << close)

-- writes the given data in a normaliz input file
writeNmzData = method()
writeNmzData(Matrix, String) := (sgr, nmzMode) -> writeNmzData {(sgr, nmzMode)}
writeNmzData List := matrices -> doWriteNmzData(getNmzProgram(), checkNmzFile "writeNmzData", matrices)

nmzInteger = s -> (
    if not match("^-?[0-9]+$", s) then error("Normaliz: expected an integer, got ", s);
    value s)

nmzIntegerRow = s -> apply(select("\\S+", s), nmzInteger)

-- Read the matrices in one output file, including the constraint blocks in .cst.
readNmzMatrices = (project, nmzSuffix) -> (
    if not fileExists(project | "." | nmzSuffix)
    then error("readMultipleNmzData: No file ", project, ".", nmzSuffix, " found. Perhaps you need to activate another option.");

    if debugLevel > 0 then << "--reading " << project << "." << nmzSuffix << endl;

    s := lines get(project | "." | nmzSuffix);

    i := 0;
    while i < #s list (
        rows := while i < #s and match("^[[:space:]0-9-]*$", s#i) list (
            row := nmzIntegerRow s#i;
            i = i + 1;
            row);
        i = i + 1; -- skip the section label, if present
        -- Some older versions omit the two one-integer dimension lines.
        if #rows >= 2 and #rows#0 == 1 and #rows#1 == 1 and rows#0#0 == #rows - 2 then (
            width := rows#1#0;
            data := drop(rows, 2);
            if width >= 0 and all(data, row -> #row == width) then
                continue map(ZZ^(#data), ZZ^width, data));
        matrix(ZZ, rows)))

readMultipleNmzData = method()
readMultipleNmzData String := suffix -> readNmzMatrices(checkNmzFile "readMultipleNmzData", suffix)

readNmzData = method(TypicalValue => Matrix)
readNmzData String := nmzSuffix -> (
    if member(nmzSuffix, {"inv", "in", "out", "cst"})
    then error("readNmzData: ",
        "to read .inv use getNumInvs(), ",
        "to read .cst use readMultipleNmzData, ",
        "to read .out or .in there is no function provided");
    first readMultipleNmzData if nmzSuffix == "sup" then "cst" else nmzSuffix)

----------------------------------------------------------------------
-- retrieving normaliz numerical invariants
----------------------------------------------------------------------

readNmzInvs = project -> (
    if not fileExists(project | ".inv") then error("getNumInvs: No file ", project, ".inv found.");
    if debugLevel > 0 then << "--reading " << project << ".inv" << endl;
    s := lines get(project | ".inv");
    invs := new MutableHashTable;
    i := 0;
    while i < #s do (
        record := separate("=", s#i);
        i = i + 1;
        if #record != 2 then continue;
        header := select("\\S+", first record);
        if #header < 2 then continue;
        kind := first header;
        key := replace("_", " ", last header);
        data := select("\\S+", last record);
        if kind == "integer" then (
            -- Normaliz 3.10.5 renamed the multiplicity numerator.
            if key == "multiplicity num" then key = "multiplicity";
            if #data != 1 then error("getNumInvs: expected one integer for ", key);
            invs#key = nmzInteger first data)
        else if kind == "boolean" then (
            if #data != 1 or not member(first data, {"true", "false", "t", "f"}) then
                error("getNumInvs: expected a boolean for ", key);
            invs#key = member(first data, {"true", "t"}))
        else if kind == "vector" then (
            if match("^hilbert series cyclo", key) then continue;
            if #header != 3 or nmzInteger header#1 != #data then
                error("getNumInvs: wrong vector length for ", key);
            invs#key = toSequence apply(data, nmzInteger))
        else if kind == "matrix" then (
            if #header != 4 then error("getNumInvs: expected matrix dimensions for ", key);
            (height, width) := (nmzInteger header#1, nmzInteger header#2);
            if height < 0 or width < 0 then error("getNumInvs: negative matrix dimension for ", key);
            if i + height > #s then error("getNumInvs: incomplete matrix for ", key);
            rows := for j from i to i + height - 1 list nmzIntegerRow s#j;
            if any(rows, row -> #row != width) then error("getNumInvs: wrong matrix width for ", key);
            invs#key = map(ZZ^height, ZZ^width, rows);
            i = i + height));
    if invs#?"multiplicity" and invs#?"multiplicity denom" then (
        m := invs#"multiplicity" / invs#"multiplicity denom";
        invs#"multiplicity" = if denominator m == 1 then numerator m else m);
    new HashTable from invs)

getNumInvs = () -> readNmzInvs checkNmzFile "getNumInvs"

----------------------------------------------------------------------
-- running normaliz (with options)
----------------------------------------------------------------------

setNmzOption = method()
setNmzOption(String, Boolean) := Boolean => (s, onoff) -> (
    i := position(toList nmzOptions, x -> x#0 === s);
    if i === null then (
	print("setNmzOption: Invalid option ", s);
	false)
    else (
	nmzOptions#i#1 = onoff;
	true)
    )

collectNmzOptions = () -> (
    flags := for option in toList nmzOptions list (
        if not option#1 then continue;
        if option#0 == "threads" then (
            if not instance(nmzNumberThreads, ZZ) or nmzNumberThreads < 1 then
                error "nmzNumberThreads must be a positive integer";
            option#2 | "=" | toString nmzNumberThreads)
        else option#2);
    demark(" ", prepend("-f", flags)))

showNmzOptions = () -> (<< "The following options are set:" << endl << collectNmzOptions() << endl)

normaliz = method(Options => { allComputations => false, grading => {} })
normaliz(Matrix, String) := opts -> (sgr, nmzMode) -> runNormaliz({(sgr, nmzMode)}, opts)
normaliz List := opts -> L -> runNormaliz(L, opts)

-- sequence should contain pairs (sgr,nmzMode)
-- FIXME: why the duplicate?
runNormaliz = method(Options => options normaliz)
runNormaliz(Matrix, String) := opts -> (sgr, nmzMode) -> runNormaliz({(sgr, nmzMode)}, opts)
computeNmzCone = (project, s, opts) -> (
    if 0 < #opts.grading then s = append(s, (matrix {opts.grading}, "grading"));
    program := getNmzProgram();
    doWriteNmzData(program, project, s);

    -- runProgram takes shell text. Pass the entire project path as one argument.
    argument := "'" | demark("'\"'\"'", separate("'", toAbsolutePath project)) | "'";
    command := runProgram(program, collectNmzOptions() | " " | argument,
        Verbose => debugLevel > 0);
    if debugLevel <= 0 and command#"error" != "" then stderr << command#"error" << flush;

    if not opts.allComputations then (
        if not fileExists(project | ".gen") then return;
        return new RationalCone from {
            "gen" => first readNmzMatrices(project, "gen"),
            "inv" => readNmzInvs project});

    files := for suffix in nmzMatrixSuffixes list (
        if not fileExists(project | "." | suffix) then continue;
        suffix => first readNmzMatrices(project, suffix));
    if fileExists(project | ".inv") then files = append(files, "inv" => readNmzInvs project);
    if fileExists(project | ".cst") then (
        constraints := readNmzMatrices(project, "cst");
        files = join(files, {"sup" => constraints#0, "equ" => constraints#1, "cgr" => constraints#2}));
    new RationalCone from files)

runNormaliz List := opts -> s -> (
    retained := nmzFilename != "";
    destination := if retained then retainedNmzFile() else temporaryFileName();
    nmzFile = destination;
    -- Stage beside a retained project so moveFile stays on the same filesystem.
    -- mkdir also prevents two writers from publishing under one name simultaneously.
    dir := destination | ".nmz-tmp";
    mkdir dir;
    project := dir | "/" | baseFilename destination;
    (result, err) := trap (
        cone := computeNmzCone(project, s, opts);
        if retained then (
            removeNmzProject destination;
            parent := substring(0, #destination - #baseFilename destination, destination);
            scan(select(readDirectory dir, f -> f != "." and f != ".."), f ->
                moveFile(dir | "/" | f, parent | f)));
        cone);
    scan(reverse findFiles dir, f -> if isDirectory f then removeDirectory f else removeFile f);
    if err =!= null then error err;
    result)

----------------------------------------------------------------------
-- intmats to/from monomials (not exported)
----------------------------------------------------------------------

mons2intmat = method()
mons2intmat Ideal := I -> matrix(flatten \ exponents \ I)

-- expos: a matrix whose numColumns is <= numgens r
-- r: the ring where the ideal shall be
-- returns the ideal
intmat2mons = method()
intmat2mons(Matrix, Ring) := (expoVecs, r) -> (
    if numColumns expoVecs > numgens r
    then error "intmat2mons: not enough variables in the basering";
    l := {};
    for i from 0 to numRows expoVecs - 1 do l = append(l, r_((entries expoVecs)#i));
    l)

-- takes only the rows with entry d in column c, ignoring column c
intmat2mons(Matrix, Ring, ZZ, ZZ) := (expoVecs, r, d, c) -> (
    if numColumns expoVecs - 1 > numgens r
    then error "intmat2mons: not enough variables in the basering";
    v := gens r;  -- the variables of the basering
    l := {};
    rows := entries expoVecs;
    rows = select(rows,  row -> row#c == d); --only those rows with entry d in column c
    for i from 0 to #rows - 1 do (
	m := 1_r;
	for j from 0 to numColumns expoVecs - 1 do (
	    if not j == c then m = m * (v#j)^(rows#i#j));
	l = append(l, m));
    l)

----------------------------------------------------------------------
-- integral closure of rings and ideals
----------------------------------------------------------------------

hasNmzGenerators = cone -> cone =!= null and cone#?"gen"

subalgebraFromCone = (C, R) -> (
    if hasNmzGenerators C then (
        S := monomialSubalgebra(intmat2mons(C#"gen", R), R);
        S.cache#"cone" = C;
        S))

-- Use the unit to present the coefficient algebra to Normaliz.
toricRingGenerators = S -> if numgens S == 0 then {1_(ring S)} else gens S

runIntclToricRing = method(Options => options normaliz)
runIntclToricRing(Ideal, String) := opts -> (I, nmzMode) -> (
    expoVecs := mons2intmat I;
    subalgebraFromCone(runNormaliz(expoVecs, nmzMode, opts), ring I))

intclToricRing = method(Options => options normaliz)
intclToricRing List := opts -> L -> (
    if not uniform L then error "intclToricRing: monomials must be elements of the same ring";
    if #L == 0       then error "intclToricRing: expected non-empty list";
    runIntclToricRing(ideal L, "integral_closure", opts))

intclToricRing MonomialSubalgebra := opts -> S -> intclToricRing(toricRingGenerators S, opts)

normalToricRing=method(Options => options normaliz)
normalToricRing List := opts -> L -> (
  if not uniform L then error "normalToricRing: monomials must be elements of the same ring";
  if #L == 0       then error "normalToricRing: expected non-empty list";
  runIntclToricRing(ideal L, "normalization", opts))

normalToricRing MonomialSubalgebra := opts -> S -> normalToricRing(toricRingGenerators S, opts)

-- input binomial ideal
normalToricRing(Ideal, Thing) := opts -> (I, t) -> (
    R := ring I;
    n := numgens R;
    rows := for g in I_* list (
        if g == 0 then continue;
        exps := exponents g;
        if #exps != 2 then error "normalToricRing: ideal is not generated by binomials.";
        (a, b) := toSequence exps;
        if coefficient(R_a, g) == 1 and coefficient(R_b, g) == -1 then entries(vector a - vector b)
        else if coefficient(R_a, g) == -1 and coefficient(R_b, g) == 1 then entries(vector b - vector a)
        else error "normalToricRing: ideal is not generated by binomials.");
    relations := map(ZZ^(#rows), ZZ^n, rows);
    d := n - rank relations;
    C := if #rows == 0 then normaliz(relations, "equations", opts)
        else if d == 0 then (
            -- The quotient lattice is zero, so only the zero grading descends.
            if #opts.grading > 0 and opts.grading != toList(n : 0) then
                error "normalToricRing: expected the zero grading on a rank-zero quotient";
            normaliz(map(ZZ^0, ZZ^0, 0), "equations", opts ++ {grading => {}}))
        else normaliz(relations, "normal_toric_ideal", opts);
    if not hasNmzGenerators C then return;
    invs := C#"inv";
    if invs#?"dim max subspace" and invs#"dim max subspace" > 0 then
        error "normalToricRing: a monoid with nontrivial units cannot embed in a polynomial ring";
    if numColumns C#"gen" != d then
        error "normalToricRing: generator coordinates disagree with the rank of the quotient lattice";
    subalgebraFromCone(C, (coefficientRing R)(monoid[t_1..t_d])))

----------------------------------------------------------------------
-- Rees Algebra / Monomial Ideals
----------------------------------------------------------------------

adjoinAuxiliaryVariable = R -> (
    names := apply(gens R, baseName);
    used := apply(names, v -> toString if instance(v, IndexedVariable) then first v else v);
    letters := characters "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";
    i := position(letters, s -> not member(s, used));
    if i === null then error "runIntclMonIdeal: no free letter found for auxiliary variable";
    (coefficientRing R)(monoid[append(names, getSymbol letters#i)]))

runIntclMonIdeal = (I, nmzMode, t, opts) -> (
    R := if t === null then adjoinAuxiliaryVariable ring I else ring I;
    n := numgens R - 1;
    c := if t === null then n else index t;
    if t =!= null and member(t, support I) then
        error "runIntclMonIdeal: extra ring variable can not be used in the ideal.";

    expoVecs := if nmzMode == "rees_algebra" then (
        rows := for g in I_* when g != 0 list first exponents leadMonomial g;
        map(ZZ^(#rows), ZZ^(numgens ring I), rows))
    else mons2intmat I;
    if t =!= null then expoVecs = expoVecs_(delete(c, toList(0..n)));
    if nmzMode == "rees_algebra" and (numRows expoVecs == 0 or n == 0) then (
        -- In the nonnegative orthant the zero ideal imposes Rees degree zero.
        -- The unit ideal with no base variables gives the whole nonnegative ray.
        degreeCoefficient := if numRows expoVecs == 0 then 1 else 0;
        expoVecs = matrix {append(toList(n : 0), degreeCoefficient)};
        nmzMode = "equations");
    result := runNormaliz(expoVecs, nmzMode, opts);

    if not hasNmzGenerators result then return;

    -- Normaliz appends the homogenizing coordinate after the base coordinates.
    nmzData := result#"gen"_(insert(c, n, toList(0..<n)));

    S1 := monomialSubalgebra(intmat2mons(nmzData, R, 1, c), R);
    S2 := monomialSubalgebra(intmat2mons(nmzData, R), R);
    S1.cache#"cone" = S2.cache#"cone" = result;
    (S1, S2))

intclMonIdeal=method(Options => options normaliz)
intclMonIdeal Ideal := opts -> I -> (
    result := runIntclMonIdeal(I, "rees_algebra", null, opts);
    if result =!= null then (ideal vars result#0, result#1))

-- if there is a free variable in the ring, it can be given as second argument
intclMonIdeal(Ideal, RingElement) := opts -> (I, t) -> (
    if not member(t, gens ring I) then error "intclMonIdeal: second argument must be a variable of the ring of the ideal.";
    result := runIntclMonIdeal(I, "rees_algebra", t, opts);
    if result =!= null then (ideal vars result#0, result#1))

----------------------------------------------------------------------
-- Ehrhart ring
----------------------------------------------------------------------

ehrhartRing = method(Options => { allComputations => false }) -- for polytopes we use a fixed grading
ehrhartRing List := opts -> L -> (
    if not uniform L then error "ehrhartRing: monomials must be elements of the same ring";
    if #L == 0       then error "ehrhartRing: expected non-empty list";
    runIntclMonIdeal(ideal L, "polytope", null, opts))
--ehrhartRing MonomialSubalgebra := opts -> S -> ehrhartRing(gens S, opts)

-- if there is a free variable in the ring, it can be given as second argument
ehrhartRing(List, RingElement) := opts -> (L, t) -> (
    if not uniform L then error "ehrhartRing: monomials must be elements of the same ring";
    if #L == 0       then error "ehrhartRing: expected non-empty list";
    I := ideal L;
    if not member(t, gens ring I) then error "ehrhartRing: second argument must be a variable of the ring of the ideal.";
    runIntclMonIdeal(I, "polytope", t, opts))
--ehrhartRing(MonomialSubalgebra, RingElement) := opts -> (S, t) -> ehrhartRing(gens S, t, opts)

----------------------------------------------------------------------
-- torus invariants and valuation rings and ideals
----------------------------------------------------------------------

-- The order is stored for ZZ/p and GF(q). Other field presentations can
-- be fraction fields or finite-dimensional algebras over a smaller field.
fieldCardinality = K -> (
    if K.?order then return K.order;
    p := char K;
    if p == 0 then return infinity;
    if instance(K, FractionField) then return fieldCardinality baseRing K;
    if isPolynomialRing K then
        return if numgens K == 0 then fieldCardinality coefficientRing K else infinity;
    if not isQuotientRing K then error "cannot determine the cardinality of the coefficient field";
    I := flattenRing(K, Result => Ideal);
    A := ring I;
    k := coefficientRing A;
    q := if k === ZZ then p else fieldCardinality k;
    if q === infinity then return infinity;
    if k === ZZ then (
        if not isPrime p then error "expected a coefficient field";
        if numgens A == 0 then return p;
        I = sub(I, (ZZ/p)(monoid A)));
    if dim I > 0 then infinity else q^(numColumns basis comodule I))

torusConstraints = (T, R) -> (
    if numRows T == 0 or numColumns T == 0 then return (T, "equations");
    q := fieldCardinality coefficientRing R;
    if q === infinity then (T, "equations")
    else (lift(T, ZZ) | map(ZZ^(numRows T), ZZ^1, (i,j) -> q - 1), "congruences"))

torusInvariants = method(Options => options normaliz)
torusInvariants(Matrix, Ring) := opts -> (T, R) -> (
    if numgens R != numColumns T then error "torusInvariants: wrong number of columns in matrix";

    subalgebraFromCone(normaliz({torusConstraints(T, R)}, opts), R))

finiteDiagInvariants = method(Options => options normaliz);
finiteDiagInvariants(Matrix, Ring) := opts -> (M, R) -> (
    if numgens R != numColumns M - 1 then error "finiteDiagInvariants: wrong number of columns in matrix";

    subalgebraFromCone(normaliz(M, "congruences", opts), R))

diagInvariants = method(Options => options normaliz);
diagInvariants(Matrix, Matrix, Ring) := opts -> (T, F, R) -> (
    if numgens R != numColumns T or numgens R != numColumns F - 1
    then error "diagInvariants: wrong number of columns in matrix";

    subalgebraFromCone(normaliz({torusConstraints(T, R), (F, "congruences")}, opts), R))

intersectionValRings = method(Options => options normaliz)
intersectionValRings(Matrix, Ring) := opts -> (V, R) -> (
    if numgens R != numColumns V then error "intersectionValRings: wrong number of columns in matrix";

    I := id_(ZZ^(numColumns V)); -- identity matrix
    V1 := I || V;

    subalgebraFromCone(runNormaliz(V1, "inequalities", opts), R))

intersectionValRingIdeals = method(Options => options normaliz)
intersectionValRingIdeals(Matrix, Ring) := opts -> (V, R) -> (
    nc := numColumns V;
    if numgens R != nc - 1 then error "intersectionValRingIdeals: wrong number of columns in matrix";

    I:=id_(ZZ^nc); -- identity matrix
    V1:=I||V;
    V1=mutableMatrix V1;

    for i from 0 to numRows V -1
    do(
       V1_(i+nc,nc-1)=-V1_(i+nc,nc-1);
    );
    V1=matrix V1;

    nmzCone:=runNormaliz(V1, "inequalities", opts);
    if not hasNmzGenerators nmzCone then return;
    M:=nmzCone#"gen";

    R1 := monomialSubalgebra(intmat2mons(M, R, 0, numColumns M - 1), R);
    R1.cache#"cone" = nmzCone;
    R2 := intmat2mons(M, R, 1, numColumns M - 1);

    new HashTable from {"subalgebra" => R1, "module generators" => R2})

----------------------------------------------------------------------

beginDocumentation()

TEST ///
-- Finite-field torus invariants use the order of the multiplicative group.
-- Over ZZ/2 the group is trivial, and over ZZ/3 the torus modulus is two. The
-- mixed action over ZZ/5 exercises torus and finite moduli of four and two.
T = matrix {{1,-1}};
F = map(ZZ^0, ZZ^3, 0);
R = (ZZ/2)[x,y];
scan({torusInvariants(T,R), diagInvariants(T,F,R)}, S ->
    assert(ring S === R and set gens S === set {x,y}));
R = (ZZ/3)[x,y];
S = torusInvariants(T, R, grading => {1,2}, allComputations => true);
assert(set gens S === set {x^2,x*y,y^2});
assert(S.cache#"cone"#"inv"#"grading" == (1,2) and S.cache#"cone"#?"cgr");
assert(set gens torusInvariants(id_(ZZ^2), R) === set {x^2,y^2});
assert(set gens diagInvariants(T, matrix {{0,1,2}}, R) === set {x^2,y^2});
R = (ZZ/5)[x,y];
assert(set gens diagInvariants(matrix {{1,0}}, matrix {{0,1,2}}, R) === set {x^4,y^2});
///

TEST ///
-- A weight-one variable gives the invariant generator z^3 in each
-- presentation of the four-element field. The matrix over ZZ/2 also exercises
-- lifting weights to integers. The infinite rational function field has the
-- same characteristic and gives only scalar invariants.
B = (ZZ/2)[u];
E = B/(u^2+u+1);
scan({GF 4, E, toField E}, K -> (
    P := K[z];
    S := torusInvariants(matrix {{1}}, P);
    assert(ring S === P and gens S === {P_0^3})));
P = (GF 4)[z];
assert(gens torusInvariants(matrix(ZZ/2, {{1}}), P) === {z^3});
P = (frac B)[z];
S = torusInvariants(matrix {{1}}, P);
assert(ring S === P and gens S === {});
///

TEST ///
-- Binomial normalization rejects nonconstant units with either output option.
-- The relation xy = 1 makes x and y inverse units.
R = QQ[x,y,z];
(result, err) = trap normalToricRing(ideal(x*y-1), symbol h);
assert(match("monoid with nontrivial units", toString err));
R = QQ[x,y];
(result, err) = trap normalToricRing(ideal(x*y-1), symbol h, allComputations => true);
assert(match("monoid with nontrivial units", toString err));
///

TEST ///
-- Binomial normalization sizes its target by the quotient lattice rank. The
-- examples give ranks three, one, and zero, including a dependent relation
-- and a grading that fails to descend. Using ZZ/7 also checks that the target
-- retains the coefficient field.
R = (ZZ/7)[x,y,z,w];
S = normalToricRing(ideal(y-x), symbol h);
P = ring S;
assert(coefficientRing P === ZZ/7 and numgens P == 3);
assert(apply(gens P, v -> toString baseName v) === {"h_1","h_2","h_3"});
assert(set gens S === set gens P);
R = QQ[x,y,z];
S = normalToricRing(ideal(x-y,y-z,x-z), symbol h);
P = ring S;
assert(numgens P == 1 and gens S === {P_0});
R = QQ[x];
S = normalToricRing(ideal(x-1), symbol h, grading => {0}, allComputations => true);
assert(numgens ring S == 0 and coefficientRing ring S === QQ and gens S === {});
assert(S.cache#"cone"#"gen" == map(ZZ^0, ZZ^0, 0));
(result, err) = trap normalToricRing(ideal(x-1), symbol h, grading => {1});
assert(match("expected the zero grading", toString err));
///

TEST ///
-- Redundant zeros leave the binomial normalization unchanged. The zero ideal
-- recovers the polynomial ring, and the plus sign in x+y exercises
-- coefficient validation even in the presence of a stored zero.
R = QQ[x,y];
scan({ideal(x-y), ideal(0_R,x-y,0_R)}, I -> (
    S := normalToricRing(I, symbol h);
    assert(numgens ring S == 1 and gens S === {(ring S)_0})));
scan({ideal(0_R), ideal map(R^1, R^0, 0)}, I -> (
    S := normalToricRing(I, symbol h, grading => {2,3}, allComputations => true);
    P := ring S;
    assert(numgens P == 2 and set gens S === set gens P);
    assert(S.cache#"cone"#"inv"#"grading" == (2,3))));
K = QQ[];
S = normalToricRing(ideal(0_K), symbol h);
assert(numgens ring S == 0 and coefficientRing ring S === QQ and gens S === {});
(result, err) = trap normalToricRing(ideal(0_R,x+y), symbol h);
assert(match("not generated by binomials", toString err));
///

TEST ///
-- The Rees algebra of the zero ideal has only degree-zero generators. The
-- test covers both a stored zero and an empty generator matrix, including a
-- grading with the auxiliary variable in the middle of the ring.
R = QQ[x,y];
(J,S) = intclMonIdeal ideal(0_R);
P = ring S;
assert(numgens P == 3 and coefficientRing P === QQ);
assert(ring J === P and J == ideal(0_P) and set gens S === set {P_0, P_1});
R = (ZZ/7)[x,t,y];
I = ideal map(R^1, R^0, 0);
(J,S) = intclMonIdeal(I, t, grading => {2,3,1}, allComputations => true);
assert(ring J === R and J == ideal(0_R) and ring S === R and set gens S === set {x,y});
C = S.cache#"cone";
assert(C#"equ" == matrix {{0,0,1}} and C#"inv"#"grading" == (2,3,1));
///

TEST ///
-- Rees algebras with no base variables handle both the zero and unit ideals.
-- The zero ideal gives scalars, and the unit ideal gives the polynomial ring
-- in the auxiliary variable.
K = QQ[];
(J,S) = intclMonIdeal ideal(0_K);
P = ring S;
assert(numgens P == 1 and coefficientRing P === QQ);
assert(ring J === P and J == ideal(0_P) and gens S === {});
assert(S.cache#"cone"#"gen" == map(ZZ^0, ZZ^1, 0));
(J,S) = intclMonIdeal ideal(1_K);
P = ring S;
assert(ring J === P and J == ideal(1_P) and gens S === {P_0});
assert(S.cache#"cone"#"gen" == matrix {{1}});
(J,S) = intclMonIdeal(ideal(1_P), P_0);
assert(ring J === P and J == ideal(1_P) and ring S === P and gens S === {P_0});
///

TEST ///
-- The monomial subalgebra constructor accepts monomials with coefficient one
-- in a common polynomial ring. The rejected inputs include sums, zero, a
-- coefficient other than one, a scalar, mixed rings, and the empty list.
R = QQ[x,y];
S = createMonomialSubalgebra {1_R, x*y, y^2};
assert(ring S === R and gens S === {1_R, x*y, y^2});
scan({{x,x+y}, {x,0_R}, {x,2*y}, {42}}, L -> (
    (result, err) := trap createMonomialSubalgebra L;
    assert(match("expected monomials with coefficient one", toString err))));
T = (ZZ/7)[z];
(result, err) = trap createMonomialSubalgebra {x,z};
assert(match("same ring", toString err));
(result, err) = trap createMonomialSubalgebra {};
assert(match("nonempty list", toString err));
///

TEST ///
-- The Rees calculation honors the input term order and chooses its auxiliary
-- name from the names available in the input ring. Lex makes x lead y^3, and
-- binding a to 42 checks that this global value does not affect the choice.
R = QQ[x,y,t, MonomialOrder => Lex];
I = ideal(3*x + y^3, x + y);
(J,S) = intclMonIdeal(I,t);
assert(J == ideal x and set gens S === set {x, y, x*t});
a = 42;
(J,S) = intclMonIdeal I;
assert(a === 42);
P = ring S;
assert(J == ideal P_0 and set gens S === set {P_0, P_1, P_2, P_0*P_3});
assert(baseName P_3 === getSymbol "a");
///

TEST ///
-- The automatic Ehrhart overload chooses a fresh name from the input ring. A
-- second ring rebinds a and x to check that those global values are preserved
-- and do not affect the result.
R = QQ[a,x];
L = {a^2,x^3};
T = (ZZ/5)[a,x];
(A,B) = ehrhartRing L;
assert(a === T_0 and x === T_1);
P = ring A;
assert(apply(gens P, baseName) === apply({"a","x","b"}, getSymbol));
assert(set gens A === set {P_0^2, P_1^3});
assert(set gens B === set {P_0^2*P_2, P_1^3*P_2});
///

TEST ///
-- The Rees grading follows Normaliz's coordinate order with t in the middle
-- of the ambient ring. Distinct weights distinguish the base coordinates from
-- the trailing Rees degree.
R = QQ[x,t,y];
I = ideal(x^2, y^2);
(J, S) = intclMonIdeal(I, t, allComputations => true, grading => {2,3,1});
assert(ring J === R and ring S === R and J == ideal(x^2, x*y, y^2));
assert(set gens S === set {x, y, x^2*t, x*y*t, y^2*t});
C = S.cache#"cone";
assert(C#?"sup" and C#"inv"#"grading" === (2,3,1));
assert(set entries C#"gen" === set {{1,0,0},{0,1,0},{2,0,1},{1,1,1},{0,2,1}});
///

TEST ///
-- The Rees and Ehrhart constructions preserve the base-variable order.
-- Placing t first leaves two variables after it, so swapping columns would
-- exchange the exponents of x and y.
R = QQ[t,x,y];
(J,S) = intclMonIdeal(ideal(x^2,y^3), t);
assert(J == ideal(x^2, x*y^2, y^3));
assert(set gens S === set {x, y, x^2*t, x*y^2*t, y^3*t});
(A,B) = ehrhartRing({x^2,y^3}, t);
assert(set gens A === set {x^2, y^3});
assert(set gens B === set {x^2*t, y^3*t});
///

TEST ///
-- Both Ehrhart algebras for a single point retain QQ[t]. With t as the only
-- variable, the degree-one slice takes an empty product of base-variable
-- factors and must return the unit in QQ[t].
R = QQ[t];
(A,B) = ehrhartRing({1_R}, t);
assert(ring A === R and gens A === {1_R});
assert(ring B === R and gens B === {t});
///

TEST ///
-- The cached and retained invariants report exact multiplicity. Weights 2 and
-- 3 on the nonnegative orthant give Hilbert series 1/((1-t^2)(1-t^3)) and
-- multiplicity 1/6.
nmzFilename = temporaryFileName();
C = normaliz(id_(ZZ^2), "integral_closure", grading => {2,3});
invs = C#"inv";
assert(getNumInvs() === invs and not invs#?"");
assert(invs#"multiplicity" === 1/6 and invs#"multiplicity denom" === 6);
Q = invs#"hilbert quasipolynomial";
d = invs#"hilbert quasipolynomial denom";
assert(numRows Q == 6 and numColumns Q == 2 and d == 6);
-- Count monomials of weighted degree n in two variables of weights 2 and 3.
scan(0..17, n -> (
    h := #select(0..(n//3), j -> even(n - 3*j));
    assert(Q_(n%6, 0) + n * Q_(n%6, 1) == d * h)));
rmNmzFiles();
///

TEST ///
-- The invariant reader accepts both multiplicity names and skips unknown
-- records. The matrix fixtures check that a declared width survives zero rows
-- and that a truncated block raises an error.
nmzFilename = temporaryFileName();
file = nmzFilename | ".inv";
file << "integer multiplicity_denom = 6\nunknown future_record = 47\n" <<
    "matrix 0 3 empty_matrix =\ninteger multiplicity_num = 2\n" << close;
assert(getNumInvs() === hashTable {"multiplicity" => 1/3, "multiplicity denom" => 6,
    "empty matrix" => map(ZZ^0, ZZ^3, 0)});
file << "integer multiplicity = 7\n" << close;
assert((getNumInvs())#"multiplicity" === 7);
file << "matrix 2 1 hilbert_quasipolynomial =\n5\n" << close;
(result, err) = trap getNumInvs();
assert(match("incomplete matrix.*hilbert quasipolynomial", toString err));
rmNmzFiles();
///

TEST ///
-- An action matrix with no rows imposes no constraints. The examples exercise
-- each trivial factor and check that the result keeps the ambient ring,
-- including the ring with zero variables.
R = QQ[x,y];
T = map(ZZ^0, ZZ^2, 0);
F = map(ZZ^0, ZZ^3, 0);
C = normaliz {{T, "equations"}, {F, "congruences"}};
assert(set entries C#"gen" == set entries id_(ZZ^2));
C = normaliz {{matrix {{1,1}}, "normalization"}};
assert(C#"gen" == matrix {{1,1}});
(result, err) = trap torusInvariants(T, R, grading => {1});
assert(match("[Dd]imension", toString err));
scan({torusInvariants(T, R), finiteDiagInvariants(F, R), diagInvariants(T, F, R)}, S -> (
    assert(ring S === R and set gens S === set {x,y});
    assert(set entries S.cache#"cone"#"gen" == set entries id_(ZZ^2))));
assert(set gens diagInvariants(T, matrix {{1,0,2}}, R) === set {x^2,y});
assert(gens diagInvariants(matrix {{1,-1}}, F, R) === {x*y});
S = diagInvariants(T, F, R, grading => {2,3}, allComputations => true);
assert(S.cache#"cone"#"inv"#"grading" == (2,3));
assert(set entries S.cache#"cone"#"sup" == set entries id_(ZZ^2));
setNmzOption("supp", true);
assert(torusInvariants(T, R) === null);
setNmzOption("supp", false);
K = QQ[];
A = diagInvariants(map(ZZ^0, ZZ^0, 0), map(ZZ^0, ZZ^1, 0), K);
assert(ring A === K and gens A === {} and A.cache#"cone"#"gen" == map(ZZ^0, ZZ^0, 0));
///

TEST ///
-- The matrix reader preserves the widths of empty bases and constraint
-- blocks. Positive weights force the cone to consist of the origin, so the
-- computed algebras contain only scalars and retain the ambient ring.
nmzFilename = temporaryFileName();
R = QQ[x,y];
zeroBasis = map(ZZ^0, ZZ^2, 0);
zeroCongruences = map(ZZ^0, ZZ^3, 0);
C = normaliz(matrix {{1,1}}, "equations", allComputations => true);
assert(C#"gen" == zeroBasis and readNmzData "gen" == zeroBasis);
constraints = readMultipleNmzData "cst";
assert(constraints#0 == zeroBasis and set entries constraints#1 == set entries id_(ZZ^2));
assert(constraints#2 == zeroCongruences);
C = normaliz(id_(ZZ^2), "integral_closure", allComputations => true);
assert(set entries C#"sup" == set entries id_(ZZ^2));
assert(C#"equ" == zeroBasis and C#"cgr" == zeroCongruences);
-- Headerless rows can start with numbers that resemble dimensions.
(nmzFilename | ".gen") << "1 0\n2 1\n3 4\n" << close;
assert(readNmzData "gen" == matrix {{1,0},{2,1},{3,4}});
rmNmzFiles();
A = torusInvariants(matrix {{1,1}}, R);
scan({A, diagInvariants(matrix {{1,1}}, matrix {{1,1,2}}, R),
        intersectionValRings(matrix {{-1,-1}}, R),
        normalToricRing {1_R}, intclToricRing {1_R},
        normalToricRing A, intclToricRing A}, S -> (
    assert(ring S === R and gens S === {} and numgens S == 0);
    assert(vars S === map(R^1, R^0, 0));
    assert(S.cache#"cone"#"gen" == zeroBasis)));
///

TEST ///
-- The constraint reader returns inequalities, equations, and congruences in
-- file order. The test compares the blocks with the cached cone and checks
-- their dimensions and entries.
-- In the plane y = 0 the cone is the first quadrant in (x,z), with x even.
nmzFilename = temporaryFileName();
M = matrix {{2,0,0}, {0,0,1}};
C = normaliz(M, "normalization", allComputations => true);
blocks = readMultipleNmzData "cst";
labels = select(lines get(nmzFilename | ".cst"), s -> match("^[a-z]", s));
assert(take(labels, 3) === {"inequalities", "equations", "congruences"});
assert(take(blocks, 3) === {C#"sup", C#"equ", C#"cgr"});
(supports, eq, cg) = toSequence take(blocks, 3);
-- Restrict the support forms and the congruence to the plane, independently of their lifts.
assert(numRows supports == 2 and numColumns supports == 3);
assert(set entries supports_{0,2} === set {{1,0}, {0,1}});
assert(eq == matrix {{0,1,0}} or eq == matrix {{0,-1,0}});
assert(numRows cg == 1 and numColumns cg == 4 and cg_(0,3) == 2);
assert(odd cg_(0,0) and even cg_(0,2));
rmNmzFiles();
///

TEST ///
-- Valuation-ideal intersections retain the coefficient algebra when the
-- degree-zero slice is empty. For v(x) = -1, the bound -2 admits 1, x, and
-- x^2. The bound 1 admits no monomials.
R = QQ[x];
H = intersectionValRingIdeals(matrix {{-1,-2}}, R);
S = H#"subalgebra";
assert(ring S === R and gens S === {} and vars S === map(R^1, R^0, 0));
assert(set H#"module generators" === set {1_R, x, x^2});
assert(set entries S.cache#"cone"#"gen" == set {{0,1},{1,1},{2,1}});
H = intersectionValRingIdeals(matrix {{-1,1}}, R);
assert(H#"module generators" === {} and gens H#"subalgebra" === {});
assert(H#"subalgebra".cache#"cone"#"gen" == map(ZZ^0, ZZ^2, 0));
///

TEST ///
-- An enabled thread limit tracks changes to its value, and invalid limits are
-- rejected. A stand-in executable echoes the thread flag and emits a warning
-- so the child process can check option forwarding and standard error at the
-- default debug level.
-- no-capture-flag: run a child M2 to observe standard error at the default debug level.
dir = makeDirectory temporaryFileName();
exe = dir | "/normbig";
backend = findProgram("normaliz", "normaliz --help");
exe << "#!/bin/sh\nfor arg do\n  case \"$arg\" in\n" <<
    "    -x=*) echo \"thread limit $arg\" >&2;;\n" <<
    "    -e) echo 'fixture warning: -e is ignored' >&2;;\n  esac\ndone\n" <<
    "exec " << backend#"path" << "normaliz \"$@\"\n" << close;
fileMode(0o755, exe);
script = "check-normaliz-options.m2";
script << "needsPackage(\"Normaliz\", FileName => " << format Normaliz#"source file" << ");\n" <<
    "programPaths#\"normbig\" = " << format dir << ";\nnmzVersion = \"normbig\";\n" <<
    "assert(setNmzOption(\"height1\", true));\nassert(not setNmzOption(\"unknown\", true));\n" <<
    "showNmzOptions();\nassert(setNmzOption(\"height1\", false));\n" <<
    "nmzNumberThreads = 1;\nassert(setNmzOption(\"threads\", true));\nshowNmzOptions();\n" <<
    "nmzNumberThreads = 2;\nshowNmzOptions();\nsetNmzOption(\"errorcheck\", true);\n" <<
    "assert((normaliz(matrix {{1}}, \"normalization\"))#\"gen\" == matrix {{1}});\n" <<
    "assert(setNmzOption(\"errorcheck\", false));\nassert(setNmzOption(\"threads\", false));\nshowNmzOptions();\n" << close;
child = runProgram(findProgram("M2-binary", "M2-binary --version"), "--script " | script);
assert(select(lines child#"output", line -> match("^-f", line)) ===
    {"-f -1", "-f -x=1", "-f -x=2", "-f"});
assert(member("thread limit -x=2", lines child#"error"));
assert(member("fixture warning: -e is ignored", lines child#"error"));
removeFile script;
removeFile exe;
removeDirectory dir;
setNmzOption("threads", true);
scan({0, -1, 1/2, "2"}, count -> (
    nmzNumberThreads = count;
    (result, err) := trap normaliz(matrix {{1}}, "normalization");
    assert(toString err == "nmzNumberThreads must be a positive integer")));
setNmzOption("threads", false);
assert((normaliz(matrix {{1}}, "normalization"))#"gen" == matrix {{1}});
nmzNumberThreads = 1;
///

TEST ///
-- The selected legacy executable determines the lattice-ideal input keyword.
-- The private stubs report versions on opposite sides of the keyword change.
-- no-capture-flag: use private executable search paths for the two legacy names.
dir = makeDirectory temporaryFileName();
nmzFilename = dir | "/input";
scan({("norm64", "3.9.4", "lattice_ideal"), ("normbig", "3.10", "normal_toric_ideal")},
    (name, release, inputType) -> (
        exe := dir | "/" | name;
        exe << "#!/bin/sh\ncase \"$1\" in\n"
            << "--help) exit 0;;\n--version) echo Normaliz " << release << "; exit 0;;\nesac\n"
            << "for project do :; done\n"
            << "test \"$(tail -n 1 \"$project.in\")\" = " << inputType << " || exit 1\n"
            << "printf '1\\n1\\n1\\n' > \"$project.gen\"\n"
            << "echo 'integer rank = 1' > \"$project.inv\"\n" << close;
        fileMode(0o755, exe);
        programPaths#name = dir;
        nmzVersion = name;
        writeNmzData(matrix {{1,-1}}, "normal_toric_ideal");
        assert(last lines get(nmzFilename | ".in") == inputType);
        C := normaliz(matrix {{1,-1}}, "normal_toric_ideal");
        assert(C#"gen" == matrix {{1}} and C#"inv"#"rank" == 1);
        removeFile exe));
rmNmzFiles();
removeDirectory dir;
nmzVersion = "normaliz";
assert((normaliz(matrix {{1}}, "normalization"))#"gen" == matrix {{1}});
nmzVersion = "";
///

TEST ///
-- Support-only computation returns constraints without a generator basis.
-- Clearing the option restores the default result. A cone containing a line
-- exercises the extra lattice and lineality output selected by allf.
M = id_(ZZ^2);
setNmzOption("supp", true);
showNmzOptions();
assert(normaliz(M, "normalization") === null);
C = normaliz({(M, "normalization")}, allComputations => true);
assert(not C#?"gen" and set entries C#"sup" == set entries M);
assert(C#"inv"#"number support hyperplanes" == 2);
R = QQ[x,y];
assert(finiteDiagInvariants(matrix {{1,1,2}}, R) === null);
assert(diagInvariants(matrix {{1,-1}}, matrix {{1,1,2}}, R, allComputations => true) === null);
assert(intclMonIdeal(ideal(x^2), y, allComputations => true) === null);
setNmzOption("supp", false);
C = normaliz(M, "normalization");
assert(set keys C === set {"gen", "inv"} and set entries C#"gen" == set entries M);
assert(set gens intclToricRing {x,y} == set {x,y});
setNmzOption("allf", true);
C = normaliz(matrix {{1,0},{-1,0},{0,1}}, "integral_closure", allComputations => true);
assert(C#"lat" == id_(ZZ^2) and C#"msp" == matrix {{1,0}});
setNmzOption("allf", false);
///

TEST ///
-- Reusing a retained project retires stale output and preserves unrelated
-- files. The first cone contains a line and writes .msp. The second is
-- pointed and runs with allf disabled. A failed rerun leaves the saved basis
-- readable.
nmzFilename = temporaryFileName();
prefix = nmzFilename;
(prefix | ".notes") << "keep" << close;
setNmzOption("allf", true);
C = normaliz(matrix {{1,0},{-1,0},{0,1}}, "integral_closure", allComputations => true);
assert(fileExists(prefix | ".ext") and fileExists(prefix | ".msp"));
setNmzOption("allf", false);
C = normaliz(matrix {{1,1}}, "normalization", allComputations => true);
assert(C#"gen" == matrix {{1,1}} and not C#?"ext");
assert(not fileExists(prefix | ".ext") and not fileExists(prefix | ".msp"));
(result, err) = trap normaliz(matrix {{1}}, "unknown_mode");
assert(match("unknown_mode", toString err) and readNmzData "gen" == C#"gen");
setNmzOption("allf", true);
normaliz(matrix {{1,0},{-1,0},{0,1}}, "integral_closure");
rmNmzFiles();
assert(not fileExists(prefix | ".msp") and get(prefix | ".notes") == "keep");
removeFile(prefix | ".notes");
setNmzOption("allf", false);
scratch = replace("[^/]+$", "", temporaryFileName());
before = set readDirectory scratch;
(result, err) = trap normaliz(matrix {{1}}, "unknown_mode");
assert(match("unknown_mode", toString err));
assert(set readDirectory scratch === before);
opened = set apply(openFiles(), toString);
(result, err) = trap normaliz({(matrix {{1}}, "normalization"), (3, "normalization")});
assert(match("numRows", toString err));
assert(set apply(openFiles(), toString) === opened and set readDirectory scratch === before);
assert((normaliz(matrix {{1}}, "normalization"))#"gen" == matrix {{1}});
rmNmzFiles();
assert(set readDirectory scratch === before);
///

TEST ///
-- Retained projects use the same path for writing, reading, and cleanup. The
-- directory is tested with and without a trailing slash. The space,
-- apostrophe, and dollar sign exercise shell quoting.
dir = temporaryFileName() | " space directory";
makeDirectory dir;
scan({dir, dir | "/"}, path -> (
    nmzDataPath = path;
    nmzFilename = "project's $name";
    prefix := dir | "/" | nmzFilename;
    C := normaliz(matrix {{1,1}}, "normalization");
    assert(fileExists(prefix | ".gen"));
    assert(C#"gen" == matrix {{1,1}} and readNmzData "gen" == C#"gen");
    rmNmzFiles();
    assert(not fileExists(prefix | ".gen"))));
-- An absolute project name takes precedence over the selected data directory.
nmzDataPath = dir | "/unused";
nmzFilename = dir | "/absolute";
C = normaliz(matrix {{2}}, "normalization");
assert(C#"gen" == matrix {{2}} and fileExists(nmzFilename | ".gen"));
rmNmzFiles();
nmzDataPath = "";
removeDirectory dir;
///

TEST ///
-- Grading and allComputations reach both normaliz overloads and the toric
-- ring wrappers. The cached cone gains the requested data and keeps the same
-- generators. Weights of two on both x and y descend modulo x-y.
M = id_(ZZ^2);
R = QQ[x,y];
L = {x^2, y^2};
S = createMonomialSubalgebra L;
checkCone = (basic, full, expected) -> (
    assert(set keys basic === set {"gen", "inv"});
    assert(set entries basic#"gen" === expected and set entries full#"gen" === expected);
    assert(set entries full#"sup" === set {{1,0}, {0,1}});
    assert(full#"inv"#"grading" === (2,3) and basic#"inv"#"grading" =!= (2,3)));
checkCone(normaliz(M, "integral_closure"),
    normaliz(M, "integral_closure", grading => {2,3}, allComputations => true), set entries M);
checkCone(normaliz {(M, "integral_closure")},
    normaliz({(M, "integral_closure")}, grading => {2,3}, allComputations => true), set entries M);
-- Normalization uses the lattice spanned by the rows. Integral closure uses the ambient lattice.
scan({L, S}, input -> (
    A := normalToricRing input;
    B := normalToricRing(input, grading => {2,3}, allComputations => true);
    assert(ring B === R and set gens B === set L);
    checkCone(A.cache#"cone", B.cache#"cone", set {{2,0}, {0,2}});
    A = intclToricRing input;
    B = intclToricRing(input, grading => {2,3}, allComputations => true);
    assert(ring B === R and set gens B === set {x,y});
    checkCone(A.cache#"cone", B.cache#"cone", set entries M)));
I = ideal(x-y);
A = normalToricRing(I, symbol h);
B = normalToricRing(I, symbol h, grading => {2,2}, allComputations => true);
assert(numgens ring B == 1 and gens B === {(ring B)_0});
assert(not A.cache#"cone"#?"sup" and B.cache#"cone"#"sup" == matrix {{1}});
assert(A.cache#"cone"#"inv"#"grading" =!= toSequence {2} and B.cache#"cone"#"inv"#"grading" === toSequence {2});
///

TEST ///
-- The invariant and valuation wrappers forward grading and allComputations.
-- The test checks the cached constraints, the algebra generators, and the
-- valuation module generators against their expected values.
R = QQ[x,y];
T = matrix {{1,-1}};
F = matrix {{1,0,2}};
V = matrix {{1,-1}};
checkAlgebra = (basic, full, expected, weights) -> (
    assert(ring basic === R and ring full === R);
    assert(set gens basic === set expected and set gens full === set expected);
    A := basic.cache#"cone";
    B := full.cache#"cone";
    assert(not A#?"sup" and B#?"sup" and B#?"equ" and B#?"cgr");
    assert(A#"inv"#"grading" =!= weights and B#"inv"#"grading" === weights));
-- Torus invariance forces equal exponents. The finite factor forces the first exponent even.
checkAlgebra(torusInvariants(T,R), torusInvariants(T,R, grading => {2,3}, allComputations => true),
    {x*y}, (2,3));
checkAlgebra(finiteDiagInvariants(F,R), finiteDiagInvariants(F,R, grading => {2,3}, allComputations => true),
    {x^2,y}, (2,3));
checkAlgebra(diagInvariants(T,F,R), diagInvariants(T,F,R, grading => {2,3}, allComputations => true),
    {x^2*y^2}, (2,3));
-- Valuation a-b >= 0 gives K[x,xy]. Lowering the bound to -1 adds y as a module generator.
checkAlgebra(intersectionValRings(V,R), intersectionValRings(V,R, grading => {2,3}, allComputations => true),
    {x,x*y}, (2,3));
V = matrix {{1,-1,-1}};
H = intersectionValRingIdeals(V,R);
G = intersectionValRingIdeals(V,R, grading => {2,3,1}, allComputations => true);
checkAlgebra(H#"subalgebra", G#"subalgebra", {x,x*y}, (2,3,1));
assert(set H#"module generators" === set {1_R,y} and set G#"module generators" === set {1_R,y});
///

TEST ///
-- The Rees calculation and both Ehrhart overloads retain their generators
-- when extra cone output is requested. The cache records the explicit Rees
-- grading and the natural Ehrhart grading by homogenizing degree.
R = QQ[x,y];
I = ideal(x^2, y^2);
(J, S) = intclMonIdeal I;
(K, T) = intclMonIdeal(I, grading => {2,3,1}, allComputations => true);
C = S.cache#"cone";
D = T.cache#"cone";
assert(not C#?"sup" and D#?"sup" and D#"inv"#"grading" === (2,3,1));
assert(C#"inv"#"grading" =!= (2,3,1) and set entries C#"gen" === set entries D#"gen");
P = ring T;
assert(K == ideal(P_0^2, P_0*P_1, P_1^2) and set gens T === set {P_0, P_1, P_0^2*P_2, P_0*P_1*P_2, P_1^2*P_2});
-- The segment from (2,0) to (0,2) has three lattice points and a degree-one Hilbert basis.
checkSegment = (basic, full) -> (
    (A, B) := basic;
    (E, F) := full;
    P := ring E;
    C := E.cache#"cone";
    assert(not A.cache#"cone"#?"sup" and not B.cache#"cone"#?"sup");
    assert(C === F.cache#"cone" and C#?"sup" and C#"inv"#"grading" === (0,0,1));
    assert(set gens E === set {P_0^2, P_0*P_1, P_1^2});
    assert(set gens F === set {P_0^2*P_2, P_0*P_1*P_2, P_1^2*P_2}));
L = {R_0^2, R_1^2};
checkSegment(ehrhartRing L, ehrhartRing(L, allComputations => true));
R = QQ[x,y,t];
L = {x^2, y^2};
checkSegment(ehrhartRing(L,t), ehrhartRing(L,t, allComputations => true));
///

document {
     Key => Normaliz,
     Headline => "an interface to use Normaliz in Macaulay 2",
     "The package provides an interface to ", EM "Normaliz", " 3. The executable selected by ", TO "nmzVersion", " must report version 2.11 or later.",

PARA{}, "The program computes Hilbert bases and enumerative invariants of rational cones.
It is included in the Macaulay 2 distribution. For more details on the program, see ", HREF "http://www.math.uos.de/normaliz/", ".
For the theory of affine semigroups and the notions of commutative algebra we refer to
W. Bruns and J. Gubeladze, ", EM "Polytopes, rings and K-theory.", " Springer 2009.",
PARA{},"For algorithms see: ",
UL{
{ "W. Bruns and R. Koch, ", EM "Computing the integral closure of an affine semigroup. ", "Univ. Iagiell. Acta Math. 39, (2001), 59-70"},
{ "W. Bruns and B. Ichim ", EM "Normaliz: Algorithms for affine monoids and rational cones,"," J. Algebra (2010)", ", available at ", HREF "http://dx.doi.org/10.1016/j.jalgebra.2010.01.031"},
{ "W. Bruns, B. Ichim and C.Soeger ", EM "The power of pyramid decomposition in Normaliz,"," arXiv:1206.1916v1", ", available at ", HREF "http://arxiv.org/abs/1206.1916v1"},
},

PARA{},"Using ", TT "Normaliz", " one may for example compute the following: ",
UL{
   {TO "The Hilbert basis and the support hyperplanes of a rational cone."},
   {TO "The lattice points, Ehrhart series and the support hyperplanes of an integral polytope."},
   {TOH "The generators of the integral closure of the Rees algebra of a monomial ideal." },
},

PARA{},"If the associated semigroup or corresponding semigroup algebra is graded, then one may also compute the Hilbert series and Hilbert (quasi)polynomial of the semigroup.",

PARA{}, "The package gives direct access to ", TT "Normaliz", ". The exchange of data between ", TT "Normaliz", " and Macaulay 2 is via files. These files are automatically created and erased behind the scenes. As long as one wants to use only the ring-theoretic functions there is no need for file management. The key function for the direct use of ", TT "Normaliz", " is ", TO normaliz, ", which calls the program ", TT "Normaliz", ". To handle the in- and output one can use the functions ", TO writeNmzData, " and ", TO readNmzData, ", to set the options for the program ", TO setNmzOption, ". The output files are explained in ", TO "output files written by Normaliz",".",

PARA{},"If you want to keep the results of the computations by ", TT "Normaliz"," (i.e. the files written by the program), the package offers several methods for this purpose, see ", TO "Keeping results of the computation by Normaliz", " for an example how to do this.",

PARA{},"The package introduces two new classes ", TO MonomialSubalgebra , " and " , TO RationalCone, ".",

PARA{}, "The package provides four top level functions that aim directly at algebraic objects:",
UL{
   TO normalToricRing,
   TO intclToricRing,
   TO intclMonIdeal,
   TO ehrhartRing,
},

PARA{}, "The package offers the following additional functions:",
UL{
   TO torusInvariants,
   TO finiteDiagInvariants,
   TO diagInvariants,
   TO intersectionValRings,
   TO intersectionValRingIdeals,
},
}

document {
     Key => "The Hilbert basis and the support hyperplanes of a rational cone.",

"We want to calculate the Hilbert basis of a rational cone.  The cone may be given by ",
UL{
   "a system of generators;",
   "a linear system of inequalities;",
   "a linear system of equations."
},
PARA{}, "First of all consider the cone generated by the 16 vectors",

PRE"
 1 0 0 0 0 0 0             1 0 1 0 1 0 1
 0 1 0 0 0 0 0             1 0 0 1 0 1 1
 0 0 1 0 0 0 0             1 0 0 0 1 1 1
 0 0 0 1 0 0 0             0 1 1 0 0 1 1
 0 0 0 0 1 0 0             0 1 0 1 1 0 1
 0 0 0 0 0 1 0             0 1 0 0 1 1 1
 1 1 1 0 0 0 1             0 0 1 1 1 0 1
 1 1 0 1 0 0 1             0 0 1 1 0 1 1
",
PARA{},"in dimension 7. We compute its integral closure  in the ambient lattice ", TEX "\\ZZ^7", ". Apply ", TO intclToricRing, " to the list of monomials whose exponent vectors generate the cone (to compute it in the group of the monoid generated by these vectors use ", TO normalToricRing, ") .",
PARA{},"One can convert the vectors to monomials in the following way:",
EXAMPLE {
  "R=ZZ/37[x_1..x_7];",
  "l={{1, 0, 0, 0, 0, 0, 0},
   {0, 1, 0, 0, 0, 0, 0},
   {0, 0, 1, 0, 0, 0, 0},
   {0, 0, 0, 1, 0, 0, 0},
   {0, 0, 0, 0, 1, 0, 0},
   {0, 0, 0, 0, 0, 1, 0},
   {1, 1, 1, 0, 0, 0, 1},
   {1, 1, 0, 1, 0, 0, 1},
   {1, 0, 1, 0, 1, 0, 1},
   {1, 0, 0, 1, 0, 1, 1},
   {1, 0, 0, 0, 1, 1, 1},
   {0, 1, 1, 0, 0, 1, 1},
   {0, 1, 0, 1, 1, 0, 1},
   {0, 1, 0, 0, 1, 1, 1},
   {0, 0, 1, 1, 1, 0, 1},
   {0, 0, 1, 1, 0, 1, 1}};",
  "L=for i in l list R_i",
  "S=intclToricRing L"
},
PARA{},"The function ", TO intclToricRing, " returns a ", TO MonomialSubalgebra, ". The Hilbert basis of the cone consists of the exponent vectors of the generators of the subalgebra. The generators can be extracted with ", TO gens, ".",
EXAMPLE lines ///
hb = flatten \ exponents \  gens S
///,
PARA{}, "It is also possible to call ", TT "Normaliz", " directly to do this computation by using the function ", TO normaliz, ". It takes as input the matrix containing the generators as rows, and the type for the computation.",

EXAMPLE lines ///
M=matrix l;
d=(normaliz(M,"integral_closure"))#"gen"
set entries d===set hb
///,
PARA{}, "The result is an object of type ", TO RationalCone, " from which you obtain the Hilbert basis via the key \"gen\".",
PARA{}, "To read the support hyperplanes from a retained project, set ", TO "nmzFilename", " before computing. The call ", TT "readNmzData \"sup\"", " reads the first matrix in the ", TT ".cst", " file.",

EXAMPLE lines ///
 nmzFilename="rproj2";
 intclToricRing L;
hypes=readNmzData("sup")
///,

PARA{}, "This means there are 24 support hyperplanes in ", TEX "\\ZZ^7",". So in contrast to the convention of M2 Normaliz writes vectors as rows. If you don't want to keep the results of the computations any longer, use ", TO rmNmzFiles, " to delete the files created by ", TT "Normaliz", ".",

EXAMPLE lines ///
 rmNmzFiles();
///,

HR{},
PARA{}, "Conversely, suppose the cone is given by the above hyperplanes. In that case, to compute the Hilbert basis, you should use ", TT "Normaliz", " in type inequalities. The result is an object of type ", TO RationalCone,". The Hilbert basis is accessible via the key \"gen\". Not surprisingly, it is the same Hilbert basis as above (but in another order).",
EXAMPLE lines ///
normaliz(hypes,"inequalities")
set entries oo#"gen"===set hb
///,

PARA{}, "Note that for the comparison ", TO set, " has to be used because the order of the generators may differ.",
HR{},
PARA{}, "To illustrate the third possibility we compute the Hilbert basis of the cone given by the equations ",
PRE"
1 1 1 -1 -1 -1  0  0  0
1 1 1  0  0  0 -1 -1 -1
0 1 1 -1  0  0 -1  0  0
1 0 1  0 -1  0  0 -1  0
1 1 0  0  0 -1  0  0 -1
0 1 1  0 -1  0  0  0 -1
1 1 0  0 -1  0 -1  0  0
",
PARA{}, "These equations define the cone of nonnegative three-by-three magic squares. Use the input type ", TT "\"equations\"", ".",
EXAMPLE lines ///
eq=matrix {{1, 1, 1, -1, -1, -1,  0,  0,  0}, {1, 1, 1,  0,  0,  0, -1, -1, -1}, {0, 1, 1, -1,  0,  0, -1,  0,  0}, {1, 0, 1,  0, -1,  0,  0, -1,  0}, {1, 1, 0,  0,  0, -1,  0,  0, -1}, {0, 1, 1,  0, -1,  0,  0,  0, -1}, {1, 1, 0,  0, -1,  0, -1,  0,  0}};
(normaliz(eq,"equations"))#"gen"
///,
"Each row is an element of the Hilbert basis.",
}

document {
     Key => "The lattice points, Ehrhart series and the support hyperplanes of an integral polytope.",

"The lattice points of the integral polytope with the 4 vertices",
PRE"
 (0,0,0),  (2,0,0),  (0,3,0),  (0,0,5)
",
"in ", TEX "\\RR^3", " are to be computed. This can be done using the function ", TO ehrhartRing, ".",

EXAMPLE lines ///
R=ZZ/37[x,y,z];
L={x^0,x^2,y^3,z^5};
(l,e)=ehrhartRing L;
 l
 e
 flatten \ exponents \ gens l
///,
PARA{}, "The first subalgebra represents the lattice points by monomials with exponent zero in the new variable. The second is the Ehrhart ring, graded by the exponent of that variable.",
PARA{}, "In the direct call, the rows at the key ", TT "gen", " form the Hilbert basis of the homogenized cone. The final coordinate is the degree. The rows of degree one give the lattice points of the original polytope after dropping this coordinate.",
EXAMPLE lines ///
M = matrix {{0,0,0},{2,0,0},{0,3,0},{0,0,5}};
rows = entries (normaliz(M, "polytope"))#"gen";
apply(select(rows, v -> last v == 1), v -> drop(v, -1))
select(rows, v -> last v > 1)
///,
}

document {
     Key =>"The generators of the integral closure of the Rees algebra of a monomial ideal.",
PARA{},"We use ", TO intclMonIdeal, " to compute the integral closure of a monomial ideal and of its Rees algebra.",
EXAMPLE lines ///
  R=ZZ/37[x_1..x_7];
  I=ideal(x_1..x_6, x_1*x_2*x_3*x_7, x_1*x_2*x_4*x_7, x_1*x_3*x_5*x_7, x_1*x_4*x_6*x_7, x_1*x_5*x_6*x_7, x_2*x_3*x_6*x_7, x_2*x_4*x_5*x_7, x_2*x_5*x_6*x_7,x_3*x_4*x_5*x_7,x_3*x_4*x_6*x_7);
  (intcl,rees)=intclMonIdeal I;
  intcl
  rees
///,
PARA{}, "The first entry is an ideal, the integral closure of the original ideal, the second one a monomial subalgebra. Each variable in the example appears in a generator of the ideal. The one-argument form appends a new variable, named ", TT "a", " here. If there were a free variable in the ring, say ", TEX "x_8", ", then one can give this variable as a second argument to the function, which then is used as auxiliary variable.",
EXAMPLE lines ///
  R=ZZ/37[x_1..x_8];
  I=ideal(x_1..x_6, x_1*x_2*x_3*x_7, x_1*x_2*x_4*x_7, x_1*x_3*x_5*x_7, x_1*x_4*x_6*x_7, x_1*x_5*x_6*x_7, x_2*x_3*x_6*x_7, x_2*x_4*x_5*x_7, x_2*x_5*x_6*x_7,x_3*x_4*x_5*x_7,x_3*x_4*x_6*x_7);
  (intcl,rees)=intclMonIdeal(I,x_8);
  intcl
  rees
///,
}


document {
    Key => MonomialSubalgebra,
    Headline => "class of monomial subalgebras",
PARA{},
"A monomial subalgebra is a subalgebra of a polynomial ring generated by monomials. In other words, it is a monoid algebra. An empty list of generators in a computed subalgebra represents the coefficient ring inside the ambient polynomial ring. A new monomial subalgebra can be created using ", TO createMonomialSubalgebra, ".",
EXAMPLE lines ///
R=ZZ/37[x,y,z];
S=createMonomialSubalgebra {x^2*y, x*z, z^3}
ring S
gens S
///,
SeeAlso => createMonomialSubalgebra,
}

document {
   Key => {createMonomialSubalgebra, (createMonomialSubalgebra,List)},
   Headline => "creates a monomial subalgebra",
   Usage => "createMonomialSubalgebra L",
   Inputs => {List => "a nonempty list of monomials with coefficient one in a common polynomial ring"},
   Outputs => { MonomialSubalgebra => " the subalgebra of the polynomial ring of the monomials that has the given monomials as generators"},
PARA{},
EXAMPLE lines ///
R=ZZ/37[x,y,z];
S=createMonomialSubalgebra {x^2*y, x*z, z^3}
///,
SeeAlso =>MonomialSubalgebra
}



document {
   Key => (vars,MonomialSubalgebra),
   Headline => "row matrix of the generators of a monomial subalgebra",
   Usage => "vars S",
   Inputs => {MonomialSubalgebra => " "},
   Outputs => {Matrix => " with one row whose entries are the generators of the monomial subalgebra S"},
EXAMPLE lines ///
R=ZZ/37[x,y,z];
S=createMonomialSubalgebra {x^2*y, x*z, z^3}
vars S
///,
TEST ///
R=ZZ/37[x,y,z];
assert (vars createMonomialSubalgebra {x^2*y, x*z, z^3}==matrix({{x^2*y, x*z, z^3}}))
///,
SeeAlso=> (gens, MonomialSubalgebra)
}

document {
   Key => (gens,MonomialSubalgebra),
   Headline => "generators of a monomial subalgebra",
   Usage => "gens S",
   Inputs => {MonomialSubalgebra => " "},
   Outputs => {List => " whose entries are the generators of the monomial subalgebra S"},
EXAMPLE lines ///
R=ZZ/37[x,y,z];
S=createMonomialSubalgebra {x^2*y, x*z, z^3}
gens S
///,
TEST ///
R=ZZ/37[x,y,z];
assert (gens createMonomialSubalgebra {x^2*y, x*z, z^3}=={x^2*y, x*z, z^3})
///,
SeeAlso => (vars,MonomialSubalgebra)
}

document {
   Key => (numgens,MonomialSubalgebra),
   Headline => "number of generators of a monomial subalgebra",
   Usage => "numgens S",
   Inputs => {MonomialSubalgebra => " "},
   Outputs => {ZZ => " the number of generators of the monomial subalgebra S"},
EXAMPLE lines ///
R=ZZ/37[x,y,z];
S=createMonomialSubalgebra {x^2*y, x*z, z^3}
numgens S
///,
TEST ///
R=ZZ/37[x,y,z];
assert (numgens createMonomialSubalgebra {x^2*y, x*z, z^3}==3)
///,
}

document {
   Key => (ring,MonomialSubalgebra),
   Headline => "surrounding ring of a monomial subalgebra",
   Usage => "ring S",
   Inputs => {MonomialSubalgebra => " "},
   Outputs => {Ring => "the surrounding ring of the monomial subalgebra S"},
EXAMPLE lines ///
R=ZZ/37[x,y,z];
S=createMonomialSubalgebra {x^2*y, x*z, z^3}
ring S
///,
TEST ///
R=ZZ/37[x,y,z];
assert (ring createMonomialSubalgebra {x^2*y, x*z, z^3}===R)
///,
}



document {
  Key => RationalCone,
  Headline => "class of rational cones",
PARA{}, "A cone returned by ", TO normaliz, " holds the results of one computation. Under the default options, the key ", TT "gen", " holds one generator per row and ", TT "inv", " holds the numerical invariants. An empty generator matrix retains its column dimension. A mode that writes no generator file returns ", TT "null", " unless ", TO allComputations, " is enabled.",
EXAMPLE lines ///
setNmzOption("allf",true);
eq=matrix {{1, 1, 1, -1, -1, -1,  0,  0,  0}, {1, 1, 1,  0,  0,  0, -1, -1, -1}, {0, 1, 1, -1,  0,  0, -1,  0,  0}, {1, 0, 1,  0, -1,  0,  0, -1,  0}, {1, 1, 0,  0,  0, -1,  0,  0, -1}, {0, 1, 1,  0, -1,  0,  0,  0, -1}, {1, 1, 0,  0, -1,  0, -1,  0,  0}};
rc=normaliz(eq,"equations");
rc#"gen"
rc#"inv"
///,
PARA{}, "Set ", TO allComputations, " to true to include the available matrix outputs and constraints. The option page lists the supported keys.",
EXAMPLE lines ///
arc=normaliz(allComputations=>true,eq,"equations");
arc#"gen"
arc#"ext"
///,
PARA{}, "See ", TO "output files written by Normaliz", " for an explanation of the different output files.",
SeeAlso => {normaliz, setNmzOption, allComputations, readNmzData, "Keeping results of the computation by Normaliz","output files written by Normaliz"},
}

document {
   Key => "output files written by Normaliz",
PARA{},"Depending on the options enabled (see ", TO setNmzOption, "), ", TT "Normaliz", " writes additional output files. To obtain the content of these files within Macaulay2, use ", TO readNmzData, " or ", TO allComputations,". The following files may be written, provided certain conditions are satisfied and the information that should go into them has been computed. We denote the files simply by their types.
For the most types of inputs the ambient lattice is ", TEX "\\ZZ^n", " if the input of Normaliz is a matrix of n columns. In types polytope and rees_algebra the ambient lattice is ", TEX "\\ZZ^{n+1}", " since the input vectors are extended by 1 component. For congruences and inhomogeneous input it is ", TEX "\\ZZ^{n-1}", " and for inhomogeneous congruences ", TEX "\\ZZ^{n-2}", ".
For input of type normal_toric_ideal the lattice is ", TEX "\\ZZ^{r}", " where n-r is the rank of the input matrix. The essential lattice is gp(M) where M is the monoid computed by Normaliz internally, i.e. after a linear transformation such that the cone is full-dimensional and the integral closure has to be computed.
See the documentation of Normaliz at ", HREF "https://github.com/Normaliz/Normaliz/blob/master/doc/Normaliz.pdf", " for more details.",
UL{
   {TT "gen      ", "   The Hilbert basis"},
   {TT "ext      ", "   The extreme rays"},
   {TT "cst      ", "   The constraints defining the cone and the lattice in the same format as they would appear in the input. Using this file as input for ", TT "Normaliz"," will reproduce the Hilbert basis and all the other data computed."},
   {TT "egn, esp  ", "   These contain the Hilbert basis and the support hyperplanes respectively, however with respect to the essential lattice and a basis of it."},
   {TT "typ       ", "   This is the product of the matrices corresponding to ", TT "egn", " and ",  TT "esp", ". That is, the support hyperplanes of the cone are evaluated (as  linear forms) on the generators. "},
   {TT "tri       ", "   The file ", TT "tri", " contains a triangulation of the cone computed by ", TT "Normaliz", ". Each of the rows of the matrix specifies a simplicial cone D: the entries except the last are the indices (with respect to the order in ", TT "tgn",") of those generators that span D, and the last entry is the multiplicity of D in the essential lattice, i.e. the absolute value of the determinant of the matrix of the spanning vectors (as elements of the essential lattice)."},
   {TT "tgn        ", "The file ", TT "tgn", " contains a matrix of vectors (in the coordinates of the ambient lattice) spanning the simplicial cones in the triangulation."},
   {TT "ht1        ", "If the there was a grading available, the file ", TT "ht1", " contains the degree 1 elements of the cone."},
   {TT "inv         ", "   The file ", TT "inv", " contains all the information computed that is not contained in any of the other files, e.g. the h-vector, the Hilbert polynomial, whether the semigroup is generated in degree 1, the index, the multiplicity, and the cardinality of sets like the Hilbert basis, support hyperplanes and so one."},
},
}


document {
     Key => "Keeping results of the computation by Normaliz",
PARA{}, TT "Normaliz", " prints the Hilbert basis and some auxiliary data as, e.g., the support hyperplanes, into files. When ", TT "Normaliz", " is called within the package Normaliz, all the files created are deleted at the end of the function call by default. Sometimes it is desirable to keep these results for later use. To switch the file handling from \"delete\" to \"keep\", a filename has to be specified in the global variable ", TO "nmzFilename", ".",
EXAMPLE lines ///
nmzFilename="polytope";
setNmzOption("allf",true);
R=ZZ/37[x,y,z];
ehrhartRing {x^0,x^2,y^3,z^5};
///,
PARA{}, "Now all the files created by ", TT "Normaliz", " are saved as ", TT "polytope.suffix", ". During computation the package reserves a scratch directory with suffix ", TT ".nmz-tmp", " beside the project. When the computation and parsing succeed, the package replaces the previous project's recognized Normaliz files. If the computation or parsing fails, the previous results remain available. The generators of the integral closure are in the file with suffix ", TT "gen", ", when the computation mode produces a Hilbert basis. The support hyperplanes, the defining equations and congruences are printed into the file with suffix ", TT "cst", ". For more suffixes see ", TO "output files written by Normaliz", ".  Use ", TO readNmzData , " to read the files into Macaulay 2 provided they have been written, except for the suffix ", TT "cst", " you should use ", TO readMultipleNmzData," as there are several matrices in this file. Which files are written depends on the input data and on the \"computation mode\" which is determined by the options set, here the option ", TT "allf", " means that all possible data is written. For more options see ", TO setNmzOption, ".",
EXAMPLE lines ///
extremeRays=readNmzData "ext"
constraints=readMultipleNmzData "cst"
///,
PARA{},"The selected filename also applies to subsequent calls. Assigning the empty string switches new computations back to temporary files.",
EXAMPLE lines ///
nmzFilename="square";
nmzFilename=""; -- deletes the filename
///,
PARA{}, "The files are kept beyond the Macaulay 2 process. To delete them call the function ", TO rmNmzFiles,". Assure yourself that the right filename is specified before calling the function! This function also resets ", TO "nmzFilename", " to the empty string.",
EXAMPLE lines ///
nmzFilename="polytope";
rmNmzFiles();
nmzFilename
///,
PARA{}, "Use ", TO "nmzDataPath", " to select the directory for a relative project name.",
}

document {
  Key => "nmzVersion",
  Headline => "name of the Normaliz executable",
PARA{}, "The default empty string and ", TT "normaliz", " select the normaliz executable. The legacy names ", TT "norm64", " and ", TT "normbig", " select separate executables when installed. On first use the package locates the selected name with ", TO findProgram, " and checks that its version is at least 2.11. The selected executable's version determines the input format.",
EXAMPLE lines ///
nmzVersion
nmzVersion = "normaliz";
(normaliz(matrix {{2}}, "normalization"))#"gen"
///,
     SeeAlso => {normaliz},
}
document  {
   Key => "nmzDataPath",
   Headline => "directory for retained Normaliz projects",
   PARA{}, "Set this variable to an existing directory for a relative ", TO "nmzFilename", ". The directory may have a trailing slash. An empty directory name selects the current directory. An absolute project name selects its own directory. Spaces and dollar signs are valid in either name.",
   EXAMPLE lines ///
       dir = makeDirectory temporaryFileName();
       nmzDataPath = dir;
       nmzFilename = "sample $cone";
       C = normaliz(matrix {{2}}, "normalization");
       readNmzData "gen" == C#"gen"
       rmNmzFiles();
       nmzDataPath = "";
       removeDirectory dir;
   ///,
   SeeAlso => {normaliz, readNmzData, rmNmzFiles, "Keeping results of the computation by Normaliz"}
}

document  {
   Key => "nmzFilename",
   Headline => "global variable holding the filename",
PARA{},"The user can specify a filename in the global variable nmzFilename to switch the file handling from \"delete\" to \"keep\". Note that the files written by ", TT "Normaliz", " are not removed automatically if nmzFilename is not the empty string. Use ", TO rmNmzFiles," to remove these files manually.",
EXAMPLE lines ///
nmzFilename="polytope";
setNmzOption("allf",true);
R=ZZ/37[x,y,z];
hb=intclToricRing {x^2,y^2,z^2};
extremalRays=readNmzData "ext"
rmNmzFiles();
nmzFilename
///,
SeeAlso => {intclToricRing, readNmzData, rmNmzFiles, setNmzOption, "Keeping results of the computation by Normaliz"}
}

document {
  Key => "nmzNumberThreads",
  Headline => "global variable holding the number of threads",
PARA{},"This global variable holds a positive integer limiting the number of threads that ", TT "Normaliz"," can access on your
system. If you want to run ", TT "Normaliz", " in a strictly serial mode, choose nmzNumberThreads=1. With the option \"threads\" enabled, each call reads the current value. The default limit is one thread when enabled.",
EXAMPLE lines ///
nmzNumberThreads=2;
showNmzOptions()
setNmzOption("threads",true);
showNmzOptions()
///,
     SeeAlso => {setNmzOption, showNmzOptions},
}

document {
     Key => rmNmzFiles,
     Headline => "removes the files created by Normaliz",
     Usage => "rmNmzFiles()",
     PARA{},"This function removes the recognized Normaliz files for the project selected by ", TO "nmzFilename", " and resets that variable to the empty string. If it is already empty, cleanup uses the last project path. Other files with the same basename are preserved.",
     EXAMPLE lines ///
          nmzFilename="VeryInteresting";
          R=ZZ/37[x,y,z];
          normalToricRing {x^2*y, y^3};
          get ("VeryInteresting.cst")
          rmNmzFiles();
          nmzFilename
          ///,
     TEST ///
     nmzFilename="VeryInteresting";
          R=ZZ/37[x,y,z];

          normalToricRing {x^2*y, y^3};
          rmNmzFiles();
          assert( nmzFilename=="");
      assert ( fileExists("VeryInteresting.gen")==false)
     ///,
     SeeAlso => {normalToricRing, "nmzFilename", "Keeping results of the computation by Normaliz"},
}

document {
     Key => {writeNmzData, },
     Headline => "creates an input file for Normaliz",
     PARA{},"This function creates an input file for ", TT "Normaliz", " containing one or several matrices, whose rows are considered according to the type:",
     UL {
         "integral_closure, normalization: generators of a rational cone",
         "polytope:   lattice points or rational points spanning a polytope",
         "rees_algebra:   exponent vectors of monomials generating an ideal",
         "inequalities, equations, congruences:   constraints defining the cone to be computed",
         "inhom_inequalities, inhom_equations, inhom_congruences:   inhomogeneous constraints defining the cone to be computed",
         "normal_toric_ideal:  generators of a lattice ideal",
         "grading:  a grading which gives positive degree to all generators"
     },
     "When all constraints are zero-row equations or congruences, their column counts must specify the same number of unknowns. The writer includes a trivial congruence modulo one to convey that dimension to the executable.",
     SeeAlso => {normaliz, "output files written by Normaliz"},
}

document {
     Key => {(writeNmzData, Matrix, String),},
     Headline => "creates an input file for Normaliz with one matrix",
     Usage => "writeNmzData(mat, nmzType)",
     Inputs =>{
                Matrix => "whose rows are interpreted according to the type",
                String => "the type"
      },
      Consequences => {"an input file filename.in is written, using the last filename created"},
     PARA{},"This function creates an input file for ", TT "Normaliz", " with a single input matrix and its type. ",
            "If no filename has been specified, an error occurs.",
     PARA{},
     EXAMPLE lines ///
          nmzFilename="example"; -- to keep the files
          mat=matrix({{1,2,3},{4,5,6},{7,8,10}})
          writeNmzData(mat,"normalization")
          get ("example.in")
          rmNmzFiles();
          ///,
     SeeAlso => {readNmzData, rmNmzFiles},
     TEST ///
      nmzFilename="example";
          sgr=matrix({{1,2,3},{4,5,6},{7,8,10}})
          writeNmzData(sgr,"normalization")
          assert (lines get (nmzDataPath|nmzFilename|".in")=={"3","3","1 2 3 ","4 5 6 ","7 8 10 ","normalization"})
     ///,
     }

document {
     Key => {(writeNmzData,List)},
     Headline => "creates an input file for Normaliz with several matrices",
     Usage => "writeNmzData L",
     Inputs =>{
               List => "containing pairs (mat,nmzType)",},
PARA{},"This function writes an input file for ", TT "Normaliz", " containing several matrices. The input is a list consisting of pairs (mat,nmzType), each is handled as in ", TO writeNmzData," but all written into the same input file. If no filename has been specified, an error occurs.",
     EXAMPLE lines ///
          nmzFilename="example"; -- to keep the files
          hy=(matrix {{1, -1, 0},{1, 1, -2}},"inequalities")
          eq=(matrix {{1, 2, 3},{2, 2, 3}},"equations")
          cg=(matrix {{9, 8, 7, 2},{7, 6, 5, 3}},"congruences")
          writeNmzData {hy, eq, cg};
          get ("example.in")
          rmNmzFiles();
          ///,
     SeeAlso => {rmNmzFiles},
}


document {
     Key => {readNmzData, (readNmzData, String)},
     Headline => "reads an output file of Normaliz containing one matrix",
     Usage => "readNmzData s",
     Inputs => {
                String => "the suffix of the file to be read"
     },
     Outputs => {
                 Matrix => " the content of the file"
     },
     PARA{},"The result is an integer matrix with one computed vector per row. A zero-row matrix retains its declared number of columns. The suffix ", TT "sup", " selects the support hyperplanes in the first block of the constraint file. To read the ", TT ".inv", " file, use ", TO getNumInvs, ". The filename is created from the current filename specified by the user and the suffix given to the function. The possible suffixes depend on the input and the computation mode. The computation mode is controlled via the options, see ", TO setNmzOption, ". For the possible output files see ", TO "output files written by Normaliz", ". For more details we refer to the documentation of ", TT "Normaliz", " available as pdf file at ", HREF "http://www.math.uos.de/normaliz/", ".",
     EXAMPLE lines ///
         nmzFilename="example" -- to keep the files
         setNmzOption("allf",true); -- to write all files
         mat=matrix({{1,2,3},{4,5,6},{7,8,10}});
         normaliz(mat,"integral_closure")
         readNmzData "typ"
         rmNmzFiles();
          ///,
     SeeAlso => {writeNmzData, readMultipleNmzData, normaliz, setNmzOption, rmNmzFiles, allComputations, "Keeping results of the computation by Normaliz","output files written by Normaliz" },
     TEST ///
          nmzFilename="example";
          sgr=matrix({{1,1,1,-1,-1,-1,0,0,0},
{1, 1, 1,  0,  0,  0, -1, -1, -1},
{0, 1, 1, -1,  0,  0, -1,  0,  0},
{1, 0, 1,  0, -1,  0,  0, -1,  0},
{1, 1, 0,  0,  0, -1,  0,  0, -1},
{0, 1, 1,  0, -1,  0,  0,  0, -1},
{1, 1, 0,  0, -1,  0, -1,  0,  0}}); --3x3magic
          normaliz(sgr,"equations");
          assert ( sort transpose readNmzData "gen"==sort transpose matrix({{1, 2, 0, 0, 1, 2, 2, 0, 1},
{0, 2, 1, 2, 1, 0, 1, 0, 2},
{1, 1, 1, 1, 1, 1, 1, 1, 1},
{2, 0, 1, 0, 1, 2, 1, 2, 0},
{1, 0, 2, 2, 1, 0, 0, 2, 1}}) )
    rmNmzFiles();
     ///,
     }

document {
     Key => {readMultipleNmzData, (readMultipleNmzData, String)},
     Headline => "reads an output file of Normaliz containing several matrices",
     Usage => "readMultipleNmzData s",
     Inputs => {
                String => "the suffix of the file to be read"
     },
     Outputs => {
                 List => "the integer matrices in file order, including the column dimensions of empty blocks"
     },
    PARA{}, "The first three matrices of a ", TT ".cst", " file give the support hyperplanes, defining equations, and lattice congruences, respectively. Additional blocks, such as a grading, follow when present.",
    EXAMPLE lines ///
         nmzFilename="example" -- to keep the files
         mat=matrix({{1,2,3},{4,5,6},{7,8,10}});
         normaliz(allComputations => true,mat,"integral_closure")
         readMultipleNmzData "cst"
         rmNmzFiles();
///,
     SeeAlso => {normaliz, readNmzData, rmNmzFiles},
}

document {
     Key => {normaliz},
     Headline => "calls Normaliz",
     PARA{}, "Pass a matrix and a string naming its input type, or a list of pairs consisting of a matrix and its type string. The input type determines what the rows represent and which monoid the program computes.",
     UL{
        {"integral_closure: Computes the Hilbert basis of the rational cone generated by the rows with respect to the ambient lattice ", TEX "\\ZZ^n", ";"},
        {"normalization: The same as integral_closure, but with respect to the sublattice of ", TEX "\\ZZ^n", " generated by the rows;"},
        {"polytope: Computes the Hilbert basis of the homogenized cone over the convex hull of the rows. The last coordinate records the degree."},
        {"rees_algebra: Computes the integral closure of the Rees algebra of the ideal generated by the monomials with exponent vectors the rows;"},
        {"inequalities: Computes the Hilbert basis of the rational cone in ", TEX "\\RR^m", " given by the system of homogeneous inequalities ", TT "mat ", TEX "x\\ \\geq\\ 0", ";"},
        {"equations: Computes the Hilbert basis of the rational cone given by the nonnegative solutions of the homogeneous system ", TT "mat ", TEX "x\\ =\\ 0", "."},
        {"congruences: Computes the Hilbert basis of the rational cone given by the nonnegative solutions of the system of congruences defined by the rows as follows: Each row (",TEX "x_1,\\dots,x_n,c",") represents a congruence ",TEX "x_1 z_1+\\dots+x_n z_n \\equiv \\ 0 \\mod \\ c","."},
        {"inhom_inequalities, inhom_equations: Each row ", TEX "(a,b)", " imposes ", TEX "a\\cdot x+b\\geq 0", " or ", TEX "a\\cdot x+b=0", ", respectively."},
        {"inhom_congruences: Each row ", TEX "(a,b,c)", " imposes ", TEX "a\\cdot x+b\\equiv 0\\pmod c", "."},
        {"normal_toric_ideal: Computes the monoid as a quotient of ", TEX"\\ZZ_+^n"," modulo a system of congruences (in the semigroup sense) defined by the rows of the input matrix."},
     },
PARA{}, "For inhomogeneous input, the final coordinate in the generator matrix distinguishes the Hilbert basis of the recession monoid (zero) from module generators for the lattice points satisfying the constraints (one).",
PARA{},"It is possible to combine certain input types, see ", TO (normaliz,List),". If you want to input only one matrix you can also use ", TO (normaliz,Matrix,String),".",
 PARA{}, "With the default options, the result is a ", TO RationalCone, " with the generator matrix under ", TT "gen", " and numerical invariants under ", TT "inv", ". A computed empty basis has zero rows. If the selected computation writes no generator file, the default return value is ", TT "null", ".",
EXAMPLE lines ///
setNmzOption("allf",true);
eq=matrix {{1, 1, 1, -1, -1, -1,  0,  0,  0}, {1, 1, 1,  0,  0,  0, -1, -1, -1}, {0, 1, 1, -1,  0,  0, -1,  0,  0}, {1, 0, 1,  0, -1,  0,  0, -1,  0}, {1, 1, 0,  0,  0, -1,  0,  0, -1}, {0, 1, 1,  0, -1,  0,  0,  0, -1}, {1, 1, 0,  0, -1,  0, -1,  0,  0}};
rc=normaliz(eq,"equations")
///,
PARA{}, "Set ", TO allComputations, " to true to include the available matrix outputs and constraints. The option page lists the supported keys.",
EXAMPLE lines ///
arc=normaliz(allComputations=>true,eq,"equations");
arc#"gen"
arc#"ext"
arc#"inv"
///,
SeeAlso => {RationalCone, grading, readNmzData, setNmzOption, "Keeping results of the computation by Normaliz", "output files written by Normaliz"},
TEST ///
          nmzFilename="example";
          mat=matrix({{1,1,1,-1,-1,-1,0,0,0},
{1, 1, 1,  0,  0,  0, -1, -1, -1},
{0, 1, 1, -1,  0,  0, -1,  0,  0},
{1, 0, 1,  0, -1,  0,  0, -1,  0},
{1, 1, 0,  0,  0, -1,  0,  0, -1},
{0, 1, 1,  0, -1,  0,  0,  0, -1},
{1, 1, 0,  0, -1,  0, -1,  0,  0}}); --3x3magic
          normaliz(mat,"equations");
          assert ( sort transpose readNmzData "gen"==sort transpose matrix({{1, 2, 0, 0, 1, 2, 2, 0, 1},
{0, 2, 1, 2, 1, 0, 1, 0, 2},
{1, 1, 1, 1, 1, 1, 1, 1, 1},
{2, 0, 1, 0, 1, 2, 1, 2, 0},
{1, 0, 2, 2, 1, 0, 0, 2, 1}}) )
    rmNmzFiles();
     ///,
}


document {
     Key => {(normaliz, Matrix, String), [(normaliz, Matrix, String), allComputations], [(normaliz,Matrix,String),grading]},
     Headline => "calls Normaliz",
     Usage => "normaliz(mat,nmzType)",
     Inputs => {
                Matrix => {TT "mat", " the input matrix for ", TT "Normaliz"},
                String =>{TT "nmzType", " the type"}},
     Outputs => {RationalCone => "the generators and invariants computed for the specified input types, when available"},
     PARA{}, "This function applies ", TT "Normaliz", " to the parameter ", TT "mat", " in the type set by ", TT "nmzType", ". The type determines how the rows of the matrix are interpreted, see also ", TO (normaliz,List)," and ", TO writeNmzData, ".",
 PARA{}, "With the default options, the result is a ", TO RationalCone, " with the generator matrix under ", TT "gen", " and numerical invariants under ", TT "inv", ". A computed empty basis has zero rows. If the selected computation writes no generator file, the default return value is ", TT "null", ".",
EXAMPLE lines ///
setNmzOption("allf",true);
eq=matrix {{1, 1, 1, -1, -1, -1,  0,  0,  0}, {1, 1, 1,  0,  0,  0, -1, -1, -1}, {0, 1, 1, -1,  0,  0, -1,  0,  0}, {1, 0, 1,  0, -1,  0,  0, -1,  0}, {1, 1, 0,  0,  0, -1,  0,  0, -1}, {0, 1, 1,  0, -1,  0,  0,  0, -1}, {1, 1, 0,  0, -1,  0, -1,  0,  0}};
rc=normaliz(eq,"equations");
rc#"gen"
///,
PARA{}, "Set ", TO allComputations, " to true to include the available matrix outputs and constraints. The option page lists the supported keys.",
EXAMPLE lines ///
arc=normaliz(allComputations=>true,eq,"equations");
arc#"gen"
arc#"ext"
arc#"inv"
///,
SeeAlso => {RationalCone, grading, readNmzData, setNmzOption, "Keeping results of the computation by Normaliz", "output files written by Normaliz"},
TEST ///
          nmzFilename="example";
          mat=matrix({{1,1,1,-1,-1,-1,0,0,0},
{1, 1, 1,  0,  0,  0, -1, -1, -1},
{0, 1, 1, -1,  0,  0, -1,  0,  0},
{1, 0, 1,  0, -1,  0,  0, -1,  0},
{1, 1, 0,  0,  0, -1,  0,  0, -1},
{0, 1, 1,  0, -1,  0,  0,  0, -1},
{1, 1, 0,  0, -1,  0, -1,  0,  0}}); --3x3magic
          normaliz(mat,"equations");
          assert ( sort transpose readNmzData "gen"==sort transpose matrix({{1, 2, 0, 0, 1, 2, 2, 0, 1},
{0, 2, 1, 2, 1, 0, 1, 0, 2},
{1, 1, 1, 1, 1, 1, 1, 1, 1},
{2, 0, 1, 0, 1, 2, 1, 2, 0},
{1, 0, 2, 2, 1, 0, 0, 2, 1}}) )
    rmNmzFiles();
     ///,
TEST ///
-- check that normaliz works with rational polytopes
V = matrix "1/2,0;-1/2,0;0,1;0,-1";
expected = set {{0,-1,1}, {0,0,1}, {0,1,1}, {-1,0,2}, {1,0,2}};
scan({normaliz(V, "polytope"), normaliz {(V, "polytope")}}, C ->
    assert(instance(C, RationalCone) and set entries C#"gen" === expected));
///,
}

document{
    Key =>  {(normaliz, List), [(normaliz, List), allComputations],[(normaliz,List),grading]},
     Headline => "calls Normaliz with several input matrices",
  Usage => "normaliz L",
     Inputs => {
                List => "pairs consisting of an input matrix and its type string"},
     Outputs => {RationalCone => "the generators and invariants computed for the specified input types, when available"},

     PARA{}, "Each pair specifies a matrix and its input type. The program combines matrices of the same type by stacking their rows. See ", TO normaliz, " for the meaning of each type and of the generator rows it produces.",
 PARA{}, "With the default options, the result is a ", TO RationalCone, " with the generator matrix under ", TT "gen", " and numerical invariants under ", TT "inv", ". A computed empty basis has zero rows. If the selected computation writes no generator file, the default return value is ", TT "null", ".",
EXAMPLE lines ///
hy=matrix {{-1,0,-1,0,3,0,0,0,0},{-1,0,1,0,1,0,0,0,0},{1,0,1,0,-1,0,0,0,0},{1,0,-1,0,1,0,0,0,0}};
eq=matrix {{1,1,1,-1,-1,-1,0,0,0},{1,1,1,0,0,0,-1,-1,-1},{0,1,1,-1,0, 0,-1,0,0},{1,0,1,0,-1,0,0,-1,0},{1,1,0,0,0,-1,0,0,-1},{0,1,1,0,-1,0,0,0,-1},{1,1,0,0,-1,0,-1,0,0}};
cg=matrix {{1,0,0,0,0,0,0,0,0,2},{0,0,1,0,0,0,0,0,0,2},{0,0,0,0,0,0,1,0,0,2},{0,0,0,0,0,0,0,0,1,2}};
rc=normaliz({(hy,"inequalities"),(eq,"equations"),(cg,"congruences")});
rc#"gen"
///,
PARA{}, "Set ", TO allComputations, " to true to include the available matrix outputs and constraints. The option page lists the supported keys.",
EXAMPLE lines ///
setNmzOption("allf",true);
arc=normaliz(allComputations=>true,{(hy,"inequalities"),(eq,"equations"),(cg,"congruences")});
arc#"gen"
arc#"ext"
arc#"inv"
///,
SeeAlso => {RationalCone, grading, readNmzData, setNmzOption, "Keeping results of the computation by Normaliz", "output files written by Normaliz"},
}



document {
     Key => {allComputations, [normaliz, allComputations], [intclToricRing, allComputations],
         [normalToricRing, allComputations], [intclMonIdeal, allComputations], [ehrhartRing, allComputations],
         [torusInvariants, allComputations], [finiteDiagInvariants, allComputations], [diagInvariants, allComputations],
         [intersectionValRings, allComputations], [intersectionValRingIdeals, allComputations]},
PARA{}, "By default ", TO normaliz, " returns the generators and numerical invariants, or ", TT "null", " if the computation produces no generator file. With this option enabled it returns a ", TO RationalCone, " containing the available results even in support-only mode. Methods that construct rings or ideals return ", TT "null", " when the generator file is absent. A file with zero generator rows gives a computed empty basis. The returned subalgebra caches the cone under the key ", TT "cone", " with either setting of this option.",
PARA{}, "The matrix keys are ", TT "gen, egn, esp, tri, typ, ht1, ext, tgn, lat, mod, msp, ogn", ". Each contains the first matrix in the corresponding file, when present. In particular, ", TT "lat", " gives a lattice basis and ", TT "msp", " gives a basis of the maximal subspace. The first three constraint blocks in ", TT ".cst", " supply the keys ", TT "sup, equ, cgr", ". Numerical invariants from ", TT ".inv", " appear under ", TT "inv", ".",
PARA{}, "The computation mode and ", TO setNmzOption, " determine which files Normaliz writes. Set ", TO "nmzFilename", " to keep the report and other output files for separate inspection.",
EXAMPLE lines ///
          R=ZZ/37[x,y,t];
          L={x^3, x^2*y, y^3, x*y^2};
          T=intclToricRing(allComputations=>true,L)
          T.cache#"cone"
     ///,
}

document {
     Key => {grading, [normaliz, grading], [intclToricRing, grading], [normalToricRing, grading],
         [intclMonIdeal, grading], [torusInvariants, grading], [finiteDiagInvariants, grading],
         [diagInvariants, grading], [intersectionValRings, grading], [intersectionValRingIdeals, grading]},
PARA{}, "The default empty list leaves the grading to ", EM "Normaliz", ". A supplied list of integers gives the coefficients of the degree as a linear form. Individual weights may be zero or negative. For a Hilbert series the degree must be positive on every nonzero generator of the graded monoid. The grading determines such invariants as the Hilbert series and multiplicity and preserves the Hilbert basis.",
UL{
    {"For ", TO intclToricRing, ", ", TO normalToricRing, " on monomials, ",
     TO torusInvariants, ", ", TO finiteDiagInvariants, ", ", TO diagInvariants, ", and ",
     TO intersectionValRings, ", give one weight per polynomial variable, in ring order. The final modulus in a congruence row has no weight."},
    {"For ", TO (normalToricRing,Ideal,Thing), ", give one weight per variable of the input ring. Every binomial relation must be homogeneous for these weights. The result expresses the induced grading in quotient-lattice coordinates. On a rank-zero quotient all input weights must be zero."},
    {"For ", TO intclMonIdeal, ", list the weights of the base variables in ring order, followed by the weight of the Rees variable. If the input ring has ", TEX "n", " variables, the automatic-variable form needs ", TEX "n+1", " entries. With an explicit variable it needs ", TEX "n", " entries. Move that variable's weight to the end even when it occurs first or in the middle of the ring."},
    {"For ", TO intersectionValRingIdeals, ", give one weight per ring variable followed by one for the auxiliary coordinate. The latter multiplies the bound in each homogenized inequality. Thus a ring in ", TEX "n", " variables needs ", TEX "n+1", " weights."},
},
PARA{}, "For direct calls to ", TO normaliz, ", the input type determines the layout.",
UL{
    {TT "integral_closure, normalization, inequalities, equations", " take one weight per column. For ", TT "normal_toric_ideal", ", use one per column of the relation matrix and give both terms of each relation the same degree."},
    {TT "congruences", " takes one weight per column preceding the modulus. With ", TT "inhom_inequalities, inhom_equations, inhom_congruences", ", give just the weights of the unknowns, omitting the constant and any modulus. The program appends a zero weight for the homogenizing coordinate."},
    {TT "rees_algebra", " takes one weight per input column followed by the Rees weight. The ", TT "polytope", " input type uses its fixed last-coordinate grading and requires the default empty list. The wrapper ", TO ehrhartRing, " uses this fixed grading."},
},
EXAMPLE lines ///
          R=ZZ/37[x,y,t];
          L={x^3, x^2*y, y^3, x*y^2};
          T=intclToricRing(allComputations=>true,L);
          T.cache#"cone"#"inv"#"hilbert series num"
          T.cache#"cone"#"inv"#"hilbert series denom"
          T=intclToricRing(allComputations=>true,grading=>{3,2,1},L);
          T.cache#"cone"#"inv"#"hilbert series num"
          T.cache#"cone"#"inv"#"hilbert series denom"
     ///,
SeeAlso => {intclToricRing, allComputations},
}

document {
     Key => {getNumInvs},
     Headline => "returns the numerical invariants computed",
     Usage => "getNumInvs()",
     Outputs => {HashTable => "the numerical invariants"},
     PARA{}, "This function reads the numerical invariants from a retained ", TT ".inv",
     " file. The same table is available under the key ", TT "inv", " in a computed cone. See ",
     TO "Keeping results of the computation by Normaliz", ".",
     PARA{}, "The keys are strings. Rank and index are integers. The value at ", TT "multiplicity",
     " is the exact multiplicity, an integer or a rational number. The grading and Hilbert series vectors are sequences. Flags such as ",
     TT "graded", " are booleans.",
     PARA{}, "When the file contains a matrix under ", TT "hilbert quasipolynomial",
     ", its rows give the constituent polynomials in residue order, starting at zero. For sufficiently large degrees ",
     TEX "n", ", use row ", TEX "n \\bmod p", ", where ", TEX "p",
     " is the number of rows. Column ", TEX "j", " gives the coefficient of ", TEX "n^j",
     " multiplied by the common denominator stored under ", TT "hilbert quasipolynomial denom", ".",
     EXAMPLE lines ///
          R=ZZ/37[x,y,t];
          I=ideal(x^3,x^2*y,y^3);
          nmzFilename="example";
          setNmzOption("hilb",true);
          intclMonIdeal I;
          invs=getNumInvs()
          hvector=invs#"hilbert series num"
          invs#"hilbert series denom"
          rmNmzFiles();
          ///,
TEST ///
          nmzFilename="example";
          sgr=matrix({{2, 0, 0, 1},
{0, 3, 0, 1},
{0, 0, 5, 1},
{0, 0, 0, 1}});
          normaliz(sgr,"integral_closure");
          n=getNumInvs();
          assert ( n#"hilbert basis elements"==19 and n#"number extreme rays"==4 and n#"rank"==4 and n#"number support hyperplanes"==4 and n#"graded"==true and n#"degree 1 elements"==18 and n#"grading"==(0,0,0,1) and n#"multiplicity"===30 )
    rmNmzFiles();
     ///,
     SeeAlso => {intclMonIdeal, setNmzOption, rmNmzFiles},
}

document {
     Key => {setNmzOption,(setNmzOption,String,Boolean)},
     Headline => "sets a command line option for Normaliz",
     Usage => "setNmzOption(s,b)",
     Inputs => {
               String => "name of the option",
               Boolean => "true switches the option on, false off"
          },
     Outputs => {Boolean => "true when the option name is recognized and its setting is applied, or false for an unknown name"},
     PARA{}, "The ", TT "Normaliz"," options are accessible via the following names: ", BR{},BR{},
     "Computation mode:",
     UL{
        {TT "-s", ":   supp, only the support hyperplanes are computed."},
        {TT "-tT", ":   triang, computes the support hyperplanes, the triangulation and the multiplicity."},
        {TT "-v", ":   volume, computes the support hyperplanes and the multiplicity."},
        {TT "-p", ":   hvect, computes the support hyperplanes, the multiplicity, the h-vector and the Hilbert polynomial."},
       {TT "-n",  ":   normal, computes the support hyperplanes, the triangulation, the multiplicity and the Hilbert basis."},
       {TT "-N",  ":   normal_l, computes the support hyperplanes and the Hilbert basis."},
       {TT "-h",  ":   hilb, computes the support hyperplanes, the multiplicity, the Hilbert basis, the h-vector and the Hilbert polynomial."},
       {TT "-1",  ":   height1, computes the elements of degree one."},
       {TT "-d",  ":   dual, computes the Hilbert basis using Pottier's algorithm, cf. L. Pottier, ", EM "The Euclide algorithm in dimension n.", " Research report, ISSAC 96, ACM Press 1996."}
     },
	 "The options with _l indicate that they are in particular useful for big examples.",
     "Further options:",
     UL{
        {TT "-c", ":   control, gives you some access to 'control' data during the computation. When switched on, data will be printed on the screen."},
        {TT "-a", ":   allf, all files are written",},
        {TT "-e", ": errorcheck requests arithmetic checks on legacy executables. Normaliz 3.10.4 ignores this switch and reports a warning. The package displays backend warnings on standard error."},
        {TT "-B", ":   bigint, use indefinite precision arithmetic",},
        {TT "-x=<N>", ": threads, there ",TT "<N>"," stands for a positive integer limiting the number of threads that ", TT "Normaliz"," can access on your system. The default value is ", TT "<N>=",TEX"\\infty",". If you want to run ", TT "Normaliz"," in a strictly serial mode, choose ", TT "<N>=1",". If this option is enabled,",TT "<N>"," is read from ", TO "nmzNumberThreads", " at each call."}
     },
     PARA{}, "The switches above are initially disabled. Settings persist until changed. The package always passes ", TT "-f", " to request output files for the data actually computed.",
     PARA{}, "To check which options are set use ", TO showNmzOptions,".",
     EXAMPLE lines ///
          setNmzOption("height1", true)
          showNmzOptions()
          setNmzOption("height1", false)
          ///,
     SeeAlso => showNmzOptions,
     }

document {
     Key => {showNmzOptions},
     Headline => "prints the enabled options",
     Usage => "showNmzOptions()",
     PARA{},"Prints the enabled options to the standard output. The ", TT "-f", " option is always set. See ", TO setNmzOption, " for the possible options.",
     EXAMPLE lines ///
          setNmzOption("triang",true);
          showNmzOptions()
          ///,
     SeeAlso => setNmzOption
     }



document {
     Key => {normalToricRing},
     Headline => "normalization of a toric ring",
    "A toric ring S is a subalgebra of a polynomial ring generated by  monomials. The function computes the normalization T of S, which is the integral closure in its field of fractions.",
     }

document {
     Key => {(normalToricRing,List)},
     Headline => "normalization of a toric ring",
     Usage => "normalToricRing L",
     Inputs => {List => "the generators of the toric ring"},
     Outputs => {MonomialSubalgebra => "the normalization of the toric ring"},
    PARA{},"The toric ring S is the monomial subalgebra of the basering generated by the monomials in the list L. The function computes the normalization T of S, which is the integral closure in its field of fractions.",
     EXAMPLE lines ///
          R=ZZ/37[x,y,t];
          L={x^3, x^2*y, y^3, x*y^2};
          normalToricRing L
     ///,
     TEST ///
         R=ZZ/37[x_1..x_9];
         l={
{1, 0, 0, 0, 0, 0, 0, 0, 0},
{0, 1, 0, 0, 0, 0, 0, 0, 0},
{0, 0, 1, 0, 0, 0, 0, 0, 0},
{0, 0, 0, 1, 0, 0, 0, 0, 0},
{0, 0, 0, 0, 1, 0, 0, 0, 0},
{0, 0, 0, 0, 0, 1, 0, 0, 0},
{0, 0, 0, 0, 0, 0, 1, 0, 0},
{0, 0, 0, 0, 0, 0, 0, 1, 0},
{1, 1, 1, 1, 0, 0, 0, 0, 1},
{0, 0, 0, 0, 1, 1, 1, 1, 1},
{1, 1, 0, 1, 1, 0, 0, 0, 1},
{0, 0, 1, 1, 0, 1, 0, 1, 1},
{1, 0, 1, 0, 0, 0, 1, 0, 1},
{0, 1, 0, 0, 0, 0, 1, 1, 1}};
L=for i in l list R_i; --rafa1409
        assert(set(flatten \ exponents \ gens normalToricRing L)===set{{ 0, 0, 0, 1, 0, 0, 0, 0, 0},
{ 1, 0, 0, 0, 0, 0, 0, 0, 0},
{ 0, 0, 0, 0, 0, 0, 0, 1, 0},
{ 1, 0, 1, 0, 0, 0, 1, 0, 1},
{ 1, 1, 0, 1, 1, 0, 0, 0, 1},
{ 0, 0, 1, 1, 0, 1, 0, 1, 1},
{ 0, 0, 0, 0, 0, 1, 0, 0, 0},
{ 0, 1, 0, 0, 0, 0, 1, 1, 1},
{ 0, 0, 0, 0, 1, 0, 0, 0, 0},
{ 0, 0, 0, 0, 1, 1, 1, 1, 1},
{ 0, 0, 0, 0, 0, 0, 1, 0, 0},
{ 1, 1, 1, 1, 0, 0, 0, 0, 1},
{ 0, 0, 1, 0, 0, 0, 0, 0, 0},
{ 0, 1, 0, 0, 0, 0, 0, 0, 0}})
     ///
     }

document {
     Key => {[(normalToricRing,List),allComputations],[(normalToricRing,List),grading]},
     Headline => "normalization of a toric ring",
     Usage => "normalToricRing L",
     Inputs => {List => "the generators of the toric ring"},
     Outputs => {MonomialSubalgebra => "the normalization of the toric ring"},
    PARA{},"The toric ring S is the monomial subalgebra of the basering generated by the monomials in the list L. The function computes the normalization T of S, which is the integral closure in its field of fractions. If the option ", TO allComputations, " is set to true, the available outputs listed on the option page are stored in a ", TO RationalCone, " in the CacheTable of the monomial subalgebra returned.",
     EXAMPLE lines ///
          R=ZZ/37[x,y,t];
          L={x^3, x^2*y, y^3, x*y^2};
          T=normalToricRing(allComputations=> true, L)
          T.cache#"cone"
     ///,
     }

document {
     Key => {(normalToricRing,MonomialSubalgebra)},
     Headline => "normalization of a toric ring",
     Usage => "normalToricRing S",
     Inputs => {MonomialSubalgebra => "the toric ring"},
     Outputs => {MonomialSubalgebra => "the normalization of the toric ring"},
    PARA{},"The toric ring S is the monomial subalgebra given. The function computes the normalization T of S, which is the integral closure in its field of fractions.",
     EXAMPLE lines ///
          R=ZZ/37[x,y,t];
          S=createMonomialSubalgebra {x^3, x^2*y, y^3, x*y^2};
          normalToricRing S
     ///,
     SeeAlso => {createMonomialSubalgebra},
}

document {
     Key => {[(normalToricRing,MonomialSubalgebra),allComputations],[(normalToricRing,MonomialSubalgebra),grading]},
     Headline => "normalization of a toric ring",
     Usage => "normalToricRing S",
     Inputs => {MonomialSubalgebra => "the toric ring"},
     Outputs => {MonomialSubalgebra => "the normalization of the toric ring"},
    PARA{},"The toric ring S is the monomial subalgebra given. The function computes the normalization T of S, which is the integral closure in its field of fractions. If the option ", TO allComputations, " is set to true, the available outputs listed on the option page are stored in a ", TO RationalCone, " in the CacheTable of the monomial subalgebra returned.",
     EXAMPLE lines ///
          R=ZZ/37[x,y,t];
          S=createMonomialSubalgebra {x^3, x^2*y, y^3, x*y^2};
          T=normalToricRing(allComputations=> true, S)
          T.cache#"cone"
     ///,
     SeeAlso => {createMonomialSubalgebra},
}

document {
     Key => {(normalToricRing,Ideal,Thing),[(normalToricRing,Ideal,Thing),allComputations],[(normalToricRing,Ideal,Thing),grading]},
     Headline => "normalization of a toric ring given by a binomial ideal",
     Usage => "normalToricRing(I,t)",
     Inputs => {Ideal => "a binomial ideal defining a pointed toric monoid",
                Thing => "letter naming variables in new polynomial ring"},
     Outputs => {MonomialSubalgebra => "the normalization of the toric ring"},
     PARA{}, "The ideal I is generated by binomials of type ", TEX "X^a-X^b", " (multiindex notation) in the surrounding polynomial ring ", TEX "K[X]=K[X_1,...,X_n]",".  The binomials represent a congruence on the monoid ", TEX "\\NN^n"," with residue monoid M. Let N be the image of M in gp(M)/torsion. Then N is universal in the sense that every homomorphism from M to an affine monoid factors through N.  If I is a prime ideal, then ", TEX "K[N] \\cong K[X]/I",". In general, ", TEX "K[N]\\cong K[X]/P"," where P is the unique minimal prime ideal of I generated by binomials of type ", TEX "X^a-X^b",".",
     PARA{}, "The function computes the normalization of K[N] and returns it as a monomial subalgebra in a newly created polynomial ring of the same Krull dimension, whose variables are ", TEX "t_1,\\ldots,t_{n-r}",", where r is the rank of the matrix with rows a-b. (In general there is no canonical choice for such an embedding.) ",
     PARA{}, "The cone of ", TEX "N", " must be pointed. If it contains a line, the normalization has nonconstant monomial units and the function raises an error. For example, the relation ", TEX "xy-1", " makes the classes of ", TEX "x", " and ", TEX "y", " inverse units.",
     PARA{}, "Zero generators impose no relations. In particular, a zero ideal gives a polynomial algebra on as many variables as the input ring. A rank-zero quotient gives the coefficient algebra with an empty list of monomial generators.",
     EXAMPLE lines ///
          R=ZZ/37[x,y,z,w];
          I=ideal(x*z-y^2, x*w-y*z);
          normalToricRing(I,t)
     ///,
}



document {
     Key => {intclToricRing},
     Headline => "integral closure of a toric ring",
    "A toric ring S is a subalgebra of a polynomial ring generated by  monomials. The function computes the integral closure T of S in the surrounding polynomial ring.",
     }

document {
     Key => {(intclToricRing, List)},
     Headline => "integral closure of a toric ring",
     Usage => "intclToricRing L",
     Inputs => {
                List => "generators of the toric ring"},
     Outputs => {
                 MonomialSubalgebra => "the integral closure of the toric ring"},
    PARA{},"The toric ring S is the subalgebra of the basering generated by the monomials in the list L. The function computes the integral closure T of S in the surrounding polynomial ring.",
     EXAMPLE lines ///
          R=ZZ/37[x,y,t];
          L={x^3, x^2*y, y^3, x*y^2};
          intclToricRing L
     ///,
     TEST ///
      R=ZZ/37[x_1..x_7];
          l={{1, 0, 0, 0, 0, 0, 0},
{0, 1, 0, 0, 0, 0, 0},
{0, 0, 1, 0, 0, 0, 0},
{0, 0, 0, 1, 0, 0, 0},
{0, 0, 0, 0, 1, 0, 0},
{0, 0, 0, 0, 0, 1, 0},
{1, 1, 1, 0, 0, 0, 1},
{1, 1, 0, 1, 0, 0, 1},
{1, 0, 1, 0, 1, 0, 1},
{1, 0, 0, 1, 0, 1, 1},
{1, 0, 0, 0, 1, 1, 1},
{0, 1, 1, 0, 0, 1, 1},
{0, 1, 0, 1, 1, 0, 1},
{0, 1, 0, 0, 1, 1, 1},
{0, 0, 1, 1, 1, 0, 1},
{0, 0, 1, 1, 0, 1, 1}};
L=for i in l list R_i; -- rproj2
        assert(set(flatten \ exponents \ gens intclToricRing L)===set{{0, 0, 0, 0, 0, 1, 0},
{ 0, 0, 0, 0, 1, 0, 0},
{ 0, 0, 0, 1, 0, 0, 0},
{ 0, 0, 1, 0, 0, 0, 0},
{ 0, 0, 1, 1, 0, 1, 1},
{ 0, 0, 1, 1, 1, 0, 1},
{ 0, 1, 0, 0, 0, 0, 0},
{ 0, 1, 0, 0, 1, 1, 1},
{ 0, 1, 0, 1, 1, 0, 1},
{ 0, 1, 1, 0, 0, 1, 1},
{ 1, 0, 0, 0, 0, 0, 0},
{ 1, 0, 0, 0, 1, 1, 1},
{ 1, 0, 0, 1, 0, 1, 1},
{ 1, 0, 1, 0, 1, 0, 1},
{ 1, 1, 0, 1, 0, 0, 1},
{ 1, 1, 1, 0, 0, 0, 1},
{ 1, 1, 1, 1, 1, 1, 2}})
     ///
     }

document {
     Key => {[(intclToricRing,List),allComputations],[(intclToricRing,List),grading]},
     Headline => "integral closure of a toric ring",
     Usage => "intclToricRing L",
     Inputs => {
                List => "generators of the toric ring"},
     Outputs => {
                 MonomialSubalgebra => "the integral closure of the toric ring"},
    PARA{},"The toric ring S is the subalgebra of the basering generated by the monomials in the list L. The function computes the integral closure T of S in the surrounding polynomial ring. If the option ", TO allComputations, " is set to true, the available outputs listed on the option page are stored in a ", TO RationalCone, " in the CacheTable of the monomial subalgebra returned.",
     EXAMPLE lines ///
          R=ZZ/37[x,y,t];
          L={x^3, x^2*y, y^3, x*y^2};
          T=intclToricRing(allComputations=>true,L)
          T.cache#"cone"
     ///,
}

document {
     Key => {(intclToricRing, MonomialSubalgebra)},
     Headline => "integral closure of a toric ring",
     Usage => "intclToricRing S",
     Inputs => {
                MonomialSubalgebra => "the toric ring"},
     Outputs => {
                 MonomialSubalgebra => "the integral closure of the toric ring"},
    PARA{},"The toric ring S is the monomial subalgebra given. The function computes the integral closure T of S in the surrounding polynomial ring.",
     EXAMPLE lines ///
          R=ZZ/37[x,y,t];
          S=createMonomialSubalgebra {x^3, x^2*y, y^3, x*y^2};
          intclToricRing S
     ///,
     SeeAlso => {createMonomialSubalgebra},
}

document {
     Key => {[(intclToricRing,MonomialSubalgebra),allComputations], [(intclToricRing,MonomialSubalgebra),grading]},
     Headline => "integral closure of a toric ring",
     Usage => "intclToricRing S",
     Inputs => {
                MonomialSubalgebra => "the toric ring"},
     Outputs => {
                 MonomialSubalgebra => "the integral closure of the toric ring"},
    PARA{},"The toric ring S is the monomial subalgebra given. The function computes the integral closure T of S in the surrounding polynomial ring. If the option ", TO allComputations, " is set to true, the available outputs listed on the option page are stored in a ", TO RationalCone, " in the CacheTable of the monomial subalgebra returned.",
     EXAMPLE lines ///
          R=ZZ/37[x,y,t];
          S=createMonomialSubalgebra {x^3, x^2*y, y^3, x*y^2};
          T=intclToricRing(allComputations=>true,S)
          T.cache#"cone"
     ///,
     SeeAlso => {createMonomialSubalgebra},
}

document {
     Key => {ehrhartRing},
     Headline => "Ehrhart ring",
     "The input of this function is considered as vertices of a lattice polytope P. The Ehrhart ring of a (lattice) polytope P is the monoid algebra defined by the monoid of lattice points in the cone over the polytope P; see Bruns and Gubeladze, Polytopes, Rings, and K-theory, Springer 2009, pp. 228, 229. The function computes the lattice points of the polytope and its Ehrhart ring.",
}

document {
     Key => {(ehrhartRing, List)},
     Headline => "Ehrhart ring",
     Usage => "ehrhartRing L",
     Inputs => {List => "the monomials corresponding to the vertices of a lattice polytope"},
     Outputs => {
       MonomialSubalgebra => "generated by the lattice points of the polytope",
       MonomialSubalgebra => "the Ehrhart ring of the polytope"},
     PARA{},"The exponent vectors of the given monomials are considered as vertices of a lattice polytope P.
     The Ehrhart ring of a (lattice) polytope P is the monoid algebra defined by the monoid of lattice points in the cone over the polytope P; see Bruns and Gubeladze, Polytopes, Rings, and K-theory, Springer 2009, pp. 228, 229. The function returns two monomial subalgebras, the first has as generators the monomials representing the lattice points of the polytope, the second is the Ehrhart ring. Both subalgebras lie in a new ambient polynomial ring. The last variable is the homogenizing variable. Its name is the first available letter among a through z, then A through Z, using the variable names in the input ring.",
     EXAMPLE lines ///
          R=ZZ/37[x,y];
          L={x^3, x^2*y, y^3, x*y^2};
          (A, B) = ehrhartRing L;
          A
          B
     ///,
   TEST ///
   -- The degree-one rows give the lattice points of the intercept simplex.
   -- The separate higher-degree assertion identifies the rest of its Hilbert
   -- basis.
   -- The intercept simplex has 15x + 10y + 6z <= 30.
   V = matrix {{0,0,0}, {2,0,0}, {0,3,0}, {0,0,5}};
   rows = entries (normaliz(V, "polytope"))#"gen";
   points = flatten for x from 0 to 2 list flatten for y from 0 to 3 list (
       for z from 0 to 5 when 15*x + 10*y + 6*z <= 30 list {x,y,z});
   assert(set apply(select(rows, v -> last v == 1), v -> drop(v, -1)) === set points);
   assert(select(rows, v -> last v > 1) === {{1,2,4,2}});
   ///,
   TEST ///
   R=ZZ/37[x,y,z,t];
   l={{0, 0, 0},{2, 0, 0},{0, 3, 0},{0, 0, 5}};
   L=for i in l list R_i; --polytope
   (p,e)=ehrhartRing(L,t);
    assert(set(flatten \ exponents \ gens p)===set{{0, 0, 0,0},
{ 0, 0, 1,0},
{ 0, 0, 2,0},
{ 0, 0, 3,0},
{ 0, 0, 4,0},
{ 0, 0, 5,0},
{ 0, 1, 0,0},
{ 0, 1, 1,0},
{ 0, 1, 2,0},
{ 0, 1, 3,0},
{ 0, 2, 0,0},
{ 0, 2, 1,0},
{ 0, 3, 0,0},
{ 1, 0, 0,0},
{ 1, 0, 1,0},
{ 1, 0, 2,0},
{ 1, 1, 0,0},
{ 2, 0, 0,0}})
assert(set(flatten \ exponents \ gens e)===set{{2, 0, 0, 1},
{ 0, 3, 0, 1},
{ 0, 0, 5, 1},
{ 0, 1, 3, 1},
{ 1, 0, 2, 1},
{ 0, 2, 1, 1},
{ 1, 1, 0, 1},
{ 1, 2, 4, 2},
{ 0, 0, 4, 1},
{ 0, 1, 2, 1},
{ 1, 0, 1, 1},
{ 0, 2, 0, 1},
{ 0, 0, 3, 1},
{ 0, 1, 1, 1},
{ 1, 0, 0, 1},
{ 0, 0, 2, 1},
{ 0, 1, 0, 1},
{ 0, 0, 1, 1},
{ 0, 0, 0, 1}})
   ///
}

document {
     Key => {[(ehrhartRing,List),allComputations]},
     Headline => "Ehrhart ring",
     Usage => "ehrhartRing L",
     Inputs => {List => "the monomials corresponding to the vertices of a lattice polytope"},
     Outputs => {
       MonomialSubalgebra => "generated by the lattice points of the polytope",
       MonomialSubalgebra => "the Ehrhart ring of the polytope"},
    PARA{}, "The exponent vectors of the given monomials are considered as vertices of a lattice polytope P.
     The Ehrhart ring of a (lattice) polytope P is the monoid algebra defined by the monoid of lattice points in the cone over the polytope P; see Bruns and Gubeladze, Polytopes, Rings, and K-theory, Springer 2009, pp. 228, 229. The function returns two monomial subalgebras, the first has as generators the monomials representing the lattice points of the polytope, the second is the Ehrhart ring. Both subalgebras lie in a new ambient polynomial ring. The last variable is the homogenizing variable. Its name is the first available letter among a through z, then A through Z, using the variable names in the input ring. If the option ", TO allComputations, " is set to true, the available outputs listed on the option page are stored in a ", TO RationalCone, " in the CacheTable of the monomial subalgebras returned (it is the same cone for both subalgebras).",
     EXAMPLE lines ///
          R=ZZ/37[x,y];
          L={x^3, x^2*y, y^3, x*y^2};
	  (A, B) = ehrhartRing(L, allComputations => true);
	  A.cache#"cone"
	  B.cache#"cone"
     ///,
}

document {
     Key => {(ehrhartRing,List,RingElement)},
     Headline => "Ehrhart ring",
     Usage => "ehrhartRing(L,t)",
     Inputs => {List => "the monomials corresponding to the vertices of a lattice polytope", RingElement => " the free variable that should be used for the computation"},
     Outputs => {
       MonomialSubalgebra => "generated by the lattice points of the polytope",
       MonomialSubalgebra => "the Ehrhart ring of the polytope"},
    PARA{}, "The exponent vectors of the given monomials are considered as vertices of a lattice polytope P.
     The Ehrhart ring of a (lattice) polytope P is the monoid algebra defined by the monoid of lattice points in the cone over the polytope P; see Bruns and Gubeladze, Polytopes, Rings, and K-theory, Springer 2009, pp. 228, 229. The function returns two monomial subalgebras, the first has as generators the monomials representing the lattice points of the polytope, the second is the Ehrhart ring. If there is already a free variable in the original ring (i.e. a variable that does not appear in any of the monomials in L), give the function that variable as second input. The function then uses it instead of creating a new one. ",
     PARA{}, "The chosen variable may occur anywhere in the input ring. The returned monomials use the original variable order. The cached cone lists the other coordinates in ring order and the homogenizing coordinate last. For the polytope consisting of the origin, the degree-one slice gives the unit of the input ring.",
    EXAMPLE  lines ///
    R=ZZ/37[x,y,t];
    L={x^3, x^2*y, y^3, x*y^2};
    (A, B) = ehrhartRing(L, t);
    A
    B
   ///,
}

document {
     Key => {[(ehrhartRing,List,RingElement),allComputations]},
     Headline => "Ehrhart ring",
     Usage => "ehrhartRing(L,t)",
     Inputs => {List => "the monomials corresponding to the vertices of a lattice polytope", RingElement => " the free variable that should be used for the computation"},
     Outputs => {
       MonomialSubalgebra => "generated by the lattice points of the polytope",
       MonomialSubalgebra => "the Ehrhart ring of the polytope"},
     PARA{},"The exponent vectors of the given monomials are considered as vertices of a lattice polytope P.
     The Ehrhart ring of a (lattice) polytope P is the monoid algebra defined by the monoid of lattice points in the cone over the polytope P; see Bruns and Gubeladze, Polytopes, Rings, and K-theory, Springer 2009, pp. 228, 229. The function returns two monomial subalgebras, the first has as generators the monomials representing the lattice points of the polytope, the second is the Ehrhart ring. If there is already a free variable in the original ring (i.e. a variable that does not appear in any of the monomials in L), you can give the function that variable as second input. The function then uses it instead of creating a new one.  If the option ", TO allComputations, " is set to true, the available outputs listed on the option page are stored in a ", TO RationalCone, " in the CacheTable of the monomial subalgebras returned (it is the same cone for both subalgebras). ",
     PARA{}, "The chosen variable may occur anywhere in the input ring. The returned monomials use the original variable order. The cached cone lists the other coordinates in ring order and the homogenizing coordinate last. For the polytope consisting of the origin, the degree-one slice gives the unit of the input ring.",
    EXAMPLE  lines ///
    R=ZZ/37[x,y,t];
    L={x^3, x^2*y, y^3, x*y^2};
    (A, B) = ehrhartRing(L, t, allComputations => true);
    A.cache#"cone"
    B.cache#"cone"
   ///,
}


document {
     Key => {intclMonIdeal},
     Headline => "normalization of Rees algebra",
     "Given an ideal, take the leading monomials of its nonzero supplied generators in the input ring's monomial order. Let ", TEX "J=(f_1,\\ldots,f_m)\\subset R", " be the resulting monomial ideal. The function returns its integral closure, extended to ", TEX "R[t]", ", and the integral closure of its Rees algebra ", TEX "R[Jt]=R[f_1t,\\ldots,f_mt]", " in ", TEX "R[t]", ". See Bruns and Herzog, ", EM "Cohen-Macaulay Rings", ", Cambridge University Press, 1998, p. 182.",
     PARA{}, "The automatic form chooses the first available letter among a through z, then A through Z, using the variable names in the input ring. The Rees algebra of the zero ideal consists of the base ring in degree zero. Over a polynomial ring with no variables, the Rees algebra of the unit ideal is ", TEX "R[t]", ". In both cases the returned subalgebra stores the computed cone in its cache.",
     }

document {
     Key => {(intclMonIdeal, Ideal)},
     Headline => "normalization of Rees algebra",
     Usage => "intclMonIdeal I",
     Inputs => {Ideal => "an ideal whose supplied generators determine a monomial ideal by their leading monomials"},
     Outputs => {Ideal => "the integral closure of the monomial ideal, extended to the output polynomial ring", MonomialSubalgebra => "the normalization of the Rees algebra of the monomial ideal" },
     PARA{}, "Let ", TEX "R", " be the input ring. The function creates an ambient polynomial ring ", TEX "R[t]", " for both outputs, appending a variable whose name is free in ", TEX "R", ". Let ", TEX "f_1,\\ldots,f_m", " be the leading monomials of the nonzero supplied generators in the input ring. The normalized Rees algebra is the integral closure of ", TEX "R[f_1t,\\ldots,f_mt]", " in ", TEX "R[t]", ". Its degree-zero part is ", TEX "R", " and its degree-one part gives the integral closure of the monomial ideal times ", TEX "t", ".",
     EXAMPLE lines ///
          R=ZZ/37[x,y];
          I=ideal(x^3, x^2*y, y^3, x*y^2);
          (intCl,normRees)=intclMonIdeal I;
          intCl
      normRees
     ///,
   TEST ///
   R=ZZ/37[x_1..x_6,t];
   l={
{1, 1, 1, 0, 0, 0},
{1, 1, 0, 1, 0, 0},
{1, 0, 1, 0, 1, 0},
{1, 0, 0, 1, 0, 1},
{1, 0, 0, 0, 1, 1},
{0, 1, 1, 0, 0, 1},
{0, 1, 0, 1, 1, 0},
{0, 1, 0, 0, 1, 1},
{0, 0, 1, 1, 1, 0},
{0, 0, 1, 1, 0, 1}};
  I=ideal(for i in l list R_i); --rees
   (i,n)=intclMonIdeal(I,t);
    assert(set(flatten \ exponents \ first entries gens i)===set{
 {1, 1, 1, 0, 0, 0,0},
 {0, 1, 1, 0, 0, 1,0},
 {1, 0, 1, 0, 1, 0,0},
 {1, 0, 0, 0, 1, 1,0},
 {0, 1, 0, 0, 1, 1,0},
 {1, 1, 0, 1, 0, 0,0},
 {1, 0, 0, 1, 0, 1,0},
 {0, 0, 1, 1, 0, 1,0},
 {0, 1, 0, 1, 1, 0,0},
 {0, 0, 1, 1, 1, 0,0}})
 assert(set(flatten \ exponents \ gens n)===set{
 {1, 0, 0, 0, 0, 0, 0},
 {0, 1, 0, 0, 0, 0, 0},
 {0, 0, 1, 0, 0, 0, 0},
 {1, 1, 1, 0, 0, 0, 1},
 {0, 0, 0, 0, 0, 1, 0},
 {0, 1, 1, 0, 0, 1, 1},
 {0, 0, 0, 0, 1, 0, 0},
 {1, 0, 1, 0, 1, 0, 1},
 {1, 0, 0, 0, 1, 1, 1},
 {0, 1, 0, 0, 1, 1, 1},
 {0, 0, 0, 1, 0, 0, 0},
 {1, 1, 0, 1, 0, 0, 1},
 {1, 0, 0, 1, 0, 1, 1},
 {0, 0, 1, 1, 0, 1, 1},
 {0, 1, 0, 1, 1, 0, 1},
 {0, 0, 1, 1, 1, 0, 1},
 {1, 1, 1, 1, 1, 1, 2}})

   ///
     }

document {
     Key => {(intclMonIdeal,Ideal,RingElement),},
     Headline => "normalization of Rees algebra",
     Usage => "intclMonIdeal(I,t)",
     Inputs => {
         Ideal => "an ideal whose supplied generators determine a monomial ideal by their leading monomials",
         RingElement => "a variable of the input ring absent from every supplied generator"},
     Outputs => {
	      Ideal => "the integral closure of the monomial ideal, extended to the output polynomial ring",
	      MonomialSubalgebra => "the normalization of the Rees algebra of the monomial ideal"},
     PARA{}, "The base ring ", TEX "R", " is generated by all variables of the input ring except the chosen Rees variable ", TEX "t", ". Both outputs belong to the original ambient polynomial ring ", TEX "R[t]", ". Let ", TEX "f_1,\\ldots,f_m", " be the leading monomials of the nonzero supplied generators in the input ring. The normalized Rees algebra is the integral closure of ", TEX "R[f_1t,\\ldots,f_mt]", " in ", TEX "R[t]", ". Its degree-zero part is ", TEX "R", " and its degree-one part gives the integral closure of the monomial ideal times ", TEX "t", ".",
     EXAMPLE  lines ///
      R=ZZ/37[x,y,t];
      I=ideal(x^3, x^2*y, y^3, x*y^2);
      (intCl,normRees)=intclMonIdeal(I,t);
      intCl
      normRees
   ///,
}

document {
     Key => { [(intclMonIdeal,Ideal),allComputations],[(intclMonIdeal,Ideal),grading]},
     Headline => "normalization of Rees algebra",
     Usage => "intclMonIdeal I",
     Inputs => {Ideal => "an ideal whose supplied generators determine a monomial ideal by their leading monomials",},
     Outputs => {
	      Ideal => "the integral closure of the monomial ideal, extended to the output polynomial ring",
	      MonomialSubalgebra => "the normalization of the Rees algebra of the monomial ideal"},
     PARA{}, "Let ", TEX "R", " be the input ring. The function creates an ambient polynomial ring ", TEX "R[t]", " for both outputs, appending a variable whose name is free in ", TEX "R", ". Let ", TEX "f_1,\\ldots,f_m", " be the leading monomials of the nonzero supplied generators in the input ring. The normalized Rees algebra is the integral closure of ", TEX "R[f_1t,\\ldots,f_mt]", " in ", TEX "R[t]", ". Its degree-zero part is ", TEX "R", " and its degree-one part gives the integral closure of the monomial ideal times ", TEX "t", ".",
     PARA{}, "Set ", TO allComputations, " to store additional output in the subalgebra's cached cone. The option ", TO grading, " takes the weights of the base variables in order followed by the Rees weight.",
     EXAMPLE lines ///
          R=ZZ/37[x,y];
          I=ideal(x^3, x^2*y, y^3, x*y^2);
          (intCl,normRees)=intclMonIdeal(allComputations=>true,I)
           normRees.cache#"cone"
     ///,
}

document {
     Key => {[(intclMonIdeal,Ideal,RingElement),allComputations],
            [(intclMonIdeal,Ideal,RingElement),grading]},
     Headline => "normalization of Rees algebra",
     Usage => "intclMonIdeal(I,t)",
     Inputs => {Ideal => "an ideal whose supplied generators determine a monomial ideal by their leading monomials",
                RingElement => "a variable of the input ring absent from every supplied generator"},
     Outputs => {
	      Ideal => "the integral closure of the monomial ideal, extended to the output polynomial ring",
	      MonomialSubalgebra => "the normalization of the Rees algebra of the monomial ideal"},
     PARA{}, "The base ring ", TEX "R", " is generated by all variables of the input ring except the chosen Rees variable ", TEX "t", ". Both outputs belong to the original ambient polynomial ring ", TEX "R[t]", ". Let ", TEX "f_1,\\ldots,f_m", " be the leading monomials of the nonzero supplied generators in the input ring. The normalized Rees algebra is the integral closure of ", TEX "R[f_1t,\\ldots,f_mt]", " in ", TEX "R[t]", ". Its degree-zero part is ", TEX "R", " and its degree-one part gives the integral closure of the monomial ideal times ", TEX "t", ".",
     PARA{}, "Set ", TO allComputations, " to store additional output in the subalgebra's cached cone. The option ", TO grading, " takes the weights of the base variables in order followed by the Rees weight.",
     EXAMPLE lines ///
          R = (ZZ/37)[x,t,y];
          I = ideal(x^2, y^2);
          (J, S) = intclMonIdeal(I, t, allComputations => true, grading => {2,3,1});
          (ring S === R, J == ideal(x^2, x*y, y^2))
          gens S
          S.cache#"cone"#"inv"#"grading"
     ///,
}

document {
     Key => { torusInvariants, (torusInvariants, Matrix,Ring),
              [(torusInvariants,Matrix,Ring),allComputations],
              [(torusInvariants,Matrix,Ring),grading]
            },
     Headline => "ring of invariants of torus action",
     Usage => "torusInvariants(T,R)",
     Inputs => {
                Matrix=> {"matrix ", TEX "(a_{ij})", " of the action"},
                Ring => " the ring on which the action takes place"
     },
     Outputs => {
                 MonomialSubalgebra => {"the ring of invariants ",TEX "R^T"}
     },
     PARA{}," Let ", TEX "T=(K^*)^r"," be the ", TEX "r","-dimensional torus acting on the polynomial ring ",TEX "R=K[X_1,\\ldots,X_n]"," diagonally. Such an action can be described as follows: there are integers ",TEX "a_{ij}, i=1,\\ldots,r, j=1,\\ldots,n",", such that ",TEX "(\\lambda_1,\\ldots,\\lambda_r)\\in T"," acts by the substitution ",BR{},BR{}, TEX "X_j\\mapsto \\lambda_1^{a_{1j}}*\\ldots*\\lambda_r^{a_{rj}}X_j,", "    ", TEX "j=1,\\ldots,n.", BR{},BR{},"The function takes the matrix ", TEX "(a_{ij})", " as input and computes the ring of invariants ",TEX "R^T=\\{f\\in R: \\lambda f=f", " for all ", TEX "\\lambda \\in T\\}",".",
PARA{},"This method can be used with the options ", TO allComputations, " and ", TO grading , ".",
     EXAMPLE lines ///
          R=QQ[x,y,z,w];
          T=matrix({{-1,-1,2,0},{1,1,-2,-1}});
          torusInvariants(T,R)
     ///,
     PARA{}, "A zero-row matrix with one column per variable specifies a trivial action. The invariant subalgebra then contains every variable. If only constants are invariant, its generator list is empty and its ambient ring is the input ring.",
     PARA{}, "For a field with ", TEX "q", " elements, the multiplicative group is cyclic of order ", TEX "q-1", ". A monomial is invariant exactly when its weight in every row is divisible by ", TEX "q-1", ". Over an infinite field each weight must be zero.",
     EXAMPLE lines ///
          R=(ZZ/3)[x,y];
          torusInvariants(matrix {{1,-1}}, R)
     ///,
     SeeAlso => {finiteDiagInvariants, diagInvariants},
     }

document {
     Key => { diagInvariants, (diagInvariants,Matrix,Matrix,Ring),
              [(diagInvariants,Matrix,Matrix,Ring),allComputations],
              [(diagInvariants,Matrix,Matrix,Ring),grading]},
     Headline => "ring of invariants of a diagonalizable group action",
     Usage => "diagInvariants(T,U,R)",
     Inputs => {
                Matrix =>"whose rows are the values of the indeterminates under the torus action",
                Matrix=> "whose rows are the values of the indeterminates under action of the finite group",
                Ring => " the basering"
},
     Outputs => {
                 MonomialSubalgebra => {"the ring of invariants"}},
     PARA{}, "This function computes the ring of invariants of a diagonalizable group ", TEX "D = T\\times G", " where T is a torus and G is a finite abelian group, both acting diagonally on the polynomial ring ", TEX "K[X_1,\\ldots,X_n]",". Each torus row has one column per variable. Each finite-group row has one additional column for its modulus. A factor with no rows acts trivially when its matrix retains this column count. If both matrices have no rows, the invariant ring is the ambient polynomial ring.",
     PARA{}, "The torus acts through its points over the coefficient field. Over a field with ", TEX "q",
     " elements, the rows of the torus weight matrix impose congruences modulo ", TEX "q-1",
     ". Each row of the finite group matrix imposes a congruence with its specified modulus. See ", TO torusInvariants, " or ", TO finiteDiagInvariants, " for more detail. The output is the monomial subalgebra of invariants.",
PARA{},"This method can be used with the options ", TO allComputations, " and ", TO grading , ".",
     EXAMPLE lines ///
          R=QQ[x,y,z,w];
          T=matrix({{-1,-1,2,0},{1,1,-2,-1}});
          U=matrix{{1,1,1,1,5},{1,0,2,0,7}}
          diagInvariants(T,U,R)
    ///,
    SeeAlso => {torusInvariants, finiteDiagInvariants},
}

document {
     Key => { finiteDiagInvariants, (finiteDiagInvariants,Matrix,Ring),
              [(finiteDiagInvariants,Matrix,Ring),allComputations],
              [(finiteDiagInvariants,Matrix,Ring),grading],},
     Headline => "ring of invariants of a finite group action",
     Usage => "finiteDiagInvariants(U,R)",
     Inputs => {
                Matrix=> "whose rows are the values of the indeterminates under the action of a finite group",
                Ring => " the basering"
},
     Outputs => {
                 MonomialSubalgebra => {"the ring of invariants"}},
     PARA{}, "This function computes the ring of invariants of a finite abelian group G acting diagonally on the surrounding polynomial ring ", TEX "K[X_1,\\ldots,X_n]",". The group is the direct product of cyclic groups generated by finitely many elements ", TEX "g_1,\\ldots,g_w",". The element ", TEX "g_i", " acts on the indeterminate ", TEX "X_j", " by ", TEX "g_i(X_j)= \\lambda_i^{u_{ij}}X_j", "where ", TEX "\\lambda_i", " is a primitive root of unity of order equal to ord(",TEX "g_i","). The ring of invariants is generated by all monomials satisfying the system ",
TEX "u_{i1}a_1+...+u_{in} a_n \\equiv \\ 0 mod ord(g_i),  i=1,\\ldots,w", ".
The input to the function is the ", TEX "w\\times (n+1)", " matrix U with rows ", TEX "u_{i1} \\ldots u_{in} ord(g_i), i=1,\\ldots,w", ".
The output is the monomial subalgebra of invariants ", TEX "R^G=\\{f\\in R : g_i f= f ", " for all ", TEX "i=1,\\ldots,w\\}",".",
PARA{}, "A trivial action may be specified by a matrix with zero rows and ", TEX "n+1", " columns. Its invariant ring is the entire polynomial ring.",
PARA{},"This method can be used with the options ", TO allComputations, " and ", TO grading , ".",
EXAMPLE lines ///
 R=QQ[x,y,z,w];

         U=matrix{{1,1,1,1,5},{1,0,2,0,7}}
          finiteDiagInvariants(U,R)
///,
SeeAlso => {diagInvariants, torusInvariants}
}

document {
     Key => { intersectionValRings, (intersectionValRings,Matrix,Ring),
              [(intersectionValRings,Matrix,Ring),grading],
              [(intersectionValRings,Matrix,Ring),allComputations]},
     Headline => "intersection of ring of valuations",
     Usage => "intersectionValRings(v,r)",
     Inputs => {
                Matrix=> "rows are the values of the indeterminates",
                Ring => " the basering"},
     Outputs => {
                 MonomialSubalgebra => {"the subalgebra consisting of the elements with valuation ",TEX "\\geq 0", " for all given valuations"}},
     PARA{},{"A discrete monomial valuation ", TEX "v"," on ", TEX "R=K[X_1,\\ldots,X_n]"," is determined by the values ", TEX "v(X_j)"," of the indeterminates. This function computes the subalgebra ", TEX "S=\\{f\\in R: v_i(f)\\geq 0, i=1,\\ldots,r\\}"," that is the intersection of the valuation rings of the given valuations ", TEX "v_1, \\ldots,v_r", ", i.e. it consists of all elements of R that have a nonnegative value for all r valuations. It takes as input the matrix ", TEX "V=(v_i(X_j))"," whose rows correspond to the values of the indeterminates.",
     PARA{},"This method can be used with the options ", TO allComputations, " and ", TO grading , ".",},
     EXAMPLE lines ///
         R=QQ[x,y,z,w];
         V0=matrix({{0,1,2,3},{-1,1,2,1}});
         intersectionValRings(V0,R)
     ///,
     SeeAlso => {intersectionValRingIdeals}
     }

document {
     Key => { intersectionValRingIdeals, (intersectionValRingIdeals,Matrix,Ring),
              [(intersectionValRingIdeals,Matrix,Ring),grading],
              [(intersectionValRingIdeals,Matrix,Ring),allComputations]},
     Headline => "intersection of valuation ideals",
     Usage => "intersectionValRingIdeals(v,r)",
     Inputs => {
                Matrix=> {"values of the indeterminates, the last column contains the lower bounds ", TT "w_i"},
                Ring => " the basering"
     },
     Outputs => {HashTable => "the subalgebra and the generators of the module over it"},
     PARA{}, "Let ", TEX "v_1,\\ldots,v_r", " be the monomial valuations given by the rows, with lower bounds ", TEX "w_1,\\ldots,w_r", ". The key ", TT "subalgebra", " holds the algebra ", TEX "S", " of polynomials with nonnegative value for every valuation. The key ", TT "module generators", " holds monomials that generate over ", TEX "S", " all polynomials satisfying ", TEX "v_i(f)\\geq w_i", " for every ", TEX "i", ". When all bounds are nonnegative, this module is an ideal of ", TEX "S", ".",
     PARA{}, "The subalgebra can be the coefficient ring, represented by an empty generator list in the given polynomial ring. The zero module has an empty list of module generators. The cone used by ", TO allComputations, " and ", TO grading, " is cached on the subalgebra.",
     EXAMPLE lines ///
           R=QQ[x,y,z,w];
           V=matrix({{0,1,2,3,4},{-1,1,2,1,3}});
           intersectionValRingIdeals(V,R)
     ///,
     SeeAlso=> {intersectionValRings}
     }

end--

restart
uninstallAllPackages()
check "Normaliz"
installPackage "Normaliz"

restart
errorDepth=2
needsPackage "Normaliz"
R=ZZ/37[x,y,z,w];
I=ideal(x*z-y^2, x*w-y*z);
normalToricRing(I,t)
