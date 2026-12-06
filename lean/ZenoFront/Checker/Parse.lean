/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Checker.CheckerV2
public import ZenoFront.Checker.CheckerCentral
public import ZenoFront.Checker.CheckerGraph

/-!
# Parser for certificate formats v1, v2 and v3 (untrusted)

Reads the text format of `doc/certificate-format.md` into a `Cert` (v1), a `Cert2` (v2) or a
`GraphCert` (v3, a front on a flight graph), mirroring `readCertificate` in
`src/zeno/certificate.cpp` and `readGraphCertificate` in `src/zeno/graph.cpp`: blank lines and
lines starting with `#` are ignored, tokens are separated by white space, numbers are
non-negative integers written with decimal digits only (no sign, no `_`), plans, planes and gaps
are listed in order, and nothing may follow `end`. An assumption other than `S`, `A1`, `A1|AD`,
`A1-NS`, `T+AL`, `T` and `H` is rejected.

A v3 certificate is read with the limits of the C++ reader: no number above `2^36`, and `n`, `t`
and `p` at most `100000`; the prices of its trees may name any pair of locations (a flight of a
graph may join the hubs, or a location to itself). The tests of its header (`p ≥ 1`, the
locations of the flights, no ordered pair twice) are the checker's (`GraphCert.headerOK`).

The parser is **not** part of the verified statement: `Cert.check_sound` is about the `Cert`
value. A wrong parser could make the checker verify a different front than the file's. It is
kept small and only translates numbers and indices (`1`-based in the file, `0`-based in Lean).
-/

@[expose] public section

namespace ZenoFront

namespace Parse

/-- The parser's state: the remaining lines, each with its line number and tokens. -/
abbrev ParseM := StateT (List (ℕ × List String)) (Except String)

/-- Split a text into numbered lines of tokens, dropping blank lines and comments. -/
def tokenize (text : String) : List (ℕ × List String) :=
  let lines := text.splitOn "\n"
  let numbered := lines.zipIdx.map fun (line, i) =>
    (i + 1, ((line.split Char.isWhitespace).toList.map toString).filter fun w => !w.isEmpty)
  numbered.filter fun (_, toks) => match toks with
    | [] => false
    | tok :: _ => !tok.startsWith "#"

/-- The next line, checking its keyword (unless empty) and its number of tokens (if given). -/
def nextLine (keyword : String) (arity : Option ℕ) : ParseM (ℕ × List String) := do
  match ← get with
  | [] => throw s!"certificate: unexpected end of file, expected '{keyword}'"
  | (num, toks) :: rest =>
    set rest
    if keyword != "" && toks.head? != some keyword then
      throw s!"certificate, line {num}: expected '{keyword}', found '{toks.headD ""}'"
    if let some a := arity then
      if toks.length != a then
        throw s!"certificate, line {num}: expected {a} tokens"
    return (num, toks)

/-- A non-empty list of decimal digits `0`–`9`. `String.toNat?` also accepts `_` between digits
(`0_5`), which the reader of `src/zeno/certificate.cpp` rejects. -/
def isDigits (cs : List Char) : Bool := !cs.isEmpty && cs.all Char.isDigit

/-- A non-negative integer: decimal digits only, no sign and no separator. -/
def number (num : ℕ) (tok : String) : ParseM ℕ :=
  match (if isDigits tok.toList then tok.toNat? else none) with
  | some v => pure v
  | none => throw s!"certificate, line {num}: expected a non-negative integer, found '{tok}'"

/-- A list of `k` numbers following a keyword. -/
def numbers (keyword : String) (k : ℕ) : ParseM (Array ℕ) := do
  let (num, toks) ← nextLine keyword (some (k + 1))
  let vals ← (toks.drop 1).mapM (number num)
  return vals.toArray

/-- A location: `0` is `C_I`, `1..n` the central cities, `n + 1` is `C_G`. -/
def location (n : ℕ) (num v : ℕ) : ParseM (Loc n) :=
  if h0 : v = 0 then pure .ci
  else if h : v ≤ n then pure (.city ⟨v - 1, by omega⟩)
  else if v = n + 1 then pure .cg
  else throw s!"certificate, line {num}: unknown location {v}"

/-- A passenger: `0` is none, `1..t` a passenger. -/
def passenger (t : ℕ) (num v : ℕ) : ParseM (Option (Fin t)) :=
  if h0 : v = 0 then pure none
  else if h : v ≤ t then pure (some ⟨v - 1, by omega⟩)
  else throw s!"certificate, line {num}: unknown passenger {v}"

/-- One leg: `from to depart arrive passenger`. -/
def leg (n t : ℕ) : ParseM (Leg n t) := do
  let (num, toks) ← nextLine "" (some 5)
  let v ← toks.mapM (number num)
  match v with
  | [src, dst, dep, arr, pax] =>
    return ⟨← location n num src, ← location n num dst, dep, arr, ← passenger t num pax⟩
  | _ => throw s!"certificate, line {num}: expected 5 numbers"

/-- One plane: `plane k m` and its `m` legs. -/
def plane (n t : ℕ) (k : ℕ) : ParseM (List (Leg n t)) := do
  let (num, toks) ← nextLine "plane" (some 3)
  if (← number num (toks.getD 1 "")) != k + 1 then
    throw s!"certificate, line {num}: planes must be listed in order"
  let m ← number num (toks.getD 2 "")
  (List.range m).mapM fun _ => leg n t

/-- One plan: `plan i p` and its `p` planes. -/
def plan (n t p : ℕ) (i : ℕ) : ParseM (Plan n t p) := do
  let (num, toks) ← nextLine "plan" (some 3)
  if (← number num (toks.getD 1 "")) != i + 1 then
    throw s!"certificate, line {num}: plans must be listed in order"
  let planes ← number num (toks.getD 2 "")
  if planes != p then
    throw s!"certificate, line {num}: plan {i + 1} has {planes} planes, the instance {p}"
  let legs ← (List.range p).mapM (plane n t)
  let arr := legs.toArray
  return fun k => arr.getD k.val []

/-- One gap: `i relaxed` or `i forest`. -/
def gap (i : ℕ) : ParseM GapKind := do
  let (num, toks) ← nextLine "" (some 2)
  if (← number num (toks.getD 0 "")) != i + 1 then
    throw s!"certificate, line {num}: lower bounds must be listed in order"
  match toks.getD 1 "" with
  | "relaxed" => return .relaxed
  | "forest" => return .forest
  | other => throw s!"certificate, line {num}: unknown lower bound '{other}'"

/-- A signed integer (a Lagrangian multiplier): decimal digits, after an optional `-`. -/
def signedNumber (num : ℕ) (tok : String) : ParseM ℤ :=
  let digits := match tok.toList with
    | '-' :: cs => cs
    | cs => cs
  match (if isDigits digits then tok.toInt? else none) with
  | some v => pure v
  | none => throw s!"certificate, line {num}: expected an integer, found '{tok}'"

/-- The prices of a `price` kind (or of `price-central`, when `central`) from `toks`:
`<level> <q> <k>` and `k` triples `<from> <to> <price>`, locations `0` (`C_I`), `1..n` (the
cities) and `n + 1` (`C_G`); a pair of hubs is not a flight, and a flight has at most one price.
As the C++ reader. -/
def priceKind (central : Bool) (n num : ℕ) (toks : List String) : ParseM Kind2 := do
  let vals ← toks.mapM (number num)
  match vals with
  | level :: q :: k :: rest =>
    if rest.length != 3 * k then
      throw s!"certificate, line {num}: a price bound lists '<level> <q> <k>' and k prices \
        '<from> <to> <price>'"
    let rec triples : List ℕ → List (ℕ × ℕ × ℕ)
      | a :: b :: m :: more => (a, b, m) :: triples more
      | _ => []
    let prices := triples rest
    for (a, b, _) in prices do
      if a > n + 1 || b > n + 1 then
        throw s!"certificate, line {num}: unknown location in a price"
      if (a == 0 || a == n + 1) && (b == 0 || b == n + 1) then
        throw s!"certificate, line {num}: a price names {a} {b}, which is not a flight"
    let pairs := prices.map fun (a, b, _) => (a, b)
    if !pairs.Nodup then
      throw s!"certificate, line {num}: a flight has two prices"
    return if central then .priceCentral level q prices else .price level q prices
  | _ => throw s!"certificate, line {num}: a price bound lists '<level> <q> <k>' and k prices"

/-- The first `k` items of a list of tokens and the rest; an error if there are fewer. -/
def takeToks (num k : ℕ) (toks : List String) : ParseM (List String × List String) :=
  if toks.length < k then throw s!"certificate, line {num}: a split bound ends too early"
  else pure (toks.take k, toks.drop k)

/-- A leaf from `toks` (after its keyword), and the tokens after it: `<q> <m>`, `m` pairs
`<city> <charge>` (cities `1..n`, each at most once), for an `fleaf` (`flight`) `<f>` and `f`
triples `<from> <to> <charge>` (locations `0..n+1`, each flight at most once), then `<k>` and `k`
triples `<from> <to> <price>`. As the C++ reader. -/
def leafToks (n num : ℕ) (anyPair flight : Bool) (rest : List String) :
    ParseM (SplitTree × List String) := do
  let (hd, rest) ← takeToks num 2 rest
  let q ← number num (hd.getD 0 "")
  let m ← number num (hd.getD 1 "")
  let (chToks, rest) ← takeToks num (2 * m) rest
  let rec pairs : List String → ParseM (List (ℕ × ℤ))
    | a :: b :: more => do
      let x ← number num a
      if x < 1 || x > n then
        throw s!"certificate, line {num}: a charge names city {x}, not one of 1..{n}"
      return (x - 1, ← signedNumber num b) :: (← pairs more)
    | _ => pure []
  let charges ← pairs chToks
  if !(charges.map fun e => e.1).Nodup then
    throw s!"certificate, line {num}: a city has two charges"
  let (fcharges, rest) ← if flight then do
      let (fTok, rest) ← takeToks num 1 rest
      let f ← number num (fTok.getD 0 "")
      let (fToks, rest) ← takeToks num (3 * f) rest
      let rec fTriples : List String → ParseM (List (ℕ × ℕ × ℤ))
        | a :: b :: v :: more => do
          let x ← number num a
          let y ← number num b
          if x > n + 1 || y > n + 1 then
            throw s!"certificate, line {num}: unknown location in a flight charge"
          return (x, y, ← signedNumber num v) :: (← fTriples more)
        | _ => pure []
      let fch ← fTriples fToks
      if !(fch.map fun (a, b, _) => (a, b)).Nodup then
        throw s!"certificate, line {num}: a flight has two charges"
      pure (fch, rest)
    else pure ([], rest)
  let (kTok, rest) ← takeToks num 1 rest
  let k ← number num (kTok.getD 0 "")
  let (prToks, rest) ← takeToks num (3 * k) rest
  let vals ← prToks.mapM (number num)
  let rec triples : List ℕ → List (ℕ × ℕ × ℕ)
    | a :: b :: m :: more => (a, b, m) :: triples more
    | _ => []
  let prices := triples vals
  for (a, b, _) in prices do
    if a > n + 1 || b > n + 1 then
      throw s!"certificate, line {num}: unknown location in a price"
    if !anyPair && (a == 0 || a == n + 1) && (b == 0 || b == n + 1) then
      throw s!"certificate, line {num}: a price names {a} {b}, which is not a flight"
  if !(prices.map fun (a, b, _) => (a, b)).Nodup then
    throw s!"certificate, line {num}: a flight has two prices"
  return (if flight then .fleaf q charges fcharges prices else .leaf q charges prices, rest)

/-- A tree of case splits from `toks`, and the tokens after it: a leaf (`leaf`, or `fleaf` with
charges on the flights, `leafToks`); `branch <city> <k>` and two trees, for the plans with at most
`k` landings in the city and for those with at least `k + 1`; or `fbranch <from> <to> <k>` and two
trees, the same on the number of flights from `from` to `to` (locations `0..n+1`). `fuel` bounds
the depth of the recursion; the caller gives the number of tokens. With `anyPair` (format v3) a
price may name any pair of locations; otherwise a pair of hubs is rejected. As the C++ reader. -/
def splitTree (n num : ℕ) (anyPair : Bool := false) :
    ℕ → List String → ParseM (SplitTree × List String)
  | 0, _ => throw s!"certificate, line {num}: a split bound ends too early"
  | fuel + 1, toks => do
    match toks with
    | "leaf" :: rest => leafToks n num anyPair false rest
    | "fleaf" :: rest => leafToks n num anyPair true rest
    | "branch" :: rest =>
      let (hd, rest) ← takeToks num 2 rest
      let x ← number num (hd.getD 0 "")
      if x < 1 || x > n then
        throw s!"certificate, line {num}: a branch names city {x}, not one of 1..{n}"
      let k ← number num (hd.getD 1 "")
      let (low, rest) ← splitTree n num anyPair fuel rest
      let (high, rest) ← splitTree n num anyPair fuel rest
      return (.branch (x - 1) k low high, rest)
    | "fbranch" :: rest =>
      let (hd, rest) ← takeToks num 3 rest
      let a ← number num (hd.getD 0 "")
      let b ← number num (hd.getD 1 "")
      for x in [a, b] do
        if x > n + 1 then
          throw s!"certificate, line {num}: a flight split names location {x}, not one of \
            0..{n + 1}"
      let k ← number num (hd.getD 2 "")
      let (low, rest) ← splitTree n num anyPair fuel rest
      let (high, rest) ← splitTree n num anyPair fuel rest
      return (.fbranch a b k low high, rest)
    | [] => throw s!"certificate, line {num}: a split bound ends too early"
    | _ => throw s!"certificate, line {num}: a split bound is made of 'leaf', 'branch', 'fleaf' \
      and 'fbranch'"

/-- The kind `split` from `toks`: `<level>` and one tree. -/
def splitKind (n num : ℕ) (toks : List String) : ParseM Kind2 := do
  match toks with
  | lvl :: rest =>
    let level ← number num lvl
    let (tree, after) ← splitTree n num false (rest.length + 1) rest
    if !after.isEmpty then
      throw s!"certificate, line {num}: unexpected values after a split bound"
    return .split level tree
  | [] => throw s!"certificate, line {num}: a split bound lists '<level>' and a tree"

/-- A v2 kind without multipliers. -/
def kind2 (num : ℕ) : String → ParseM Kind2
  | "closed" => pure .closed
  | "relaxed" => pure .relaxed
  | "forest" => pure .forest
  | "roles" => pure .roles
  | "balanced" => pure .balanced
  | "search" => pure .search
  | "work" => pure .work
  | "odd" => pure .odd
  | other => throw s!"certificate, line {num}: unknown bound '{other}'"

/-- One v2 gap: `i <kind>`, `i lagrangian mu_1 … mu_n`, `i price <level> <q> <k> …`,
`i price-central <level> <q> <k> …`, or `i split <level> <tree>`. -/
def gap2 (n : ℕ) (i : ℕ) : ParseM Kind2 := do
  let (num, toks) ← nextLine "" none
  if toks.length < 2 then
    throw s!"certificate, line {num}: lower bounds must be listed as '<gap> <kind>'"
  if (← number num (toks.getD 0 "")) != i + 1 then
    throw s!"certificate, line {num}: lower bounds must be listed in order"
  match toks.getD 1 "" with
  | "lagrangian" =>
    if toks.length != n + 2 then
      throw s!"certificate, line {num}: a lagrangian bound lists one multiplier per city"
    return .lagrangian (← (toks.drop 2).mapM (signedNumber num))
  | "price" => priceKind false n num (toks.drop 2)
  | "price-central" => priceKind true n num (toks.drop 2)
  | "split" => splitKind n num (toks.drop 2)
  | name =>
    if toks.length != 2 then
      throw s!"certificate, line {num}: unexpected values after '{name}'"
    match ← kind2 num name with
    | .closed => throw s!"certificate, line {num}: unknown lower bound 'closed'"
    | .work => throw s!"certificate, line {num}: unknown lower bound 'work'"
    | k => return k

/-- A parsed certificate of any version; `v2c` is a version 2 certificate that lists central
flights (a `central` block), `v3` a certificate of a front on a flight graph. -/
inductive AnyCert where
  | v1 (C : Cert)
  | v2 (C : Cert2)
  | v2c (K : CentralCert)
  | v3 (K : GraphCert)

/-- A city `1..n` of a `central` entry. -/
def city (n : ℕ) (num v : ℕ) : ParseM (Fin n) :=
  if h : 1 ≤ v ∧ v ≤ n then pure ⟨v - 1, by omega⟩
  else throw s!"certificate, line {num}: a central flight names city {v}, not one of 1..{n}"

/-- The optional block `central k` and its `k ≥ 1` lines `i j duration`, after the line `c`: the
flights between central cities that the plans use. Nothing is consumed if the next line is not
`central`. -/
def centralBlock (n : ℕ) : ParseM (List (Fin n × Fin n × ℕ)) := do
  match ← get with
  | (_, "central" :: _) :: _ =>
    let (num, toks) ← nextLine "central" (some 2)
    let k ← number num (toks.getD 1 "")
    if k = 0 then
      throw s!"certificate, line {num}: a central block lists at least one flight"
    (List.range k).mapM fun _ => do
      let (num, toks) ← nextLine "" (some 3)
      let v ← toks.mapM (number num)
      match v with
      | [i, j, δ] => return (← city n num i, ← city n num j, δ)
      | _ => throw s!"certificate, line {num}: expected 3 numbers"
  | _ => return []

/-- The assumptions a certificate may list (`doc/certificate-format.md`). -/
def knownAssumptions : List String := ["S", "A1", "A1|AD", "A1-NS", "T+AL", "T", "H"]

/-- The largest number a v3 certificate may hold (the limit of the C++ reader). -/
def maxValue3 : ℕ := 2 ^ 36

/-- Every number of a v3 certificate (a token of digits, after an optional `-`) is at most
`2 ^ 36`, as the C++ reader requires. -/
def valuesInRange : ParseM Unit := do
  for (num, toks) in ← get do
    for tok in toks do
      let digits := match tok.toList with
        | '-' :: cs => cs
        | cs => cs
      if isDigits digits then
        if (String.ofList digits).toNat! > maxValue3 then
          throw s!"certificate, line {num}: value {tok} exceeds the limit 2^36 of this reader"

/-- A tree on the rest of a line, after its first `skip` tokens: the whole line. -/
def wholeTree (n num skip : ℕ) (toks : List String) : ParseM SplitTree := do
  let rest := toks.drop skip
  if rest.isEmpty then throw s!"certificate, line {num}: a bound lists a tree"
  let (tree, after) ← splitTree n num true (rest.length + 1) rest
  if !after.isEmpty then
    throw s!"certificate, line {num}: unexpected values after a tree"
  return tree

/-- A version 3 certificate, after its first line: `graph n t p`, the line `c`, `flights k` and
`k` lines `from to duration`, `front r` and `r` points, `r` plans, `fastest <tree>`,
`lower-bounds g` and `g` lines `i <tree>`, `floor <tree>`, `end`. -/
def graphCert : ParseM GraphCert := do
  valuesInRange
  let (num, head) ← nextLine "graph" (some 4)
  let n ← number num (head.getD 1 "")
  let t ← number num (head.getD 2 "")
  let p ← number num (head.getD 3 "")
  if n > 100000 || t > 100000 || p > 100000 then
    throw s!"certificate, line {num}: n, t and p are limited to 100000 by this reader"
  let c ← numbers "c" n
  let (num, fh) ← nextLine "flights" (some 2)
  let k ← number num (fh.getD 1 "")
  let flights ← (List.range k).mapM fun _ => do
    let (num, toks) ← nextLine "" (some 3)
    let v ← toks.mapM (number num)
    match v with
    | [a, b, δ] => return (a, b, δ)
    | _ => throw s!"certificate, line {num}: expected 3 numbers"
  let (num, frontHead) ← nextLine "front" (some 2)
  let r ← number num (frontHead.getD 1 "")
  let front ← (List.range r).mapM fun _ => do
    let (num, toks) ← nextLine "" (some 2)
    return (← number num (toks.getD 0 ""), ← number num (toks.getD 1 ""))
  let plans ← (List.range r).mapM (plan n t p)
  let (num, toks) ← nextLine "fastest" none
  let fastest ← wholeTree n num 1 toks
  let (num, gapHead) ← nextLine "lower-bounds" (some 2)
  let g ← number num (gapHead.getD 1 "")
  let gaps ← (List.range g).mapM fun i => do
    let (num, toks) ← nextLine "" none
    if (← number num (toks.getD 0 "")) != i + 1 then
      throw s!"certificate, line {num}: lower bounds must be listed in order"
    wholeTree n num 1 toks
  let (num, toks) ← nextLine "floor" none
  let floor ← wholeTree n num 1 toks
  let _ ← nextLine "end" (some 1)
  if !(← get).isEmpty then throw "certificate: content after 'end'"
  return { n, t, p, flights
           c := fun i => c.getD i.val 0
           front, plans, fastest, gaps, floor }

/-- A whole certificate. -/
def anyCert : ParseM AnyCert := do
  let (num, header) ← nextLine "zeno-certificate" (some 2)
  let version := header.getD 1 ""
  if version == "3" then
    return .v3 (← graphCert)
  if version != "1" && version != "2" then
    throw s!"certificate, line {num}: unsupported version {version}"
  let (num, head) ← nextLine "instance" (some 4)
  let n ← number num (head.getD 1 "")
  let t ← number num (head.getD 2 "")
  let p ← number num (head.getD 3 "")
  let d ← numbers "d" n
  let dbar ← numbers "dbar" n
  let c ← numbers "c" n
  let central ← centralBlock n
  if version == "1" && !central.isEmpty then
    throw "certificate: a central block needs version 2"
  let (num, assume) ← nextLine "assume" none
  for a in assume.drop 1 do
    if !knownAssumptions.contains a then
      throw s!"certificate, line {num}: unknown assumption '{a}'"
  let (num, frontHead) ← nextLine "front" (some 2)
  let r ← number num (frontHead.getD 1 "")
  let front ← (List.range r).mapM fun _ => do
    let (num, toks) ← nextLine "" (some 2)
    return (← number num (toks.getD 0 ""), ← number num (toks.getD 1 ""))
  let fastest ← if version == "2" then do
      let (num, toks) ← nextLine "fastest" none
      if toks.length < 2 then throw s!"certificate, line {num}: expected 2 tokens"
      if toks.getD 1 "" == "price" then priceKind false n num (toks.drop 2)
      else if toks.getD 1 "" == "price-central" then priceKind true n num (toks.drop 2)
      else
        if toks.length != 2 then throw s!"certificate, line {num}: expected 2 tokens"
        match ← kind2 num (toks.getD 1 "") with
        | .forest => throw s!"certificate, line {num}: unknown fastest bound 'forest'"
        | k => pure k
    else pure .closed
  let plans ← (List.range r).mapM (plan n t p)
  let (num, gapHead) ← nextLine "lower-bounds" (some 2)
  let g ← number num (gapHead.getD 1 "")
  if version == "1" then
    let gaps ← (List.range g).mapM gap
    let _ ← nextLine "end" (some 1)
    if !(← get).isEmpty then throw "certificate: content after 'end'"
    return .v1 { n, t, p
                 d := fun i => d.getD i.val 0
                 dbar := fun i => dbar.getD i.val 0
                 c := fun i => c.getD i.val 0
                 assumptions := assume.drop 1
                 front, plans, gaps }
  else
    let gaps ← (List.range g).mapM (gap2 n)
    let _ ← nextLine "end" (some 1)
    if !(← get).isEmpty then throw "certificate: content after 'end'"
    let C : Cert2 := { n, t, p
                       d := fun i => d.getD i.val 0
                       dbar := fun i => dbar.getD i.val 0
                       c := fun i => c.getD i.val 0
                       assumptions := assume.drop 1
                       front, fastest, plans, gaps }
    if central.isEmpty then return .v2 C
    return .v2c ⟨C, central⟩

end Parse

/-- Parse a certificate of either version from its text. -/
def parseAnyCert (text : String) : Except String Parse.AnyCert :=
  (Parse.anyCert.run (Parse.tokenize text)).map Prod.fst

/-- Parse a version 1 certificate from its text. -/
def parseCert (text : String) : Except String Cert :=
  match parseAnyCert text with
  | .ok (.v1 C) => .ok C
  | .ok (.v2 _) => .error "certificate: version 2, expected version 1"
  | .ok (.v2c _) => .error "certificate: version 2, expected version 1"
  | .ok (.v3 _) => .error "certificate: version 3, expected version 1"
  | .error e => .error e

end ZenoFront
