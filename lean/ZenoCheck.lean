import ZenoFront.Parse
import ZenoFront.CheckerOnePlane

/-!
# `zeno-check`: the Lean checker for front certificates

`lake exe zeno-check FILE` parses a certificate (format v1 or v2), runs the verified checker
(`ZenoFront.Cert.check`, `ZenoFront.Cert2.check`, or `ZenoFront.Cert2.checkOdd` for the one-plane
certificates, whose bounds have the kind `odd`), and prints

* `accepted: …` (exit code 0) when the checker returns `true`. By
  `ZenoFront.Cert.check_sound_hub`, the listed points of a v1 certificate are then the exact
  Pareto front of the instance: for every table of central flight durations if all gaps are
  `relaxed`, and for every table satisfying the triangles through a hub otherwise, in particular
  (A1) (`Cert.check_sound`) and (AΔ) (`Cert.check_sound_ATri`). Those of a v2 certificate are
  the exact front of every feasible plan: for every table if the certificate lists none of
  `A1-NS`, `T+AL` and `T`, and for every table satisfying (A1-NS) if it lists `A1-NS`
  (`ZenoFront.Cert2.check_sound`, `ZenoFront.Cert2.check_sound_A1NS`); for every table satisfying
  the hub triangles (T) if it lists `T+AL`, in which case the checker has tested that the
  durations are aligned (`ZenoFront.Cert2.check_sound_aligned`); and for every table satisfying
  the hub triangles (T) if it lists `T` alone, the token of `fastest work` and of `price`
  (`ZenoFront.Cert2.check_sound_work`, `ZenoFront.Cert2.check_sound_price`). Those of a one-plane
  certificate are the exact front of every feasible plan for every table satisfying the hub
  triangles through `C_I` (H), the assumption `H` it lists; the checker has tested that there is
  one plane (`ZenoFront.Cert2.checkOdd_sound`);
* `rejected: <reason>` (exit code 1) when the certificate is malformed or an obligation fails.

Only the `accepted` verdict is backed by the theorem; the reasons are diagnostics recomputed
here, outside the verified function.
-/

open ZenoFront

/-- Print an element of `WithTop ℕ`. -/
def showBound (b : WithTop ℕ) : String :=
  match (b : Option ℕ) with
  | some v => toString v
  | none => "∞"

/-- Why a plan is rejected. -/
def planReason {n t p : ℕ} (d dbar c : Fin n → ℕ) (i : ℕ) (P : Plan n t p) (x : ℕ × ℕ) :
    Option String :=
  match (List.finRange p).find? (fun k => !planeOK d dbar (P k)) with
  | some k => some s!"plan {i + 1}: plane {k.val + 1} does not fly a route of hub–central \
      flights from C_I to C_G"
  | none =>
    match (List.finRange t).find? (fun π => !paxOK P π) with
    | some π => some s!"plan {i + 1}: passenger {π.val + 1} cannot follow its legs from C_I to C_G"
    | none =>
      if planCost c P != x.1 || planMakespan P != x.2 then
        some s!"plan {i + 1} has cost {planCost c P} and makespan {planMakespan P}, \
          not {x.1} and {x.2}"
      else none

/-- The failed obligations. -/
def reasons (C : Cert) : Array String := Id.run do
  let mut errs : Array String := #[]
  if !C.headerOK then
    errs := errs.push "the header needs 1 ≤ n, 1 ≤ p ≤ t, symmetric durations (d = dbar) and \
      assumption S"
  if C.front.isEmpty then
    errs := errs.push "the front is empty"
  if !strictlyMonotone C.front then
    errs := errs.push "the points are not strictly increasing in makespan and decreasing in cost"
  if C.plans.length != C.front.length || C.gaps.length + 1 != C.front.length then
    errs := errs.push "one plan per point and one lower bound per gap are required"
  for ((P, x), i) in (C.plans.zip C.front).zipIdx do
    if let some why := planReason C.d C.dbar C.c i P x then
      errs := errs.push why
  if !C.firstOK then
    errs := errs.push s!"the fastest point's makespan is not 2 * d_min * ceil(s / p) = \
      {2 * minOf C.d * ((C.s + C.p - 1) / C.p)}"
  if !C.lastOK then
    errs := errs.push s!"the cheapest point's cost is not s * c_min = {C.s * minOf C.c}"
  if errs.isEmpty then
    let scale := durationScale C.d
    let Tmax := (C.front.map fun x => (x.2 - 1) / 2 / scale).foldr max 0
    let dArr := Array.ofFn (n := C.n) fun i => C.d i / scale
    let dS : Fin C.n → ℕ := fun i => dArr.getD i 0
    let bound := C.boundWith scale Tmax dS (oneplaneTable dS C.c Tmax C.s)
    for (((x, y), g), i) in ((C.front.zip C.front.tail).zip C.gaps).zipIdx do
      match g with
      | .forest =>
        if !C.assumptions.contains "A1" then
          errs := errs.push s!"gap {i + 1} uses the forest bound, which needs assumption A1"
        else
          let b := bound .forest y.2
          if !decide ((x.1 : WithTop ℕ) ≤ b) then
            errs := errs.push s!"gap {i + 1}: the forest bound {showBound b} is below the cost \
              {x.1}"
      | .relaxed =>
        let b := bound .relaxed y.2
        if !decide ((x.1 : WithTop ℕ) ≤ b) then
          errs := errs.push s!"gap {i + 1}: the relaxed bound {showBound b} is below the cost {x.1}"
  return errs

/-- A crossed pair of cities, if any: `d x < d y` and `d̄ y < d̄ x`. -/
def crossedPair (C : Cert2) : Option (Fin C.n × Fin C.n) :=
  (List.finRange C.n).findSome? fun x =>
    ((List.finRange C.n).find? fun y => C.d x < C.d y && C.dbar y < C.dbar x).map fun y => (x, y)

/-- The failed obligations of a v2 certificate. -/
def reasons2 (C : Cert2) : Array String := Id.run do
  let mut errs : Array String := #[]
  if C.assumptions.contains "T+AL" && !C.aligned then
    errs := errs.push (match crossedPair C with
      | some (x, y) => s!"assumption T+AL listed for crossed durations: cities {x.val + 1} and \
          {y.val + 1} have d {C.d x} < {C.d y} and dbar {C.dbar x} > {C.dbar y}"
      | none => "assumption T+AL listed for crossed durations")
  else if !C.headerOK then
    errs := errs.push "the header needs 1 ≤ n, 1 ≤ p ≤ t, and assumption S only for symmetric \
      durations"
  if C.front.isEmpty then
    errs := errs.push "the front is empty"
  if !strictlyMonotone C.front then
    errs := errs.push "the points are not strictly increasing in makespan and decreasing in cost"
  if C.plans.length != C.front.length || C.gaps.length + 1 != C.front.length then
    errs := errs.push "one plan per point and one lower bound per gap are required"
  for ((P, x), i) in (C.plans.zip C.front).zipIdx do
    if let some why := planReason C.d C.dbar C.c i P x then
      errs := errs.push why
  if !C.lastOK then
    errs := errs.push s!"the cheapest point's cost is not s * c_min = {C.s * minOf C.c}"
  if errs.isEmpty then
    let scale := durationScale C.weight
    let Tmax := C.maxLevel scale
    let wArr := Array.ofFn (n := C.n) fun i => C.weight i / scale
    let wS : Fin C.n → ℕ := fun i => wArr.getD i 0
    let dArr := Array.ofFn (n := C.n) C.dR
    let dbArr := Array.ofFn (n := C.n) C.dbR
    let bound := C.boundWith scale Tmax (oneplaneTable wS C.c Tmax C.s)
      (C.rolesWith (fun i => dArr.getD i 0) (fun i => dbArr.getD i 0))
      (C.lagWith (fun i => dArr.getD i 0) (fun i => dbArr.getD i 0))
      (C.balWith (fun i => dArr.getD i 0) (fun i => dbArr.getD i 0))
      (C.searchWith (fun i => dArr.getD i 0) (fun i => dbArr.getD i 0))
    let sched := C.schedAssumed
    let needs := "needs assumption A1-NS or T+AL"
    if !C.fastestOK bound then
      errs := errs.push (match C.fastest with
        | .closed => "fastest point: the closed form needs symmetric durations and makespan \
            2 * d_min * ceil(s / p)"
        | .relaxed => "fastest point: the relaxed bound does not rule out faster plans"
        | .roles | .balanced => if sched then
              s!"fastest point: the {C.fastest.name} bound does not rule out faster plans"
            else s!"fastest point: the {C.fastest.name} bound {needs}"
        | .search => if !sched then s!"fastest point: the search bound {needs}"
            else "fastest point: the exhaustive search finds a faster schedule"
        | .work => if !C.triAssumed then "fastest point: the work bound needs assumption T or T+AL"
            else s!"fastest point: the work bound {workBound C.d C.dbar C.t C.p} is not the \
              fastest makespan {(C.front.head?.map (·.2)).getD 0}"
        | .price level q prices =>
          let first := (C.front.head?.map (·.2)).getD 0
          if !C.triAssumed then "fastest point: the price bound needs assumption T or T+AL"
          else if level + 1 != first then
            s!"fastest point: the price bound is at level {level}, not M_1 - 1 = {first - 1}"
          else if q = 0 then "fastest point: the price bound needs a denominator q ≥ 1"
          else if !(priceRun C.priceNet (fun _ => 0) q level (C.priceMu prices)).ok then
            "fastest point: the price bound does not verify (a walk or route inequality fails)"
          else "fastest point: the price bound does not rule out faster plans"
        | k => s!"fastest point: the {k.name} bound is not verified by the Lean checker")
    for (((x, y), g), i) in ((C.front.zip C.front.tail).zip C.gaps).zipIdx do
      match g with
      | .relaxed | .roles | .lagrangian _ | .balanced =>
        if g != .relaxed && !sched then
          errs := errs.push s!"gap {i + 1}: the {g.name} bound {needs}"
        else
          let b := bound g y.2
          if !decide ((x.1 : WithTop ℕ) ≤ b) then
            errs := errs.push s!"gap {i + 1}: the {g.name} bound {showBound b} is below the \
              cost {x.1}"
      | .search =>
        if !sched then errs := errs.push s!"gap {i + 1}: the search bound {needs}"
        else if !decide ((x.1 : WithTop ℕ) ≤ bound .search y.2) then
          errs := errs.push s!"gap {i + 1}: the exhaustive search finds a schedule cheaper than \
            {x.1} and faster than {y.2}"
      | .price level q prices =>
        if !C.triAssumed then
          errs := errs.push s!"gap {i + 1}: the price bound needs assumption T or T+AL"
        else if level + 1 != y.2 then
          errs := errs.push s!"gap {i + 1}: the price bound is at level {level}, not \
            M_(i+1) - 1 = {y.2 - 1}"
        else if q = 0 then
          errs := errs.push s!"gap {i + 1}: the price bound needs a denominator q ≥ 1"
        else if !(priceRun C.priceNet C.c q level (C.priceMu prices)).ok then
          errs := errs.push s!"gap {i + 1}: the price bound does not verify (a walk or route \
            inequality fails)"
        else
          let b := bound g y.2
          if !decide ((x.1 : WithTop ℕ) ≤ b) then
            errs := errs.push s!"gap {i + 1}: the price bound {showBound b} is below the cost {x.1}"
      | k => errs := errs.push s!"gap {i + 1}: the {k.name} bound is not verified by the Lean \
          checker"
  return errs

/-- Whether a v2 certificate uses the kind `odd`, the bound of the one-plane certificates. -/
def usesOdd (C : Cert2) : Bool := C.fastest == .odd || C.gaps.any (· == .odd)

/-- The failed obligations of a one-plane certificate (`Cert2.checkOdd`). -/
def reasonsOdd (C : Cert2) : Array String := Id.run do
  let mut errs : Array String := #[]
  if !C.headerOK then
    errs := errs.push "the header needs 1 ≤ n, 1 ≤ p ≤ t, assumption S only for symmetric \
      durations, and assumption T+AL only for aligned durations"
  if C.p != 1 then
    errs := errs.push s!"the odd bound needs one plane, and the certificate has {C.p}"
  if !C.hubAssumed then
    errs := errs.push "the odd bound needs assumption H"
  if C.front.isEmpty then
    errs := errs.push "the front is empty"
  if !strictlyMonotone C.front then
    errs := errs.push "the points are not strictly increasing in makespan and decreasing in cost"
  if C.plans.length != C.front.length || C.gaps.length + 1 != C.front.length then
    errs := errs.push "one plan per point and one lower bound per gap are required"
  for ((P, x), i) in (C.plans.zip C.front).zipIdx do
    if let some why := planReason C.d C.dbar C.c i P x then
      errs := errs.push why
  if !C.lastOK then
    errs := errs.push s!"the cheapest point's cost is not s * c_min = {C.s * minOf C.c}"
  if errs.isEmpty then
    let b := C.oddBound
    if !C.fastestOddOK b then
      errs := errs.push (if C.fastest != .odd then
          s!"fastest point: a certificate that uses the odd bound needs it for the fastest point \
            and for every gap, and its fastest bound is {C.fastest.name}"
        else "fastest point: the odd bound does not rule out faster plans")
    for (((x, y), g), i) in ((C.front.zip C.front.tail).zip C.gaps).zipIdx do
      if g != .odd then
        errs := errs.push s!"gap {i + 1}: a certificate that uses the odd bound needs it for the \
          fastest point and for every gap, and this gap's bound is {g.name}"
      else if !decide ((x.1 : WithTop ℕ) ≤ b y.2) then
        errs := errs.push s!"gap {i + 1}: the odd bound {showBound (b y.2)} is below the cost {x.1}"
  return errs

def main (args : List String) : IO UInt32 := do
  let [file] := args | do
    IO.eprintln "usage: zeno-check FILE"
    return 64
  let text ← IO.FS.readFile file
  match parseAnyCert text with
  | .error e =>
    IO.println s!"rejected: {e}"
    return 1
  | .ok (.v2 C) =>
    if usesOdd C then
      if C.checkOdd then
        IO.println s!"accepted: the {C.front.length} points are the Pareto front of all feasible \
          plans (version 2, one plane, fastest {C.fastest.name}, {C.gaps.length} odd gap(s): for every central \
          flight table satisfying the hub triangles through C_I (H); \
          ZenoFront.Cert2.checkOdd_sound)"
        return 0
      IO.println s!"rejected: {(reasonsOdd C).getD 0 "an obligation fails"}"
      return 1
    if C.check then
      let roles := (C.gaps.filter (· = .roles)).length
      let lag := (C.gaps.filter fun g => g.name == "lagrangian").length
      let bal := (C.gaps.filter (· = .balanced)).length
      let srch := (C.gaps.filter (· = .search)).length
      let a1ns := C.assumptions.contains "A1-NS"
      let al := C.assumptions.contains "T+AL"
      -- `T` alone: the hub triangles, which only `fastest work` uses.
      let tri := C.assumptions.contains "T" && !C.schedAssumed
      -- `T+AL`: the checker has tested that the durations are aligned (`Cert2.aligned`).
      let tables := if a1ns && al then "satisfying A1-NS, or the hub triangles (T) (T+AL: the \
            durations are aligned)"
        else if al then "satisfying the hub triangles (T) (T+AL: the durations are aligned)"
        else "satisfying A1-NS"
      let pr := (C.gaps.filter Kind2.isPrice).length
      let scope := if C.schedAssumed then
          if pr = 0 then
            s!"{roles} roles, {lag} lagrangian, {bal} balanced and {srch} search gap(s), the \
              others relaxed: for every central flight table {tables}"
          else
            s!"{roles} roles, {lag} lagrangian, {bal} balanced, {srch} search and {pr} price \
              gap(s), the others relaxed: for every central flight table {tables}"
        else if tri then
          if pr = 0 then "all gaps relaxed: for every central flight table satisfying the hub \
            triangles (T)"
          else s!"{pr} price gap(s), the others relaxed: for every central flight table \
            satisfying the hub triangles (T)"
        else "all gaps relaxed: for every central flight table"
      -- `A1-NS` and `T`: (A1-NS) alone suffices (`check_sound_A1NS`), as the bounds and the work
      -- bound hold under schedulable domination.
      let thm := if a1ns && al then
          "ZenoFront.Cert2.check_sound_A1NS, ZenoFront.Cert2.check_sound_aligned"
        else if al then "ZenoFront.Cert2.check_sound_aligned"
        else if tri then
          if C.usesPrice then "ZenoFront.Cert2.check_sound_price" else "ZenoFront.Cert2.check_sound_work"
        else if a1ns && C.assumptions.contains "T" then "ZenoFront.Cert2.check_sound_A1NS"
        else "ZenoFront.Cert2.check_sound"
      IO.println s!"accepted: the {C.front.length} points are the Pareto front of all feasible \
        plans (version 2, fastest {C.fastest.name}, {scope}; {thm})"
      return 0
    IO.println s!"rejected: {(reasons2 C).getD 0 "an obligation fails"}"
    return 1
  | .ok (.v1 C) =>
    if C.check then
      let forest := (C.gaps.filter (· = .forest)).length
      let scope := if forest = 0 then "all gaps relaxed: for every central flight table"
        else s!"{forest} forest gap(s): for every central flight table satisfying A1 or AΔ"
      IO.println s!"accepted: the {C.front.length} points are the Pareto front ({scope}; \
        ZenoFront.Cert.check_sound_hub)"
      return 0
    IO.println s!"rejected: {(reasons C).getD 0 "an obligation fails"}"
    return 1
