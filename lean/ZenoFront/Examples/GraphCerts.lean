/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Checker.CheckerGraph
public import Mathlib.Data.Fin.VecNotation

/-!
# Certificates of fronts on flight graphs: five instances checked by the kernel

Each instance is a certificate of a graph instance (`GraphCert`): the flights, the costs, one plan
per point and the trees of the bounds. The kernel evaluates the checker on it
(`decide +kernel`), and Theorem 8.17 (`GraphCert.check_sound`) gives the front of **all** the
feasible plans of the graph. The plans and the prices were found outside Lean, by a flow model
and a linear program; nothing of them is trusted.

* `GraphCerts.Path`: the path `C_I – a – b – C_G` of Example 5.9 of the note (durations `1, 2, 1`,
  costs `1, 1`), three passengers and two planes. Its front is the single point `(8, 8)`: every
  plane lands in both cities on each of its ways. The metric closure of the path, which has a
  direct flight `C_I → b`, gives the cost `5` at the makespan `8` (Example 3.2 of
  `doc/theory/general-graphs.md`): on a graph the certificate must be verified on the graph.
* `GraphCerts.OneWay`: two cities; the flight `a → C_G` is one-way (the way back is through `b`).
  Two passengers, one plane; three points.
* `GraphCerts.HubFlight`: one city and a flight between the hubs, in both directions. Three
  passengers, two planes; four points, the last of cost `0`.
* `GraphCerts.Split`: four cities and a one-way flight `C_I → C_G`. Two passengers, one plane;
  three points. No prices close the gap below the second point: its bound is a tree with one
  case split, on the number of landings in the first city (at most `2`, or at least `3`).
* `GraphCerts.FlightSplit` (Example 8.21): three cities and a flight between the hubs, four
  passengers and two planes; five points. No tree of case splits on the landings closes the gap
  below the fourth point: its tree splits on the number of flights `C_I → 1`, then on the landings
  in city `1`, with charges on the flight `C_I → 1` in two of its three leaves.

## Main results

* `ZenoFront.GraphCerts.Path.front`, `ZenoFront.GraphCerts.OneWay.front`,
  `ZenoFront.GraphCerts.HubFlight.front`, `ZenoFront.GraphCerts.Split.front`: the fronts
  (Example 8.18).
* `ZenoFront.GraphCerts.FlightSplit.front`: the front of Example 8.21.
-/

@[expose] public section

namespace ZenoFront

namespace GraphCerts

namespace Path

/-- The certificate of the path `C_I – a – b – C_G`: three passengers, two planes. -/
def cert : GraphCert where
  n := 2
  t := 3
  p := 2
  flights := [(0, 1, 1), (1, 0, 1), (1, 2, 2), (2, 1, 2), (2, 3, 1), (3, 2, 1)]
  c := ![1, 1]
  front := [(8, 8)]
  plans := [![[⟨.ci, .city 0, 0, 1, some 2⟩, ⟨.city 0, .ci, 1, 2, none⟩,
       ⟨.ci, .city 0, 2, 3, some 0⟩, ⟨.city 0, .city 1, 3, 5, some 1⟩,
       ⟨.city 1, .cg, 5, 6, some 2⟩, ⟨.cg, .city 1, 6, 7, none⟩, ⟨.city 1, .cg, 7, 8, some 1⟩],
      [⟨.ci, .city 0, 0, 1, some 1⟩, ⟨.city 0, .city 1, 1, 3, some 2⟩,
       ⟨.city 1, .city 0, 3, 5, none⟩, ⟨.city 0, .city 1, 5, 7, some 0⟩,
       ⟨.city 1, .cg, 7, 8, some 0⟩]]]
  fastest := .leaf 1 []
    [(1, 2, 20)]
  gaps := []
  floor := .leaf 1 []
    [(0, 1, 1), (1, 2, 2), (2, 3, 1)]

/-- The kernel evaluates the checker on the certificate. -/
theorem cert_check : cert.check = true := by decide +kernel

/-- **The front of the instance**, over all its feasible plans. -/
theorem front :
    IsParetoFront (gAchievable cert.graph cert.c 3 2) [(8, 8)] :=
  cert.check_sound cert_check

/-- The points of the front are the minimal points of the feasible plans. -/
theorem mem_front_iff (x : ℕ × ℕ) :
    x ∈ ([(8, 8)] : List (ℕ × ℕ)) ↔
      Minimal (· ∈ gAchievable cert.graph cert.c 3 2) x :=
  cert.check_sound_minimal cert_check x

end Path

namespace OneWay

/-- The certificate of a graph with the one-way flight `a → C_G`: two passengers, one plane. -/
def cert : GraphCert where
  n := 2
  t := 2
  p := 1
  flights := [(0, 1, 1), (0, 2, 2), (1, 0, 1), (1, 3, 1), (2, 0, 2), (2, 3, 1), (3, 2, 1)]
  c := ![3, 1]
  front := [(7, 7), (5, 8), (3, 9)]
  plans := [![[⟨.ci, .city 0, 0, 1, some 1⟩, ⟨.city 0, .cg, 1, 2, some 1⟩,
       ⟨.cg, .city 1, 2, 3, none⟩, ⟨.city 1, .ci, 3, 5, none⟩, ⟨.ci, .city 0, 5, 6, some 0⟩,
       ⟨.city 0, .cg, 6, 7, some 0⟩]],
    ![[⟨.ci, .city 1, 0, 2, some 1⟩, ⟨.city 1, .cg, 2, 3, some 1⟩,
       ⟨.cg, .city 1, 3, 4, none⟩, ⟨.city 1, .ci, 4, 6, none⟩, ⟨.ci, .city 0, 6, 7, some 0⟩,
       ⟨.city 0, .cg, 7, 8, some 0⟩]],
    ![[⟨.ci, .city 1, 0, 2, some 1⟩, ⟨.city 1, .cg, 2, 3, some 1⟩,
       ⟨.cg, .city 1, 3, 4, none⟩, ⟨.city 1, .ci, 4, 6, none⟩, ⟨.ci, .city 1, 6, 8, some 0⟩,
       ⟨.city 1, .cg, 8, 9, some 0⟩]]]
  fastest := .leaf 1 []
    [(0, 1, 7), (0, 2, 13), (1, 3, 13), (2, 3, 7)]
  gaps := [.leaf 1 []
      [(0, 1, 7), (0, 2, 9), (1, 3, 7), (2, 3, 5)],
    .leaf 1 []
      [(0, 1, 5), (0, 2, 5), (1, 3, 3), (2, 3, 3)]]
  floor := .leaf 1 []
    [(0, 1, 3), (0, 2, 1), (1, 3, 1), (2, 3, 1)]

/-- The kernel evaluates the checker on the certificate. -/
theorem cert_check : cert.check = true := by decide +kernel

/-- **The front of the instance**, over all its feasible plans. -/
theorem front :
    IsParetoFront (gAchievable cert.graph cert.c 2 1) [(7, 7), (5, 8), (3, 9)] :=
  cert.check_sound cert_check

/-- The points of the front are the minimal points of the feasible plans. -/
theorem mem_front_iff (x : ℕ × ℕ) :
    x ∈ ([(7, 7), (5, 8), (3, 9)] : List (ℕ × ℕ)) ↔
      Minimal (· ∈ gAchievable cert.graph cert.c 2 1) x :=
  cert.check_sound_minimal cert_check x

end OneWay

namespace HubFlight

/-- The certificate of a graph with a flight between the hubs: three passengers, two planes. -/
def cert : GraphCert where
  n := 1
  t := 3
  p := 2
  flights := [(0, 1, 1), (0, 2, 3), (1, 0, 1), (1, 2, 1), (2, 0, 3), (2, 1, 1)]
  c := ![2]
  front := [(8, 4), (4, 5), (2, 8), (0, 9)]
  plans := [![[⟨.ci, .city 0, 0, 1, some 2⟩, ⟨.city 0, .ci, 1, 2, none⟩,
       ⟨.ci, .city 0, 2, 3, some 0⟩, ⟨.city 0, .cg, 3, 4, some 1⟩],
      [⟨.ci, .city 0, 0, 1, some 1⟩, ⟨.city 0, .cg, 1, 2, some 2⟩,
       ⟨.cg, .city 0, 2, 3, none⟩, ⟨.city 0, .cg, 3, 4, some 0⟩]],
    ![[⟨.ci, .city 0, 0, 1, some 1⟩, ⟨.city 0, .ci, 1, 2, none⟩, ⟨.ci, .cg, 2, 5, some 0⟩],
      [⟨.ci, .cg, 0, 3, some 2⟩, ⟨.cg, .city 0, 3, 4, none⟩, ⟨.city 0, .cg, 4, 5, some 1⟩]],
    ![[⟨.ci, .cg, 1, 4, some 1⟩],
      [⟨.ci, .city 0, 0, 1, some 2⟩, ⟨.city 0, .cg, 1, 2, some 2⟩, ⟨.cg, .ci, 2, 5, none⟩,
       ⟨.ci, .cg, 5, 8, some 0⟩]],
    ![[⟨.ci, .cg, 0, 3, some 2⟩, ⟨.cg, .ci, 3, 6, none⟩, ⟨.ci, .cg, 6, 9, none⟩],
      [⟨.ci, .cg, 0, 3, some 1⟩, ⟨.cg, .ci, 3, 6, none⟩, ⟨.ci, .cg, 6, 9, some 0⟩]]]
  fastest := .leaf 1 []
    [(0, 1, 20), (0, 2, 20)]
  gaps := [.leaf 1 []
      [(0, 1, 4), (0, 2, 8), (1, 2, 4)],
    .leaf 1 []
      [(0, 1, 2), (0, 2, 4), (1, 2, 2)],
    .leaf 1 []
      [(0, 1, 2), (0, 2, 2)]]
  floor := .leaf 1 []
    []

/-- The kernel evaluates the checker on the certificate. -/
theorem cert_check : cert.check = true := by decide +kernel

/-- **The front of the instance**, over all its feasible plans. -/
theorem front :
    IsParetoFront (gAchievable cert.graph cert.c 3 2) [(8, 4), (4, 5), (2, 8), (0, 9)] :=
  cert.check_sound cert_check

/-- The points of the front are the minimal points of the feasible plans. -/
theorem mem_front_iff (x : ℕ × ℕ) :
    x ∈ ([(8, 4), (4, 5), (2, 8), (0, 9)] : List (ℕ × ℕ)) ↔
      Minimal (· ∈ gAchievable cert.graph cert.c 3 2) x :=
  cert.check_sound_minimal cert_check x

end HubFlight

namespace Split

/-- The certificate of a graph with a one-way flight `C_I → C_G`: two passengers, one plane. The
first gap is closed by a tree with one case split. -/
def cert : GraphCert where
  n := 4
  t := 2
  p := 1
  flights := [(0, 1, 1), (0, 2, 3), (0, 5, 6), (1, 0, 1), (1, 2, 3), (1, 4, 1), (1, 5, 2),
    (2, 0, 3), (2, 1, 3), (2, 5, 3), (3, 4, 3), (4, 1, 1), (4, 3, 3), (5, 1, 2), (5, 2, 3)]
  c := ![3, 5, 0, 1]
  front := [(9, 9), (6, 12), (3, 15)]
  plans := [![[⟨.ci, .city 0, 0, 1, some 1⟩, ⟨.city 0, .cg, 1, 3, some 1⟩,
       ⟨.cg, .city 0, 3, 5, none⟩, ⟨.city 0, .ci, 5, 6, none⟩, ⟨.ci, .city 0, 6, 7, some 0⟩,
       ⟨.city 0, .cg, 7, 9, some 0⟩]],
    ![[⟨.ci, .cg, 0, 6, some 1⟩, ⟨.cg, .city 0, 6, 8, none⟩, ⟨.city 0, .ci, 8, 9, none⟩,
       ⟨.ci, .city 0, 9, 10, some 0⟩, ⟨.city 0, .cg, 10, 12, some 0⟩]],
    ![[⟨.ci, .cg, 0, 6, some 1⟩, ⟨.cg, .city 0, 6, 8, none⟩, ⟨.city 0, .ci, 8, 9, none⟩,
       ⟨.ci, .cg, 9, 15, some 0⟩]]]
  fastest := .leaf 1 []
    [(0, 1, 7), (0, 5, 20), (1, 5, 13), (2, 0, 7), (2, 1, 20), (2, 5, 27)]
  gaps := [.branch 0 2
      (.leaf 1 [(0, 26), (3, -17)]
        [(0, 1, 42), (0, 2, 50), (0, 5, 100), (1, 2, 8), (1, 4, 16), (1, 5, 58), (2, 5, 50)])
      (.leaf 1 [(0, -3), (3, -1)]
        [(0, 2, 5)]),
    .leaf 1 []
      [(0, 1, 3), (0, 2, 5), (0, 5, 6), (1, 2, 2), (1, 5, 3), (2, 5, 1)]]
  floor := .leaf 1 []
    [(0, 1, 3), (0, 2, 3), (0, 5, 3)]

/-- The kernel evaluates the checker on the certificate. -/
theorem cert_check : cert.check = true := by decide +kernel

/-- **The front of the instance**, over all its feasible plans. -/
theorem front :
    IsParetoFront (gAchievable cert.graph cert.c 2 1) [(9, 9), (6, 12), (3, 15)] :=
  cert.check_sound cert_check

/-- The points of the front are the minimal points of the feasible plans. -/
theorem mem_front_iff (x : ℕ × ℕ) :
    x ∈ ([(9, 9), (6, 12), (3, 15)] : List (ℕ × ℕ)) ↔
      Minimal (· ∈ gAchievable cert.graph cert.c 2 1) x :=
  cert.check_sound_minimal cert_check x

end Split

namespace FlightSplit

/-- The certificate of an instance of three cities with a flight between the hubs: four
passengers, two planes, five points. The gap below the fourth point (cost `32`, makespan `15`) is
closed by a tree with a case split on the number of flights `C_I → a` (at most `0`, or at least
`1`), and then on the number of landings in `a` (at most `1`, or at least `2`). No tree of case
splits on the landings alone closes it. -/
def cert : GraphCert where
  n := 3
  t := 4
  p := 2
  flights := [(0, 1, 4), (0, 3, 2), (0, 4, 6), (1, 0, 4), (1, 2, 4), (1, 4, 3), (2, 1, 4),
    (2, 3, 2), (3, 0, 2), (3, 2, 2), (3, 4, 1), (4, 0, 6), (4, 1, 3), (4, 3, 1)]
  c := ![1, 9, 8]
  front := [(48, 9), (40, 11), (32, 12), (16, 15), (0, 18)]
  plans := [![[⟨.ci, .city 2, 0, 2, some 3⟩, ⟨.city 2, .cg, 2, 3, some 3⟩,
       ⟨.cg, .city 2, 3, 4, none⟩, ⟨.city 2, .ci, 4, 6, none⟩, ⟨.ci, .city 2, 6, 8, some 1⟩,
       ⟨.city 2, .cg, 8, 9, some 1⟩],
      [⟨.ci, .city 2, 0, 2, some 2⟩, ⟨.city 2, .cg, 2, 3, some 2⟩,
       ⟨.cg, .city 2, 3, 4, none⟩, ⟨.city 2, .ci, 4, 6, none⟩, ⟨.ci, .city 2, 6, 8, some 0⟩,
       ⟨.city 2, .cg, 8, 9, some 0⟩]],
    ![[⟨.ci, .city 2, 0, 2, some 3⟩, ⟨.city 2, .ci, 2, 4, none⟩, ⟨.ci, .cg, 4, 10, some 1⟩],
      [⟨.ci, .city 2, 0, 2, some 2⟩, ⟨.city 2, .cg, 2, 3, some 3⟩,
       ⟨.cg, .city 2, 3, 4, none⟩, ⟨.city 2, .cg, 4, 5, some 2⟩, ⟨.cg, .city 2, 5, 6, none⟩,
       ⟨.city 2, .ci, 6, 8, none⟩, ⟨.ci, .city 2, 8, 10, some 0⟩, ⟨.city 2, .cg, 10, 11, some 0⟩]],
    ![[⟨.ci, .city 2, 0, 2, some 3⟩, ⟨.city 2, .cg, 2, 3, some 3⟩,
       ⟨.cg, .city 2, 3, 4, none⟩, ⟨.city 2, .ci, 4, 6, none⟩, ⟨.ci, .cg, 6, 12, some 1⟩],
      [⟨.ci, .city 2, 0, 2, some 2⟩, ⟨.city 2, .cg, 2, 3, some 2⟩,
       ⟨.cg, .city 2, 3, 4, none⟩, ⟨.city 2, .ci, 4, 6, none⟩, ⟨.ci, .cg, 6, 12, some 0⟩]],
    ![[⟨.ci, .city 2, 0, 2, some 3⟩, ⟨.city 2, .cg, 2, 3, some 3⟩, ⟨.cg, .ci, 3, 9, none⟩,
       ⟨.ci, .cg, 9, 15, some 1⟩],
      [⟨.ci, .city 2, 0, 2, some 2⟩, ⟨.city 2, .cg, 2, 3, some 2⟩, ⟨.cg, .ci, 3, 9, none⟩,
       ⟨.ci, .cg, 9, 15, some 0⟩]],
    ![[⟨.ci, .cg, 0, 6, some 3⟩, ⟨.cg, .ci, 6, 12, none⟩, ⟨.ci, .cg, 12, 18, some 1⟩],
      [⟨.ci, .cg, 0, 6, some 2⟩, ⟨.cg, .ci, 6, 12, none⟩, ⟨.ci, .cg, 12, 18, some 0⟩]]]
  fastest := .leaf 1 []
    [(0, 1, 33), (0, 3, 13), (0, 4, 20), (2, 1, 20), (3, 4, 7), (4, 1, 13)]
  gaps := [.leaf 1 []
      [(0, 1, 40), (0, 3, 24), (0, 4, 40), (2, 1, 16), (3, 4, 16)],
    .leaf 1 []
      [(0, 1, 17), (0, 3, 16), (0, 4, 28), (1, 4, 11), (3, 2, 1), (3, 4, 12)],
    .fbranch 0 1 0
      (.fleaf 1 [] [(0, 1, 14)]
        [(0, 1, 15), (0, 3, 8), (0, 4, 16), (1, 4, 1), (2, 1, 7), (3, 4, 8)])
      (.branch 0 1
        (.fleaf 1 [(0, 15)] [(0, 1, -16)]
          [(0, 3, 8), (0, 4, 16), (1, 2, 8), (1, 4, 16), (3, 4, 8)])
        (.leaf 1 [(0, -9)]
          [(0, 1, 24), (0, 3, 24), (0, 4, 40), (1, 4, 16), (3, 4, 16)])),
    .leaf 1 []
      [(0, 1, 7), (0, 3, 6), (0, 4, 14), (1, 2, 7), (1, 4, 7), (3, 2, 8), (3, 4, 8)]]
  floor := .leaf 1 []
    []

/-- The kernel evaluates the checker on the certificate. -/
theorem cert_check : cert.check = true := by decide +kernel

/-- **The front of the instance**, over all its feasible plans. -/
theorem front :
    IsParetoFront (gAchievable cert.graph cert.c 4 2)
      [(48, 9), (40, 11), (32, 12), (16, 15), (0, 18)] :=
  cert.check_sound cert_check

end FlightSplit

end GraphCerts

end ZenoFront
