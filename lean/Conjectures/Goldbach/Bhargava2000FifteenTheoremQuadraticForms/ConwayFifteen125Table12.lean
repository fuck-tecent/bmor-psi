import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteen125Table12Data

/- Adapted from Conway-Schneeberger fifteen theorem, by Kenta Kitamura.
Copyright 2026 Kenta Kitamura, licensed under Apache License 2.0.
Source: KitaKen1/lean-eval-conway-schneeberger-fifteen, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Adapted for the Goldbach toolchain and module layout. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125


set_option maxHeartbeats 2000000 in
private theorem route_check_12_2 :
    routeValidCheck 1 2 2 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_12_2 : RouteValid 1 2 2 :=
  routeValid_of_check route_check_12_2

set_option maxHeartbeats 2000000 in
private theorem sound_check_12_2 :
    smallSparseSoundCheck 1 2 2 (small12 2) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_12_2 :
    SmallSound 1 2 2 (guardedSmallLookup 1 2 2 (small12 2)) :=
  smallSound_of_sparse_check sound_check_12_2

set_option maxHeartbeats 2000000 in
private theorem complete_check_12_2 :
    smallSparseCompleteCheck 1 2 2 (small12 2) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_12_2 :
    SmallComplete 1 2 2 (guardedSmallLookup 1 2 2 (small12 2)) :=
  smallComplete_of_sparse_check complete_check_12_2

set_option maxHeartbeats 2000000 in
theorem represents_12_2 :
    ∀ n : ℕ, 0 < n → ChildRep 1 2 2 n := by
  apply represents_all_of_route route_12_2
  · intro n s hle hrep
    exact represents_child12 (d := 70) (k := 2) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_12_2 sound_12_2 complete_12_2
      hn hn4 hn25 hlt


end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125


set_option maxHeartbeats 2000000 in
private theorem route_check_12_3 :
    routeValidCheck 1 2 3 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_12_3 : RouteValid 1 2 3 :=
  routeValid_of_check route_check_12_3

set_option maxHeartbeats 2000000 in
private theorem sound_check_12_3 :
    smallSparseSoundCheck 1 2 3 (small12 3) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_12_3 :
    SmallSound 1 2 3 (guardedSmallLookup 1 2 3 (small12 3)) :=
  smallSound_of_sparse_check sound_check_12_3

set_option maxHeartbeats 2000000 in
private theorem complete_check_12_3 :
    smallSparseCompleteCheck 1 2 3 (small12 3) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_12_3 :
    SmallComplete 1 2 3 (guardedSmallLookup 1 2 3 (small12 3)) :=
  smallComplete_of_sparse_check complete_check_12_3

set_option maxHeartbeats 2000000 in
theorem represents_12_3 :
    ∀ n : ℕ, 0 < n → ChildRep 1 2 3 n := by
  apply represents_all_of_route route_12_3
  · intro n s hle hrep
    exact represents_child12 (d := 170) (k := 3) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_12_3 sound_12_3 complete_12_3
      hn hn4 hn25 hlt


end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125


set_option maxHeartbeats 2000000 in
private theorem route_check_12_4 :
    routeValidCheck 1 2 4 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_12_4 : RouteValid 1 2 4 :=
  routeValid_of_check route_check_12_4

set_option maxHeartbeats 2000000 in
private theorem sound_check_12_4 :
    smallSparseSoundCheck 1 2 4 (small12 4) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_12_4 :
    SmallSound 1 2 4 (guardedSmallLookup 1 2 4 (small12 4)) :=
  smallSound_of_sparse_check sound_check_12_4

set_option maxHeartbeats 2000000 in
private theorem complete_check_12_4 :
    smallSparseCompleteCheck 1 2 4 (small12 4) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_12_4 :
    SmallComplete 1 2 4 (guardedSmallLookup 1 2 4 (small12 4)) :=
  smallComplete_of_sparse_check complete_check_12_4

set_option maxHeartbeats 2000000 in
theorem represents_12_4 :
    ∀ n : ℕ, 0 < n → ChildRep 1 2 4 n := by
  apply represents_all_of_route route_12_4
  · intro n s hle hrep
    exact represents_child12 (d := 270) (k := 4) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_12_4 sound_12_4 complete_12_4
      hn hn4 hn25 hlt


end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125


set_option maxHeartbeats 2000000 in
private theorem route_check_12_5 :
    routeValidCheck 1 2 5 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_12_5 : RouteValid 1 2 5 :=
  routeValid_of_check route_check_12_5

set_option maxHeartbeats 2000000 in
private theorem sound_check_12_5 :
    smallSparseSoundCheck 1 2 5 (small12 5) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_12_5 :
    SmallSound 1 2 5 (guardedSmallLookup 1 2 5 (small12 5)) :=
  smallSound_of_sparse_check sound_check_12_5

set_option maxHeartbeats 2000000 in
private theorem complete_check_12_5 :
    smallSparseCompleteCheck 1 2 5 (small12 5) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_12_5 :
    SmallComplete 1 2 5 (guardedSmallLookup 1 2 5 (small12 5)) :=
  smallComplete_of_sparse_check complete_check_12_5

set_option maxHeartbeats 2000000 in
theorem represents_12_5 :
    ∀ n : ℕ, 0 < n → ChildRep 1 2 5 n := by
  apply represents_all_of_route route_12_5
  · intro n s hle hrep
    exact represents_child12 (d := 370) (k := 5) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_12_5 sound_12_5 complete_12_5
      hn hn4 hn25 hlt


end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125


set_option maxHeartbeats 2000000 in
private theorem route_check_12_6 :
    routeValidCheck 1 2 6 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_12_6 : RouteValid 1 2 6 :=
  routeValid_of_check route_check_12_6

set_option maxHeartbeats 2000000 in
private theorem sound_check_12_6 :
    smallSparseSoundCheck 1 2 6 (small12 6) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_12_6 :
    SmallSound 1 2 6 (guardedSmallLookup 1 2 6 (small12 6)) :=
  smallSound_of_sparse_check sound_check_12_6

set_option maxHeartbeats 2000000 in
private theorem complete_check_12_6 :
    smallSparseCompleteCheck 1 2 6 (small12 6) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_12_6 :
    SmallComplete 1 2 6 (guardedSmallLookup 1 2 6 (small12 6)) :=
  smallComplete_of_sparse_check complete_check_12_6

set_option maxHeartbeats 2000000 in
theorem represents_12_6 :
    ∀ n : ℕ, 0 < n → ChildRep 1 2 6 n := by
  apply represents_all_of_route route_12_6
  · intro n s hle hrep
    exact represents_child12 (d := 470) (k := 6) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_12_6 sound_12_6 complete_12_6
      hn hn4 hn25 hlt


end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125


set_option maxHeartbeats 2000000 in
private theorem route_check_12_8 :
    routeValidCheck 1 2 8 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_12_8 : RouteValid 1 2 8 :=
  routeValid_of_check route_check_12_8

set_option maxHeartbeats 2000000 in
private theorem sound_check_12_8 :
    smallSparseSoundCheck 1 2 8 (small12 8) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_12_8 :
    SmallSound 1 2 8 (guardedSmallLookup 1 2 8 (small12 8)) :=
  smallSound_of_sparse_check sound_check_12_8

set_option maxHeartbeats 2000000 in
private theorem complete_check_12_8 :
    smallSparseCompleteExcept15Check 1 2 8 (small12 8) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_12_8 :
    SmallCompleteExcept15 1 2 8 (guardedSmallLookup 1 2 8 (small12 8)) :=
  smallCompleteExcept15_of_sparse_check complete_check_12_8

set_option maxHeartbeats 2000000 in
theorem represents_12_8_except15 :
    ∀ n : ℕ, 0 < n → n ≠ 15 → ChildRep 1 2 8 n := by
  apply represents_except_fifteen_of_route route_12_8
  · intro n s hle hrep
    exact represents_child12 (d := 670) (k := 8) (by norm_num) hle hrep
  · intro n hn hn15 hn4 hn25 hlt
    exact small_rep_except15_of_table route_12_8 sound_12_8 complete_12_8
      hn hn15 hn4 hn25 hlt
  · exact ⟨(1 : ℤ), (-3 : ℤ), (1 : ℤ), (-2 : ℤ), by
      norm_num [ChildRep, childPoly]⟩
  · exact ⟨(2 : ℤ), (-5 : ℤ), (3 : ℤ), (-6 : ℤ), by
      norm_num [ChildRep, childPoly]⟩


end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125


set_option maxHeartbeats 2000000 in
private theorem route_check_12_9 :
    routeValidCheck 1 2 9 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_12_9 : RouteValid 1 2 9 :=
  routeValid_of_check route_check_12_9

set_option maxHeartbeats 2000000 in
private theorem sound_check_12_9 :
    smallSparseSoundCheck 1 2 9 (small12 9) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_12_9 :
    SmallSound 1 2 9 (guardedSmallLookup 1 2 9 (small12 9)) :=
  smallSound_of_sparse_check sound_check_12_9

set_option maxHeartbeats 2000000 in
private theorem complete_check_12_9 :
    smallSparseCompleteCheck 1 2 9 (small12 9) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_12_9 :
    SmallComplete 1 2 9 (guardedSmallLookup 1 2 9 (small12 9)) :=
  smallComplete_of_sparse_check complete_check_12_9

set_option maxHeartbeats 2000000 in
theorem represents_12_9 :
    ∀ n : ℕ, 0 < n → ChildRep 1 2 9 n := by
  apply represents_all_of_route route_12_9
  · intro n s hle hrep
    exact represents_child12 (d := 770) (k := 9) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_12_9 sound_12_9 complete_12_9
      hn hn4 hn25 hlt


end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125


set_option maxHeartbeats 2000000 in
private theorem route_check_12_10 :
    routeValidCheck 1 2 10 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_12_10 : RouteValid 1 2 10 :=
  routeValid_of_check route_check_12_10

set_option maxHeartbeats 2000000 in
private theorem sound_check_12_10 :
    smallSparseSoundCheck 1 2 10 (small12 10) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_12_10 :
    SmallSound 1 2 10 (guardedSmallLookup 1 2 10 (small12 10)) :=
  smallSound_of_sparse_check sound_check_12_10

set_option maxHeartbeats 2000000 in
private theorem complete_check_12_10 :
    smallSparseCompleteCheck 1 2 10 (small12 10) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_12_10 :
    SmallComplete 1 2 10 (guardedSmallLookup 1 2 10 (small12 10)) :=
  smallComplete_of_sparse_check complete_check_12_10

set_option maxHeartbeats 2000000 in
theorem represents_12_10 :
    ∀ n : ℕ, 0 < n → ChildRep 1 2 10 n := by
  apply represents_all_of_route route_12_10
  · intro n s hle hrep
    exact represents_child12 (d := 870) (k := 10) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_12_10 sound_12_10 complete_12_10
      hn hn4 hn25 hlt


end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125
