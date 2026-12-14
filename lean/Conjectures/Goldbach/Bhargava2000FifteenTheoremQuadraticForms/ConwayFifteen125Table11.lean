import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteen125Table11Data

/- Adapted from Conway-Schneeberger fifteen theorem, by Kenta Kitamura.
Copyright 2026 Kenta Kitamura, licensed under Apache License 2.0.
Source: KitaKen1/lean-eval-conway-schneeberger-fifteen, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Adapted for the Goldbach toolchain and module layout. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125


set_option maxHeartbeats 2000000 in
private theorem route_check_11_1 :
    routeValidCheck 1 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_11_1 : RouteValid 1 1 1 :=
  routeValid_of_check route_check_11_1

set_option maxHeartbeats 2000000 in
private theorem sound_check_11_1 :
    smallSparseSoundCheck 1 1 1 (small11 1) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_11_1 :
    SmallSound 1 1 1 (guardedSmallLookup 1 1 1 (small11 1)) :=
  smallSound_of_sparse_check sound_check_11_1

set_option maxHeartbeats 2000000 in
private theorem complete_check_11_1 :
    smallSparseCompleteCheck 1 1 1 (small11 1) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_11_1 :
    SmallComplete 1 1 1 (guardedSmallLookup 1 1 1 (small11 1)) :=
  smallComplete_of_sparse_check complete_check_11_1

set_option maxHeartbeats 2000000 in
theorem represents_11_1 :
    ∀ n : ℕ, 0 < n → ChildRep 1 1 1 n := by
  apply represents_all_of_route route_11_1
  · intro n s hle hrep
    exact represents_child11 (d := 30) (k := 1) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_11_1 sound_11_1 complete_11_1
      hn hn4 hn25 hlt


end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125


set_option maxHeartbeats 2000000 in
private theorem route_check_11_2 :
    routeValidCheck 1 1 2 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_11_2 : RouteValid 1 1 2 :=
  routeValid_of_check route_check_11_2

set_option maxHeartbeats 2000000 in
private theorem sound_check_11_2 :
    smallSparseSoundCheck 1 1 2 (small11 2) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_11_2 :
    SmallSound 1 1 2 (guardedSmallLookup 1 1 2 (small11 2)) :=
  smallSound_of_sparse_check sound_check_11_2

set_option maxHeartbeats 2000000 in
private theorem complete_check_11_2 :
    smallSparseCompleteCheck 1 1 2 (small11 2) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_11_2 :
    SmallComplete 1 1 2 (guardedSmallLookup 1 1 2 (small11 2)) :=
  smallComplete_of_sparse_check complete_check_11_2

set_option maxHeartbeats 2000000 in
theorem represents_11_2 :
    ∀ n : ℕ, 0 < n → ChildRep 1 1 2 n := by
  apply represents_all_of_route route_11_2
  · intro n s hle hrep
    exact represents_child11 (d := 130) (k := 2) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_11_2 sound_11_2 complete_11_2
      hn hn4 hn25 hlt


end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125


set_option maxHeartbeats 2000000 in
private theorem route_check_11_3 :
    routeValidCheck 1 1 3 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_11_3 : RouteValid 1 1 3 :=
  routeValid_of_check route_check_11_3

set_option maxHeartbeats 2000000 in
private theorem sound_check_11_3 :
    smallSparseSoundCheck 1 1 3 (small11 3) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_11_3 :
    SmallSound 1 1 3 (guardedSmallLookup 1 1 3 (small11 3)) :=
  smallSound_of_sparse_check sound_check_11_3

set_option maxHeartbeats 2000000 in
private theorem complete_check_11_3 :
    smallSparseCompleteCheck 1 1 3 (small11 3) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_11_3 :
    SmallComplete 1 1 3 (guardedSmallLookup 1 1 3 (small11 3)) :=
  smallComplete_of_sparse_check complete_check_11_3

set_option maxHeartbeats 2000000 in
theorem represents_11_3 :
    ∀ n : ℕ, 0 < n → ChildRep 1 1 3 n := by
  apply represents_all_of_route route_11_3
  · intro n s hle hrep
    exact represents_child11 (d := 230) (k := 3) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_11_3 sound_11_3 complete_11_3
      hn hn4 hn25 hlt


end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125


set_option maxHeartbeats 2000000 in
private theorem route_check_11_5 :
    routeValidCheck 1 1 5 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_11_5 : RouteValid 1 1 5 :=
  routeValid_of_check route_check_11_5

set_option maxHeartbeats 2000000 in
private theorem sound_check_11_5 :
    smallSparseSoundCheck 1 1 5 (small11 5) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_11_5 :
    SmallSound 1 1 5 (guardedSmallLookup 1 1 5 (small11 5)) :=
  smallSound_of_sparse_check sound_check_11_5

set_option maxHeartbeats 2000000 in
private theorem complete_check_11_5 :
    smallSparseCompleteExcept15Check 1 1 5 (small11 5) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_11_5 :
    SmallCompleteExcept15 1 1 5 (guardedSmallLookup 1 1 5 (small11 5)) :=
  smallCompleteExcept15_of_sparse_check complete_check_11_5

set_option maxHeartbeats 2000000 in
theorem represents_11_5_except15 :
    ∀ n : ℕ, 0 < n → n ≠ 15 → ChildRep 1 1 5 n := by
  apply represents_except_fifteen_of_route route_11_5
  · intro n s hle hrep
    exact represents_child11 (d := 430) (k := 5) (by norm_num) hle hrep
  · intro n hn hn15 hn4 hn25 hlt
    exact small_rep_except15_of_table route_11_5 sound_11_5 complete_11_5
      hn hn15 hn4 hn25 hlt
  · exact ⟨(2 : ℤ), (0 : ℤ), (-1 : ℤ), (-3 : ℤ), by
      norm_num [ChildRep, childPoly]⟩
  · exact ⟨(0 : ℤ), (-3 : ℤ), (1 : ℤ), (-8 : ℤ), by
      norm_num [ChildRep, childPoly]⟩


end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125


set_option maxHeartbeats 2000000 in
private theorem route_check_11_6 :
    routeValidCheck 1 1 6 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_11_6 : RouteValid 1 1 6 :=
  routeValid_of_check route_check_11_6

set_option maxHeartbeats 2000000 in
private theorem sound_check_11_6 :
    smallSparseSoundCheck 1 1 6 (small11 6) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_11_6 :
    SmallSound 1 1 6 (guardedSmallLookup 1 1 6 (small11 6)) :=
  smallSound_of_sparse_check sound_check_11_6

set_option maxHeartbeats 2000000 in
private theorem complete_check_11_6 :
    smallSparseCompleteCheck 1 1 6 (small11 6) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_11_6 :
    SmallComplete 1 1 6 (guardedSmallLookup 1 1 6 (small11 6)) :=
  smallComplete_of_sparse_check complete_check_11_6

set_option maxHeartbeats 2000000 in
theorem represents_11_6 :
    ∀ n : ℕ, 0 < n → ChildRep 1 1 6 n := by
  apply represents_all_of_route route_11_6
  · intro n s hle hrep
    exact represents_child11 (d := 530) (k := 6) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_11_6 sound_11_6 complete_11_6
      hn hn4 hn25 hlt


end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125


set_option maxHeartbeats 2000000 in
private theorem route_check_11_7 :
    routeValidCheck 1 1 7 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_11_7 : RouteValid 1 1 7 :=
  routeValid_of_check route_check_11_7

set_option maxHeartbeats 2000000 in
private theorem sound_check_11_7 :
    smallSparseSoundCheck 1 1 7 (small11 7) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_11_7 :
    SmallSound 1 1 7 (guardedSmallLookup 1 1 7 (small11 7)) :=
  smallSound_of_sparse_check sound_check_11_7

set_option maxHeartbeats 2000000 in
private theorem complete_check_11_7 :
    smallSparseCompleteCheck 1 1 7 (small11 7) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_11_7 :
    SmallComplete 1 1 7 (guardedSmallLookup 1 1 7 (small11 7)) :=
  smallComplete_of_sparse_check complete_check_11_7

set_option maxHeartbeats 2000000 in
theorem represents_11_7 :
    ∀ n : ℕ, 0 < n → ChildRep 1 1 7 n := by
  apply represents_all_of_route route_11_7
  · intro n s hle hrep
    exact represents_child11 (d := 630) (k := 7) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_11_7 sound_11_7 complete_11_7
      hn hn4 hn25 hlt


end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125


set_option maxHeartbeats 2000000 in
private theorem route_check_11_9 :
    routeValidCheck 1 1 9 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_11_9 : RouteValid 1 1 9 :=
  routeValid_of_check route_check_11_9

set_option maxHeartbeats 2000000 in
private theorem sound_check_11_9 :
    smallSparseSoundCheck 1 1 9 (small11 9) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_11_9 :
    SmallSound 1 1 9 (guardedSmallLookup 1 1 9 (small11 9)) :=
  smallSound_of_sparse_check sound_check_11_9

set_option maxHeartbeats 2000000 in
private theorem complete_check_11_9 :
    smallSparseCompleteExcept15Check 1 1 9 (small11 9) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_11_9 :
    SmallCompleteExcept15 1 1 9 (guardedSmallLookup 1 1 9 (small11 9)) :=
  smallCompleteExcept15_of_sparse_check complete_check_11_9

set_option maxHeartbeats 2000000 in
theorem represents_11_9_except15 :
    ∀ n : ℕ, 0 < n → n ≠ 15 → ChildRep 1 1 9 n := by
  apply represents_except_fifteen_of_route route_11_9
  · intro n s hle hrep
    exact represents_child11 (d := 830) (k := 9) (by norm_num) hle hrep
  · intro n hn hn15 hn4 hn25 hlt
    exact small_rep_except15_of_table route_11_9 sound_11_9 complete_11_9
      hn hn15 hn4 hn25 hlt
  · exact ⟨(3 : ℤ), (-1 : ℤ), (-1 : ℤ), (-2 : ℤ), by
      norm_num [ChildRep, childPoly]⟩
  · exact ⟨(2 : ℤ), (-3 : ℤ), (1 : ℤ), (-6 : ℤ), by
      norm_num [ChildRep, childPoly]⟩


end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125


set_option maxHeartbeats 2000000 in
private theorem route_check_11_10 :
    routeValidCheck 1 1 10 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_11_10 : RouteValid 1 1 10 :=
  routeValid_of_check route_check_11_10

set_option maxHeartbeats 2000000 in
private theorem sound_check_11_10 :
    smallSparseSoundCheck 1 1 10 (small11 10) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_11_10 :
    SmallSound 1 1 10 (guardedSmallLookup 1 1 10 (small11 10)) :=
  smallSound_of_sparse_check sound_check_11_10

set_option maxHeartbeats 2000000 in
private theorem complete_check_11_10 :
    smallSparseCompleteCheck 1 1 10 (small11 10) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_11_10 :
    SmallComplete 1 1 10 (guardedSmallLookup 1 1 10 (small11 10)) :=
  smallComplete_of_sparse_check complete_check_11_10

set_option maxHeartbeats 2000000 in
theorem represents_11_10 :
    ∀ n : ℕ, 0 < n → ChildRep 1 1 10 n := by
  apply represents_all_of_route route_11_10
  · intro n s hle hrep
    exact represents_child11 (d := 930) (k := 10) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_11_10 sound_11_10 complete_11_10
      hn hn4 hn25 hlt


end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125
