import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteen125TableCore

/- Adapted from Conway-Schneeberger fifteen theorem, by Kenta Kitamura.
Copyright 2026 Kenta Kitamura, licensed under Apache License 2.0.
Source: KitaKen1/lean-eval-conway-schneeberger-fifteen, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Adapted for the Goldbach toolchain and module layout. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125


set_option maxHeartbeats 2000000 in
private def small00 (k n : ℕ) : Option (Fin 4 → ℤ) :=
  match k, n with
  | 6, 10 => some ![(2 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 7, 15 => some ![(0 : ℤ), (-2 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 10, 10 => some ![(0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 10, 35 => some ![(5 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 10, 90 => some ![(0 : ℤ), (0 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | _, _ => none

set_option maxHeartbeats 2000000 in
private theorem route_check_00_1 :
    routeValidCheck 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_00_1 : RouteValid 0 0 1 :=
  routeValid_of_check route_check_00_1

set_option maxHeartbeats 2000000 in
private theorem sound_check_00_1 :
    smallSoundCheck 0 0 1 (small00 1) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_00_1 :
    SmallSound 0 0 1 (small00 1) :=
  smallSound_of_check sound_check_00_1

set_option maxHeartbeats 2000000 in
private theorem complete_check_00_1 :
    smallCompleteCheck 0 0 1 (small00 1) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_00_1 :
    SmallComplete 0 0 1 (small00 1) :=
  smallComplete_of_check complete_check_00_1

set_option maxHeartbeats 2000000 in
theorem represents_00_1 :
    ∀ n : ℕ, 0 < n → ChildRep 0 0 1 n := by
  apply represents_all_of_route route_00_1
  · intro n s hle hrep
    exact represents_child00 hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_00_1 sound_00_1 complete_00_1
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_00_2 :
    routeValidCheck 0 0 2 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_00_2 : RouteValid 0 0 2 :=
  routeValid_of_check route_check_00_2

set_option maxHeartbeats 2000000 in
private theorem sound_check_00_2 :
    smallSoundCheck 0 0 2 (small00 2) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_00_2 :
    SmallSound 0 0 2 (small00 2) :=
  smallSound_of_check sound_check_00_2

set_option maxHeartbeats 2000000 in
private theorem complete_check_00_2 :
    smallCompleteCheck 0 0 2 (small00 2) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_00_2 :
    SmallComplete 0 0 2 (small00 2) :=
  smallComplete_of_check complete_check_00_2

set_option maxHeartbeats 2000000 in
theorem represents_00_2 :
    ∀ n : ℕ, 0 < n → ChildRep 0 0 2 n := by
  apply represents_all_of_route route_00_2
  · intro n s hle hrep
    exact represents_child00 hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_00_2 sound_00_2 complete_00_2
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_00_3 :
    routeValidCheck 0 0 3 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_00_3 : RouteValid 0 0 3 :=
  routeValid_of_check route_check_00_3

set_option maxHeartbeats 2000000 in
private theorem sound_check_00_3 :
    smallSoundCheck 0 0 3 (small00 3) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_00_3 :
    SmallSound 0 0 3 (small00 3) :=
  smallSound_of_check sound_check_00_3

set_option maxHeartbeats 2000000 in
private theorem complete_check_00_3 :
    smallCompleteCheck 0 0 3 (small00 3) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_00_3 :
    SmallComplete 0 0 3 (small00 3) :=
  smallComplete_of_check complete_check_00_3

set_option maxHeartbeats 2000000 in
theorem represents_00_3 :
    ∀ n : ℕ, 0 < n → ChildRep 0 0 3 n := by
  apply represents_all_of_route route_00_3
  · intro n s hle hrep
    exact represents_child00 hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_00_3 sound_00_3 complete_00_3
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_00_4 :
    routeValidCheck 0 0 4 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_00_4 : RouteValid 0 0 4 :=
  routeValid_of_check route_check_00_4

set_option maxHeartbeats 2000000 in
private theorem sound_check_00_4 :
    smallSoundCheck 0 0 4 (small00 4) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_00_4 :
    SmallSound 0 0 4 (small00 4) :=
  smallSound_of_check sound_check_00_4

set_option maxHeartbeats 2000000 in
private theorem complete_check_00_4 :
    smallCompleteCheck 0 0 4 (small00 4) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_00_4 :
    SmallComplete 0 0 4 (small00 4) :=
  smallComplete_of_check complete_check_00_4

set_option maxHeartbeats 2000000 in
theorem represents_00_4 :
    ∀ n : ℕ, 0 < n → ChildRep 0 0 4 n := by
  apply represents_all_of_route route_00_4
  · intro n s hle hrep
    exact represents_child00 hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_00_4 sound_00_4 complete_00_4
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_00_5 :
    routeValidCheck 0 0 5 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_00_5 : RouteValid 0 0 5 :=
  routeValid_of_check route_check_00_5

set_option maxHeartbeats 2000000 in
private theorem sound_check_00_5 :
    smallSoundCheck 0 0 5 (small00 5) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_00_5 :
    SmallSound 0 0 5 (small00 5) :=
  smallSound_of_check sound_check_00_5

set_option maxHeartbeats 2000000 in
private theorem complete_check_00_5 :
    smallCompleteExcept15Check 0 0 5 (small00 5) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_00_5 :
    SmallCompleteExcept15 0 0 5 (small00 5) :=
  smallCompleteExcept15_of_check complete_check_00_5

set_option maxHeartbeats 2000000 in
theorem represents_00_5_except15 :
    ∀ n : ℕ, 0 < n → n ≠ 15 → ChildRep 0 0 5 n := by
  apply represents_except_fifteen_of_route route_00_5
  · intro n s hle hrep
    exact represents_child00 hle hrep
  · intro n hn hn15 hn4 hn25 hlt
    exact small_rep_except15_of_table route_00_5 sound_00_5 complete_00_5
      hn hn15 hn4 hn25 hlt
  · exact ⟨(0 : ℤ), (-5 : ℤ), (-1 : ℤ), (-1 : ℤ), by
      norm_num [ChildRep, childPoly]⟩
  · exact ⟨(0 : ℤ), (-5 : ℤ), (-1 : ℤ), (-8 : ℤ), by
      norm_num [ChildRep, childPoly]⟩

set_option maxHeartbeats 2000000 in
private theorem route_check_00_6 :
    routeValidCheck 0 0 6 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_00_6 : RouteValid 0 0 6 :=
  routeValid_of_check route_check_00_6

set_option maxHeartbeats 2000000 in
private theorem sound_check_00_6 :
    smallSoundCheck 0 0 6 (small00 6) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_00_6 :
    SmallSound 0 0 6 (small00 6) :=
  smallSound_of_check sound_check_00_6

set_option maxHeartbeats 2000000 in
private theorem complete_check_00_6 :
    smallCompleteCheck 0 0 6 (small00 6) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_00_6 :
    SmallComplete 0 0 6 (small00 6) :=
  smallComplete_of_check complete_check_00_6

set_option maxHeartbeats 2000000 in
theorem represents_00_6 :
    ∀ n : ℕ, 0 < n → ChildRep 0 0 6 n := by
  apply represents_all_of_route route_00_6
  · intro n s hle hrep
    exact represents_child00 hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_00_6 sound_00_6 complete_00_6
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_00_7 :
    routeValidCheck 0 0 7 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_00_7 : RouteValid 0 0 7 :=
  routeValid_of_check route_check_00_7

set_option maxHeartbeats 2000000 in
private theorem sound_check_00_7 :
    smallSoundCheck 0 0 7 (small00 7) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_00_7 :
    SmallSound 0 0 7 (small00 7) :=
  smallSound_of_check sound_check_00_7

set_option maxHeartbeats 2000000 in
private theorem complete_check_00_7 :
    smallCompleteCheck 0 0 7 (small00 7) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_00_7 :
    SmallComplete 0 0 7 (small00 7) :=
  smallComplete_of_check complete_check_00_7

set_option maxHeartbeats 2000000 in
theorem represents_00_7 :
    ∀ n : ℕ, 0 < n → ChildRep 0 0 7 n := by
  apply represents_all_of_route route_00_7
  · intro n s hle hrep
    exact represents_child00 hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_00_7 sound_00_7 complete_00_7
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_00_8 :
    routeValidCheck 0 0 8 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_00_8 : RouteValid 0 0 8 :=
  routeValid_of_check route_check_00_8

set_option maxHeartbeats 2000000 in
private theorem sound_check_00_8 :
    smallSoundCheck 0 0 8 (small00 8) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_00_8 :
    SmallSound 0 0 8 (small00 8) :=
  smallSound_of_check sound_check_00_8

set_option maxHeartbeats 2000000 in
private theorem complete_check_00_8 :
    smallCompleteCheck 0 0 8 (small00 8) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_00_8 :
    SmallComplete 0 0 8 (small00 8) :=
  smallComplete_of_check complete_check_00_8

set_option maxHeartbeats 2000000 in
theorem represents_00_8 :
    ∀ n : ℕ, 0 < n → ChildRep 0 0 8 n := by
  apply represents_all_of_route route_00_8
  · intro n s hle hrep
    exact represents_child00 hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_00_8 sound_00_8 complete_00_8
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_00_9 :
    routeValidCheck 0 0 9 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_00_9 : RouteValid 0 0 9 :=
  routeValid_of_check route_check_00_9

set_option maxHeartbeats 2000000 in
private theorem sound_check_00_9 :
    smallSoundCheck 0 0 9 (small00 9) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_00_9 :
    SmallSound 0 0 9 (small00 9) :=
  smallSound_of_check sound_check_00_9

set_option maxHeartbeats 2000000 in
private theorem complete_check_00_9 :
    smallCompleteCheck 0 0 9 (small00 9) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_00_9 :
    SmallComplete 0 0 9 (small00 9) :=
  smallComplete_of_check complete_check_00_9

set_option maxHeartbeats 2000000 in
theorem represents_00_9 :
    ∀ n : ℕ, 0 < n → ChildRep 0 0 9 n := by
  apply represents_all_of_route route_00_9
  · intro n s hle hrep
    exact represents_child00 hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_00_9 sound_00_9 complete_00_9
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_00_10 :
    routeValidCheck 0 0 10 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_00_10 : RouteValid 0 0 10 :=
  routeValid_of_check route_check_00_10

set_option maxHeartbeats 2000000 in
private theorem sound_check_00_10 :
    smallSoundCheck 0 0 10 (small00 10) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_00_10 :
    SmallSound 0 0 10 (small00 10) :=
  smallSound_of_check sound_check_00_10

set_option maxHeartbeats 2000000 in
private theorem complete_check_00_10 :
    smallCompleteCheck 0 0 10 (small00 10) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_00_10 :
    SmallComplete 0 0 10 (small00 10) :=
  smallComplete_of_check complete_check_00_10

set_option maxHeartbeats 2000000 in
theorem represents_00_10 :
    ∀ n : ℕ, 0 < n → ChildRep 0 0 10 n := by
  apply represents_all_of_route route_00_10
  · intro n s hle hrep
    exact represents_child00 hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_00_10 sound_00_10 complete_00_10
      hn hn4 hn25 hlt

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125
