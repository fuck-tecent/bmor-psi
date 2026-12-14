import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteen125TableCore

/- Adapted from Conway-Schneeberger fifteen theorem, by Kenta Kitamura.
Copyright 2026 Kenta Kitamura, licensed under Apache License 2.0.
Source: KitaKen1/lean-eval-conway-schneeberger-fifteen, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Adapted for the Goldbach toolchain and module layout. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125


set_option maxHeartbeats 2000000 in
private def small10 (k n : ℕ) : Option (Fin 4 → ℤ) :=
  match k, n with
  | 2, 10 => some ![(2 : ℤ), (1 : ℤ), (0 : ℤ), (-2 : ℤ)]
  | 3, 10 => some ![(0 : ℤ), (1 : ℤ), (0 : ℤ), (-2 : ℤ)]
  | 3, 35 => some ![(0 : ℤ), (-1 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | 3, 90 => some ![(0 : ℤ), (3 : ℤ), (0 : ℤ), (-6 : ℤ)]
  | 4, 10 => some ![(1 : ℤ), (0 : ℤ), (-1 : ℤ), (-1 : ℤ)]
  | 5, 10 => some ![(1 : ℤ), (-1 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 5, 15 => some ![(1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)]
  | 6, 10 => some ![(0 : ℤ), (-1 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 6, 15 => some ![(0 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)]
  | 9, 10 => some ![(1 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 9, 15 => some ![(1 : ℤ), (0 : ℤ), (-1 : ℤ), (-1 : ℤ)]
  | 9, 90 => some ![(1 : ℤ), (-1 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | 9, 110 => some ![(2 : ℤ), (-2 : ℤ), (-1 : ℤ), (-3 : ℤ)]
  | 10, 10 => some ![(0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 10, 15 => some ![(1 : ℤ), (-1 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 10, 35 => some ![(1 : ℤ), (-3 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 10, 90 => some ![(0 : ℤ), (0 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | 10, 110 => some ![(0 : ℤ), (-2 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | _, _ => none

set_option maxHeartbeats 2000000 in
private theorem route_check_10_1 :
    routeValidCheck 1 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_10_1 : RouteValid 1 0 1 :=
  routeValid_of_check route_check_10_1

set_option maxHeartbeats 2000000 in
private theorem sound_check_10_1 :
    smallSoundCheck 1 0 1 (small10 1) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_10_1 :
    SmallSound 1 0 1 (small10 1) :=
  smallSound_of_check sound_check_10_1

set_option maxHeartbeats 2000000 in
private theorem complete_check_10_1 :
    smallCompleteCheck 1 0 1 (small10 1) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_10_1 :
    SmallComplete 1 0 1 (small10 1) :=
  smallComplete_of_check complete_check_10_1

set_option maxHeartbeats 2000000 in
theorem represents_10_1 :
    ∀ n : ℕ, 0 < n → ChildRep 1 0 1 n := by
  apply represents_all_of_route route_10_1
  · intro n s hle hrep
    exact represents_child10 (d := 2) (k := 1) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_10_1 sound_10_1 complete_10_1
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_10_2 :
    routeValidCheck 1 0 2 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_10_2 : RouteValid 1 0 2 :=
  routeValid_of_check route_check_10_2

set_option maxHeartbeats 2000000 in
private theorem sound_check_10_2 :
    smallSoundCheck 1 0 2 (small10 2) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_10_2 :
    SmallSound 1 0 2 (small10 2) :=
  smallSound_of_check sound_check_10_2

set_option maxHeartbeats 2000000 in
private theorem complete_check_10_2 :
    smallCompleteCheck 1 0 2 (small10 2) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_10_2 :
    SmallComplete 1 0 2 (small10 2) :=
  smallComplete_of_check complete_check_10_2

set_option maxHeartbeats 2000000 in
theorem represents_10_2 :
    ∀ n : ℕ, 0 < n → ChildRep 1 0 2 n := by
  apply represents_all_of_route route_10_2
  · intro n s hle hrep
    exact represents_child10 (d := 6) (k := 2) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_10_2 sound_10_2 complete_10_2
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_10_3 :
    routeValidCheck 1 0 3 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_10_3 : RouteValid 1 0 3 :=
  routeValid_of_check route_check_10_3

set_option maxHeartbeats 2000000 in
private theorem sound_check_10_3 :
    smallSoundCheck 1 0 3 (small10 3) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_10_3 :
    SmallSound 1 0 3 (small10 3) :=
  smallSound_of_check sound_check_10_3

set_option maxHeartbeats 2000000 in
private theorem complete_check_10_3 :
    smallCompleteCheck 1 0 3 (small10 3) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_10_3 :
    SmallComplete 1 0 3 (small10 3) :=
  smallComplete_of_check complete_check_10_3

set_option maxHeartbeats 2000000 in
theorem represents_10_3 :
    ∀ n : ℕ, 0 < n → ChildRep 1 0 3 n := by
  apply represents_all_of_route route_10_3
  · intro n s hle hrep
    exact represents_child10 (d := 10) (k := 3) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_10_3 sound_10_3 complete_10_3
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_10_4 :
    routeValidCheck 1 0 4 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_10_4 : RouteValid 1 0 4 :=
  routeValid_of_check route_check_10_4

set_option maxHeartbeats 2000000 in
private theorem sound_check_10_4 :
    smallSoundCheck 1 0 4 (small10 4) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_10_4 :
    SmallSound 1 0 4 (small10 4) :=
  smallSound_of_check sound_check_10_4

set_option maxHeartbeats 2000000 in
private theorem complete_check_10_4 :
    smallCompleteCheck 1 0 4 (small10 4) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_10_4 :
    SmallComplete 1 0 4 (small10 4) :=
  smallComplete_of_check complete_check_10_4

set_option maxHeartbeats 2000000 in
theorem represents_10_4 :
    ∀ n : ℕ, 0 < n → ChildRep 1 0 4 n := by
  apply represents_all_of_route route_10_4
  · intro n s hle hrep
    exact represents_child10 (d := 14) (k := 4) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_10_4 sound_10_4 complete_10_4
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_10_5 :
    routeValidCheck 1 0 5 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_10_5 : RouteValid 1 0 5 :=
  routeValid_of_check route_check_10_5

set_option maxHeartbeats 2000000 in
private theorem sound_check_10_5 :
    smallSoundCheck 1 0 5 (small10 5) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_10_5 :
    SmallSound 1 0 5 (small10 5) :=
  smallSound_of_check sound_check_10_5

set_option maxHeartbeats 2000000 in
private theorem complete_check_10_5 :
    smallCompleteCheck 1 0 5 (small10 5) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_10_5 :
    SmallComplete 1 0 5 (small10 5) :=
  smallComplete_of_check complete_check_10_5

set_option maxHeartbeats 2000000 in
theorem represents_10_5 :
    ∀ n : ℕ, 0 < n → ChildRep 1 0 5 n := by
  apply represents_all_of_route route_10_5
  · intro n s hle hrep
    exact represents_child10 (d := 18) (k := 5) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_10_5 sound_10_5 complete_10_5
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_10_6 :
    routeValidCheck 1 0 6 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_10_6 : RouteValid 1 0 6 :=
  routeValid_of_check route_check_10_6

set_option maxHeartbeats 2000000 in
private theorem sound_check_10_6 :
    smallSoundCheck 1 0 6 (small10 6) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_10_6 :
    SmallSound 1 0 6 (small10 6) :=
  smallSound_of_check sound_check_10_6

set_option maxHeartbeats 2000000 in
private theorem complete_check_10_6 :
    smallCompleteCheck 1 0 6 (small10 6) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_10_6 :
    SmallComplete 1 0 6 (small10 6) :=
  smallComplete_of_check complete_check_10_6

set_option maxHeartbeats 2000000 in
theorem represents_10_6 :
    ∀ n : ℕ, 0 < n → ChildRep 1 0 6 n := by
  apply represents_all_of_route route_10_6
  · intro n s hle hrep
    exact represents_child10 (d := 22) (k := 6) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_10_6 sound_10_6 complete_10_6
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_10_9 :
    routeValidCheck 1 0 9 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_10_9 : RouteValid 1 0 9 :=
  routeValid_of_check route_check_10_9

set_option maxHeartbeats 2000000 in
private theorem sound_check_10_9 :
    smallSoundCheck 1 0 9 (small10 9) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_10_9 :
    SmallSound 1 0 9 (small10 9) :=
  smallSound_of_check sound_check_10_9

set_option maxHeartbeats 2000000 in
private theorem complete_check_10_9 :
    smallCompleteCheck 1 0 9 (small10 9) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_10_9 :
    SmallComplete 1 0 9 (small10 9) :=
  smallComplete_of_check complete_check_10_9

set_option maxHeartbeats 2000000 in
theorem represents_10_9 :
    ∀ n : ℕ, 0 < n → ChildRep 1 0 9 n := by
  apply represents_all_of_route route_10_9
  · intro n s hle hrep
    exact represents_child10 (d := 34) (k := 9) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_10_9 sound_10_9 complete_10_9
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_10_10 :
    routeValidCheck 1 0 10 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_10_10 : RouteValid 1 0 10 :=
  routeValid_of_check route_check_10_10

set_option maxHeartbeats 2000000 in
private theorem sound_check_10_10 :
    smallSoundCheck 1 0 10 (small10 10) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_10_10 :
    SmallSound 1 0 10 (small10 10) :=
  smallSound_of_check sound_check_10_10

set_option maxHeartbeats 2000000 in
private theorem complete_check_10_10 :
    smallCompleteCheck 1 0 10 (small10 10) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_10_10 :
    SmallComplete 1 0 10 (small10 10) :=
  smallComplete_of_check complete_check_10_10

set_option maxHeartbeats 2000000 in
theorem represents_10_10 :
    ∀ n : ℕ, 0 < n → ChildRep 1 0 10 n := by
  apply represents_all_of_route route_10_10
  · intro n s hle hrep
    exact represents_child10 (d := 38) (k := 10) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_10_10 sound_10_10 complete_10_10
      hn hn4 hn25 hlt

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125
