import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosQ13UniformCriticalInputObstruction.AnalyticCore
import Conjectures.Goldbach.AlpogeRouteRatiosQ13UniformCriticalInputObstruction.CertInfra
import Conjectures.Goldbach.AlpogeRouteRatiosQ13UniformCriticalInputObstruction.PowersSmall
import Conjectures.Goldbach.AlpogeRouteRatiosQ13UniformCriticalInputObstruction.PowersPrimes

open scoped BigOperators

namespace Conjectures.Goldbach.AlpogeQ13

def czZ_a : ℕ → ℤ × ℤ
  | 1 => (10000, 0)
  | 2 => (6965, -1219)
  | 3 => (5557, -1566)
  | 4 => (4703, -1698)
  | 5 => (4115, -1751)
  | 6 => (3680, -1768)
  | 7 => (3341, -1767)
  | 8 => (3068, -1756)
  | 9 => (2843, -1740)
  | 10 => (2653, -1721)
  | 11 => (2489, -1701)
  | 12 => (2347, -1680)
  | 13 => (2223, -1659)
  | 14 => (2112, -1638)
  | _ => (0, 0)

def czZ_s : ℕ → ℤ × ℤ
  | 1 => (10000, 0)
  | 2 => (7066, 0)
  | 3 => (5767, 0)
  | 4 => (4993, 0)
  | 5 => (4465, 0)
  | 6 => (4075, 0)
  | 7 => (3772, 0)
  | 8 => (3528, 0)
  | 9 => (3326, 0)
  | 10 => (3155, 0)
  | 11 => (3008, 0)
  | 12 => (2880, 0)
  | 13 => (2767, 0)
  | 14 => (2666, 0)
  | _ => (0, 0)

lemma czZ_a_ball : ∀ n ∈ Finset.Icc (1 : ℕ) 14,
    InBall ((n : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkCZ 10000 (czZ_a n)) ((1 : ℝ) / 10000) := by
  intro n hn
  have hn14 : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
      n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by
    simp only [Finset.mem_Icc] at hn; omega
  rcases hn14 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [czZ_a, mkCZ, mkC, InBall]
  · have hb := InBall_mono (mkC_round cpow_a_2 (by norm_num) (by norm_num) (by norm_num) (d := ((51 : ℝ) / 2000000)) (x₂ := ((1393 : ℝ) / 2000)) (y₂ := (-(1219 : ℝ) / 10000)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_a 2) = (mkC ((1393 : ℝ) / 2000) (-(1219 : ℝ) / 10000)) := by
      dsimp [czZ_a, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_a_3 (by norm_num) (by norm_num) (by norm_num) (d := ((1861 : ℝ) / 100000000)) (x₂ := ((5557 : ℝ) / 10000)) (y₂ := (-(783 : ℝ) / 5000)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_a 3) = (mkC ((5557 : ℝ) / 10000) (-(783 : ℝ) / 5000)) := by
      dsimp [czZ_a, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_a_4 (by norm_num) (by norm_num) (by norm_num) (d := ((4861 : ℝ) / 100000000)) (x₂ := ((4703 : ℝ) / 10000)) (y₂ := (-(849 : ℝ) / 5000)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_a 4) = (mkC ((4703 : ℝ) / 10000) (-(849 : ℝ) / 5000)) := by
      dsimp [czZ_a, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_a_5 (by norm_num) (by norm_num) (by norm_num) (d := ((2403 : ℝ) / 100000000)) (x₂ := ((823 : ℝ) / 2000)) (y₂ := (-(1751 : ℝ) / 10000)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_a 5) = (mkC ((823 : ℝ) / 2000) (-(1751 : ℝ) / 10000)) := by
      dsimp [czZ_a, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_a_6 (by norm_num) (by norm_num) (by norm_num) (d := ((3313 : ℝ) / 100000000)) (x₂ := ((46 : ℝ) / 125)) (y₂ := (-(221 : ℝ) / 1250)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_a 6) = (mkC ((46 : ℝ) / 125) (-(221 : ℝ) / 1250)) := by
      dsimp [czZ_a, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_a_7 (by norm_num) (by norm_num) (by norm_num) (d := ((1553 : ℝ) / 100000000)) (x₂ := ((3341 : ℝ) / 10000)) (y₂ := (-(1767 : ℝ) / 10000)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_a 7) = (mkC ((3341 : ℝ) / 10000) (-(1767 : ℝ) / 10000)) := by
      dsimp [czZ_a, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_a_8 (by norm_num) (by norm_num) (by norm_num) (d := ((1093 : ℝ) / 20000000)) (x₂ := ((767 : ℝ) / 2500)) (y₂ := (-(439 : ℝ) / 2500)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_a 8) = (mkC ((767 : ℝ) / 2500) (-(439 : ℝ) / 2500)) := by
      dsimp [czZ_a, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_a_9 (by norm_num) (by norm_num) (by norm_num) (d := ((3239 : ℝ) / 100000000)) (x₂ := ((2843 : ℝ) / 10000)) (y₂ := (-(87 : ℝ) / 500)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_a 9) = (mkC ((2843 : ℝ) / 10000) (-(87 : ℝ) / 500)) := by
      dsimp [czZ_a, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_a_10 (by norm_num) (by norm_num) (by norm_num) (d := ((5861 : ℝ) / 100000000)) (x₂ := ((2653 : ℝ) / 10000)) (y₂ := (-(1721 : ℝ) / 10000)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_a 10) = (mkC ((2653 : ℝ) / 10000) (-(1721 : ℝ) / 10000)) := by
      dsimp [czZ_a, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_a_11 (by norm_num) (by norm_num) (by norm_num) (d := ((3993 : ℝ) / 100000000)) (x₂ := ((2489 : ℝ) / 10000)) (y₂ := (-(1701 : ℝ) / 10000)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_a 11) = (mkC ((2489 : ℝ) / 10000) (-(1701 : ℝ) / 10000)) := by
      dsimp [czZ_a, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_a_12 (by norm_num) (by norm_num) (by norm_num) (d := ((4387 : ℝ) / 100000000)) (x₂ := ((2347 : ℝ) / 10000)) (y₂ := (-(21 : ℝ) / 125)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_a 12) = (mkC ((2347 : ℝ) / 10000) (-(21 : ℝ) / 125)) := by
      dsimp [czZ_a, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_a_13 (by norm_num) (by norm_num) (by norm_num) (d := ((557 : ℝ) / 12500000)) (x₂ := ((2223 : ℝ) / 10000)) (y₂ := (-(1659 : ℝ) / 10000)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_a 13) = (mkC ((2223 : ℝ) / 10000) (-(1659 : ℝ) / 10000)) := by
      dsimp [czZ_a, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_a_14 (by norm_num) (by norm_num) (by norm_num) (d := ((3047 : ℝ) / 100000000)) (x₂ := ((132 : ℝ) / 625)) (y₂ := (-(819 : ℝ) / 5000)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_a 14) = (mkC ((132 : ℝ) / 625) (-(819 : ℝ) / 5000)) := by
      dsimp [czZ_a, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb

lemma czZ_s_ball : ∀ n ∈ Finset.Icc (1 : ℕ) 14,
    InBall ((n : ℂ) ^ (-(513 / 1024 : ℂ))) (mkCZ 10000 (czZ_s n)) ((1 : ℝ) / 10000) := by
  intro n hn
  have hn14 : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
      n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by
    simp only [Finset.mem_Icc] at hn; omega
  rcases hn14 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [czZ_s, mkCZ, mkC, InBall]
  · have hb := InBall_mono (mkC_round cpow_s_2 (by norm_num) (by norm_num) (by norm_num) (d := ((7 : ℝ) / 250000)) (x₂ := ((3533 : ℝ) / 5000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_s 2) = (mkC ((3533 : ℝ) / 5000) (0 : ℝ)) := by
      dsimp [czZ_s, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_s_3 (by norm_num) (by norm_num) (by norm_num) (d := ((1 : ℝ) / 31250)) (x₂ := ((5767 : ℝ) / 10000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_s 3) = (mkC ((5767 : ℝ) / 10000) (0 : ℝ)) := by
      dsimp [czZ_s, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_s_4 (by norm_num) (by norm_num) (by norm_num) (d := ((3 : ℝ) / 125000)) (x₂ := ((4993 : ℝ) / 10000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_s 4) = (mkC ((4993 : ℝ) / 10000) (0 : ℝ)) := by
      dsimp [czZ_s, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_s_5 (by norm_num) (by norm_num) (by norm_num) (d := ((3 : ℝ) / 250000)) (x₂ := ((893 : ℝ) / 2000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_s 5) = (mkC ((893 : ℝ) / 2000) (0 : ℝ)) := by
      dsimp [czZ_s, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_s_6 (by norm_num) (by norm_num) (by norm_num) (d := ((17 : ℝ) / 500000)) (x₂ := ((163 : ℝ) / 400)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_s 6) = (mkC ((163 : ℝ) / 400) (0 : ℝ)) := by
      dsimp [czZ_s, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_s_7 (by norm_num) (by norm_num) (by norm_num) (d := ((47 : ℝ) / 1000000)) (x₂ := ((943 : ℝ) / 2500)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_s 7) = (mkC ((943 : ℝ) / 2500) (0 : ℝ)) := by
      dsimp [czZ_s, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_s_8 (by norm_num) (by norm_num) (by norm_num) (d := ((9 : ℝ) / 250000)) (x₂ := ((441 : ℝ) / 1250)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_s 8) = (mkC ((441 : ℝ) / 1250) (0 : ℝ)) := by
      dsimp [czZ_s, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_s_9 (by norm_num) (by norm_num) (by norm_num) (d := ((19 : ℝ) / 1000000)) (x₂ := ((1663 : ℝ) / 5000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_s 9) = (mkC ((1663 : ℝ) / 5000) (0 : ℝ)) := by
      dsimp [czZ_s, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_s_10 (by norm_num) (by norm_num) (by norm_num) (d := ((9 : ℝ) / 500000)) (x₂ := ((631 : ℝ) / 2000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_s 10) = (mkC ((631 : ℝ) / 2000) (0 : ℝ)) := by
      dsimp [czZ_s, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_s_11 (by norm_num) (by norm_num) (by norm_num) (d := ((3 : ℝ) / 500000)) (x₂ := ((188 : ℝ) / 625)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_s 11) = (mkC ((188 : ℝ) / 625) (0 : ℝ)) := by
      dsimp [czZ_s, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_s_12 (by norm_num) (by norm_num) (by norm_num) (d := ((3 : ℝ) / 125000)) (x₂ := ((36 : ℝ) / 125)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_s 12) = (mkC ((36 : ℝ) / 125) (0 : ℝ)) := by
      dsimp [czZ_s, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_s_13 (by norm_num) (by norm_num) (by norm_num) (d := ((11 : ℝ) / 250000)) (x₂ := ((2767 : ℝ) / 10000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_s 13) = (mkC ((2767 : ℝ) / 10000) (0 : ℝ)) := by
      dsimp [czZ_s, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb
  · have hb := InBall_mono (mkC_round cpow_s_14 (by norm_num) (by norm_num) (by norm_num) (d := ((13 : ℝ) / 500000)) (x₂ := ((1333 : ℝ) / 5000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 10000))) (by norm_num : ((1 : ℝ) / 10000) ≤ ((1 : ℝ) / 10000))
    have hmk : mkCZ 10000 (czZ_s 14) = (mkC ((1333 : ℝ) / 5000) (0 : ℝ)) := by
      dsimp [czZ_s, mkCZ]; apply congr_arg₂ mkC <;> norm_num
    rw [hmk]; exact hb

lemma MT_le_5_k1 : ∀ n : ℕ, ‖∑ m ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) m, χ13 ⟨1, by norm_num⟩ (j : ZMod 13) -
    ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 ⟨1, by norm_num⟩ (j : ZMod 13)) / (13 : ℂ)))‖ ≤ 5 :=
  mod13_T_periodic (χ13 ⟨1, by norm_num⟩) (χ13_ortho_sum _ (by decide)) 5
    (MT_le_5_of_int ⟨1, by norm_num⟩ (by decide)) (by norm_num)

lemma MT_le_5_k2 : ∀ n : ℕ, ‖∑ m ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) m, χ13 ⟨2, by norm_num⟩ (j : ZMod 13) -
    ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 ⟨2, by norm_num⟩ (j : ZMod 13)) / (13 : ℂ)))‖ ≤ 5 :=
  mod13_T_periodic (χ13 ⟨2, by norm_num⟩) (χ13_ortho_sum _ (by decide)) 5
    (MT_le_5_of_int ⟨2, by norm_num⟩ (by decide)) (by norm_num)

lemma MT_le_5_k3 : ∀ n : ℕ, ‖∑ m ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) m, χ13 ⟨3, by norm_num⟩ (j : ZMod 13) -
    ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 ⟨3, by norm_num⟩ (j : ZMod 13)) / (13 : ℂ)))‖ ≤ 5 :=
  mod13_T_periodic (χ13 ⟨3, by norm_num⟩) (χ13_ortho_sum _ (by decide)) 5
    (MT_le_5_of_int ⟨3, by norm_num⟩ (by decide)) (by norm_num)

lemma MT_le_5_k4 : ∀ n : ℕ, ‖∑ m ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) m, χ13 ⟨4, by norm_num⟩ (j : ZMod 13) -
    ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 ⟨4, by norm_num⟩ (j : ZMod 13)) / (13 : ℂ)))‖ ≤ 5 :=
  mod13_T_periodic (χ13 ⟨4, by norm_num⟩) (χ13_ortho_sum _ (by decide)) 5
    (MT_le_5_of_int ⟨4, by norm_num⟩ (by decide)) (by norm_num)

lemma MT_le_5_k5 : ∀ n : ℕ, ‖∑ m ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) m, χ13 ⟨5, by norm_num⟩ (j : ZMod 13) -
    ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 ⟨5, by norm_num⟩ (j : ZMod 13)) / (13 : ℂ)))‖ ≤ 5 :=
  mod13_T_periodic (χ13 ⟨5, by norm_num⟩) (χ13_ortho_sum _ (by decide)) 5
    (MT_le_5_of_int ⟨5, by norm_num⟩ (by decide)) (by norm_num)

lemma MT_le_5_k6_all : ∀ n : ℕ, ‖∑ m ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) m, χ13 ⟨6, by norm_num⟩ (j : ZMod 13) -
    ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 ⟨6, by norm_num⟩ (j : ZMod 13)) / (13 : ℂ)))‖ ≤ 5 :=
  mod13_T_periodic (χ13 ⟨6, by norm_num⟩) (χ13_ortho_sum _ (by decide)) 5 MT_le_5_k6 (by norm_num)

lemma MT_le_5_k7 : ∀ n : ℕ, ‖∑ m ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) m, χ13 ⟨7, by norm_num⟩ (j : ZMod 13) -
    ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 ⟨7, by norm_num⟩ (j : ZMod 13)) / (13 : ℂ)))‖ ≤ 5 := by
  have hst : star (χ13 ⟨5, by norm_num⟩) = χ13 ⟨7, by norm_num⟩ := by rw [star_χ13]; congr 1
  rw [← hst]; exact star_mod13_T_bound _ 5 MT_le_5_k5

lemma MT_le_5_k8 : ∀ n : ℕ, ‖∑ m ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) m, χ13 ⟨8, by norm_num⟩ (j : ZMod 13) -
    ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 ⟨8, by norm_num⟩ (j : ZMod 13)) / (13 : ℂ)))‖ ≤ 5 := by
  have hst : star (χ13 ⟨4, by norm_num⟩) = χ13 ⟨8, by norm_num⟩ := by rw [star_χ13]; congr 1
  rw [← hst]; exact star_mod13_T_bound _ 5 MT_le_5_k4

lemma MT_le_5_k9 : ∀ n : ℕ, ‖∑ m ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) m, χ13 ⟨9, by norm_num⟩ (j : ZMod 13) -
    ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 ⟨9, by norm_num⟩ (j : ZMod 13)) / (13 : ℂ)))‖ ≤ 5 := by
  have hst : star (χ13 ⟨3, by norm_num⟩) = χ13 ⟨9, by norm_num⟩ := by rw [star_χ13]; congr 1
  rw [← hst]; exact star_mod13_T_bound _ 5 MT_le_5_k3

lemma MT_le_5_k10 : ∀ n : ℕ, ‖∑ m ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) m, χ13 ⟨10, by norm_num⟩ (j : ZMod 13) -
    ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 ⟨10, by norm_num⟩ (j : ZMod 13)) / (13 : ℂ)))‖ ≤ 5 := by
  have hst : star (χ13 ⟨2, by norm_num⟩) = χ13 ⟨10, by norm_num⟩ := by rw [star_χ13]; congr 1
  rw [← hst]; exact star_mod13_T_bound _ 5 MT_le_5_k2

lemma MT_le_5_k11 : ∀ n : ℕ, ‖∑ m ∈ Finset.Icc (1 : ℕ) n, (∑ j ∈ Finset.Icc (1 : ℕ) m, χ13 ⟨11, by norm_num⟩ (j : ZMod 13) -
    ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc (1 : ℕ) r, χ13 ⟨11, by norm_num⟩ (j : ZMod 13)) / (13 : ℂ)))‖ ≤ 5 := by
  have hst : star (χ13 ⟨1, by norm_num⟩) = χ13 ⟨11, by norm_num⟩ := by rw [star_χ13]; congr 1
  rw [← hst]; exact star_mod13_T_bound _ 5 MT_le_5_k1

lemma hAbel_a_mod13 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    5 * ‖a * (a + 1)‖ / (a.re + 1) * (14 : ℝ) ^ (-a.re - 1) ≤ 5 / 91 := by
  intro a
  have hre : a.re = 1 / 2 := by simp [a]
  have hnorm : ‖a * (a + 1)‖ ≤ 6 / 7 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have h1 : (a * (a + 1)).re = 11 / 16 := by simp [a]; norm_num
    have h2 : (a * (a + 1)).im = 1 / 2 := by simp [a]; norm_num
    rw [h1, h2]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hrpow : (14 : ℝ) ^ (-a.re - 1) ≤ 1 / 52 := by
    rw [hre, show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num), ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) (le_of_sq_le_sq ?_ (Real.rpow_nonneg (by norm_num) _))
    have hsq : ((14 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 2744 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [hsq]; norm_num
  rw [hre] at hrpow ⊢
  have hnum : 5 * ‖a * (a + 1)‖ / (1 / 2 + 1) ≤ 5 * (6 / 7) / (3 / 2) := by
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  calc 5 * ‖a * (a + 1)‖ / (1 / 2 + 1) * (14 : ℝ) ^ (-(1 / 2 : ℝ) - 1)
      ≤ (5 * (6 / 7) / (3 / 2)) * (1 / 52) := mul_le_mul hnum hrpow (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    _ = 5 / 91 := by norm_num

lemma hAbel_s_mod13 :
    let s : ℂ := 513 / 1024
    5 * ‖s * (s + 1)‖ / (s.re + 1) * (14 : ℝ) ^ (-s.re - 1) ≤ 1 / 20 := by
  intro s
  have hre : s.re = 513 / 1024 := by simp [s]
  have hnorm : ‖s * (s + 1)‖ = (513 / 1024) * (1537 / 1024) := by
    have hs : s * (s + 1) = (((513 / 1024 * (1537 / 1024) : ℝ)) : ℂ) := by simp [s]; norm_num
    rw [hs, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hrpow : (14 : ℝ) ^ (-s.re - 1) ≤ 1 / 52 := by
    have h1 : (14 : ℝ) ^ (-s.re - 1) ≤ (14 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num); rw [hre]; norm_num
    refine h1.trans ?_; rw [Real.rpow_neg (by norm_num), ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) (le_of_sq_le_sq ?_ (Real.rpow_nonneg (by norm_num) _))
    have hsq : ((14 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 2744 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [hsq]; norm_num
  rw [hre] at hrpow ⊢; rw [hnorm]
  calc 5 * ((513 / 1024) * (1537 / 1024)) / (513 / 1024 + 1) * (14 : ℝ) ^ (-(513 / 1024 : ℝ) - 1)
      ≤ (5 * ((513 / 1024) * (1537 / 1024)) / (513 / 1024 + 1)) * (1 / 52) := mul_le_mul_of_nonneg_left hrpow (by norm_num)
    _ ≤ 1 / 20 := by norm_num

lemma L_a_ball_1 :
    InBall ((χ13 ⟨1, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4))
      (mkCZ 52000000000 (76020186292, 38523511361)) ((56941 : ℝ) / 1000000) :=
  mod13_LFunction_ball ⟨1, by norm_num⟩ (by decide) MT_le_5_k1 ((1 / 2 : ℂ) + Complex.I / 4)
    (by simp) (5 / 91) hAbel_a_mod13 czZ_a ((1 : ℝ) / 10000) czZ_a_ball (by decide)
    (76020186292, 38523511361) rfl ((56941 : ℝ) / 1000000) (by norm_num)

lemma L_s_ball_1 :
    InBall ((χ13 ⟨1, by norm_num⟩).LFunction (513 / 1024 : ℂ))
      (mkCZ 52000000000 (69529306773, 38951185409)) ((10399 : ℝ) / 200000) :=
  mod13_LFunction_ball ⟨1, by norm_num⟩ (by decide) MT_le_5_k1 (513 / 1024 : ℂ)
    (by norm_num) (1 / 20) hAbel_s_mod13 czZ_s ((1 : ℝ) / 10000) czZ_s_ball (by decide)
    (69529306773, 38951185409) rfl ((10399 : ℝ) / 200000) (by norm_num)

lemma L_a_ball_2 :
    InBall ((χ13 ⟨2, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4))
      (mkCZ 52000000000 (26632648848, 18168813767)) ((56941 : ℝ) / 1000000) :=
  mod13_LFunction_ball ⟨2, by norm_num⟩ (by decide) MT_le_5_k2 ((1 / 2 : ℂ) + Complex.I / 4)
    (by simp) (5 / 91) hAbel_a_mod13 czZ_a ((1 : ℝ) / 10000) czZ_a_ball (by decide)
    (26632648848, 18168813767) rfl ((56941 : ℝ) / 1000000) (by norm_num)

lemma L_s_ball_2 :
    InBall ((χ13 ⟨2, by norm_num⟩).LFunction (513 / 1024 : ℂ))
      (mkCZ 52000000000 (27180400000, 7313429032)) ((10399 : ℝ) / 200000) :=
  mod13_LFunction_ball ⟨2, by norm_num⟩ (by decide) MT_le_5_k2 (513 / 1024 : ℂ)
    (by norm_num) (1 / 20) hAbel_s_mod13 czZ_s ((1 : ℝ) / 10000) czZ_s_ball (by decide)
    (27180400000, 7313429032) rfl ((10399 : ℝ) / 200000) (by norm_num)

lemma L_a_ball_3 :
    InBall ((χ13 ⟨3, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4))
      (mkCZ 52000000000 (62197200000, 42270800000)) ((56941 : ℝ) / 1000000) :=
  mod13_LFunction_ball ⟨3, by norm_num⟩ (by decide) MT_le_5_k3 ((1 / 2 : ℂ) + Complex.I / 4)
    (by simp) (5 / 91) hAbel_a_mod13 czZ_a ((1 : ℝ) / 10000) czZ_a_ball (by decide)
    (62197200000, 42270800000) rfl ((56941 : ℝ) / 1000000) (by norm_num)

lemma L_s_ball_3 :
    InBall ((χ13 ⟨3, by norm_num⟩).LFunction (513 / 1024 : ℂ))
      (mkCZ 52000000000 (55801200000, 41412800000)) ((10399 : ℝ) / 200000) :=
  mod13_LFunction_ball ⟨3, by norm_num⟩ (by decide) MT_le_5_k3 (513 / 1024 : ℂ)
    (by norm_num) (1 / 20) hAbel_s_mod13 czZ_s ((1 : ℝ) / 10000) czZ_s_ball (by decide)
    (55801200000, 41412800000) rfl ((10399 : ℝ) / 200000) (by norm_num)

lemma L_a_ball_4 :
    InBall ((χ13 ⟨4, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4))
      (mkCZ 52000000000 (14305839262, 21242453271)) ((56941 : ℝ) / 1000000) :=
  mod13_LFunction_ball ⟨4, by norm_num⟩ (by decide) MT_le_5_k4 ((1 / 2 : ℂ) + Complex.I / 4)
    (by simp) (5 / 91) hAbel_a_mod13 czZ_a ((1 : ℝ) / 10000) czZ_a_ball (by decide)
    (14305839262, 21242453271) rfl ((56941 : ℝ) / 1000000) (by norm_num)

lemma L_s_ball_4 :
    InBall ((χ13 ⟨4, by norm_num⟩).LFunction (513 / 1024 : ℂ))
      (mkCZ 52000000000 (17118400000, 12744460690)) ((10399 : ℝ) / 200000) :=
  mod13_LFunction_ball ⟨4, by norm_num⟩ (by decide) MT_le_5_k4 (513 / 1024 : ℂ)
    (by norm_num) (1 / 20) hAbel_s_mod13 czZ_s ((1 : ℝ) / 10000) czZ_s_ball (by decide)
    (17118400000, 12744460690) rfl ((10399 : ℝ) / 200000) (by norm_num)

lemma L_a_ball_5 :
    InBall ((χ13 ⟨5, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4))
      (mkCZ 52000000000 (15209813708, -17214711361)) ((56941 : ℝ) / 1000000) :=
  mod13_LFunction_ball ⟨5, by norm_num⟩ (by decide) MT_le_5_k5 ((1 / 2 : ℂ) + Complex.I / 4)
    (by simp) (5 / 91) hAbel_a_mod13 czZ_a ((1 : ℝ) / 10000) czZ_a_ball (by decide)
    (15209813708, -17214711361) rfl ((56941 : ℝ) / 1000000) (by norm_num)

lemma L_s_ball_5 :
    InBall ((χ13 ⟨5, by norm_num⟩).LFunction (513 / 1024 : ℂ))
      (mkCZ 52000000000 (20932693227, -21753185409)) ((10399 : ℝ) / 200000) :=
  mod13_LFunction_ball ⟨5, by norm_num⟩ (by decide) MT_le_5_k5 (513 / 1024 : ℂ)
    (by norm_num) (1 / 20) hAbel_s_mod13 czZ_s ((1 : ℝ) / 10000) czZ_s_ball (by decide)
    (20932693227, -21753185409) rfl ((10399 : ℝ) / 200000) (by norm_num)

lemma L_a_ball_6 :
    InBall ((χ13 ⟨6, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4))
      (mkCZ 52000000000 (23114000000, 8096400000)) ((56941 : ℝ) / 1000000) :=
  mod13_LFunction_ball ⟨6, by norm_num⟩ (by decide) MT_le_5_k6_all ((1 / 2 : ℂ) + Complex.I / 4)
    (by simp) (5 / 91) hAbel_a_mod13 czZ_a ((1 : ℝ) / 10000) czZ_a_ball (by decide)
    (23114000000, 8096400000) rfl ((56941 : ℝ) / 1000000) (by norm_num)

lemma L_s_ball_6 :
    InBall ((χ13 ⟨6, by norm_num⟩).LFunction (513 / 1024 : ℂ))
      (mkCZ 52000000000 (21876400000, 0)) ((10399 : ℝ) / 200000) :=
  mod13_LFunction_ball ⟨6, by norm_num⟩ (by decide) MT_le_5_k6_all (513 / 1024 : ℂ)
    (by norm_num) (1 / 20) hAbel_s_mod13 czZ_s ((1 : ℝ) / 10000) czZ_s_ball (by decide)
    (21876400000, 0) rfl ((10399 : ℝ) / 200000) (by norm_num)

lemma L_a_ball_7 :
    InBall ((χ13 ⟨7, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4))
      (mkCZ 52000000000 (26882005798, 25723621511)) ((56941 : ℝ) / 1000000) :=
  mod13_LFunction_ball ⟨7, by norm_num⟩ (by decide) MT_le_5_k7 ((1 / 2 : ℂ) + Complex.I / 4)
    (by simp) (5 / 91) hAbel_a_mod13 czZ_a ((1 : ℝ) / 10000) czZ_a_ball (by decide)
    (26882005798, 25723621511) rfl ((56941 : ℝ) / 1000000) (by norm_num)

lemma L_s_ball_7 :
    InBall ((χ13 ⟨7, by norm_num⟩).LFunction (513 / 1024 : ℂ))
      (mkCZ 52000000000 (20932693227, 21753185409)) ((10399 : ℝ) / 200000) :=
  mod13_LFunction_ball ⟨7, by norm_num⟩ (by decide) MT_le_5_k7 (513 / 1024 : ℂ)
    (by norm_num) (1 / 20) hAbel_s_mod13 czZ_s ((1 : ℝ) / 10000) czZ_s_ball (by decide)
    (20932693227, 21753185409) rfl ((10399 : ℝ) / 200000) (by norm_num)

lemma L_a_ball_8 :
    InBall ((χ13 ⟨8, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4))
      (mkCZ 52000000000 (21204960738, -6651253271)) ((56941 : ℝ) / 1000000) :=
  mod13_LFunction_ball ⟨8, by norm_num⟩ (by decide) MT_le_5_k8 ((1 / 2 : ℂ) + Complex.I / 4)
    (by simp) (5 / 91) hAbel_a_mod13 czZ_a ((1 : ℝ) / 10000) czZ_a_ball (by decide)
    (21204960738, -6651253271) rfl ((56941 : ℝ) / 1000000) (by norm_num)

lemma L_s_ball_8 :
    InBall ((χ13 ⟨8, by norm_num⟩).LFunction (513 / 1024 : ℂ))
      (mkCZ 52000000000 (17118400000, -12744460690)) ((10399 : ℝ) / 200000) :=
  mod13_LFunction_ball ⟨8, by norm_num⟩ (by decide) MT_le_5_k8 (513 / 1024 : ℂ)
    (by norm_num) (1 / 20) hAbel_s_mod13 czZ_s ((1 : ℝ) / 10000) czZ_s_ball (by decide)
    (17118400000, -12744460690) rfl ((10399 : ℝ) / 200000) (by norm_num)

lemma L_a_ball_9 :
    InBall ((χ13 ⟨9, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4))
      (mkCZ 52000000000 (50216400000, -40658800000)) ((56941 : ℝ) / 1000000) :=
  mod13_LFunction_ball ⟨9, by norm_num⟩ (by decide) MT_le_5_k9 ((1 / 2 : ℂ) + Complex.I / 4)
    (by simp) (5 / 91) hAbel_a_mod13 czZ_a ((1 : ℝ) / 10000) czZ_a_ball (by decide)
    (50216400000, -40658800000) rfl ((56941 : ℝ) / 1000000) (by norm_num)

lemma L_s_ball_9 :
    InBall ((χ13 ⟨9, by norm_num⟩).LFunction (513 / 1024 : ℂ))
      (mkCZ 52000000000 (55801200000, -41412800000)) ((10399 : ℝ) / 200000) :=
  mod13_LFunction_ball ⟨9, by norm_num⟩ (by decide) MT_le_5_k9 (513 / 1024 : ℂ)
    (by norm_num) (1 / 20) hAbel_s_mod13 czZ_s ((1 : ℝ) / 10000) czZ_s_ball (by decide)
    (55801200000, -41412800000) rfl ((10399 : ℝ) / 200000) (by norm_num)

lemma L_a_ball_10 :
    InBall ((χ13 ⟨10, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4))
      (mkCZ 52000000000 (30811751152, 2235986233)) ((56941 : ℝ) / 1000000) :=
  mod13_LFunction_ball ⟨10, by norm_num⟩ (by decide) MT_le_5_k10 ((1 / 2 : ℂ) + Complex.I / 4)
    (by simp) (5 / 91) hAbel_a_mod13 czZ_a ((1 : ℝ) / 10000) czZ_a_ball (by decide)
    (30811751152, 2235986233) rfl ((56941 : ℝ) / 1000000) (by norm_num)

lemma L_s_ball_10 :
    InBall ((χ13 ⟨10, by norm_num⟩).LFunction (513 / 1024 : ℂ))
      (mkCZ 52000000000 (27180400000, -7313429032)) ((10399 : ℝ) / 200000) :=
  mod13_LFunction_ball ⟨10, by norm_num⟩ (by decide) MT_le_5_k10 (513 / 1024 : ℂ)
    (by norm_num) (1 / 20) hAbel_s_mod13 czZ_s ((1 : ℝ) / 10000) czZ_s_ball (by decide)
    (27180400000, -7313429032) rfl ((10399 : ℝ) / 200000) (by norm_num)

lemma L_a_ball_11 :
    InBall ((χ13 ⟨11, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4))
      (mkCZ 52000000000 (64004794202, -39471621511)) ((56941 : ℝ) / 1000000) :=
  mod13_LFunction_ball ⟨11, by norm_num⟩ (by decide) MT_le_5_k11 ((1 / 2 : ℂ) + Complex.I / 4)
    (by simp) (5 / 91) hAbel_a_mod13 czZ_a ((1 : ℝ) / 10000) czZ_a_ball (by decide)
    (64004794202, -39471621511) rfl ((56941 : ℝ) / 1000000) (by norm_num)

lemma L_s_ball_11 :
    InBall ((χ13 ⟨11, by norm_num⟩).LFunction (513 / 1024 : ℂ))
      (mkCZ 52000000000 (69529306773, -38951185409)) ((10399 : ℝ) / 200000) :=
  mod13_LFunction_ball ⟨11, by norm_num⟩ (by decide) MT_le_5_k11 (513 / 1024 : ℂ)
    (by norm_num) (1 / 20) hAbel_s_mod13 czZ_s ((1 : ℝ) / 10000) czZ_s_ball (by decide)
    (69529306773, -38951185409) rfl ((10399 : ℝ) / 200000) (by norm_num)

lemma mkCZ_norm_le {z : ℂ} {sc m M : ℝ} {p : ℤ × ℤ} {r : ℝ}
    (h : InBall z (mkCZ sc p) r) (hsc : 0 < sc) (hm0 : 0 ≤ m)
    (hm : (p.1 : ℝ) * (p.1 : ℝ) + (p.2 : ℝ) * (p.2 : ℝ) ≤ (m * sc) ^ 2)
    (hM : m + r ≤ M) : ‖z‖ ≤ M := by
  refine mkC_norm_le h hm0 ?_ hM
  have hdiv : ((p.1 : ℝ) / sc) * ((p.1 : ℝ) / sc) + ((p.2 : ℝ) / sc) * ((p.2 : ℝ) / sc) =
      ((p.1 : ℝ) * (p.1 : ℝ) + (p.2 : ℝ) * (p.2 : ℝ)) / (sc ^ 2) := by ring
  rw [hdiv, div_le_iff₀ (sq_pos_of_pos hsc)]
  exact hm.trans_eq (by ring)

lemma le_mkCZ_norm {z : ℂ} {sc d M : ℝ} {p : ℤ × ℤ} {r : ℝ}
    (h : InBall z (mkCZ sc p) r) (hsc : 0 < sc) (hd0 : 0 ≤ d)
    (hd : (d * sc) ^ 2 ≤ (p.1 : ℝ) * (p.1 : ℝ) + (p.2 : ℝ) * (p.2 : ℝ))
    (hM : M ≤ d - r) : M ≤ ‖z‖ := by
  refine le_mkC_norm h hd0 ?_ hM
  have hdiv : ((p.1 : ℝ) / sc) * ((p.1 : ℝ) / sc) + ((p.2 : ℝ) / sc) * ((p.2 : ℝ) / sc) =
      ((p.1 : ℝ) * (p.1 : ℝ) + (p.2 : ℝ) * (p.2 : ℝ)) / (sc ^ 2) := by ring
  rw [hdiv, le_div_iff₀ (sq_pos_of_pos hsc)]
  exact (by ring : d ^ 2 * sc ^ 2 = (d * sc) ^ 2).symm ▸ hd

lemma R_term_le_1 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    ‖(χ13 ⟨1, by norm_num⟩).LFunction a * (star (χ13 ⟨1, by norm_num⟩)).LFunction a /
      ((χ13 ⟨1, by norm_num⟩).LFunction s * (star (χ13 ⟨1, by norm_num⟩)).LFunction s)‖ ≤ ((11629 : ℝ) / 10000) := by
  intro a s
  have hst : star (χ13 ⟨1, by norm_num⟩) = χ13 ⟨11, by norm_num⟩ := by rw [star_χ13]; congr 1
  rw [hst, norm_div, norm_mul, norm_mul]; dsimp only [a, s]
  have h1 : ‖(χ13 ⟨1, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((1695941 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((1639 : ℝ) / 1000)) L_a_ball_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : ‖(χ13 ⟨11, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((1503141 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((7231 : ℝ) / 5000)) L_a_ball_11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((296121 : ℝ) / 200000) ≤ ‖(χ13 ⟨1, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((7663 : ℝ) / 5000)) L_s_ball_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : ((296121 : ℝ) / 200000) ≤ ‖(χ13 ⟨11, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((7663 : ℝ) / 5000)) L_s_ball_11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnum : ‖(χ13 ⟨1, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ * ‖(χ13 ⟨11, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((1695941 : ℝ) / 1000000) * ((1503141 : ℝ) / 1000000) :=
    mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
  have hden : ((296121 : ℝ) / 200000) * ((296121 : ℝ) / 200000) ≤ ‖(χ13 ⟨1, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ * ‖(χ13 ⟨11, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    mul_le_mul h3 h4 (by norm_num) (norm_nonneg _)
  exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden).trans (by norm_num)

lemma R_term_le_2 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    ‖(χ13 ⟨2, by norm_num⟩).LFunction a * (star (χ13 ⟨2, by norm_num⟩)).LFunction a /
      ((χ13 ⟨2, by norm_num⟩).LFunction s * (star (χ13 ⟨2, by norm_num⟩)).LFunction s)‖ ≤ ((1151 : ℝ) / 625) := by
  intro a s
  have hst : star (χ13 ⟨2, by norm_num⟩) = χ13 ⟨10, by norm_num⟩ := by rw [star_χ13]; congr 1
  rw [hst, norm_div, norm_mul, norm_mul]; dsimp only [a, s]
  have h1 : ‖(χ13 ⟨2, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((676941 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((31 : ℝ) / 50)) L_a_ball_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : ‖(χ13 ⟨10, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((651041 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((5941 : ℝ) / 10000)) L_a_ball_10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((97841 : ℝ) / 200000) ≤ ‖(χ13 ⟨2, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((1353 : ℝ) / 2500)) L_s_ball_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : ((97841 : ℝ) / 200000) ≤ ‖(χ13 ⟨10, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((1353 : ℝ) / 2500)) L_s_ball_10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnum : ‖(χ13 ⟨2, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ * ‖(χ13 ⟨10, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((676941 : ℝ) / 1000000) * ((651041 : ℝ) / 1000000) :=
    mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
  have hden : ((97841 : ℝ) / 200000) * ((97841 : ℝ) / 200000) ≤ ‖(χ13 ⟨2, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ * ‖(χ13 ⟨10, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    mul_le_mul h3 h4 (by norm_num) (norm_nonneg _)
  exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden).trans (by norm_num)

lemma R_term_le_3 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    ‖(χ13 ⟨3, by norm_num⟩).LFunction a * (star (χ13 ⟨3, by norm_num⟩)).LFunction a /
      ((χ13 ⟨3, by norm_num⟩).LFunction s * (star (χ13 ⟨3, by norm_num⟩)).LFunction s)‖ ≤ ((11843 : ℝ) / 10000) := by
  intro a s
  have hst : star (χ13 ⟨3, by norm_num⟩) = χ13 ⟨9, by norm_num⟩ := by rw [star_χ13]; congr 1
  rw [hst, norm_div, norm_mul, norm_mul]; dsimp only [a, s]
  have h1 : ‖(χ13 ⟨3, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((1503141 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((7231 : ℝ) / 5000)) L_a_ball_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : ‖(χ13 ⟨9, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((1299541 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((6213 : ℝ) / 5000)) L_a_ball_9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((256861 : ℝ) / 200000) ≤ ‖(χ13 ⟨3, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((13363 : ℝ) / 10000)) L_s_ball_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : ((256861 : ℝ) / 200000) ≤ ‖(χ13 ⟨9, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((13363 : ℝ) / 10000)) L_s_ball_9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnum : ‖(χ13 ⟨3, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ * ‖(χ13 ⟨9, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((1503141 : ℝ) / 1000000) * ((1299541 : ℝ) / 1000000) :=
    mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
  have hden : ((256861 : ℝ) / 200000) * ((256861 : ℝ) / 200000) ≤ ‖(χ13 ⟨3, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ * ‖(χ13 ⟨9, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    mul_le_mul h3 h4 (by norm_num) (norm_nonneg _)
  exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden).trans (by norm_num)

lemma R_term_le_4 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    ‖(χ13 ⟨4, by norm_num⟩).LFunction a * (star (χ13 ⟨4, by norm_num⟩)).LFunction a /
      ((χ13 ⟨4, by norm_num⟩).LFunction s * (star (χ13 ⟨4, by norm_num⟩)).LFunction s)‖ ≤ ((20721 : ℝ) / 10000) := by
  intro a s
  have hst : star (χ13 ⟨4, by norm_num⟩) = χ13 ⟨8, by norm_num⟩ := by rw [star_χ13]; congr 1
  rw [hst, norm_div, norm_mul, norm_mul]; dsimp only [a, s]
  have h1 : ‖(χ13 ⟨4, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((549541 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((2463 : ℝ) / 5000)) L_a_ball_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : ‖(χ13 ⟨8, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((484341 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((2137 : ℝ) / 5000)) L_a_ball_8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((71681 : ℝ) / 200000) ≤ ‖(χ13 ⟨4, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((513 : ℝ) / 1250)) L_s_ball_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : ((71681 : ℝ) / 200000) ≤ ‖(χ13 ⟨8, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((513 : ℝ) / 1250)) L_s_ball_8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnum : ‖(χ13 ⟨4, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ * ‖(χ13 ⟨8, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((549541 : ℝ) / 1000000) * ((484341 : ℝ) / 1000000) :=
    mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
  have hden : ((71681 : ℝ) / 200000) * ((71681 : ℝ) / 200000) ≤ ‖(χ13 ⟨4, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ * ‖(χ13 ⟨8, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    mul_le_mul h3 h4 (by norm_num) (norm_nonneg _)
  exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden).trans (by norm_num)

lemma R_term_le_5 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    ‖(χ13 ⟨5, by norm_num⟩).LFunction a * (star (χ13 ⟨5, by norm_num⟩)).LFunction a /
      ((χ13 ⟨5, by norm_num⟩).LFunction s * (star (χ13 ⟨5, by norm_num⟩)).LFunction s)‖ ≤ ((2759 : ℝ) / 2000) := by
  intro a s
  have hst : star (χ13 ⟨5, by norm_num⟩) = χ13 ⟨7, by norm_num⟩ := by rw [star_χ13]; congr 1
  rw [hst, norm_div, norm_mul, norm_mul]; dsimp only [a, s]
  have h1 : ‖(χ13 ⟨5, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((498741 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((2209 : ℝ) / 5000)) L_a_ball_5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : ‖(χ13 ⟨7, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((772541 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((1789 : ℝ) / 2500)) L_a_ball_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((105701 : ℝ) / 200000) ≤ ‖(χ13 ⟨5, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((1161 : ℝ) / 2000)) L_s_ball_5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : ((105701 : ℝ) / 200000) ≤ ‖(χ13 ⟨7, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((1161 : ℝ) / 2000)) L_s_ball_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnum : ‖(χ13 ⟨5, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ * ‖(χ13 ⟨7, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((498741 : ℝ) / 1000000) * ((772541 : ℝ) / 1000000) :=
    mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
  have hden : ((105701 : ℝ) / 200000) * ((105701 : ℝ) / 200000) ≤ ‖(χ13 ⟨5, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ * ‖(χ13 ⟨7, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    mul_le_mul h3 h4 (by norm_num) (norm_nonneg _)
  exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden).trans (by norm_num)

lemma R_term_le_6 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    ‖(χ13 ⟨6, by norm_num⟩).LFunction a * (star (χ13 ⟨6, by norm_num⟩)).LFunction a /
      ((χ13 ⟨6, by norm_num⟩).LFunction s * (star (χ13 ⟨6, by norm_num⟩)).LFunction s)‖ ≤ ((20503 : ℝ) / 10000) := by
  intro a s
  have hst : star (χ13 ⟨6, by norm_num⟩) = χ13 ⟨6, by norm_num⟩ := by rw [star_χ13]; congr 1
  rw [hst, norm_div, norm_mul, norm_mul]; dsimp only [a, s]
  have h1 : ‖(χ13 ⟨6, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((527941 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((471 : ℝ) / 1000)) L_a_ball_6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : ‖(χ13 ⟨6, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((527941 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((471 : ℝ) / 1000)) L_a_ball_6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((73741 : ℝ) / 200000) ≤ ‖(χ13 ⟨6, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((4207 : ℝ) / 10000)) L_s_ball_6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : ((73741 : ℝ) / 200000) ≤ ‖(χ13 ⟨6, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((4207 : ℝ) / 10000)) L_s_ball_6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnum : ‖(χ13 ⟨6, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ * ‖(χ13 ⟨6, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((527941 : ℝ) / 1000000) * ((527941 : ℝ) / 1000000) :=
    mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
  have hden : ((73741 : ℝ) / 200000) * ((73741 : ℝ) / 200000) ≤ ‖(χ13 ⟨6, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ * ‖(χ13 ⟨6, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    mul_le_mul h3 h4 (by norm_num) (norm_nonneg _)
  exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden).trans (by norm_num)

lemma R_term_le_7 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    ‖(χ13 ⟨7, by norm_num⟩).LFunction a * (star (χ13 ⟨7, by norm_num⟩)).LFunction a /
      ((χ13 ⟨7, by norm_num⟩).LFunction s * (star (χ13 ⟨7, by norm_num⟩)).LFunction s)‖ ≤ ((2759 : ℝ) / 2000) := by
  intro a s
  have hst : star (χ13 ⟨7, by norm_num⟩) = χ13 ⟨5, by norm_num⟩ := by rw [star_χ13]; congr 1
  rw [hst, norm_div, norm_mul, norm_mul]; dsimp only [a, s]
  have h1 : ‖(χ13 ⟨7, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((772541 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((1789 : ℝ) / 2500)) L_a_ball_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : ‖(χ13 ⟨5, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((498741 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((2209 : ℝ) / 5000)) L_a_ball_5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((105701 : ℝ) / 200000) ≤ ‖(χ13 ⟨7, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((1161 : ℝ) / 2000)) L_s_ball_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : ((105701 : ℝ) / 200000) ≤ ‖(χ13 ⟨5, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((1161 : ℝ) / 2000)) L_s_ball_5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnum : ‖(χ13 ⟨7, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ * ‖(χ13 ⟨5, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((772541 : ℝ) / 1000000) * ((498741 : ℝ) / 1000000) :=
    mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
  have hden : ((105701 : ℝ) / 200000) * ((105701 : ℝ) / 200000) ≤ ‖(χ13 ⟨7, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ * ‖(χ13 ⟨5, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    mul_le_mul h3 h4 (by norm_num) (norm_nonneg _)
  exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden).trans (by norm_num)

lemma R_term_le_8 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    ‖(χ13 ⟨8, by norm_num⟩).LFunction a * (star (χ13 ⟨8, by norm_num⟩)).LFunction a /
      ((χ13 ⟨8, by norm_num⟩).LFunction s * (star (χ13 ⟨8, by norm_num⟩)).LFunction s)‖ ≤ ((20721 : ℝ) / 10000) := by
  intro a s
  have hst : star (χ13 ⟨8, by norm_num⟩) = χ13 ⟨4, by norm_num⟩ := by rw [star_χ13]; congr 1
  rw [hst, norm_div, norm_mul, norm_mul]; dsimp only [a, s]
  have h1 : ‖(χ13 ⟨8, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((484341 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((2137 : ℝ) / 5000)) L_a_ball_8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : ‖(χ13 ⟨4, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((549541 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((2463 : ℝ) / 5000)) L_a_ball_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((71681 : ℝ) / 200000) ≤ ‖(χ13 ⟨8, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((513 : ℝ) / 1250)) L_s_ball_8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : ((71681 : ℝ) / 200000) ≤ ‖(χ13 ⟨4, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((513 : ℝ) / 1250)) L_s_ball_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnum : ‖(χ13 ⟨8, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ * ‖(χ13 ⟨4, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((484341 : ℝ) / 1000000) * ((549541 : ℝ) / 1000000) :=
    mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
  have hden : ((71681 : ℝ) / 200000) * ((71681 : ℝ) / 200000) ≤ ‖(χ13 ⟨8, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ * ‖(χ13 ⟨4, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    mul_le_mul h3 h4 (by norm_num) (norm_nonneg _)
  exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden).trans (by norm_num)

lemma R_term_le_9 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    ‖(χ13 ⟨9, by norm_num⟩).LFunction a * (star (χ13 ⟨9, by norm_num⟩)).LFunction a /
      ((χ13 ⟨9, by norm_num⟩).LFunction s * (star (χ13 ⟨9, by norm_num⟩)).LFunction s)‖ ≤ ((11843 : ℝ) / 10000) := by
  intro a s
  have hst : star (χ13 ⟨9, by norm_num⟩) = χ13 ⟨3, by norm_num⟩ := by rw [star_χ13]; congr 1
  rw [hst, norm_div, norm_mul, norm_mul]; dsimp only [a, s]
  have h1 : ‖(χ13 ⟨9, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((1299541 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((6213 : ℝ) / 5000)) L_a_ball_9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : ‖(χ13 ⟨3, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((1503141 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((7231 : ℝ) / 5000)) L_a_ball_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((256861 : ℝ) / 200000) ≤ ‖(χ13 ⟨9, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((13363 : ℝ) / 10000)) L_s_ball_9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : ((256861 : ℝ) / 200000) ≤ ‖(χ13 ⟨3, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((13363 : ℝ) / 10000)) L_s_ball_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnum : ‖(χ13 ⟨9, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ * ‖(χ13 ⟨3, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((1299541 : ℝ) / 1000000) * ((1503141 : ℝ) / 1000000) :=
    mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
  have hden : ((256861 : ℝ) / 200000) * ((256861 : ℝ) / 200000) ≤ ‖(χ13 ⟨9, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ * ‖(χ13 ⟨3, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    mul_le_mul h3 h4 (by norm_num) (norm_nonneg _)
  exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden).trans (by norm_num)

lemma R_term_le_10 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    ‖(χ13 ⟨10, by norm_num⟩).LFunction a * (star (χ13 ⟨10, by norm_num⟩)).LFunction a /
      ((χ13 ⟨10, by norm_num⟩).LFunction s * (star (χ13 ⟨10, by norm_num⟩)).LFunction s)‖ ≤ ((1151 : ℝ) / 625) := by
  intro a s
  have hst : star (χ13 ⟨10, by norm_num⟩) = χ13 ⟨2, by norm_num⟩ := by rw [star_χ13]; congr 1
  rw [hst, norm_div, norm_mul, norm_mul]; dsimp only [a, s]
  have h1 : ‖(χ13 ⟨10, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((651041 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((5941 : ℝ) / 10000)) L_a_ball_10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : ‖(χ13 ⟨2, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((676941 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((31 : ℝ) / 50)) L_a_ball_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((97841 : ℝ) / 200000) ≤ ‖(χ13 ⟨10, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((1353 : ℝ) / 2500)) L_s_ball_10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : ((97841 : ℝ) / 200000) ≤ ‖(χ13 ⟨2, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((1353 : ℝ) / 2500)) L_s_ball_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnum : ‖(χ13 ⟨10, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ * ‖(χ13 ⟨2, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((651041 : ℝ) / 1000000) * ((676941 : ℝ) / 1000000) :=
    mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
  have hden : ((97841 : ℝ) / 200000) * ((97841 : ℝ) / 200000) ≤ ‖(χ13 ⟨10, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ * ‖(χ13 ⟨2, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    mul_le_mul h3 h4 (by norm_num) (norm_nonneg _)
  exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden).trans (by norm_num)

lemma R_term_le_11 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    ‖(χ13 ⟨11, by norm_num⟩).LFunction a * (star (χ13 ⟨11, by norm_num⟩)).LFunction a /
      ((χ13 ⟨11, by norm_num⟩).LFunction s * (star (χ13 ⟨11, by norm_num⟩)).LFunction s)‖ ≤ ((11629 : ℝ) / 10000) := by
  intro a s
  have hst : star (χ13 ⟨11, by norm_num⟩) = χ13 ⟨1, by norm_num⟩ := by rw [star_χ13]; congr 1
  rw [hst, norm_div, norm_mul, norm_mul]; dsimp only [a, s]
  have h1 : ‖(χ13 ⟨11, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((1503141 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((7231 : ℝ) / 5000)) L_a_ball_11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : ‖(χ13 ⟨1, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((1695941 : ℝ) / 1000000) :=
    mkCZ_norm_le (m := ((1639 : ℝ) / 1000)) L_a_ball_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((296121 : ℝ) / 200000) ≤ ‖(χ13 ⟨11, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((7663 : ℝ) / 5000)) L_s_ball_11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : ((296121 : ℝ) / 200000) ≤ ‖(χ13 ⟨1, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    le_mkCZ_norm (d := ((7663 : ℝ) / 5000)) L_s_ball_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnum : ‖(χ13 ⟨11, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ * ‖(χ13 ⟨1, by norm_num⟩).LFunction ((1 / 2 : ℂ) + Complex.I / 4)‖ ≤ ((1503141 : ℝ) / 1000000) * ((1695941 : ℝ) / 1000000) :=
    mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
  have hden : ((296121 : ℝ) / 200000) * ((296121 : ℝ) / 200000) ≤ ‖(χ13 ⟨11, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ * ‖(χ13 ⟨1, by norm_num⟩).LFunction (513 / 1024 : ℂ)‖ :=
    mul_le_mul h3 h4 (by norm_num) (norm_nonneg _)
  exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden).trans (by norm_num)

open Classical in
lemma R13_bound :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    ‖∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ 13 => χ.IsPrimitive),
      χ.LFunction a * (star χ).LFunction a / (χ.LFunction s * (star χ).LFunction s)‖ ≤ 25 := by
  intro a s; rw [sum_prim13_eq]
  have hfin : (Finset.univ : Finset (Fin 12)).filter (fun k => k ≠ 0) =
      {⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩,
       ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩} := by decide
  refine (norm_sum_le _ _).trans ?_; rw [hfin]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have h1 := R_term_le_1; have h2 := R_term_le_2; have h3 := R_term_le_3; have h4 := R_term_le_4
  have h5 := R_term_le_5; have h6 := R_term_le_6; have h7 := R_term_le_7; have h8 := R_term_le_8
  have h9 := R_term_le_9; have h10 := R_term_le_10; have h11 := R_term_le_11
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11; linarith


end Conjectures.Goldbach.AlpogeQ13
