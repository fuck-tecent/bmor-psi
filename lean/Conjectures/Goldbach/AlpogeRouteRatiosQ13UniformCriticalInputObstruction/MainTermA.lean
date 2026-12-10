import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosQ13UniformCriticalInputObstruction.AnalyticCore
import Conjectures.Goldbach.AlpogeRouteRatiosQ13UniformCriticalInputObstruction.ZetaAqGamma
import Conjectures.Goldbach.AlpogeRouteRatiosQ13UniformCriticalInputObstruction.CertInfra
import Conjectures.Goldbach.AlpogeRouteRatiosQ13UniformCriticalInputObstruction.PowersSmall
import Conjectures.Goldbach.AlpogeRouteRatiosQ13UniformCriticalInputObstruction.PowersPrimes

open scoped BigOperators

namespace Conjectures.Goldbach.AlpogeQ13

lemma zetaq_2a_ball :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    InBall (riemannZeta (a + a) * (1 - (13 : ℂ) ^ (-(a + a)))) (mkC ((713117 : ℝ) / 1000000) (-(937003 : ℝ) / 500000)) ((11511 : ℝ) / 1000000) := by
  intro a
  have heta_bd := eta_abel2_bound (z := a + a) (by simp [a]) (by simp [a])
  have heta_err : (1 / 2 : ℝ) * ‖(a + a) * ((a + a) + 1)‖ / ((a + a).re + 1) * (13 : ℝ) ^ (-(a + a).re - 1) ≤ 1 / 250 := by
    have hre : (a + a).re = 1 := by simp [a]; norm_num
    have hnorm : ‖(a + a) * ((a + a) + 1)‖ ≤ 5 / 2 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have h1 : ((a + a) * ((a + a) + 1)).re = 7 / 4 := by simp [a]; norm_num
      have h2 : ((a + a) * ((a + a) + 1)).im = 3 / 2 := by simp [a]; norm_num
      rw [h1, h2]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hrp : (13 : ℝ) ^ (-(a + a).re - 1) = 1 / 169 := by
      rw [hre, show -(1 : ℝ) - 1 = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
    rw [hrp, hre, show (1 : ℝ) + 1 = 2 by norm_num]; linarith
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hhalf : InBall (1 / 2 : ℂ) (mkC (1 / 2) 0) 0 := by simp [InBall, mkC]
  have htwo : InBall (2 : ℂ) (mkC 2 0) 0 := by simp [InBall, mkC]
  have hsum : InBall ((∑ n ∈ Finset.Icc (1 : ℕ) 12, (-1 : ℂ) ^ (n - 1) / (n : ℂ) ^ (a + a)) + (1 / 2 : ℂ) / (13 : ℂ) ^ (a + a))
      (mkC ((700239 : ℝ) / 1000000) ((80937 : ℝ) / 1000000)) ((7 : ℝ) / 250000) := by
    have h_1 : (-1 : ℂ) ^ (1 - 1) / (1 : ℂ) ^ (a + a) = 1 := by simp
    have h_2 : (-1 : ℂ) ^ (2 - 1) / (2 : ℂ) ^ (a + a) = -((2 : ℂ) ^ (-(a + a))) := by
      rw [show (-1 : ℂ) ^ (2 - 1) = -1 by norm_num, neg_div, one_div, ← Complex.cpow_neg]
    have h_3 : (-1 : ℂ) ^ (3 - 1) / (3 : ℂ) ^ (a + a) = ((3 : ℂ) ^ (-(a + a))) := by
      rw [show (-1 : ℂ) ^ (3 - 1) = 1 by norm_num, one_div, ← Complex.cpow_neg]
    have h_4 : (-1 : ℂ) ^ (4 - 1) / (4 : ℂ) ^ (a + a) = -((4 : ℂ) ^ (-(a + a))) := by
      rw [show (-1 : ℂ) ^ (4 - 1) = -1 by norm_num, neg_div, one_div, ← Complex.cpow_neg]
    have h_5 : (-1 : ℂ) ^ (5 - 1) / (5 : ℂ) ^ (a + a) = ((5 : ℂ) ^ (-(a + a))) := by
      rw [show (-1 : ℂ) ^ (5 - 1) = 1 by norm_num, one_div, ← Complex.cpow_neg]
    have h_6 : (-1 : ℂ) ^ (6 - 1) / (6 : ℂ) ^ (a + a) = -((6 : ℂ) ^ (-(a + a))) := by
      rw [show (-1 : ℂ) ^ (6 - 1) = -1 by norm_num, neg_div, one_div, ← Complex.cpow_neg]
    have h_7 : (-1 : ℂ) ^ (7 - 1) / (7 : ℂ) ^ (a + a) = ((7 : ℂ) ^ (-(a + a))) := by
      rw [show (-1 : ℂ) ^ (7 - 1) = 1 by norm_num, one_div, ← Complex.cpow_neg]
    have h_8 : (-1 : ℂ) ^ (8 - 1) / (8 : ℂ) ^ (a + a) = -((8 : ℂ) ^ (-(a + a))) := by
      rw [show (-1 : ℂ) ^ (8 - 1) = -1 by norm_num, neg_div, one_div, ← Complex.cpow_neg]
    have h_9 : (-1 : ℂ) ^ (9 - 1) / (9 : ℂ) ^ (a + a) = ((9 : ℂ) ^ (-(a + a))) := by
      rw [show (-1 : ℂ) ^ (9 - 1) = 1 by norm_num, one_div, ← Complex.cpow_neg]
    have h_10 : (-1 : ℂ) ^ (10 - 1) / (10 : ℂ) ^ (a + a) = -((10 : ℂ) ^ (-(a + a))) := by
      rw [show (-1 : ℂ) ^ (10 - 1) = -1 by norm_num, neg_div, one_div, ← Complex.cpow_neg]
    have h_11 : (-1 : ℂ) ^ (11 - 1) / (11 : ℂ) ^ (a + a) = ((11 : ℂ) ^ (-(a + a))) := by
      rw [show (-1 : ℂ) ^ (11 - 1) = 1 by norm_num, one_div, ← Complex.cpow_neg]
    have h_12 : (-1 : ℂ) ^ (12 - 1) / (12 : ℂ) ^ (a + a) = -((12 : ℂ) ^ (-(a + a))) := by
      rw [show (-1 : ℂ) ^ (12 - 1) = -1 by norm_num, neg_div, one_div, ← Complex.cpow_neg]
    have h_13 : (1 / 2 : ℂ) / (13 : ℂ) ^ (a + a) = (1 / 2 : ℂ) * (13 : ℂ) ^ (-(a + a)) := by
      rw [div_eq_mul_inv, ← Complex.cpow_neg]
    have hsum_eq : (∑ n ∈ Finset.Icc (1 : ℕ) 12, (-1 : ℂ) ^ (n - 1) / (n : ℂ) ^ (a + a)) + (1 / 2 : ℂ) / (13 : ℂ) ^ (a + a) =
        (((((((((((1 - (2 : ℂ) ^ (-(a + a))) + (3 : ℂ) ^ (-(a + a))) - (4 : ℂ) ^ (-(a + a))) + (5 : ℂ) ^ (-(a + a))) - (6 : ℂ) ^ (-(a + a))) + (7 : ℂ) ^ (-(a + a))) - (8 : ℂ) ^ (-(a + a))) + (9 : ℂ) ^ (-(a + a))) - (10 : ℂ) ^ (-(a + a))) + (11 : ℂ) ^ (-(a + a))) - (12 : ℂ) ^ (-(a + a))) + (1 / 2 : ℂ) * (13 : ℂ) ^ (-(a + a)) := by
      have hIcc : Finset.Icc (1 : ℕ) 12 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
      rw [hIcc]; repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; simp only [Nat.cast_one, Nat.cast_ofNat]
      rw [h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13]; ring
    rw [hsum_eq]
    have cpow_2a_2_loc : InBall ((2 : ℂ) ^ (-(a + a))) (mkC ((7348 : ℝ) / 15625) (-(84919 : ℝ) / 500000)) ((1 : ℝ) / 250000) := by
      rw [show -(a + a) = -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) by rfl]; exact cpow_2a_2
    have cpow_2a_3_loc : InBall ((3 : ℂ) ^ (-(a + a))) (mkC ((35537 : ℝ) / 125000) (-(10877 : ℝ) / 62500)) ((3 : ℝ) / 1000000) := by
      rw [show -(a + a) = -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) by rfl]; exact cpow_2a_3
    have cpow_2a_4_loc : InBall ((4 : ℂ) ^ (-(a + a))) (mkC ((19231 : ℝ) / 100000) (-(7987 : ℝ) / 50000)) ((3 : ℝ) / 1000000) := by
      rw [show -(a + a) = -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) by rfl]; exact cpow_2a_4
    have cpow_2a_5_loc : InBall ((5 : ℂ) ^ (-(a + a))) (mkC ((138663 : ℝ) / 1000000) (-(144127 : ℝ) / 1000000)) ((1 : ℝ) / 500000) := by
      rw [show -(a + a) = -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) by rfl]; exact cpow_2a_5
    have cpow_2a_6_loc : InBall ((6 : ℂ) ^ (-(a + a))) (mkC ((52069 : ℝ) / 500000) (-(130127 : ℝ) / 1000000)) ((1 : ℝ) / 500000) := by
      rw [show -(a + a) = -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) by rfl]; exact cpow_2a_6
    have cpow_2a_7_loc : InBall ((7 : ℂ) ^ (-(a + a))) (mkC ((10051 : ℝ) / 125000) (-(118079 : ℝ) / 1000000)) ((1 : ℝ) / 500000) := by
      rw [show -(a + a) = -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) by rfl]; exact cpow_2a_7
    have cpow_2a_8_loc : InBall ((8 : ℂ) ^ (-(a + a))) (mkC ((15827 : ℝ) / 250000) (-(107783 : ℝ) / 1000000)) ((1 : ℝ) / 500000) := by
      rw [show -(a + a) = -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) by rfl]; exact cpow_2a_8
    have cpow_2a_9_loc : InBall ((9 : ℂ) ^ (-(a + a))) (mkC ((50537 : ℝ) / 1000000) (-(98953 : ℝ) / 1000000)) ((1 : ℝ) / 500000) := by
      rw [show -(a + a) = -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) by rfl]; exact cpow_2a_9
    have cpow_2a_10_loc : InBall ((10 : ℂ) ^ (-(a + a))) (mkC ((40731 : ℝ) / 1000000) (-(91329 : ℝ) / 1000000)) ((1 : ℝ) / 500000) := by
      rw [show -(a + a) = -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) by rfl]; exact cpow_2a_10
    have cpow_2a_11_loc : InBall ((11 : ℂ) ^ (-(a + a))) (mkC ((33031 : ℝ) / 1000000) (-(10587 : ℝ) / 125000)) ((1 : ℝ) / 500000) := by
      rw [show -(a + a) = -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) by rfl]; exact cpow_2a_11
    have cpow_2a_12_loc : InBall ((12 : ℂ) ^ (-(a + a))) (mkC ((26873 : ℝ) / 1000000) (-(78881 : ℝ) / 1000000)) ((1 : ℝ) / 500000) := by
      rw [show -(a + a) = -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) by rfl]; exact cpow_2a_12
    have cpow_2a_13_loc : InBall ((13 : ℂ) ^ (-(a + a))) (mkC ((21873 : ℝ) / 1000000) (-(18437 : ℝ) / 250000)) ((1 : ℝ) / 500000) := by
      rw [show -(a + a) = -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) by rfl]; exact cpow_2a_13
    have heta : InBall (1 : ℂ) (mkC 1 0) 0 := hone
    have heta := (mkC_sub_round heta cpow_2a_2_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((8277 : ℝ) / 15625)) (y₃ := ((84919 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 250000)))
    have heta := (mkC_add_round heta cpow_2a_3_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((101753 : ℝ) / 125000)) (y₃ := (-(2097 : ℝ) / 500000)) (r₃ := ((7 : ℝ) / 1000000)))
    have heta := (mkC_sub_round heta cpow_2a_4_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((310857 : ℝ) / 500000)) (y₃ := ((77773 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 100000)))
    have heta := (mkC_add_round heta cpow_2a_5_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((760377 : ℝ) / 1000000)) (y₃ := ((11419 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 250000)))
    have heta := (mkC_sub_round heta cpow_2a_6_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((656239 : ℝ) / 1000000)) (y₃ := ((70773 : ℝ) / 500000)) (r₃ := ((7 : ℝ) / 500000)))
    have heta := (mkC_add_round heta cpow_2a_7_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((736647 : ℝ) / 1000000)) (y₃ := ((23467 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 62500)))
    have heta := (mkC_sub_round heta cpow_2a_8_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((673339 : ℝ) / 1000000)) (y₃ := ((21 : ℝ) / 160)) (r₃ := ((9 : ℝ) / 500000)))
    have heta := (mkC_add_round heta cpow_2a_9_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((180969 : ℝ) / 250000)) (y₃ := ((32297 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 50000)))
    have heta := (mkC_sub_round heta cpow_2a_10_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((136629 : ℝ) / 200000)) (y₃ := ((61813 : ℝ) / 500000)) (r₃ := ((11 : ℝ) / 500000)))
    have heta := (mkC_add_round heta cpow_2a_11_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((44761 : ℝ) / 62500)) (y₃ := ((3893 : ℝ) / 100000)) (r₃ := ((3 : ℝ) / 125000)))
    have heta := (mkC_sub_round heta cpow_2a_12_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((689303 : ℝ) / 1000000)) (y₃ := ((117811 : ℝ) / 1000000)) (r₃ := ((13 : ℝ) / 500000)))
    have hh13 := (mkC_mul_round hhalf cpow_2a_13_loc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1 : ℝ) / 2)) (m₂ := ((19231 : ℝ) / 250000)) (d := ((1 : ℝ) / 2000000)) (x₃ := ((1367 : ℝ) / 125000)) (y₃ := (-(18437 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 500000)))
    exact (mkC_add_round heta hh13 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((700239 : ℝ) / 1000000)) (y₃ := ((80937 : ℝ) / 1000000)) (r₃ := ((7 : ℝ) / 250000)))
  have hEta : InBall ((1 - (2 : ℂ) ^ (1 - (a + a))) * riemannZeta (a + a))
      (mkC ((700239 : ℝ) / 1000000) ((80937 : ℝ) / 1000000)) ((1007 : ℝ) / 250000) := by
    rw [InBall]
    calc ‖(1 - (2 : ℂ) ^ (1 - (a + a))) * riemannZeta (a + a) - (mkC ((700239 : ℝ) / 1000000) ((80937 : ℝ) / 1000000))‖
        = ‖((1 - (2 : ℂ) ^ (1 - (a + a))) * riemannZeta (a + a) - ((∑ n ∈ Finset.Icc (1 : ℕ) 12, (-1 : ℂ) ^ (n - 1) / (n : ℂ) ^ (a + a)) + (1 / 2 : ℂ) / (13 : ℂ) ^ (a + a))) + (((∑ n ∈ Finset.Icc (1 : ℕ) 12, (-1 : ℂ) ^ (n - 1) / (n : ℂ) ^ (a + a)) + (1 / 2 : ℂ) / (13 : ℂ) ^ (a + a)) - (mkC ((700239 : ℝ) / 1000000) ((80937 : ℝ) / 1000000)))‖ := by ring_nf
      _ ≤ _ + _ := norm_add_le _ _
      _ ≤ ((1 : ℝ) / 250) + ((7 : ℝ) / 250000) := add_le_add (heta_bd.trans heta_err) hsum
      _ = ((1007 : ℝ) / 250000) := by norm_num
  have h2_loc : InBall ((2 : ℂ) ^ (-(a + a))) (mkC ((7348 : ℝ) / 15625) (-(84919 : ℝ) / 500000)) ((1 : ℝ) / 250000) := by
    rw [show -(a + a) = -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) by rfl]; exact cpow_2a_2
  have h13_loc : InBall ((13 : ℂ) ^ (-(a + a))) (mkC ((21873 : ℝ) / 1000000) (-(18437 : ℝ) / 250000)) ((1 : ℝ) / 500000) := by
    rw [show -(a + a) = -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) by rfl]; exact cpow_2a_13
  have ht2 : InBall ((2 : ℂ) ^ (1 - (a + a))) (mkC ((14696 : ℝ) / 15625) (-(84919 : ℝ) / 250000)) ((1 : ℝ) / 125000) := by
    rw [show (1 - (a + a) : ℂ) = 1 + (-(a + a)) by ring, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
    exact (mkC_mul_round htwo h2_loc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (2 : ℝ)) (m₂ := ((500001 : ℝ) / 1000000)) (d := (0 : ℝ)) (x₃ := ((14696 : ℝ) / 15625)) (y₃ := (-(84919 : ℝ) / 250000)) (r₃ := ((1 : ℝ) / 125000)))
  have hden := (mkC_sub_round hone ht2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((929 : ℝ) / 15625)) (y₃ := ((84919 : ℝ) / 250000)) (r₃ := ((1 : ℝ) / 125000)))
  have hden_inv := (mkC_inv_round hden (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((8621 : ℝ) / 25000)) (r_inv := ((841 : ℝ) / 12500000)) (d₃ := ((9 : ℝ) / 25000000)) (x₃ := ((124997 : ℝ) / 250000)) (y₃ := (-(571293 : ℝ) / 200000)) (r₃ := ((17 : ℝ) / 250000)))
  have hne_den : (1 - (2 : ℂ) ^ (1 - (a + a))) ≠ 0 := by
    have hl : ((43099 : ℝ) / 125000) ≤ ‖1 - (2 : ℂ) ^ (1 - (a + a))‖ := le_mkC_norm hden (d := ((431 : ℝ) / 1250)) (by norm_num) (by norm_num) (by norm_num)
    exact norm_ne_zero_iff.mp (lt_of_lt_of_le (by norm_num) hl).ne'
  have hZeta : InBall (riemannZeta (a + a)) (mkC ((116261 : ℝ) / 200000) (-(1959741 : ℝ) / 1000000)) ((1173 : ℝ) / 100000) := by
    have hm := (mkC_mul_round hEta hden_inv (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((352451 : ℝ) / 500000)) (m₂ := ((1449947 : ℝ) / 500000)) (d := ((39 : ℝ) / 100000000)) (x₃ := ((116261 : ℝ) / 200000)) (y₃ := (-(1959741 : ℝ) / 1000000)) (r₃ := ((1173 : ℝ) / 100000)))
    have hcancel : ((1 - (2 : ℂ) ^ (1 - (a + a))) * riemannZeta (a + a)) * (1 - (2 : ℂ) ^ (1 - (a + a)))⁻¹ = riemannZeta (a + a) := by
      rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hne_den, one_mul]
    rwa [hcancel] at hm
  have h13 := (mkC_sub_round hone h13_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((978127 : ℝ) / 1000000)) (y₃ := ((18437 : ℝ) / 250000)) (r₃ := ((1 : ℝ) / 500000)))
  exact (mkC_mul_round hZeta h13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((2044139 : ℝ) / 1000000)) (m₂ := ((122613 : ℝ) / 125000)) (d := ((51 : ℝ) / 100000000)) (x₃ := ((713117 : ℝ) / 1000000)) (y₃ := (-(937003 : ℝ) / 500000)) (r₃ := ((11511 : ℝ) / 1000000)))

lemma zetaq_as_ball :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (riemannZeta (a + s) * (1 - (13 : ℂ) ^ (-(a + s)))) (mkC ((37081 : ℝ) / 50000) (-(740349 : ℝ) / 200000)) ((18549 : ℝ) / 1000000) := by
  intro a s
  have heta_bd := eta_abel2_bound (z := a + s) (by simp [a, s]; norm_num) (by simp [a, s])
  have heta_err : (1 / 2 : ℝ) * ‖(a + s) * ((a + s) + 1)‖ / ((a + s).re + 1) * (13 : ℝ) ^ (-(a + s).re - 1) ≤ 1 / 300 := by
    have hre : (a + s).re = 1025 / 1024 := by simp [a, s]; norm_num
    have hnorm : ‖(a + s) * ((a + s) + 1)‖ ≤ 22 / 10 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have h1 : ((a + s) * ((a + s) + 1)).re = 2034689 / 1048576 := by simp [a, s]; norm_num
      have h2 : ((a + s) * ((a + s) + 1)).im = 1537 / 2048 := by simp [a, s]; norm_num
      rw [h1, h2]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hrp : (13 : ℝ) ^ (-(a + s).re - 1) ≤ 1 / 169 := by
      have hle : (13 : ℝ) ^ (-(a + s).re - 1) ≤ (13 : ℝ) ^ ((-2 : ℤ) : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num); rw [hre]; norm_num
      refine hle.trans_eq ?_; rw [Real.rpow_intCast]; norm_num
    have hden_ge : (2 : ℝ) ≤ (a + s).re + 1 := by rw [hre]; norm_num
    have hnum_le : (1 / 2 : ℝ) * ‖(a + s) * ((a + s) + 1)‖ / ((a + s).re + 1) ≤ 11 / 20 := by
      have h1 : (1 / 2 : ℝ) * ‖(a + s) * ((a + s) + 1)‖ ≤ 11 / 10 := by linarith
      exact (div_le_div₀ (by norm_num) h1 (by norm_num) hden_ge).trans (by norm_num)
    calc (1 / 2 : ℝ) * ‖(a + s) * ((a + s) + 1)‖ / ((a + s).re + 1) * (13 : ℝ) ^ (-(a + s).re - 1)
        ≤ (11 / 20) * (1 / 169) := mul_le_mul hnum_le hrp (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      _ ≤ 1 / 300 := by norm_num
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hhalf : InBall (1 / 2 : ℂ) (mkC (1 / 2) 0) 0 := by simp [InBall, mkC]
  have htwo : InBall (2 : ℂ) (mkC 2 0) 0 := by simp [InBall, mkC]
  have hsum : InBall ((∑ n ∈ Finset.Icc (1 : ℕ) 12, (-1 : ℂ) ^ (n - 1) / (n : ℂ) ^ (a + s)) + (1 / 2 : ℂ) / (13 : ℂ) ^ (a + s))
      (mkC ((693949 : ℝ) / 1000000) ((633 : ℝ) / 15625)) ((39 : ℝ) / 1000000) := by
    have h_1 : (-1 : ℂ) ^ (1 - 1) / (1 : ℂ) ^ (a + s) = 1 := by simp
    have h_2 : (-1 : ℂ) ^ (2 - 1) / (2 : ℂ) ^ (a + s) = -((2 : ℂ) ^ (-(a + s))) := by
      rw [show (-1 : ℂ) ^ (2 - 1) = -1 by norm_num, neg_div, one_div, ← Complex.cpow_neg]
    have h_3 : (-1 : ℂ) ^ (3 - 1) / (3 : ℂ) ^ (a + s) = ((3 : ℂ) ^ (-(a + s))) := by
      rw [show (-1 : ℂ) ^ (3 - 1) = 1 by norm_num, one_div, ← Complex.cpow_neg]
    have h_4 : (-1 : ℂ) ^ (4 - 1) / (4 : ℂ) ^ (a + s) = -((4 : ℂ) ^ (-(a + s))) := by
      rw [show (-1 : ℂ) ^ (4 - 1) = -1 by norm_num, neg_div, one_div, ← Complex.cpow_neg]
    have h_5 : (-1 : ℂ) ^ (5 - 1) / (5 : ℂ) ^ (a + s) = ((5 : ℂ) ^ (-(a + s))) := by
      rw [show (-1 : ℂ) ^ (5 - 1) = 1 by norm_num, one_div, ← Complex.cpow_neg]
    have h_6 : (-1 : ℂ) ^ (6 - 1) / (6 : ℂ) ^ (a + s) = -((6 : ℂ) ^ (-(a + s))) := by
      rw [show (-1 : ℂ) ^ (6 - 1) = -1 by norm_num, neg_div, one_div, ← Complex.cpow_neg]
    have h_7 : (-1 : ℂ) ^ (7 - 1) / (7 : ℂ) ^ (a + s) = ((7 : ℂ) ^ (-(a + s))) := by
      rw [show (-1 : ℂ) ^ (7 - 1) = 1 by norm_num, one_div, ← Complex.cpow_neg]
    have h_8 : (-1 : ℂ) ^ (8 - 1) / (8 : ℂ) ^ (a + s) = -((8 : ℂ) ^ (-(a + s))) := by
      rw [show (-1 : ℂ) ^ (8 - 1) = -1 by norm_num, neg_div, one_div, ← Complex.cpow_neg]
    have h_9 : (-1 : ℂ) ^ (9 - 1) / (9 : ℂ) ^ (a + s) = ((9 : ℂ) ^ (-(a + s))) := by
      rw [show (-1 : ℂ) ^ (9 - 1) = 1 by norm_num, one_div, ← Complex.cpow_neg]
    have h_10 : (-1 : ℂ) ^ (10 - 1) / (10 : ℂ) ^ (a + s) = -((10 : ℂ) ^ (-(a + s))) := by
      rw [show (-1 : ℂ) ^ (10 - 1) = -1 by norm_num, neg_div, one_div, ← Complex.cpow_neg]
    have h_11 : (-1 : ℂ) ^ (11 - 1) / (11 : ℂ) ^ (a + s) = ((11 : ℂ) ^ (-(a + s))) := by
      rw [show (-1 : ℂ) ^ (11 - 1) = 1 by norm_num, one_div, ← Complex.cpow_neg]
    have h_12 : (-1 : ℂ) ^ (12 - 1) / (12 : ℂ) ^ (a + s) = -((12 : ℂ) ^ (-(a + s))) := by
      rw [show (-1 : ℂ) ^ (12 - 1) = -1 by norm_num, neg_div, one_div, ← Complex.cpow_neg]
    have h_13 : (1 / 2 : ℂ) / (13 : ℂ) ^ (a + s) = (1 / 2 : ℂ) * (13 : ℂ) ^ (-(a + s)) := by
      rw [div_eq_mul_inv, ← Complex.cpow_neg]
    have hsum_eq : (∑ n ∈ Finset.Icc (1 : ℕ) 12, (-1 : ℂ) ^ (n - 1) / (n : ℂ) ^ (a + s)) + (1 / 2 : ℂ) / (13 : ℂ) ^ (a + s) =
        (((((((((((1 - (2 : ℂ) ^ (-(a + s))) + (3 : ℂ) ^ (-(a + s))) - (4 : ℂ) ^ (-(a + s))) + (5 : ℂ) ^ (-(a + s))) - (6 : ℂ) ^ (-(a + s))) + (7 : ℂ) ^ (-(a + s))) - (8 : ℂ) ^ (-(a + s))) + (9 : ℂ) ^ (-(a + s))) - (10 : ℂ) ^ (-(a + s))) + (11 : ℂ) ^ (-(a + s))) - (12 : ℂ) ^ (-(a + s))) + (1 / 2 : ℂ) * (13 : ℂ) ^ (-(a + s)) := by
      have hIcc : Finset.Icc (1 : ℕ) 12 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
      rw [hIcc]; repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; simp only [Nat.cast_one, Nat.cast_ofNat]
      rw [h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13]; ring
    rw [hsum_eq]
    have cpow_as_2_loc : InBall ((2 : ℂ) ^ (-(a + s))) (mkC ((246089 : ℝ) / 500000) (-(86151 : ℝ) / 1000000)) ((1 : ℝ) / 200000) := by
      rw [show -(a + s) = -((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ) by dsimp [a, s]; ring]; exact cpow_as_2
    have cpow_as_3_loc : InBall ((3 : ℂ) ^ (-(a + s))) (mkC ((20031 : ℝ) / 62500) (-(22577 : ℝ) / 250000)) ((1 : ℝ) / 250000) := by
      rw [show -(a + s) = -((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ) by dsimp [a, s]; ring]; exact cpow_as_3
    have cpow_as_4_loc : InBall ((4 : ℂ) ^ (-(a + s))) (mkC ((117409 : ℝ) / 500000) (-(16961 : ℝ) / 200000)) ((1 : ℝ) / 250000) := by
      rw [show -(a + s) = -((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ) by dsimp [a, s]; ring]; exact cpow_as_4
    have cpow_as_5_loc : InBall ((5 : ℂ) ^ (-(a + s))) (mkC ((183739 : ℝ) / 1000000) (-(15639 : ℝ) / 200000)) ((3 : ℝ) / 1000000) := by
      rw [show -(a + s) = -((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ) by dsimp [a, s]; ring]; exact cpow_as_5
    have cpow_as_6_loc : InBall ((6 : ℂ) ^ (-(a + s))) (mkC ((149961 : ℝ) / 1000000) (-(72059 : ℝ) / 1000000)) ((3 : ℝ) / 1000000) := by
      rw [show -(a + s) = -((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ) by dsimp [a, s]; ring]; exact cpow_as_6
    have cpow_as_7_loc : InBall ((7 : ℂ) ^ (-(a + s))) (mkC ((31511 : ℝ) / 250000) (-(66661 : ℝ) / 1000000)) ((3 : ℝ) / 1000000) := by
      rw [show -(a + s) = -((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ) by dsimp [a, s]; ring]; exact cpow_as_7
    have cpow_as_8_loc : InBall ((8 : ℂ) ^ (-(a + s))) (mkC ((54133 : ℝ) / 500000) (-(61969 : ℝ) / 1000000)) ((3 : ℝ) / 1000000) := by
      rw [show -(a + s) = -((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ) by dsimp [a, s]; ring]; exact cpow_as_8
    have cpow_as_9_loc : InBall ((9 : ℂ) ^ (-(a + s))) (mkC ((47281 : ℝ) / 500000) (-(28943 : ℝ) / 500000)) ((3 : ℝ) / 1000000) := by
      rw [show -(a + s) = -((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ) by dsimp [a, s]; ring]; exact cpow_as_9
    have cpow_as_10_loc : InBall ((10 : ℂ) ^ (-(a + s))) (mkC ((5231 : ℝ) / 62500) (-(10863 : ℝ) / 200000)) ((3 : ℝ) / 1000000) := by
      rw [show -(a + s) = -((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ) by dsimp [a, s]; ring]; exact cpow_as_10
    have cpow_as_11_loc : InBall ((11 : ℂ) ^ (-(a + s))) (mkC ((37441 : ℝ) / 500000) (-(12793 : ℝ) / 250000)) ((3 : ℝ) / 1000000) := by
      rw [show -(a + s) = -((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ) by dsimp [a, s]; ring]; exact cpow_as_11
    have cpow_as_12_loc : InBall ((12 : ℂ) ^ (-(a + s))) (mkC ((67599 : ℝ) / 1000000) (-(9677 : ℝ) / 200000)) ((3 : ℝ) / 1000000) := by
      rw [show -(a + s) = -((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ) by dsimp [a, s]; ring]; exact cpow_as_12
    have cpow_as_13_loc : InBall ((13 : ℂ) ^ (-(a + s))) (mkC ((3843 : ℝ) / 62500) (-(45899 : ℝ) / 1000000)) ((3 : ℝ) / 1000000) := by
      rw [show -(a + s) = -((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ) by dsimp [a, s]; ring]; exact cpow_as_13
    have heta : InBall (1 : ℂ) (mkC 1 0) 0 := hone
    have heta := (mkC_sub_round heta cpow_as_2_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((253911 : ℝ) / 500000)) (y₃ := ((86151 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 200000)))
    have heta := (mkC_add_round heta cpow_as_3_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((414159 : ℝ) / 500000)) (y₃ := (-(4157 : ℝ) / 1000000)) (r₃ := ((9 : ℝ) / 1000000)))
    have heta := (mkC_sub_round heta cpow_as_4_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((1187 : ℝ) / 2000)) (y₃ := ((10081 : ℝ) / 125000)) (r₃ := ((13 : ℝ) / 1000000)))
    have heta := (mkC_add_round heta cpow_as_5_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((777239 : ℝ) / 1000000)) (y₃ := ((2453 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 62500)))
    have heta := (mkC_sub_round heta cpow_as_6_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((313639 : ℝ) / 500000)) (y₃ := ((4657 : ℝ) / 62500)) (r₃ := ((19 : ℝ) / 1000000)))
    have heta := (mkC_add_round heta cpow_as_7_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((376661 : ℝ) / 500000)) (y₃ := ((7851 : ℝ) / 1000000)) (r₃ := ((11 : ℝ) / 500000)))
    have heta := (mkC_sub_round heta cpow_as_8_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((10079 : ℝ) / 15625)) (y₃ := ((3491 : ℝ) / 50000)) (r₃ := ((1 : ℝ) / 40000)))
    have heta := (mkC_add_round heta cpow_as_9_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((369809 : ℝ) / 500000)) (y₃ := ((5967 : ℝ) / 500000)) (r₃ := ((7 : ℝ) / 250000)))
    have heta := (mkC_sub_round heta cpow_as_10_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((327961 : ℝ) / 500000)) (y₃ := ((66249 : ℝ) / 1000000)) (r₃ := ((31 : ℝ) / 1000000)))
    have heta := (mkC_add_round heta cpow_as_11_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((182701 : ℝ) / 250000)) (y₃ := ((15077 : ℝ) / 1000000)) (r₃ := ((17 : ℝ) / 500000)))
    have heta := (mkC_sub_round heta cpow_as_12_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((132641 : ℝ) / 200000)) (y₃ := ((31731 : ℝ) / 500000)) (r₃ := ((37 : ℝ) / 1000000)))
    have hh13 := (mkC_mul_round hhalf cpow_as_13_loc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1 : ℝ) / 2)) (m₂ := ((7673 : ℝ) / 100000)) (d := ((1 : ℝ) / 2000000)) (x₃ := ((3843 : ℝ) / 125000)) (y₃ := (-(459 : ℝ) / 20000)) (r₃ := ((1 : ℝ) / 500000)))
    exact (mkC_add_round heta hh13 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((693949 : ℝ) / 1000000)) (y₃ := ((633 : ℝ) / 15625)) (r₃ := ((39 : ℝ) / 1000000)))
  have hEta : InBall ((1 - (2 : ℂ) ^ (1 - (a + s))) * riemannZeta (a + s))
      (mkC ((693949 : ℝ) / 1000000) ((633 : ℝ) / 15625)) ((10117 : ℝ) / 3000000) := by
    rw [InBall]
    calc ‖(1 - (2 : ℂ) ^ (1 - (a + s))) * riemannZeta (a + s) - (mkC ((693949 : ℝ) / 1000000) ((633 : ℝ) / 15625))‖
        = ‖((1 - (2 : ℂ) ^ (1 - (a + s))) * riemannZeta (a + s) - ((∑ n ∈ Finset.Icc (1 : ℕ) 12, (-1 : ℂ) ^ (n - 1) / (n : ℂ) ^ (a + s)) + (1 / 2 : ℂ) / (13 : ℂ) ^ (a + s))) + (((∑ n ∈ Finset.Icc (1 : ℕ) 12, (-1 : ℂ) ^ (n - 1) / (n : ℂ) ^ (a + s)) + (1 / 2 : ℂ) / (13 : ℂ) ^ (a + s)) - (mkC ((693949 : ℝ) / 1000000) ((633 : ℝ) / 15625)))‖ := by ring_nf
      _ ≤ _ + _ := norm_add_le _ _
      _ ≤ ((1 : ℝ) / 300) + ((39 : ℝ) / 1000000) := add_le_add (heta_bd.trans heta_err) hsum
      _ = ((10117 : ℝ) / 3000000) := by norm_num
  have h2_loc : InBall ((2 : ℂ) ^ (-(a + s))) (mkC ((246089 : ℝ) / 500000) (-(86151 : ℝ) / 1000000)) ((1 : ℝ) / 200000) := by
    rw [show -(a + s) = -((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ) by dsimp [a, s]; ring]; exact cpow_as_2
  have h13_loc : InBall ((13 : ℂ) ^ (-(a + s))) (mkC ((3843 : ℝ) / 62500) (-(45899 : ℝ) / 1000000)) ((3 : ℝ) / 1000000) := by
    rw [show -(a + s) = -((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ) by dsimp [a, s]; ring]; exact cpow_as_13
  have ht2 : InBall ((2 : ℂ) ^ (1 - (a + s))) (mkC ((246089 : ℝ) / 250000) (-(86151 : ℝ) / 500000)) ((1 : ℝ) / 100000) := by
    rw [show (1 - (a + s) : ℂ) = 1 + (-(a + s)) by ring, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
    exact (mkC_mul_round htwo h2_loc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (2 : ℝ)) (m₂ := ((249831 : ℝ) / 500000)) (d := (0 : ℝ)) (x₃ := ((246089 : ℝ) / 250000)) (y₃ := (-(86151 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 100000)))
  have hden := (mkC_sub_round hone ht2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((3911 : ℝ) / 250000)) (y₃ := ((86151 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 100000)))
  have hden_inv := (mkC_inv_round hden (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((17301 : ℝ) / 100000)) (r_inv := ((33411 : ℝ) / 100000000)) (d₃ := ((19 : ℝ) / 50000000)) (x₃ := ((522639 : ℝ) / 1000000)) (y₃ := (-(5756311 : ℝ) / 1000000)) (r₃ := ((67 : ℝ) / 200000)))
  have hne_den : (1 - (2 : ℂ) ^ (1 - (a + s))) ≠ 0 := by
    have hl : ((17299 : ℝ) / 100000) ≤ ‖1 - (2 : ℂ) ^ (1 - (a + s))‖ := le_mkC_norm hden (d := ((173 : ℝ) / 1000)) (by norm_num) (by norm_num) (by norm_num)
    exact norm_ne_zero_iff.mp (lt_of_lt_of_le (by norm_num) hl).ne'
  have hZeta : InBall (riemannZeta (a + s)) (mkC ((148971 : ℝ) / 250000) (-(3973413 : ℝ) / 1000000)) ((19727 : ℝ) / 1000000) := by
    have hm := (mkC_mul_round hEta hden_inv (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((695131 : ℝ) / 1000000)) (m₂ := ((5779989 : ℝ) / 1000000)) (d := ((1 : ℝ) / 2000000)) (x₃ := ((148971 : ℝ) / 250000)) (y₃ := (-(3973413 : ℝ) / 1000000)) (r₃ := ((19727 : ℝ) / 1000000)))
    have hcancel : ((1 - (2 : ℂ) ^ (1 - (a + s))) * riemannZeta (a + s)) * (1 - (2 : ℂ) ^ (1 - (a + s)))⁻¹ = riemannZeta (a + s) := by
      rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hne_den, one_mul]
    rwa [hcancel] at hm
  have h13 := (mkC_sub_round hone h13_loc (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((58657 : ℝ) / 62500)) (y₃ := ((45899 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 1000000)))
  exact (mkC_mul_round hZeta h13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((4017847 : ℝ) / 1000000)) (m₂ := ((469817 : ℝ) / 500000)) (d := ((31 : ℝ) / 100000000)) (x₃ := ((37081 : ℝ) / 50000)) (y₃ := (-(740349 : ℝ) / 200000)) (r₃ := ((18549 : ℝ) / 1000000)))

lemma aqTerm_ball_2 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 2) (mkC ((512349 : ℝ) / 500000) (-(1693 : ℝ) / 125000)) ((3 : ℝ) / 500000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_2 cpow_2s_2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(1429 : ℝ) / 200000)) (y₃ := (-(86151 : ℝ) / 1000000)) (r₃ := ((7 : ℝ) / 1000000)))
  have h1mx := (mkC_sub_round hone cpow_as_2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((253911 : ℝ) / 500000)) (y₃ := ((86151 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 200000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((515077 : ℝ) / 1000000)) (r_inv := ((377 : ℝ) / 20000000)) (d₃ := ((1 : ℝ) / 5000000)) (x₃ := ((382821 : ℝ) / 200000)) (y₃ := (-(81181 : ℝ) / 250000)) (r₃ := ((1 : ℝ) / 50000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((86447 : ℝ) / 1000000)) (m₂ := ((970727 : ℝ) / 500000)) (d := ((11 : ℝ) / 25000000)) (x₃ := (-(10413 : ℝ) / 250000)) (y₃ := (-(81291 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 62500)))
  have hq2 : InBall ((((2 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (2 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (2 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(12349 : ℝ) / 500000) ((1693 : ℝ) / 125000)) ((3 : ℝ) / 500000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((167833 : ℝ) / 1000000)) (m₂ := ((167833 : ℝ) / 1000000)) (d := ((27 : ℝ) / 100000000)) (x₃ := (-(12349 : ℝ) / 500000)) (y₃ := ((1693 : ℝ) / 125000)) (r₃ := ((3 : ℝ) / 500000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((512349 : ℝ) / 500000)) (y₃ := (-(1693 : ℝ) / 125000)) (r₃ := ((3 : ℝ) / 500000)))

lemma aqTerm_ball_3 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 3) (mkC ((203047 : ℝ) / 200000) (-(179 : ℝ) / 20000)) ((3 : ℝ) / 1000000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_3 cpow_2s_3 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(3031 : ℝ) / 250000)) (y₃ := (-(22577 : ℝ) / 250000)) (r₃ := ((3 : ℝ) / 500000)))
  have h1mx := (mkC_sub_round hone cpow_as_3 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((42469 : ℝ) / 62500)) (y₃ := ((22577 : ℝ) / 250000)) (r₃ := ((1 : ℝ) / 250000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((342739 : ℝ) / 500000)) (r_inv := ((213 : ℝ) / 25000000)) (d₃ := ((43 : ℝ) / 100000000)) (x₃ := ((1446119 : ℝ) / 1000000)) (y₃ := (-(192193 : ℝ) / 1000000)) (r₃ := ((9 : ℝ) / 1000000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((91119 : ℝ) / 1000000)) (m₂ := ((291767 : ℝ) / 200000)) (d := ((1 : ℝ) / 3125000)) (x₃ := (-(34889 : ℝ) / 1000000)) (y₃ := (-(64133 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 100000)))
  have hq2 : InBall ((((3 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (3 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (3 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(3047 : ℝ) / 200000) ((179 : ℝ) / 20000)) ((3 : ℝ) / 1000000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((132927 : ℝ) / 1000000)) (m₂ := ((132927 : ℝ) / 1000000)) (d := ((17 : ℝ) / 100000000)) (x₃ := (-(3047 : ℝ) / 200000)) (y₃ := ((179 : ℝ) / 20000)) (r₃ := ((3 : ℝ) / 1000000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((203047 : ℝ) / 200000)) (y₃ := (-(179 : ℝ) / 20000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma aqTerm_ball_5 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 5) (mkC ((1007881 : ℝ) / 1000000) (-(1307 : ℝ) / 250000)) ((1 : ℝ) / 500000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_5 cpow_2s_5 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(7817 : ℝ) / 500000)) (y₃ := (-(15639 : ℝ) / 200000)) (r₃ := ((1 : ℝ) / 250000)))
  have h1mx := (mkC_sub_round hone cpow_as_5 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((816261 : ℝ) / 1000000)) (y₃ := ((15639 : ℝ) / 200000)) (r₃ := ((3 : ℝ) / 1000000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((819997 : ℝ) / 1000000)) (r_inv := ((447 : ℝ) / 100000000)) (d₃ := ((13 : ℝ) / 100000000)) (x₃ := ((606979 : ℝ) / 500000)) (y₃ := (-(116293 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 200000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((79743 : ℝ) / 1000000)) (m₂ := ((304879 : ℝ) / 250000)) (d := ((7 : ℝ) / 12500000)) (x₃ := (-(28073 : ℝ) / 1000000)) (y₃ := (-(93107 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 500000)))
  have hq2 : InBall ((((5 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (5 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (5 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(7881 : ℝ) / 1000000) ((1307 : ℝ) / 250000)) ((1 : ℝ) / 500000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((3039 : ℝ) / 31250)) (m₂ := ((3039 : ℝ) / 31250)) (d := ((23 : ℝ) / 50000000)) (x₃ := (-(7881 : ℝ) / 1000000)) (y₃ := ((1307 : ℝ) / 250000)) (r₃ := ((1 : ℝ) / 500000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((1007881 : ℝ) / 1000000)) (y₃ := (-(1307 : ℝ) / 250000)) (r₃ := ((1 : ℝ) / 500000)))

lemma aqTerm_ball_7 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 7) (mkC ((251237 : ℝ) / 250000) (-(113 : ℝ) / 31250)) ((1 : ℝ) / 500000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_7 cpow_2s_7 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(16271 : ℝ) / 1000000)) (y₃ := (-(66661 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 200000)))
  have h1mx := (mkC_sub_round hone cpow_as_7 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((218489 : ℝ) / 250000)) (y₃ := ((66661 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 1000000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((438247 : ℝ) / 500000)) (r_inv := ((391 : ℝ) / 100000000)) (d₃ := ((27 : ℝ) / 100000000)) (x₃ := ((284401 : ℝ) / 250000)) (y₃ := (-(86771 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 200000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((68619 : ℝ) / 1000000)) (m₂ := ((1140909 : ℝ) / 1000000)) (d := ((1 : ℝ) / 5000000)) (x₃ := (-(12147 : ℝ) / 500000)) (y₃ := (-(37211 : ℝ) / 500000)) (r₃ := ((7 : ℝ) / 1000000)))
  have hq2 : InBall ((((7 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (7 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (7 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(1237 : ℝ) / 250000) ((113 : ℝ) / 31250)) ((1 : ℝ) / 500000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((78287 : ℝ) / 1000000)) (m₂ := ((78287 : ℝ) / 1000000)) (d := ((11 : ℝ) / 25000000)) (x₃ := (-(1237 : ℝ) / 250000)) (y₃ := ((113 : ℝ) / 31250)) (r₃ := ((1 : ℝ) / 500000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((251237 : ℝ) / 250000)) (y₃ := (-(113 : ℝ) / 31250)) (r₃ := ((1 : ℝ) / 500000)))

lemma aqTerm_ball_11 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 11) (mkC ((200509 : ℝ) / 200000) (-(1077 : ℝ) / 500000)) ((1 : ℝ) / 1000000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_11 cpow_2s_11 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(7801 : ℝ) / 500000)) (y₃ := (-(12793 : ℝ) / 250000)) (r₃ := ((1 : ℝ) / 250000)))
  have h1mx := (mkC_sub_round hone cpow_as_11 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((462559 : ℝ) / 500000)) (y₃ := ((12793 : ℝ) / 250000)) (r₃ := ((3 : ℝ) / 1000000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((231633 : ℝ) / 250000)) (r_inv := ((7 : ℝ) / 2000000)) (d₃ := ((7 : ℝ) / 100000000)) (x₃ := ((538823 : ℝ) / 500000)) (y₃ := (-(59609 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 250000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((26749 : ℝ) / 500000)) (m₂ := ((539647 : ℝ) / 500000)) (d := ((39 : ℝ) / 100000000)) (x₃ := (-(2483 : ℝ) / 125000)) (y₃ := (-(10843 : ℝ) / 200000)) (r₃ := ((1 : ℝ) / 200000)))
  have hq2 : InBall ((((11 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (11 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (11 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(509 : ℝ) / 200000) ((1077 : ℝ) / 500000)) ((1 : ℝ) / 1000000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((2887 : ℝ) / 50000)) (m₂ := ((2887 : ℝ) / 50000)) (d := ((7 : ℝ) / 20000000)) (x₃ := (-(509 : ℝ) / 200000)) (y₃ := ((1077 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 1000000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((200509 : ℝ) / 200000)) (y₃ := (-(1077 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 1000000)))

lemma aqTerm_ball_17 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 17) (mkC ((1001283 : ℝ) / 1000000) (-(1271 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_17 cpow_2s_17 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(3487 : ℝ) / 250000)) (y₃ := (-(19081 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 250000)))
  have h1mx := (mkC_sub_round hone cpow_as_17 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((955449 : ℝ) / 1000000)) (y₃ := ((19081 : ℝ) / 500000)) (r₃ := ((3 : ℝ) / 1000000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((95621 : ℝ) / 100000)) (r_inv := ((329 : ℝ) / 100000000)) (d₃ := ((39 : ℝ) / 100000000)) (x₃ := ((1044961 : ℝ) / 1000000)) (y₃ := (-(41737 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 250000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((5079 : ℝ) / 125000)) (m₂ := ((209159 : ℝ) / 200000)) (d := ((37 : ℝ) / 100000000)) (x₃ := (-(2021 : ℝ) / 125000)) (y₃ := (-(614 : ℝ) / 15625)) (r₃ := ((1 : ℝ) / 200000)))
  have hq2 : InBall ((((17 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (17 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (17 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(1283 : ℝ) / 1000000) ((1271 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((42493 : ℝ) / 1000000)) (m₂ := ((42493 : ℝ) / 1000000)) (d := ((1 : ℝ) / 2500000)) (x₃ := (-(1283 : ℝ) / 1000000)) (y₃ := ((1271 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 1000000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((1001283 : ℝ) / 1000000)) (y₃ := (-(1271 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 1000000)))

lemma aqTerm_ball_19 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 19) (mkC ((1001069 : ℝ) / 1000000) (-(221 : ℝ) / 200000)) ((1 : ℝ) / 1000000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_19 cpow_2s_19 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(6719 : ℝ) / 500000)) (y₃ := (-(8809 : ℝ) / 250000)) (r₃ := ((1 : ℝ) / 250000)))
  have h1mx := (mkC_sub_round hone cpow_as_19 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((240277 : ℝ) / 250000)) (y₃ := ((8809 : ℝ) / 250000)) (r₃ := ((3 : ℝ) / 1000000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((961753 : ℝ) / 1000000)) (r_inv := ((13 : ℝ) / 4000000)) (d₃ := ((7 : ℝ) / 25000000)) (x₃ := ((1039069 : ℝ) / 1000000)) (y₃ := (-(19047 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 250000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((2357 : ℝ) / 62500)) (m₂ := ((129971 : ℝ) / 125000)) (d := ((1 : ℝ) / 2500000)) (x₃ := (-(3061 : ℝ) / 200000)) (y₃ := (-(36101 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 200000)))
  have hq2 : InBall ((((19 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (19 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (19 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(1069 : ℝ) / 1000000) ((221 : ℝ) / 200000)) ((1 : ℝ) / 1000000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((9803 : ℝ) / 250000)) (m₂ := ((9803 : ℝ) / 250000)) (d := ((7 : ℝ) / 100000000)) (x₃ := (-(1069 : ℝ) / 1000000)) (y₃ := ((221 : ℝ) / 200000)) (r₃ := ((1 : ℝ) / 1000000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((1001069 : ℝ) / 1000000)) (y₃ := (-(221 : ℝ) / 200000)) (r₃ := ((1 : ℝ) / 1000000)))

lemma aqTerm_ball_23 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 23) (mkC ((125097 : ℝ) / 125000) (-(173 : ℝ) / 200000)) ((1 : ℝ) / 1000000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_23 cpow_2s_23 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(12517 : ℝ) / 1000000)) (y₃ := (-(30603 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 250000)))
  have h1mx := (mkC_sub_round hone cpow_as_23 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((121163 : ℝ) / 125000)) (y₃ := ((30603 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 1000000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((484893 : ℝ) / 500000)) (r_inv := ((319 : ℝ) / 100000000)) (d₃ := ((27 : ℝ) / 50000000)) (x₃ := ((1030641 : ℝ) / 1000000)) (y₃ := (-(1627 : ℝ) / 50000)) (r₃ := ((1 : ℝ) / 250000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((4133 : ℝ) / 125000)) (m₂ := ((206231 : ℝ) / 200000)) (d := ((27 : ℝ) / 50000000)) (x₃ := (-(1737 : ℝ) / 125000)) (y₃ := (-(31133 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 200000)))
  have hq2 : InBall ((((23 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (23 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (23 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(97 : ℝ) / 125000) ((173 : ℝ) / 200000)) ((1 : ℝ) / 1000000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((17047 : ℝ) / 500000)) (m₂ := ((17047 : ℝ) / 500000)) (d := ((3 : ℝ) / 10000000)) (x₃ := (-(97 : ℝ) / 125000)) (y₃ := ((173 : ℝ) / 200000)) (r₃ := ((1 : ℝ) / 1000000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((125097 : ℝ) / 125000)) (y₃ := (-(173 : ℝ) / 200000)) (r₃ := ((1 : ℝ) / 1000000)))

lemma aqTerm_ball_29 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 29) (mkC ((25013 : ℝ) / 25000) (-(319 : ℝ) / 500000)) ((1 : ℝ) / 1000000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_29 cpow_2s_29 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(11363 : ℝ) / 1000000)) (y₃ := (-(5127 : ℝ) / 200000)) (r₃ := ((1 : ℝ) / 250000)))
  have h1mx := (mkC_sub_round hone cpow_as_29 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((488553 : ℝ) / 500000)) (y₃ := ((5127 : ℝ) / 200000)) (r₃ := ((3 : ℝ) / 1000000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((488721 : ℝ) / 500000)) (r_inv := ((63 : ℝ) / 20000000)) (d₃ := ((3 : ℝ) / 6250000)) (x₃ := ((511363 : ℝ) / 500000)) (y₃ := (-(1677 : ℝ) / 62500)) (r₃ := ((1 : ℝ) / 250000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((28041 : ℝ) / 1000000)) (m₂ := ((511539 : ℝ) / 500000)) (d := ((1 : ℝ) / 3125000)) (x₃ := (-(12309 : ℝ) / 1000000)) (y₃ := (-(25913 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 200000)))
  have hq2 : InBall ((((29 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (29 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (29 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(13 : ℝ) / 25000) ((319 : ℝ) / 500000)) ((1 : ℝ) / 1000000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1793 : ℝ) / 62500)) (m₂ := ((1793 : ℝ) / 62500)) (d := ((1 : ℝ) / 12500000)) (x₃ := (-(13 : ℝ) / 25000)) (y₃ := ((319 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 1000000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((25013 : ℝ) / 25000)) (y₃ := (-(319 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 1000000)))

lemma aqTerm_ball_31 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 31) (mkC ((500231 : ℝ) / 500000) (-(583 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_31 cpow_2s_31 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(1103 : ℝ) / 100000)) (y₃ := (-(24333 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 250000)))
  have h1mx := (mkC_sub_round hone cpow_as_31 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((244747 : ℝ) / 250000)) (y₃ := ((24333 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 1000000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((97929 : ℝ) / 100000)) (r_inv := ((313 : ℝ) / 100000000)) (d₃ := ((17 : ℝ) / 50000000)) (x₃ := ((31901 : ℝ) / 31250)) (y₃ := (-(25373 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 250000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((26717 : ℝ) / 1000000)) (m₂ := ((255287 : ℝ) / 250000)) (d := ((19 : ℝ) / 100000000)) (x₃ := (-(11877 : ℝ) / 1000000)) (y₃ := (-(307 : ℝ) / 12500)) (r₃ := ((1 : ℝ) / 200000)))
  have hq2 : InBall ((((31 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (31 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (31 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(231 : ℝ) / 500000) ((583 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((13641 : ℝ) / 500000)) (m₂ := ((13641 : ℝ) / 500000)) (d := ((21 : ℝ) / 50000000)) (x₃ := (-(231 : ℝ) / 500000)) (y₃ := ((583 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 1000000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((500231 : ℝ) / 500000)) (y₃ := (-(583 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 1000000)))

lemma aqTerm_ball_37 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 37) (mkC ((62521 : ℝ) / 62500) (-(459 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_37 cpow_2s_37 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(5077 : ℝ) / 500000)) (y₃ := (-(10571 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 250000)))
  have h1mx := (mkC_sub_round hone cpow_as_37 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((983317 : ℝ) / 1000000)) (y₃ := ((10571 : ℝ) / 500000)) (r₃ := ((3 : ℝ) / 1000000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((122943 : ℝ) / 125000)) (r_inv := ((311 : ℝ) / 100000000)) (d₃ := ((1 : ℝ) / 2500000)) (x₃ := ((63531 : ℝ) / 62500)) (y₃ := (-(4371 : ℝ) / 200000)) (r₃ := ((1 : ℝ) / 250000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((11727 : ℝ) / 500000)) (m₂ := ((1016731 : ℝ) / 1000000)) (d := ((47 : ℝ) / 100000000)) (x₃ := (-(337 : ℝ) / 31250)) (y₃ := (-(21269 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 200000)))
  have hq2 : InBall ((((37 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (37 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (37 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(21 : ℝ) / 62500) ((459 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((23847 : ℝ) / 1000000)) (m₂ := ((23847 : ℝ) / 1000000)) (d := ((29 : ℝ) / 100000000)) (x₃ := (-(21 : ℝ) / 62500)) (y₃ := ((459 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 1000000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((62521 : ℝ) / 62500)) (y₃ := (-(459 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 1000000)))

lemma aqTerm_ball_41 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 41) (mkC ((500139 : ℝ) / 500000) (-(199 : ℝ) / 500000)) ((1 : ℝ) / 1000000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_41 cpow_2s_41 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(4827 : ℝ) / 500000)) (y₃ := (-(19457 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 250000)))
  have h1mx := (mkC_sub_round hone cpow_as_41 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((6159 : ℝ) / 6250)) (y₃ := ((19457 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 1000000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((30801 : ℝ) / 31250)) (r_inv := ((309 : ℝ) / 100000000)) (d₃ := ((13 : ℝ) / 25000000)) (x₃ := ((50719 : ℝ) / 50000)) (y₃ := (-(5007 : ℝ) / 250000)) (r₃ := ((1 : ℝ) / 250000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((21721 : ℝ) / 1000000)) (m₂ := ((507289 : ℝ) / 500000)) (d := ((33 : ℝ) / 50000000)) (x₃ := (-(10183 : ℝ) / 1000000)) (y₃ := (-(19543 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 200000)))
  have hq2 : InBall ((((41 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (41 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (41 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(139 : ℝ) / 500000) ((199 : ℝ) / 500000)) ((1 : ℝ) / 1000000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((22037 : ℝ) / 1000000)) (m₂ := ((22037 : ℝ) / 1000000)) (d := ((3 : ℝ) / 12500000)) (x₃ := (-(139 : ℝ) / 500000)) (y₃ := ((199 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 1000000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((500139 : ℝ) / 500000)) (y₃ := (-(199 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 1000000)))

lemma aqTerm_ball_43 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 43) (mkC ((200051 : ℝ) / 200000) (-(93 : ℝ) / 250000)) ((1 : ℝ) / 1000000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_43 cpow_2s_43 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(4713 : ℝ) / 500000)) (y₃ := (-(4679 : ℝ) / 250000)) (r₃ := ((1 : ℝ) / 250000)))
  have h1mx := (mkC_sub_round hone cpow_as_43 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((49317 : ℝ) / 50000)) (y₃ := ((4679 : ℝ) / 250000)) (r₃ := ((3 : ℝ) / 1000000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((986517 : ℝ) / 1000000)) (r_inv := ((309 : ℝ) / 100000000)) (d₃ := ((7 : ℝ) / 25000000)) (x₃ := ((253371 : ℝ) / 250000)) (y₃ := (-(19231 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 250000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((5239 : ℝ) / 250000)) (m₂ := ((1013667 : ℝ) / 1000000)) (d := ((1 : ℝ) / 10000000)) (x₃ := (-(9913 : ℝ) / 1000000)) (y₃ := (-(18787 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 200000)))
  have hq2 : InBall ((((43 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (43 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (43 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(51 : ℝ) / 200000) ((93 : ℝ) / 250000)) ((1 : ℝ) / 1000000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((10621 : ℝ) / 500000)) (m₂ := ((10621 : ℝ) / 500000)) (d := ((57 : ℝ) / 100000000)) (x₃ := (-(51 : ℝ) / 200000)) (y₃ := ((93 : ℝ) / 250000)) (r₃ := ((1 : ℝ) / 1000000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((200051 : ℝ) / 200000)) (y₃ := (-(93 : ℝ) / 250000)) (r₃ := ((1 : ℝ) / 1000000)))

lemma aqTerm_ball_47 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 47) (mkC ((200043 : ℝ) / 200000) (-(329 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_47 cpow_2s_47 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(2251 : ℝ) / 250000)) (y₃ := (-(3479 : ℝ) / 200000)) (r₃ := ((1 : ℝ) / 250000)))
  have h1mx := (mkC_sub_round hone cpow_as_47 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((987887 : ℝ) / 1000000)) (y₃ := ((3479 : ℝ) / 200000)) (r₃ := ((3 : ℝ) / 1000000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((24701 : ℝ) / 25000)) (r_inv := ((77 : ℝ) / 25000000)) (d₃ := ((41 : ℝ) / 100000000)) (x₃ := ((252987 : ℝ) / 250000)) (y₃ := (-(17819 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 250000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((4897 : ℝ) / 250000)) (m₂ := ((202421 : ℝ) / 200000)) (d := ((61 : ℝ) / 100000000)) (x₃ := (-(4711 : ℝ) / 500000)) (y₃ := (-(8721 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 200000)))
  have hq2 : InBall ((((47 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (47 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (47 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(43 : ℝ) / 200000) ((329 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((793 : ℝ) / 40000)) (m₂ := ((793 : ℝ) / 40000)) (d := ((7 : ℝ) / 12500000)) (x₃ := (-(43 : ℝ) / 200000)) (y₃ := ((329 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 1000000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((200043 : ℝ) / 200000)) (y₃ := (-(329 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 1000000)))

lemma aqTerm_ball_53 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 53) (mkC ((1000171 : ℝ) / 1000000) (-(277 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_53 cpow_2s_53 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(169 : ℝ) / 20000)) (y₃ := (-(15739 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 250000)))
  have h1mx := (mkC_sub_round hone cpow_as_53 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((30929 : ℝ) / 31250)) (y₃ := ((15739 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 1000000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((989853 : ℝ) / 1000000)) (r_inv := ((307 : ℝ) / 100000000)) (d₃ := ((37 : ℝ) / 100000000)) (x₃ := ((1010123 : ℝ) / 1000000)) (y₃ := (-(16063 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 250000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((2233 : ℝ) / 125000)) (m₂ := ((1010251 : ℝ) / 1000000)) (d := ((27 : ℝ) / 50000000)) (x₃ := (-(2197 : ℝ) / 250000)) (y₃ := (-(15763 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 200000)))
  have hq2 : InBall ((((53 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (53 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (53 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(171 : ℝ) / 1000000) ((277 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((282 : ℝ) / 15625)) (m₂ := ((282 : ℝ) / 15625)) (d := ((1 : ℝ) / 4000000)) (x₃ := (-(171 : ℝ) / 1000000)) (y₃ := ((277 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 1000000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((1000171 : ℝ) / 1000000)) (y₃ := (-(277 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 1000000)))

lemma aqTerm_ball_59 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 59) (mkC ((1000139 : ℝ) / 1000000) (-(237 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_59 cpow_2s_59 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(7971 : ℝ) / 1000000)) (y₃ := (-(719 : ℝ) / 50000)) (r₃ := ((1 : ℝ) / 250000)))
  have h1mx := (mkC_sub_round hone cpow_as_59 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((247789 : ℝ) / 250000)) (y₃ := ((719 : ℝ) / 50000)) (r₃ := ((3 : ℝ) / 1000000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((49563 : ℝ) / 50000)) (r_inv := ((153 : ℝ) / 50000000)) (d₃ := ((13 : ℝ) / 25000000)) (x₃ := ((1008711 : ℝ) / 1000000)) (y₃ := (-(2927 : ℝ) / 200000)) (r₃ := ((1 : ℝ) / 250000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((8221 : ℝ) / 500000)) (m₂ := ((504409 : ℝ) / 500000)) (d := ((41 : ℝ) / 100000000)) (x₃ := (-(8251 : ℝ) / 1000000)) (y₃ := (-(14389 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 200000)))
  have hq2 : InBall ((((59 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (59 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (59 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(139 : ℝ) / 1000000) ((237 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((16587 : ℝ) / 1000000)) (m₂ := ((16587 : ℝ) / 1000000)) (d := ((9 : ℝ) / 20000000)) (x₃ := (-(139 : ℝ) / 1000000)) (y₃ := ((237 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 1000000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((1000139 : ℝ) / 1000000)) (y₃ := (-(237 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 1000000)))

lemma aqTerm_ball_61 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 61) (mkC ((100013 : ℝ) / 100000) (-(113 : ℝ) / 500000)) ((1 : ℝ) / 1000000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_61 cpow_2s_61 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(489 : ℝ) / 62500)) (y₃ := (-(6989 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 250000)))
  have h1mx := (mkC_sub_round hone cpow_as_61 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((495781 : ℝ) / 500000)) (y₃ := ((6989 : ℝ) / 500000)) (r₃ := ((3 : ℝ) / 1000000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((49583 : ℝ) / 50000)) (r_inv := ((153 : ℝ) / 50000000)) (d₃ := ((11 : ℝ) / 25000000)) (x₃ := ((1008309 : ℝ) / 1000000)) (y₃ := (-(7107 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 250000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((16019 : ℝ) / 1000000)) (m₂ := ((100841 : ℝ) / 100000)) (d := ((1 : ℝ) / 3125000)) (x₃ := (-(1011 : ℝ) / 125000)) (y₃ := (-(13983 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 200000)))
  have hq2 : InBall ((((61 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (61 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (61 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(13 : ℝ) / 100000) ((113 : ℝ) / 500000)) ((1 : ℝ) / 1000000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((8077 : ℝ) / 500000)) (m₂ := ((8077 : ℝ) / 500000)) (d := ((11 : ℝ) / 50000000)) (x₃ := (-(13 : ℝ) / 100000)) (y₃ := ((113 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 1000000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((100013 : ℝ) / 100000)) (y₃ := (-(113 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 1000000)))

lemma aqTerm_ball_67 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 67) (mkC ((250027 : ℝ) / 250000) (-(197 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_67 cpow_2s_67 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(3711 : ℝ) / 500000)) (y₃ := (-(6451 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 250000)))
  have h1mx := (mkC_sub_round hone cpow_as_67 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((992619 : ℝ) / 1000000)) (y₃ := ((6451 : ℝ) / 500000)) (r₃ := ((3 : ℝ) / 1000000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((496351 : ℝ) / 500000)) (r_inv := ((61 : ℝ) / 20000000)) (d₃ := ((3 : ℝ) / 6250000)) (x₃ := ((503633 : ℝ) / 500000)) (y₃ := (-(3273 : ℝ) / 250000)) (r₃ := ((1 : ℝ) / 250000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((2977 : ℝ) / 200000)) (m₂ := ((125919 : ℝ) / 125000)) (d := ((23 : ℝ) / 50000000)) (x₃ := (-(1529 : ℝ) / 200000)) (y₃ := (-(12899 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 200000)))
  have hq2 : InBall ((((67 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (67 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (67 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(27 : ℝ) / 250000) ((197 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((2999 : ℝ) / 200000)) (m₂ := ((2999 : ℝ) / 200000)) (d := ((3 : ℝ) / 12500000)) (x₃ := (-(27 : ℝ) / 250000)) (y₃ := ((197 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 1000000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((250027 : ℝ) / 250000)) (y₃ := (-(197 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 1000000)))

lemma aqTerm_ball_71 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 71) (mkC ((31253 : ℝ) / 31250) (-(181 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_71 cpow_2s_71 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(7181 : ℝ) / 1000000)) (y₃ := (-(6137 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 250000)))
  have h1mx := (mkC_sub_round hone cpow_as_71 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((993213 : ℝ) / 1000000)) (y₃ := ((6137 : ℝ) / 500000)) (r₃ := ((3 : ℝ) / 1000000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((124161 : ℝ) / 125000)) (r_inv := ((61 : ℝ) / 20000000)) (d₃ := ((7 : ℝ) / 12500000)) (x₃ := ((25167 : ℝ) / 25000)) (y₃ := (-(311 : ℝ) / 25000)) (r₃ := ((1 : ℝ) / 250000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((14221 : ℝ) / 1000000)) (m₂ := ((1006757 : ℝ) / 1000000)) (d := ((49 : ℝ) / 100000000)) (x₃ := (-(3691 : ℝ) / 500000)) (y₃ := (-(12267 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 200000)))
  have hq2 : InBall ((((71 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (71 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (71 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(3 : ℝ) / 31250) ((181 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((14317 : ℝ) / 1000000)) (m₂ := ((14317 : ℝ) / 1000000)) (d := ((3 : ℝ) / 25000000)) (x₃ := (-(3 : ℝ) / 31250)) (y₃ := ((181 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 1000000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((31253 : ℝ) / 31250)) (y₃ := (-(181 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 1000000)))

lemma aqTerm_ball_73 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 73) (mkC ((1000091 : ℝ) / 1000000) (-(87 : ℝ) / 500000)) ((1 : ℝ) / 1000000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_73 cpow_2s_73 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(3533 : ℝ) / 500000)) (y₃ := (-(11983 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 250000)))
  have h1mx := (mkC_sub_round hone cpow_as_73 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((496741 : ℝ) / 500000)) (y₃ := ((11983 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 1000000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((496777 : ℝ) / 500000)) (r_inv := ((19 : ℝ) / 6250000)) (d₃ := ((7 : ℝ) / 20000000)) (x₃ := ((503207 : ℝ) / 500000)) (y₃ := (-(12139 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 250000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1739 : ℝ) / 125000)) (m₂ := ((125811 : ℝ) / 125000)) (d := ((3 : ℝ) / 12500000)) (x₃ := (-(7257 : ℝ) / 1000000)) (y₃ := (-(5987 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 200000)))
  have hq2 : InBall ((((73 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (73 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (73 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(91 : ℝ) / 1000000) ((87 : ℝ) / 500000)) ((1 : ℝ) / 1000000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((7001 : ℝ) / 500000)) (m₂ := ((7001 : ℝ) / 500000)) (d := ((9 : ℝ) / 25000000)) (x₃ := (-(91 : ℝ) / 1000000)) (y₃ := ((87 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 1000000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((1000091 : ℝ) / 1000000)) (y₃ := (-(87 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 1000000)))

lemma aqTerm_ball_79 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 79) (mkC ((1000077 : ℝ) / 1000000) (-(31 : ℝ) / 200000)) ((1 : ℝ) / 1000000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_79 cpow_2s_79 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(1687 : ℝ) / 250000)) (y₃ := (-(11189 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 250000)))
  have h1mx := (mkC_sub_round hone cpow_as_79 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((994197 : ℝ) / 1000000)) (y₃ := ((11189 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 1000000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((994259 : ℝ) / 1000000)) (r_inv := ((19 : ℝ) / 6250000)) (d₃ := ((33 : ℝ) / 50000000)) (x₃ := ((1005709 : ℝ) / 1000000)) (y₃ := (-(11319 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 250000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((13067 : ℝ) / 1000000)) (m₂ := ((1005773 : ℝ) / 1000000)) (d := ((53 : ℝ) / 100000000)) (x₃ := (-(6913 : ℝ) / 1000000)) (y₃ := (-(1397 : ℝ) / 125000)) (r₃ := ((1 : ℝ) / 200000)))
  have hq2 : InBall ((((79 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (79 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (79 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(77 : ℝ) / 1000000) ((31 : ℝ) / 200000)) ((1 : ℝ) / 1000000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((6571 : ℝ) / 500000)) (m₂ := ((6571 : ℝ) / 500000)) (d := ((1 : ℝ) / 2000000)) (x₃ := (-(77 : ℝ) / 1000000)) (y₃ := ((31 : ℝ) / 200000)) (r₃ := ((1 : ℝ) / 1000000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((1000077 : ℝ) / 1000000)) (y₃ := (-(31 : ℝ) / 200000)) (r₃ := ((1 : ℝ) / 1000000)))

lemma aqTerm_ball_83 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 83) (mkC ((100007 : ℝ) / 100000) (-(9 : ℝ) / 62500)) ((1 : ℝ) / 1000000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_83 cpow_2s_83 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(3277 : ℝ) / 500000)) (y₃ := (-(10717 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 200000)))
  have h1mx := (mkC_sub_round hone cpow_as_83 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((994609 : ℝ) / 1000000)) (y₃ := ((10717 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 250000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((497333 : ℝ) / 500000)) (r_inv := ((81 : ℝ) / 20000000)) (d₃ := ((7 : ℝ) / 12500000)) (x₃ := ((125663 : ℝ) / 125000)) (y₃ := (-(677 : ℝ) / 62500)) (r₃ := ((1 : ℝ) / 200000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((12563 : ℝ) / 1000000)) (m₂ := ((1005363 : ℝ) / 1000000)) (d := ((11 : ℝ) / 50000000)) (x₃ := (-(1341 : ℝ) / 200000)) (y₃ := (-(10703 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 500000)))
  have hq2 : InBall ((((83 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (83 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (83 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(7 : ℝ) / 100000) ((9 : ℝ) / 62500)) ((1 : ℝ) / 1000000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1263 : ℝ) / 100000)) (m₂ := ((1263 : ℝ) / 100000)) (d := ((63 : ℝ) / 100000000)) (x₃ := (-(7 : ℝ) / 100000)) (y₃ := ((9 : ℝ) / 62500)) (r₃ := ((1 : ℝ) / 1000000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((100007 : ℝ) / 100000)) (y₃ := (-(9 : ℝ) / 62500)) (r₃ := ((1 : ℝ) / 1000000)))

lemma aqTerm_ball_89 :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (aqTerm a a s s 89) (mkC ((50003 : ℝ) / 50000) (-(129 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := by
  intro a s; rw [aqTerm_eq_sub_sq (by norm_num) (by decide)]; simp only [Nat.cast_ofNat]
  have hone : InBall (1 : ℂ) (mkC 1 0) 0 := by simp [InBall, mkC]
  have hxmy := (mkC_sub_round cpow_as_89 cpow_2s_89 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := (-(3143 : ℝ) / 500000)) (y₃ := (-(63 : ℝ) / 6250)) (r₃ := ((1 : ℝ) / 200000)))
  have h1mx := (mkC_sub_round hone cpow_as_89 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((248787 : ℝ) / 250000)) (y₃ := ((63 : ℝ) / 6250)) (r₃ := ((1 : ℝ) / 250000)))
  have h1mxi := (mkC_inv_round h1mx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((995199 : ℝ) / 1000000)) (r_inv := ((101 : ℝ) / 25000000)) (d₃ := ((33 : ℝ) / 50000000)) (x₃ := ((1004773 : ℝ) / 1000000)) (y₃ := (-(10177 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 200000)))
  have hq := (mkC_mul_round hxmy h1mxi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((297 : ℝ) / 25000)) (m₂ := ((40193 : ℝ) / 40000)) (d := ((11 : ℝ) / 25000000)) (x₃ := (-(6419 : ℝ) / 1000000)) (y₃ := (-(629 : ℝ) / 62500)) (r₃ := ((3 : ℝ) / 500000)))
  have hq2 : InBall ((((89 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)) - (89 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) * (1 - (89 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ)))⁻¹) ^ 2) (mkC (-(3 : ℝ) / 50000) ((129 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := by
    rw [sq]; exact (mkC_mul_round hq hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((11937 : ℝ) / 1000000)) (m₂ := ((11937 : ℝ) / 1000000)) (d := ((11 : ℝ) / 50000000)) (x₃ := (-(3 : ℝ) / 50000)) (y₃ := ((129 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 1000000)))
  exact (mkC_sub_round hone hq2 (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₃ := ((50003 : ℝ) / 50000)) (y₃ := (-(129 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 1000000)))

noncomputable def aq13 (p : ℕ) : ℂ :=
  aqTerm ((1 / 2 : ℂ) + Complex.I / 4) ((1 / 2 : ℂ) + Complex.I / 4) (513 / 1024) (513 / 1024) p

lemma Aq_part1_ball : InBall (aq13 2 * aq13 3 * aq13 5 * aq13 7 * aq13 11 * aq13 17 * aq13 19 * aq13 23 * aq13 29 * aq13 31 * aq13 37 * aq13 41) (mkC ((1060761 : ℝ) / 1000000) (-(10157 : ℝ) / 250000)) ((1 : ℝ) / 31250) := by
  have hap : InBall (aq13 2) (mkC ((512349 : ℝ) / 500000) (-(1693 : ℝ) / 125000)) ((3 : ℝ) / 500000) := aqTerm_ball_2
  have hp_3 : InBall (aq13 3) (mkC ((203047 : ℝ) / 200000) (-(179 : ℝ) / 20000)) ((3 : ℝ) / 1000000) := aqTerm_ball_3
  have hap := (mkC_mul_round hap hp_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((256197 : ℝ) / 250000)) (m₂ := ((40611 : ℝ) / 40000)) (d := ((1 : ℝ) / 2500000)) (x₃ := ((260047 : ℝ) / 250000)) (y₃ := (-(22921 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 100000)))
  have hp_5 : InBall (aq13 5) (mkC ((1007881 : ℝ) / 1000000) (-(1307 : ℝ) / 250000)) ((1 : ℝ) / 500000) := aqTerm_ball_5
  have hap := (mkC_mul_round hap hp_5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1040441 : ℝ) / 1000000)) (m₂ := ((201579 : ℝ) / 200000)) (d := ((7 : ℝ) / 25000000)) (x₃ := ((524133 : ℝ) / 500000)) (y₃ := (-(1427 : ℝ) / 50000)) (r₃ := ((13 : ℝ) / 1000000)))
  have hp_7 : InBall (aq13 7) (mkC ((251237 : ℝ) / 250000) (-(113 : ℝ) / 31250)) ((1 : ℝ) / 500000) := aqTerm_ball_7
  have hap := (mkC_mul_round hap hp_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((209731 : ℝ) / 200000)) (m₂ := ((200991 : ℝ) / 200000)) (d := ((23 : ℝ) / 50000000)) (x₃ := ((21067 : ℝ) / 20000)) (y₃ := (-(4059 : ℝ) / 125000)) (r₃ := ((1 : ℝ) / 62500)))
  have hp_11 : InBall (aq13 11) (mkC ((200509 : ℝ) / 200000) (-(1077 : ℝ) / 500000)) ((1 : ℝ) / 1000000) := aqTerm_ball_11
  have hap := (mkC_mul_round hap hp_11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1053851 : ℝ) / 1000000)) (m₂ := ((250637 : ℝ) / 250000)) (d := ((3 : ℝ) / 6250000)) (x₃ := ((1055961 : ℝ) / 1000000)) (y₃ := (-(4353 : ℝ) / 125000)) (r₃ := ((9 : ℝ) / 500000)))
  have hp_17 : InBall (aq13 17) (mkC ((1001283 : ℝ) / 1000000) (-(1271 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := aqTerm_ball_17
  have hap := (mkC_mul_round hap hp_17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((132067 : ℝ) / 125000)) (m₂ := ((250321 : ℝ) / 250000)) (d := ((51 : ℝ) / 100000000)) (x₃ := ((132159 : ℝ) / 125000)) (y₃ := (-(36211 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 50000)))
  have hp_19 : InBall (aq13 19) (mkC ((1001069 : ℝ) / 1000000) (-(221 : ℝ) / 200000)) ((1 : ℝ) / 1000000) := aqTerm_ball_19
  have hap := (mkC_mul_round hap hp_19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((264473 : ℝ) / 250000)) (m₂ := ((100107 : ℝ) / 100000)) (d := ((11 : ℝ) / 50000000)) (x₃ := ((529181 : ℝ) / 500000)) (y₃ := (-(18709 : ℝ) / 500000)) (r₃ := ((11 : ℝ) / 500000)))
  have hp_23 : InBall (aq13 23) (mkC ((125097 : ℝ) / 125000) (-(173 : ℝ) / 200000)) ((1 : ℝ) / 1000000) := aqTerm_ball_23
  have hap := (mkC_mul_round hap hp_23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((66189 : ℝ) / 62500)) (m₂ := ((1000777 : ℝ) / 1000000)) (d := ((49 : ℝ) / 100000000)) (x₃ := ((1059151 : ℝ) / 1000000)) (y₃ := (-(38363 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 125000)))
  have hp_29 : InBall (aq13 29) (mkC ((25013 : ℝ) / 25000) (-(319 : ℝ) / 500000)) ((1 : ℝ) / 1000000) := aqTerm_ball_29
  have hap := (mkC_mul_round hap hp_29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((529923 : ℝ) / 500000)) (m₂ := ((1000521 : ℝ) / 1000000)) (d := ((43 : ℝ) / 100000000)) (x₃ := ((1059677 : ℝ) / 1000000)) (y₃ := (-(39059 : ℝ) / 1000000)) (r₃ := ((13 : ℝ) / 500000)))
  have hp_31 : InBall (aq13 31) (mkC ((500231 : ℝ) / 500000) (-(583 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := aqTerm_ball_31
  have hap := (mkC_mul_round hap hp_31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1060397 : ℝ) / 1000000)) (m₂ := ((1000463 : ℝ) / 1000000)) (d := ((13 : ℝ) / 50000000)) (x₃ := ((66259 : ℝ) / 62500)) (y₃ := (-(7939 : ℝ) / 200000)) (r₃ := ((7 : ℝ) / 250000)))
  have hp_37 : InBall (aq13 37) (mkC ((62521 : ℝ) / 62500) (-(459 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := aqTerm_ball_37
  have hap := (mkC_mul_round hap hp_37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1060887 : ℝ) / 1000000)) (m₂ := ((1000337 : ℝ) / 1000000)) (d := ((3 : ℝ) / 50000000)) (x₃ := ((530241 : ℝ) / 500000)) (y₃ := (-(8039 : ℝ) / 200000)) (r₃ := ((3 : ℝ) / 100000)))
  have hp_41 : InBall (aq13 41) (mkC ((500139 : ℝ) / 500000) (-(199 : ℝ) / 500000)) ((1 : ℝ) / 1000000) := aqTerm_ball_41
  have hap := (mkC_mul_round hap hp_41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((265311 : ℝ) / 250000)) (m₂ := ((1000279 : ℝ) / 1000000)) (d := ((31 : ℝ) / 100000000)) (x₃ := ((1060761 : ℝ) / 1000000)) (y₃ := (-(10157 : ℝ) / 250000)) (r₃ := ((1 : ℝ) / 31250)))
  exact hap

lemma Aq_part2_ball : InBall (aq13 43 * aq13 47 * aq13 53 * aq13 59 * aq13 61 * aq13 67 * aq13 71 * aq13 73 * aq13 79 * aq13 83 * aq13 89) (mkC ((250353 : ℝ) / 250000) (-(2421 : ℝ) / 1000000)) ((21 : ℝ) / 1000000) := by
  have hap : InBall (aq13 43) (mkC ((200051 : ℝ) / 200000) (-(93 : ℝ) / 250000)) ((1 : ℝ) / 1000000) := aqTerm_ball_43
  have hp_47 : InBall (aq13 47) (mkC ((200043 : ℝ) / 200000) (-(329 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := aqTerm_ball_47
  have hap := (mkC_mul_round hap hp_47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((15629 : ℝ) / 15625)) (m₂ := ((125027 : ℝ) / 125000)) (d := ((9 : ℝ) / 50000000)) (x₃ := ((100047 : ℝ) / 100000)) (y₃ := (-(701 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 1000000)))
  have hp_53 : InBall (aq13 53) (mkC ((1000171 : ℝ) / 1000000) (-(277 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := aqTerm_ball_53
  have hap := (mkC_mul_round hap hp_53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000471 : ℝ) / 1000000)) (m₂ := ((250043 : ℝ) / 250000)) (d := ((7 : ℝ) / 25000000)) (x₃ := ((1000641 : ℝ) / 1000000)) (y₃ := (-(489 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 200000)))
  have hp_59 : InBall (aq13 59) (mkC ((1000139 : ℝ) / 1000000) (-(237 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := aqTerm_ball_59
  have hap := (mkC_mul_round hap hp_59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((500321 : ℝ) / 500000)) (m₂ := ((50007 : ℝ) / 50000)) (d := ((33 : ℝ) / 100000000)) (x₃ := ((50039 : ℝ) / 50000)) (y₃ := (-(243 : ℝ) / 200000)) (r₃ := ((7 : ℝ) / 1000000)))
  have hp_61 : InBall (aq13 61) (mkC ((100013 : ℝ) / 100000) (-(113 : ℝ) / 500000)) ((1 : ℝ) / 1000000) := aqTerm_ball_61
  have hap := (mkC_mul_round hap hp_61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000781 : ℝ) / 1000000)) (m₂ := ((1000131 : ℝ) / 1000000)) (d := ((19 : ℝ) / 50000000)) (x₃ := ((100091 : ℝ) / 100000)) (y₃ := (-(1441 : ℝ) / 1000000)) (r₃ := ((9 : ℝ) / 1000000)))
  have hp_67 : InBall (aq13 67) (mkC ((250027 : ℝ) / 250000) (-(197 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := aqTerm_ball_67
  have hap := (mkC_mul_round hap hp_67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((62557 : ℝ) / 62500)) (m₂ := ((1000109 : ℝ) / 1000000)) (d := ((39 : ℝ) / 100000000)) (x₃ := ((500509 : ℝ) / 500000)) (y₃ := (-(819 : ℝ) / 500000)) (r₃ := ((11 : ℝ) / 1000000)))
  have hp_71 : InBall (aq13 71) (mkC ((31253 : ℝ) / 31250) (-(181 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := aqTerm_ball_71
  have hap := (mkC_mul_round hap hp_71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((50051 : ℝ) / 50000)) (m₂ := ((1000097 : ℝ) / 1000000)) (d := ((1 : ℝ) / 2500000)) (x₃ := ((500557 : ℝ) / 500000)) (y₃ := (-(1819 : ℝ) / 1000000)) (r₃ := ((13 : ℝ) / 1000000)))
  have hp_73 : InBall (aq13 73) (mkC ((1000091 : ℝ) / 1000000) (-(87 : ℝ) / 500000)) ((1 : ℝ) / 1000000) := aqTerm_ball_73
  have hap := (mkC_mul_round hap hp_73 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((250279 : ℝ) / 250000)) (m₂ := ((250023 : ℝ) / 250000)) (d := ((21 : ℝ) / 50000000)) (x₃ := ((200241 : ℝ) / 200000)) (y₃ := (-(1993 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 200000)))
  have hp_79 : InBall (aq13 79) (mkC ((1000077 : ℝ) / 1000000) (-(31 : ℝ) / 200000)) ((1 : ℝ) / 1000000) := aqTerm_ball_79
  have hap := (mkC_mul_round hap hp_79 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1001207 : ℝ) / 1000000)) (m₂ := ((500039 : ℝ) / 500000)) (d := ((41 : ℝ) / 100000000)) (x₃ := ((500641 : ℝ) / 500000)) (y₃ := (-(537 : ℝ) / 250000)) (r₃ := ((17 : ℝ) / 1000000)))
  have hp_83 : InBall (aq13 83) (mkC ((100007 : ℝ) / 100000) (-(9 : ℝ) / 62500)) ((1 : ℝ) / 1000000) := aqTerm_ball_83
  have hap := (mkC_mul_round hap hp_83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((200257 : ℝ) / 200000)) (m₂ := ((1000071 : ℝ) / 1000000)) (d := ((41 : ℝ) / 100000000)) (x₃ := ((125169 : ℝ) / 125000)) (y₃ := (-(573 : ℝ) / 250000)) (r₃ := ((19 : ℝ) / 1000000)))
  have hp_89 : InBall (aq13 89) (mkC ((50003 : ℝ) / 50000) (-(129 : ℝ) / 1000000)) ((1 : ℝ) / 1000000) := aqTerm_ball_89
  have hap := (mkC_mul_round hap hp_89 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((200271 : ℝ) / 200000)) (m₂ := ((1000061 : ℝ) / 1000000)) (d := ((19 : ℝ) / 50000000)) (x₃ := ((250353 : ℝ) / 250000)) (y₃ := (-(2421 : ℝ) / 1000000)) (r₃ := ((21 : ℝ) / 1000000)))
  exact hap

lemma Aq_prod_eq :
    ∏ p ∈ (Finset.range 97).filter (fun p => Nat.Prime p ∧ ¬ p ∣ 13), aq13 p =
      (aq13 2 * aq13 3 * aq13 5 * aq13 7 * aq13 11 * aq13 17 * aq13 19 * aq13 23 * aq13 29 * aq13 31 * aq13 37 * aq13 41) * (aq13 43 * aq13 47 * aq13 53 * aq13 59 * aq13 61 * aq13 67 * aq13 71 * aq13 73 * aq13 79 * aq13 83 * aq13 89) := by
  have hfilt : (Finset.range 97).filter (fun p => Nat.Prime p ∧ ¬ p ∣ 13) =
      {2, 3, 5, 7, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89} := by decide
  rw [hfilt]; repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]; ring

lemma aqTerm_tail_ball_mkC :
    InBall (∏' n : ℕ, aqTerm ((1 / 2 : ℂ) + Complex.I / 4) ((1 / 2 : ℂ) + Complex.I / 4) (513 / 1024) (513 / 1024) (n + 97)) (mkC 1 0) (1 / 45) := by
  rw [show (mkC 1 0 : ℂ) = (1 : ℂ) by simp [mkC]]
  exact aqTerm_tail_ball

lemma Aq_ball :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (∏' p : ℕ, aqTerm a a s s p) (mkC ((13277 : ℝ) / 12500) (-(43253 : ℝ) / 1000000)) ((74 : ℝ) / 3125) := by
  intro a s; rw [aqTerm_split_tail]
  rw [show (∏ p ∈ (Finset.range 97).filter (fun p => Nat.Prime p ∧ ¬ p ∣ 13), aqTerm ((1 / 2 : ℂ) + Complex.I / 4) ((1 / 2 : ℂ) + Complex.I / 4) (513 / 1024) (513 / 1024) p) =
      ∏ p ∈ (Finset.range 97).filter (fun p => Nat.Prime p ∧ ¬ p ∣ 13), aq13 p from rfl, Aq_prod_eq]
  have hap := (mkC_mul_round Aq_part1_ball Aq_part2_ball (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1061539 : ℝ) / 1000000)) (m₂ := ((200283 : ℝ) / 200000)) (d := ((1 : ℝ) / 1562500)) (x₃ := ((13277 : ℝ) / 12500)) (y₃ := (-(43253 : ℝ) / 1000000)) (r₃ := ((11 : ℝ) / 200000)))
  exact (mkC_mul_round hap aqTerm_tail_ball_mkC (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1063041 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := (0 : ℝ)) (x₃ := ((13277 : ℝ) / 12500)) (y₃ := (-(43253 : ℝ) / 1000000)) (r₃ := ((74 : ℝ) / 3125)))

lemma Z_ball :
    let a : ℂ := (1 / 2 : ℂ) + Complex.I / 4
    let s : ℂ := 513 / 1024
    InBall (riemannZeta (a + a) * (1 - (13 : ℂ) ^ (-(a + a))) * (riemannZeta (s + s) * (1 - (13 : ℂ) ^ (-(s + s)))) /
      ((riemannZeta (a + s) * (1 - (13 : ℂ) ^ (-(a + s)))) * (riemannZeta (a + s) * (1 - (13 : ℂ) ^ (-(a + s))))) *
      ∏' p : ℕ, aqTerm a a s s p) (mkC ((5127001 : ℝ) / 1000000) ((35275159 : ℝ) / 500000)) ((1512993 : ℝ) / 500000) := by
  intro a s
  have hz2s : InBall (riemannZeta (s + s) * (1 - (13 : ℂ) ^ (-(s + s)))) (mkC 473 0) 2 := by
    have hss : s + s = ((513 / 512 : ℝ) : ℂ) := by dsimp [s]; push_cast; ring
    rw [hss]; simpa [InBall, mkC] using zeta_q_2s_bound
  have has2 := (mkC_mul_round zetaq_as_ball zetaq_as_ball (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((471913 : ℝ) / 125000)) (m₂ := ((471913 : ℝ) / 125000)) (d := ((1 : ℝ) / 3125000)) (x₃ := (-(3288229 : ℝ) / 250000)) (y₃ := (-(343161 : ℝ) / 62500)) (r₃ := ((140401 : ℝ) / 1000000)))
  have has2_inv := (mkC_inv_round has2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := ((3563229 : ℝ) / 250000)) (r_inv := ((34901 : ℝ) / 50000000)) (d₃ := ((33 : ℝ) / 100000000)) (x₃ := (-(32373 : ℝ) / 500000)) (y₃ := ((6757 : ℝ) / 250000)) (r₃ := ((699 : ℝ) / 1000000)))
  have hnum := (mkC_mul_round zetaq_2a_ball hz2s (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((2005103 : ℝ) / 1000000)) (m₂ := (473 : ℝ)) (d := (0 : ℝ)) (x₃ := ((337304341 : ℝ) / 1000000)) (y₃ := (-(443202419 : ℝ) / 500000)) (r₃ := ((9477931 : ℝ) / 1000000)))
  have hquo := (mkC_mul_round hnum has2_inv (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((948413283 : ℝ) / 1000000)) (m₂ := ((70161 : ℝ) / 1000000)) (d := ((39 : ℝ) / 100000000)) (x₃ := ((2118643 : ℝ) / 1000000)) (y₃ := ((66507829 : ℝ) / 1000000)) (r₃ := ((333637 : ℝ) / 250000)))
  rw [div_eq_mul_inv]
  exact (mkC_mul_round hquo Aq_ball (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((33270783 : ℝ) / 500000)) (m₂ := ((1063041 : ℝ) / 1000000)) (d := ((3 : ℝ) / 100000000)) (x₃ := ((5127001 : ℝ) / 1000000)) (y₃ := ((35275159 : ℝ) / 500000)) (r₃ := ((1512993 : ℝ) / 500000)))


end Conjectures.Goldbach.AlpogeQ13
