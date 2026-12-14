import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.WeylVaughan
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part023
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part024
import Mathlib

/- HuaLinearMinorArcs. Adapted from Hua1938WaringGoldbachFivePrimeSquares, including a linear phase. -/
section
namespace Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

open Finset MeasureTheory Filter
open scoped BigOperators ComplexConjugate

noncomputable section

private lemma minorArc_typeI_helper_linear (P U q : ℕ) (a : ℤ) (α γ C_d C_log : ℝ)
    (hP1 : 1 ≤ P) (hP_pos : (0 : ℝ) < (P : ℝ)) (hP_ge1 : (1 : ℝ) ≤ (P : ℝ))
    (hUV_le_rpow : ((U * U : ℕ) : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 80)) (hUVP : U * U ≤ P)
    (hq1 : 1 ≤ q) (hqpos : (0 : ℝ) < (q : ℝ)) (hcop : Int.gcd a q = 1)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (hq_ge : (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32) ≤ (q : ℝ))
    (hq_le : (q : ℝ) ≤ 6 * (P : ℝ) ^ ((63 : ℝ) / 32))
    (hCd_ge1 : (1 : ℝ) ≤ C_d) (hClog_ge1 : (1 : ℝ) ≤ C_log)
    (hlogP : 1 + Real.log (P : ℝ) ≤ C_log * (P : ℝ) ^ ((1 : ℝ) / 5000))
    (hlogq : 1 + Real.log (q : ℝ) ≤ C_log * (P : ℝ) ^ ((1 : ℝ) / 5000))
    (hdiv_bound : ∀ r : ℕ, 1 ≤ r → r ≤ 4 * P ^ 2 →
      (r.divisors.card : ℝ) ≤ C_d * (P : ℝ) ^ ((1 : ℝ) / 5000))
    (M : ℕ) (hM1 : 1 ≤ M) (hMle : M ≤ U * U) (A B : ℕ → ℕ)
    (hAB : ∀ m ∈ Icc 1 M, 1 ≤ A m ∧ B m ≤ P / m) :
    (∑ m ∈ Icc 1 M, ‖∑ k ∈ Icc (A m) (B m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))‖) ≤
      (Real.sqrt (1000 * C_d * C_log) + 1) * (P : ℝ) ^ ((998 : ℝ) / 1000) := by
  let C_I : ℝ := Real.sqrt (1000 * C_d * C_log) + 1
  have hCI_pos : 0 < C_I := by dsimp only [C_I]; positivity
  change _ ≤ C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)
  have hMP : M ≤ P := hMle.trans hUVP
  have hM_rpow : (M : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 80) :=
    (by exact_mod_cast hMle : (M : ℝ) ≤ ((U * U : ℕ) : ℝ)).trans hUV_le_rpow
  have hM2_rpow : (M : ℝ) ^ 2 ≤ (P : ℝ) ^ ((1 : ℝ) / 40) := by
    calc (M : ℝ) ^ 2 ≤ ((P : ℝ) ^ ((1 : ℝ) / 80)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg M) hM_rpow 2
      _ = (P : ℝ) ^ ((1 : ℝ) / 40) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hP_pos.le]; norm_num
  have h2MP_le : 2 * M * P ≤ 4 * P ^ 2 := by nlinarith only [hMP]
  have hsq := typeI_quad_linear_bound P M hP1 hM1 hMP q a hq1 hcop α γ happrox
    A B hAB (C_d * (P : ℝ) ^ ((1 : ℝ) / 5000)) (by positivity)
    (fun r hr => hdiv_bound r (mem_Icc.mp hr).1 ((mem_Icc.mp hr).2.trans h2MP_le))
  
  have hexpand :
      (M : ℝ) * (((2 * (M : ℝ) * (P : ℝ)) / (q : ℝ) + 1) *
        ((P : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) =
      2 * (M : ℝ) ^ 2 * (P : ℝ) ^ 2 / (q : ℝ) +
      2 * (M : ℝ) ^ 2 * (P : ℝ) * (1 + Real.log (q : ℝ)) +
      (M : ℝ) * (P : ℝ) +
      (M : ℝ) * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    field_simp [hqpos.ne']
    ring
  have ht1 : 2 * (M : ℝ) ^ 2 * (P : ℝ) ^ 2 / (q : ℝ) ≤
      4 * C_log * (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) := by
    have hdiv : 2 * (M : ℝ) ^ 2 * (P : ℝ) ^ 2 / (q : ℝ) ≤ 4 * (P : ℝ) ^ ((319 : ℝ) / 160) := by
      rw [div_le_iff₀ hqpos]
      have hmul : (P : ℝ) ^ ((319 : ℝ) / 160) * (P : ℝ) ^ ((1 : ℝ) / 32) =
          (P : ℝ) ^ ((81 : ℝ) / 40) := by
        rw [← Real.rpow_add hP_pos]; norm_num
      have hM2P2 : (M : ℝ) ^ 2 * (P : ℝ) ^ 2 ≤ (P : ℝ) ^ ((81 : ℝ) / 40) := by
        calc (M : ℝ) ^ 2 * (P : ℝ) ^ 2
            ≤ (P : ℝ) ^ ((1 : ℝ) / 40) * (P : ℝ) ^ (2 : ℝ) := by
              rw [Real.rpow_two]; exact mul_le_mul_of_nonneg_right hM2_rpow (sq_nonneg _)
          _ = (P : ℝ) ^ ((81 : ℝ) / 40) := by rw [← Real.rpow_add hP_pos]; norm_num
      calc 2 * (M : ℝ) ^ 2 * (P : ℝ) ^ 2 ≤ 2 * (P : ℝ) ^ ((81 : ℝ) / 40) := by linarith
        _ = 4 * (P : ℝ) ^ ((319 : ℝ) / 160) * ((1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32)) := by
            rw [← hmul]; ring
        _ ≤ 4 * (P : ℝ) ^ ((319 : ℝ) / 160) * (q : ℝ) :=
            mul_le_mul_of_nonneg_left hq_ge (by positivity)
    have hexp : (P : ℝ) ^ ((319 : ℝ) / 160) ≤ (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) :=
      Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
    have hC1 : 4 * (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) ≤
        4 * C_log * (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) := by
      nlinarith only [hClog_ge1, Real.rpow_nonneg hP_pos.le ((319 : ℝ) / 160 + (1 : ℝ) / 5000)]
    linarith
  have ht2 : 2 * (M : ℝ) ^ 2 * (P : ℝ) * (1 + Real.log (q : ℝ)) ≤
      2 * C_log * (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) := by
    have h1 : (M : ℝ) ^ 2 * (P : ℝ) ≤ (P : ℝ) ^ ((41 : ℝ) / 40) := by
      calc (M : ℝ) ^ 2 * (P : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 40) * (P : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hM2_rpow hP_pos.le
        _ = (P : ℝ) ^ ((41 : ℝ) / 40) := by rw [← Real.rpow_add hP_pos]; norm_num
    calc 2 * (M : ℝ) ^ 2 * (P : ℝ) * (1 + Real.log (q : ℝ))
        ≤ 2 * (P : ℝ) ^ ((41 : ℝ) / 40) * (C_log * (P : ℝ) ^ ((1 : ℝ) / 5000)) :=
          mul_le_mul (by linarith) hlogq (by positivity) (by positivity)
      _ = 2 * C_log * ((P : ℝ) ^ ((41 : ℝ) / 40) * (P : ℝ) ^ ((1 : ℝ) / 5000)) := by ring
      _ = 2 * C_log * (P : ℝ) ^ ((41 : ℝ) / 40 + (1 : ℝ) / 5000) := by rw [← Real.rpow_add hP_pos]
      _ ≤ 2 * C_log * (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)) (by positivity)
  have ht3 : (M : ℝ) * (P : ℝ) ≤
      C_log * (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) := by
    have h1 : (M : ℝ) * (P : ℝ) ≤ (P : ℝ) ^ ((81 : ℝ) / 80) := by
      calc (M : ℝ) * (P : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 80) * (P : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hM_rpow hP_pos.le
        _ = (P : ℝ) ^ ((81 : ℝ) / 80) := by rw [← Real.rpow_add hP_pos]; norm_num
    have h2 : (P : ℝ) ^ ((81 : ℝ) / 80) ≤ (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) :=
      Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
    nlinarith only [h1, h2, hClog_ge1, Real.rpow_nonneg hP_pos.le ((319 : ℝ) / 160 + (1 : ℝ) / 5000)]
  have ht4 : (M : ℝ) * (q : ℝ) * (1 + Real.log (q : ℝ)) ≤
      6 * C_log * (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) := by
    have h1 : (M : ℝ) * (q : ℝ) ≤ 6 * (P : ℝ) ^ ((317 : ℝ) / 160) := by
      calc (M : ℝ) * (q : ℝ)
          ≤ (P : ℝ) ^ ((1 : ℝ) / 80) * (6 * (P : ℝ) ^ ((63 : ℝ) / 32)) :=
            mul_le_mul hM_rpow hq_le hqpos.le (by positivity)
        _ = 6 * ((P : ℝ) ^ ((1 : ℝ) / 80) * (P : ℝ) ^ ((63 : ℝ) / 32)) := by ring
        _ = 6 * (P : ℝ) ^ ((317 : ℝ) / 160) := by rw [← Real.rpow_add hP_pos]; norm_num
    calc (M : ℝ) * (q : ℝ) * (1 + Real.log (q : ℝ))
        ≤ (6 * (P : ℝ) ^ ((317 : ℝ) / 160)) * (C_log * (P : ℝ) ^ ((1 : ℝ) / 5000)) :=
          mul_le_mul h1 hlogq (by positivity) (by positivity)
      _ = 6 * C_log * ((P : ℝ) ^ ((317 : ℝ) / 160) * (P : ℝ) ^ ((1 : ℝ) / 5000)) := by ring
      _ = 6 * C_log * (P : ℝ) ^ ((317 : ℝ) / 160 + (1 : ℝ) / 5000) := by rw [← Real.rpow_add hP_pos]
      _ ≤ 6 * C_log * (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)) (by positivity)
  have hsum4 :
      (M : ℝ) * (((2 * (M : ℝ) * (P : ℝ)) / (q : ℝ) + 1) *
        ((P : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) ≤
      13 * C_log * (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) := by
    rw [hexpand]; linarith
  have hdiag_t : (M : ℝ) * ((P : ℝ) * (1 + Real.log (P : ℝ))) ≤
      C_d * C_log * (P : ℝ) ^ ((1996 : ℝ) / 1000) := by
    have h1 : (M : ℝ) * (P : ℝ) ≤ (P : ℝ) ^ ((81 : ℝ) / 80) := by
      calc (M : ℝ) * (P : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 80) * (P : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hM_rpow hP_pos.le
        _ = (P : ℝ) ^ ((81 : ℝ) / 80) := by rw [← Real.rpow_add hP_pos]; norm_num
    calc (M : ℝ) * ((P : ℝ) * (1 + Real.log (P : ℝ)))
        = ((M : ℝ) * (P : ℝ)) * (1 + Real.log (P : ℝ)) := by ring
      _ ≤ (P : ℝ) ^ ((81 : ℝ) / 80) * (C_log * (P : ℝ) ^ ((1 : ℝ) / 5000)) :=
          mul_le_mul h1 hlogP (by positivity) (by positivity)
      _ = C_log * ((P : ℝ) ^ ((81 : ℝ) / 80) * (P : ℝ) ^ ((1 : ℝ) / 5000)) := by ring
      _ = C_log * (P : ℝ) ^ ((81 : ℝ) / 80 + (1 : ℝ) / 5000) := by rw [← Real.rpow_add hP_pos]
      _ ≤ C_log * (P : ℝ) ^ ((1996 : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)) (by positivity)
      _ ≤ C_d * C_log * (P : ℝ) ^ ((1996 : ℝ) / 1000) := by
          have hnn_d : 0 ≤ C_log * (P : ℝ) ^ ((1996 : ℝ) / 1000) := by positivity
          nlinarith only [hCd_ge1, hnn_d]
  have hbig_t :
      (M : ℝ) * (10 * (C_d * (P : ℝ) ^ ((1 : ℝ) / 5000)) *
        ((2 * (M : ℝ) * (P : ℝ)) / (q : ℝ) + 1) *
          ((P : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) ≤
      130 * C_d * C_log * (P : ℝ) ^ ((1996 : ℝ) / 1000) := by
    have hrearr :
        (M : ℝ) * (10 * (C_d * (P : ℝ) ^ ((1 : ℝ) / 5000)) *
          ((2 * (M : ℝ) * (P : ℝ)) / (q : ℝ) + 1) *
            ((P : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) =
        10 * C_d * (P : ℝ) ^ ((1 : ℝ) / 5000) *
          ((M : ℝ) * (((2 * (M : ℝ) * (P : ℝ)) / (q : ℝ) + 1) *
            ((P : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))))) := by ring
    rw [hrearr]
    calc 10 * C_d * (P : ℝ) ^ ((1 : ℝ) / 5000) *
            ((M : ℝ) * (((2 * (M : ℝ) * (P : ℝ)) / (q : ℝ) + 1) *
              ((P : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))))
        ≤ 10 * C_d * (P : ℝ) ^ ((1 : ℝ) / 5000) *
            (13 * C_log * (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000)) :=
          mul_le_mul_of_nonneg_left hsum4 (by positivity)
      _ = 130 * C_d * C_log * ((P : ℝ) ^ ((1 : ℝ) / 5000) *
            (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000)) := by ring
      _ = 130 * C_d * C_log * (P : ℝ) ^ ((1 : ℝ) / 5000 + ((319 : ℝ) / 160 + (1 : ℝ) / 5000)) := by
          rw [← Real.rpow_add hP_pos]
      _ ≤ 130 * C_d * C_log * (P : ℝ) ^ ((1996 : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)) (by positivity)
  have hCI_sq : 131 * C_d * C_log ≤ C_I ^ 2 := by
    dsimp only [C_I]
    have hsq' : (Real.sqrt (1000 * C_d * C_log)) ^ 2 = 1000 * C_d * C_log :=
      Real.sq_sqrt (by positivity)
    nlinarith only [hsq', hCd_ge1, hClog_ge1, Real.sqrt_nonneg (1000 * C_d * C_log)]
  have hrhs_sq :
      (∑ m ∈ Icc 1 M, ‖∑ k ∈ Icc (A m) (B m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))‖) ^ 2 ≤
        (C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)) ^ 2 := by
    have hsq_exp : ((P : ℝ) ^ ((998 : ℝ) / 1000)) ^ 2 = (P : ℝ) ^ ((1996 : ℝ) / 1000) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hP_pos.le]; norm_num
    calc (∑ m ∈ Icc 1 M, ‖∑ k ∈ Icc (A m) (B m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))‖) ^ 2
        ≤ (M : ℝ) * ((P : ℝ) * (1 + Real.log (P : ℝ))) +
            (M : ℝ) * (10 * (C_d * (P : ℝ) ^ ((1 : ℝ) / 5000)) *
              ((2 * (M : ℝ) * (P : ℝ)) / (q : ℝ) + 1) *
                ((P : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
          linarith
      _ ≤ 131 * C_d * C_log * (P : ℝ) ^ ((1996 : ℝ) / 1000) := by linarith
      _ ≤ C_I ^ 2 * (P : ℝ) ^ ((1996 : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_right hCI_sq (Real.rpow_nonneg hP_pos.le _)
      _ = (C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)) ^ 2 := by rw [mul_pow, hsq_exp]
  have hlhs_nn : 0 ≤ ∑ m ∈ Icc 1 M, ‖∑ k ∈ Icc (A m) (B m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hrhs_nn : 0 ≤ C_I * (P : ℝ) ^ ((998 : ℝ) / 1000) := by positivity
  nlinarith only [hrhs_sq, hlhs_nn, hrhs_nn]

private lemma minorArc_typeII_block_helper_linear (P U q j : ℕ) (a : ℤ) (α γ C_d C_log : ℝ)
    (hP1 : 1 ≤ P) (hP_pos : (0 : ℝ) < (P : ℝ)) (hP_ge1 : (1 : ℝ) ≤ (P : ℝ))
    (hU1 : 1 ≤ U) (hU_ge_half : (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 160) ≤ (U : ℝ))
    (hq1 : 1 ≤ q) (hqpos : (0 : ℝ) < (q : ℝ)) (hcop : Int.gcd a q = 1)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (hq_ge : (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32) ≤ (q : ℝ))
    (hq_le : (q : ℝ) ≤ 6 * (P : ℝ) ^ ((63 : ℝ) / 32))
    (hCd_ge1 : (1 : ℝ) ≤ C_d) (hClog_ge1 : (1 : ℝ) ≤ C_log)
    (hlogP : 1 + Real.log (P : ℝ) ≤ C_log * (P : ℝ) ^ ((1 : ℝ) / 5000))
    (hlogq : 1 + Real.log (q : ℝ) ≤ C_log * (P : ℝ) ^ ((1 : ℝ) / 5000))
    (hdiv_bound : ∀ r : ℕ, 1 ≤ r → r ≤ 4 * P ^ 2 →
      (r.divisors.card : ℝ) ≤ C_d * (P : ℝ) ^ ((1 : ℝ) / 5000)) :
    ‖∑ m ∈ Icc (max (U + 1) (2 ^ j)) (min (P / U) (2 ^ (j + 1) - 1)), (vaughanCoeffB U m : ℂ) *
      ∑ k ∈ Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
        ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))‖ ≤
      ((100000 * C_d ^ 6 * C_log ^ 5) ^ ((1 : ℝ) / 4) + 1) * (P : ℝ) ^ ((999 : ℝ) / 1000) := by
  let C_II : ℝ := (100000 * C_d ^ 6 * C_log ^ 5) ^ ((1 : ℝ) / 4) + 1
  have hCII_pos : 0 < C_II := by dsimp only [C_II]; positivity
  let dyad : ℕ → Finset ℕ := fun j => Icc (max (U + 1) (2 ^ j)) (min (P / U) (2 ^ (j + 1) - 1))
  change ‖∑ m ∈ dyad j, (vaughanCoeffB U m : ℂ) *
    ∑ k ∈ Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
      ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))‖ ≤ C_II * (P : ℝ) ^ ((999 : ℝ) / 1000)
  set M : ℕ := 2 ^ j
  set M₁ : ℕ := max (U + 1) M
  set M₂ : ℕ := min (P / U) (2 ^ (j + 1) - 1)
  by_cases hemp : M₂ < M₁
  · have hE : dyad j = ∅ := by
      dsimp only [dyad]
      ext m; simp only [mem_Icc, notMem_empty, iff_false]; omega
    rw [hE, Finset.sum_empty, norm_zero]
    positivity
  have hM1M2 : M₁ ≤ M₂ := not_lt.mp hemp
  have hM_pos : 1 ≤ M := Nat.one_le_pow j 2 (by norm_num)
  have hM_le_M1 : M ≤ M₁ := le_max_right _ _
  have hM2_le_2M : M₂ ≤ 2 * M := by
    have h1 : M₂ ≤ 2 ^ (j + 1) - 1 := min_le_right _ _
    have h2 : 2 ^ (j + 1) = 2 * M := by dsimp only [M]; ring
    omega
  have hM2_le_PU : M₂ ≤ P / U := min_le_left _ _
  have hM2_le_P : M₂ ≤ P := hM2_le_PU.trans (Nat.div_le_self P U)
  have hU_lt_2M : U < 2 * M := by
    have h1 : U + 1 ≤ M₁ := le_max_left _ _
    omega
  have hM_le_PU : M ≤ P / U := hM_le_M1.trans (hM1M2.trans hM2_le_PU)
  set K : ℕ := P / M
  have hMK_le_P : M * K ≤ P := Nat.mul_div_le P M
  have hM_ge_r : (1 / 4 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 160) ≤ (M : ℝ) := by
    have h1 : (U : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hU_lt_2M.le
    linarith
  have hM_le_r : (M : ℝ) ≤ 2 * (P : ℝ) ^ ((159 : ℝ) / 160) := by
    have hMU : (M : ℝ) * (U : ℝ) ≤ (P : ℝ) := by
      have : M * U ≤ P := (Nat.mul_le_mul_right U hM_le_PU).trans (Nat.div_mul_le_self P U)
      exact_mod_cast this
    have hmul : (P : ℝ) ^ ((159 : ℝ) / 160) * (P : ℝ) ^ ((1 : ℝ) / 160) = (P : ℝ) := by
      rw [← Real.rpow_add hP_pos]; norm_num
    have h1 : (M : ℝ) * ((1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 160)) ≤ (P : ℝ) :=
      (mul_le_mul_of_nonneg_left hU_ge_half (Nat.cast_nonneg M)).trans hMU
    have hpos160 : 0 < (P : ℝ) ^ ((1 : ℝ) / 160) := Real.rpow_pos_of_pos hP_pos _
    nlinarith only [h1, hmul, hpos160]
  have hK_le_r : (K : ℝ) ≤ 4 * (P : ℝ) ^ ((159 : ℝ) / 160) := by
    have hMK : (M : ℝ) * (K : ℝ) ≤ (P : ℝ) := by exact_mod_cast hMK_le_P
    have hmul : (P : ℝ) ^ ((159 : ℝ) / 160) * (P : ℝ) ^ ((1 : ℝ) / 160) = (P : ℝ) := by
      rw [← Real.rpow_add hP_pos]; norm_num
    have h1 : ((1 / 4 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 160)) * (K : ℝ) ≤ (P : ℝ) :=
      (mul_le_mul_of_nonneg_right hM_ge_r (Nat.cast_nonneg K)).trans hMK
    have hpos160 : 0 < (P : ℝ) ^ ((1 : ℝ) / 160) := Real.rpow_pos_of_pos hP_pos _
    nlinarith only [h1, hmul, hpos160]
  have h4K2M_le : 4 * K ^ 2 * M ≤ 4 * P ^ 2 := by
    have hKP : K ≤ P := Nat.div_le_self P M
    calc 4 * K ^ 2 * M = 4 * (M * K) * K := by ring
      _ ≤ 4 * P * P := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hMK_le_P) hKP
      _ = 4 * P ^ 2 := by ring
  let Bw : ℝ := C_d * (P : ℝ) ^ ((1 : ℝ) / 5000)
  let Bc : ℝ := C_log * (P : ℝ) ^ ((1 : ℝ) / 5000)
  let Cd' : ℝ := C_d * (P : ℝ) ^ ((1 : ℝ) / 5000)
  have h4 := typeII_dyadic_linear_bound P M₁ M₂ M U hM_pos hM_le_M1 hM2_le_2M hM2_le_P hU1
    q a hq1 hcop α γ happrox
    (fun m => (vaughanCoeffB U m : ℂ)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
    Bw Bc Cd' (by positivity) (by positivity) (by positivity)
    (fun m hm => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hm1 : 1 ≤ m := hM_pos.trans (hM_le_M1.trans (mem_Icc.mp hm).1)
      have hmP : m ≤ P := (mem_Icc.mp hm).2.trans hM2_le_P
      exact (abs_vaughanCoeffB_le U m).trans (hdiv_bound m hm1 (by nlinarith only [hmP, hP1])))
    (fun k hk => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hkP : k ≤ P := (mem_Icc.mp hk).2.trans (Nat.div_le_self P M)
      have hlg : Real.log (k : ℝ) ≤ Real.log (P : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hkP)
      exact (ArithmeticFunction.vonMangoldt_le_log.trans hlg).trans (by linarith))
    (fun r hr => hdiv_bound r (mem_Icc.mp hr).1 ((mem_Icc.mp hr).2.trans h4K2M_le))
  dsimp only at h4
  
  have hMK_r : (M : ℝ) * (K : ℝ) ≤ (P : ℝ) := by exact_mod_cast hMK_le_P
  have hMK2_r : (M : ℝ) ^ 2 * (K : ℝ) ^ 2 ≤ (P : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hMK_r 2
    linarith [show ((M : ℝ) * (K : ℝ)) ^ 2 = (M : ℝ) ^ 2 * (K : ℝ) ^ 2 by ring]
  have hMK3_r : (M : ℝ) ^ 3 * (K : ℝ) ^ 3 ≤ (P : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by positivity) hMK_r 3
    linarith [show ((M : ℝ) * (K : ℝ)) ^ 3 = (M : ℝ) ^ 3 * (K : ℝ) ^ 3 by ring]
  have hMK4_r : (M : ℝ) ^ 4 * (K : ℝ) ^ 4 ≤ (P : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) hMK_r 4
    linarith [show ((M : ℝ) * (K : ℝ)) ^ 4 = (M : ℝ) ^ 4 * (K : ℝ) ^ 4 by ring]
  have hpiece1 : (M : ℝ) ^ 2 * (4 * (M : ℝ) ^ 2 * (K : ℝ) ^ 2) ≤
      16 * C_d ^ 2 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (3 : ℝ) / 5000) := by
    have hM2_le : (M : ℝ) ^ 2 ≤ 4 * (P : ℝ) ^ ((159 : ℝ) / 80) := by
      calc (M : ℝ) ^ 2 ≤ (2 * (P : ℝ) ^ ((159 : ℝ) / 160)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_r 2
        _ = 4 * ((P : ℝ) ^ ((159 : ℝ) / 160)) ^ 2 := by ring
        _ = 4 * (P : ℝ) ^ ((159 : ℝ) / 80) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hP_pos.le]; norm_num
    have hbase : (M : ℝ) ^ 2 * (4 * (M : ℝ) ^ 2 * (K : ℝ) ^ 2) ≤
        16 * (P : ℝ) ^ ((319 : ℝ) / 80) := by
      calc (M : ℝ) ^ 2 * (4 * (M : ℝ) ^ 2 * (K : ℝ) ^ 2)
          = 4 * ((M : ℝ) ^ 2 * (K : ℝ) ^ 2) * (M : ℝ) ^ 2 := by ring
        _ ≤ 4 * (P : ℝ) ^ 2 * (4 * (P : ℝ) ^ ((159 : ℝ) / 80)) :=
            mul_le_mul (by linarith) hM2_le (sq_nonneg _) (by positivity)
        _ = 16 * ((P : ℝ) ^ (2 : ℝ) * (P : ℝ) ^ ((159 : ℝ) / 80)) := by rw [Real.rpow_two]; ring
        _ = 16 * (P : ℝ) ^ ((319 : ℝ) / 80) := by rw [← Real.rpow_add hP_pos]; norm_num
    have hexp : (P : ℝ) ^ ((319 : ℝ) / 80) ≤ (P : ℝ) ^ ((639 : ℝ) / 160 + (3 : ℝ) / 5000) :=
      Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
    have h1C : (1 : ℝ) ≤ C_d ^ 2 * C_log := by
      have hcd2 : (1 : ℝ) ≤ C_d ^ 2 := one_le_pow₀ hCd_ge1
      nlinarith only [hcd2, hClog_ge1]
    nlinarith only [hbase, hexp, h1C, Real.rpow_nonneg hP_pos.le ((639 : ℝ) / 160 + (3 : ℝ) / 5000)]
  have hpiece2 : (M : ℝ) ^ 2 * (2 * (K : ℝ) ^ 4 * (M : ℝ)) ≤
      8 * C_d ^ 2 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (3 : ℝ) / 5000) := by
    have hbase : (M : ℝ) ^ 2 * (2 * (K : ℝ) ^ 4 * (M : ℝ)) ≤
        8 * (P : ℝ) ^ ((639 : ℝ) / 160) := by
      calc (M : ℝ) ^ 2 * (2 * (K : ℝ) ^ 4 * (M : ℝ))
          = 2 * ((M : ℝ) ^ 3 * (K : ℝ) ^ 3) * (K : ℝ) := by ring
        _ ≤ 2 * (P : ℝ) ^ 3 * (4 * (P : ℝ) ^ ((159 : ℝ) / 160)) :=
            mul_le_mul (by linarith) hK_le_r (Nat.cast_nonneg K) (by positivity)
        _ = 8 * ((P : ℝ) ^ (3 : ℝ) * (P : ℝ) ^ ((159 : ℝ) / 160)) := by
            rw [show (P : ℝ) ^ (3 : ℝ) = (P : ℝ) ^ 3 by exact_mod_cast Real.rpow_natCast (P : ℝ) 3]; ring
        _ = 8 * (P : ℝ) ^ ((639 : ℝ) / 160) := by rw [← Real.rpow_add hP_pos]; norm_num
    have hexp : (P : ℝ) ^ ((639 : ℝ) / 160) ≤ (P : ℝ) ^ ((639 : ℝ) / 160 + (3 : ℝ) / 5000) :=
      Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
    have h1C : (1 : ℝ) ≤ C_d ^ 2 * C_log := by
      have hcd2 : (1 : ℝ) ≤ C_d ^ 2 := one_le_pow₀ hCd_ge1
      nlinarith only [hcd2, hClog_ge1]
    nlinarith only [hbase, hexp, h1C, Real.rpow_nonneg hP_pos.le ((639 : ℝ) / 160 + (3 : ℝ) / 5000)]
  have hpiece3 :
      (M : ℝ) ^ 2 * (40 * (K : ℝ) ^ 2 * Cd' ^ 2 *
        ((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
          (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) ≤
      1600 * C_d ^ 2 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (3 : ℝ) / 5000) := by
    have hexp4 :
        (M : ℝ) ^ 2 * (K : ℝ) ^ 2 * (((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
          (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) =
        8 * ((M : ℝ) ^ 4 * (K : ℝ) ^ 4) / (q : ℝ) +
        4 * ((M : ℝ) ^ 3 * (K : ℝ) ^ 3) * (K : ℝ) * (1 + Real.log (q : ℝ)) +
        2 * ((M : ℝ) ^ 2 * (K : ℝ) ^ 2) * (M : ℝ) +
        ((M : ℝ) ^ 2 * (K : ℝ) ^ 2) * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
      field_simp [hqpos.ne']
      ring
    have ha : 8 * ((M : ℝ) ^ 4 * (K : ℝ) ^ 4) / (q : ℝ) ≤
        16 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000) := by
      have hdiv : 8 * ((M : ℝ) ^ 4 * (K : ℝ) ^ 4) / (q : ℝ) ≤ 16 * (P : ℝ) ^ ((127 : ℝ) / 32) := by
        rw [div_le_iff₀ hqpos]
        have hmul : (P : ℝ) ^ ((127 : ℝ) / 32) * (P : ℝ) ^ ((1 : ℝ) / 32) = (P : ℝ) ^ 4 := by
          rw [← Real.rpow_add hP_pos]
          norm_num
        calc 8 * ((M : ℝ) ^ 4 * (K : ℝ) ^ 4) ≤ 8 * (P : ℝ) ^ 4 := by linarith
          _ = 16 * (P : ℝ) ^ ((127 : ℝ) / 32) * ((1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32)) := by
              rw [← hmul]; ring
          _ ≤ 16 * (P : ℝ) ^ ((127 : ℝ) / 32) * (q : ℝ) :=
              mul_le_mul_of_nonneg_left hq_ge (by positivity)
      have hexp : (P : ℝ) ^ ((127 : ℝ) / 32) ≤ (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000) :=
        Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
      nlinarith only [hdiv, hexp, hClog_ge1, Real.rpow_nonneg hP_pos.le ((639 : ℝ) / 160 + (1 : ℝ) / 5000)]
    have hb : 4 * ((M : ℝ) ^ 3 * (K : ℝ) ^ 3) * (K : ℝ) * (1 + Real.log (q : ℝ)) ≤
        16 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000) := by
      have h1 : 4 * ((M : ℝ) ^ 3 * (K : ℝ) ^ 3) * (K : ℝ) ≤ 16 * (P : ℝ) ^ ((639 : ℝ) / 160) := by
        calc 4 * ((M : ℝ) ^ 3 * (K : ℝ) ^ 3) * (K : ℝ)
            ≤ 4 * (P : ℝ) ^ 3 * (4 * (P : ℝ) ^ ((159 : ℝ) / 160)) :=
              mul_le_mul (by linarith) hK_le_r (Nat.cast_nonneg K) (by positivity)
          _ = 16 * ((P : ℝ) ^ (3 : ℝ) * (P : ℝ) ^ ((159 : ℝ) / 160)) := by
              rw [show (P : ℝ) ^ (3 : ℝ) = (P : ℝ) ^ 3 by exact_mod_cast Real.rpow_natCast (P : ℝ) 3]; ring
          _ = 16 * (P : ℝ) ^ ((639 : ℝ) / 160) := by rw [← Real.rpow_add hP_pos]; norm_num
      calc 4 * ((M : ℝ) ^ 3 * (K : ℝ) ^ 3) * (K : ℝ) * (1 + Real.log (q : ℝ))
          ≤ (16 * (P : ℝ) ^ ((639 : ℝ) / 160)) * (C_log * (P : ℝ) ^ ((1 : ℝ) / 5000)) :=
            mul_le_mul h1 hlogq (by positivity) (by positivity)
        _ = 16 * C_log * ((P : ℝ) ^ ((639 : ℝ) / 160) * (P : ℝ) ^ ((1 : ℝ) / 5000)) := by ring
        _ = 16 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000) := by rw [← Real.rpow_add hP_pos]
    have hc_t : 2 * ((M : ℝ) ^ 2 * (K : ℝ) ^ 2) * (M : ℝ) ≤
        2 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000) := by
      have hMP_r : (M : ℝ) ≤ (P : ℝ) := by exact_mod_cast hM_le_PU.trans (Nat.div_le_self P U)
      have h1 : 2 * ((M : ℝ) ^ 2 * (K : ℝ) ^ 2) * (M : ℝ) ≤ 2 * (P : ℝ) ^ (3 : ℝ) := by
        rw [show (P : ℝ) ^ (3 : ℝ) = (P : ℝ) ^ 3 by exact_mod_cast Real.rpow_natCast (P : ℝ) 3]
        calc 2 * ((M : ℝ) ^ 2 * (K : ℝ) ^ 2) * (M : ℝ)
            ≤ 2 * (P : ℝ) ^ 2 * (P : ℝ) := mul_le_mul (by linarith) hMP_r (Nat.cast_nonneg M) (by positivity)
          _ = 2 * (P : ℝ) ^ 3 := by ring
      have hexp : (P : ℝ) ^ (3 : ℝ) ≤ (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000) :=
        Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
      nlinarith only [h1, hexp, hClog_ge1, Real.rpow_nonneg hP_pos.le ((639 : ℝ) / 160 + (1 : ℝ) / 5000)]
    have hd_t : ((M : ℝ) ^ 2 * (K : ℝ) ^ 2) * (q : ℝ) * (1 + Real.log (q : ℝ)) ≤
        6 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000) := by
      have h1 : ((M : ℝ) ^ 2 * (K : ℝ) ^ 2) * (q : ℝ) ≤ 6 * (P : ℝ) ^ ((127 : ℝ) / 32) := by
        calc ((M : ℝ) ^ 2 * (K : ℝ) ^ 2) * (q : ℝ)
            ≤ (P : ℝ) ^ 2 * (6 * (P : ℝ) ^ ((63 : ℝ) / 32)) :=
              mul_le_mul hMK2_r hq_le hqpos.le (sq_nonneg _)
          _ = 6 * ((P : ℝ) ^ (2 : ℝ) * (P : ℝ) ^ ((63 : ℝ) / 32)) := by rw [Real.rpow_two]; ring
          _ = 6 * (P : ℝ) ^ ((127 : ℝ) / 32) := by rw [← Real.rpow_add hP_pos]; norm_num
      calc ((M : ℝ) ^ 2 * (K : ℝ) ^ 2) * (q : ℝ) * (1 + Real.log (q : ℝ))
          ≤ (6 * (P : ℝ) ^ ((127 : ℝ) / 32)) * (C_log * (P : ℝ) ^ ((1 : ℝ) / 5000)) :=
            mul_le_mul h1 hlogq (by positivity) (by positivity)
        _ = 6 * C_log * ((P : ℝ) ^ ((127 : ℝ) / 32) * (P : ℝ) ^ ((1 : ℝ) / 5000)) := by ring
        _ = 6 * C_log * (P : ℝ) ^ ((127 : ℝ) / 32 + (1 : ℝ) / 5000) := by rw [← Real.rpow_add hP_pos]
        _ ≤ 6 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)) (by positivity)
    have hsum_abcd :
        (M : ℝ) ^ 2 * (K : ℝ) ^ 2 * (((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
          (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) ≤
        40 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000) := by
      rw [hexp4]; linarith
    have hCd'2 : Cd' ^ 2 = C_d ^ 2 * (P : ℝ) ^ ((2 : ℝ) / 5000) := by
      dsimp only [Cd']
      rw [mul_pow, ← Real.rpow_natCast ((P : ℝ) ^ ((1 : ℝ) / 5000)) 2, ← Real.rpow_mul hP_pos.le]
      norm_num
    have hrearr :
        (M : ℝ) ^ 2 * (40 * (K : ℝ) ^ 2 * Cd' ^ 2 *
          ((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
            (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) =
        40 * Cd' ^ 2 * ((M : ℝ) ^ 2 * (K : ℝ) ^ 2 *
          (((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
            (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))))) := by ring
    rw [hrearr, hCd'2]
    calc 40 * (C_d ^ 2 * (P : ℝ) ^ ((2 : ℝ) / 5000)) *
            ((M : ℝ) ^ 2 * (K : ℝ) ^ 2 * (((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
              (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))))
        ≤ 40 * (C_d ^ 2 * (P : ℝ) ^ ((2 : ℝ) / 5000)) *
            (40 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000)) :=
          mul_le_mul_of_nonneg_left hsum_abcd (by positivity)
      _ = 1600 * C_d ^ 2 * C_log * ((P : ℝ) ^ ((2 : ℝ) / 5000) *
            (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000)) := by ring
      _ = 1600 * C_d ^ 2 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (3 : ℝ) / 5000) := by
          rw [← Real.rpow_add hP_pos]; congr 2; ring
  have hBwBc4 : 8 * Bw ^ 4 * Bc ^ 4 = 8 * C_d ^ 4 * C_log ^ 4 * (P : ℝ) ^ ((8 : ℝ) / 5000) := by
    dsimp only [Bw, Bc]
    have hp4 : ((P : ℝ) ^ ((1 : ℝ) / 5000)) ^ 4 = (P : ℝ) ^ ((4 : ℝ) / 5000) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hP_pos.le]; norm_num
    have hp8 : (P : ℝ) ^ ((4 : ℝ) / 5000) * (P : ℝ) ^ ((4 : ℝ) / 5000) = (P : ℝ) ^ ((8 : ℝ) / 5000) := by
      rw [← Real.rpow_add hP_pos]; norm_num
    calc 8 * (C_d * (P : ℝ) ^ ((1 : ℝ) / 5000)) ^ 4 * (C_log * (P : ℝ) ^ ((1 : ℝ) / 5000)) ^ 4
        = 8 * C_d ^ 4 * C_log ^ 4 * (((P : ℝ) ^ ((1 : ℝ) / 5000)) ^ 4 *
            ((P : ℝ) ^ ((1 : ℝ) / 5000)) ^ 4) := by ring
      _ = 8 * C_d ^ 4 * C_log ^ 4 * (P : ℝ) ^ ((8 : ℝ) / 5000) := by rw [hp4, hp8]
  have hCII_pow4 : 100000 * C_d ^ 6 * C_log ^ 5 ≤ C_II ^ 4 := by
    dsimp only [C_II]
    have hpos_in : 0 ≤ 100000 * C_d ^ 6 * C_log ^ 5 := by positivity
    have hle : (100000 * C_d ^ 6 * C_log ^ 5) ^ ((1 : ℝ) / 4) ≤
        (100000 * C_d ^ 6 * C_log ^ 5) ^ ((1 : ℝ) / 4) + 1 := by linarith
    calc 100000 * C_d ^ 6 * C_log ^ 5
        = ((100000 * C_d ^ 6 * C_log ^ 5) ^ ((1 : ℝ) / 4)) ^ 4 := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hpos_in]; norm_num
      _ ≤ ((100000 * C_d ^ 6 * C_log ^ 5) ^ ((1 : ℝ) / 4) + 1) ^ 4 :=
          pow_le_pow_left₀ (Real.rpow_nonneg hpos_in _) hle 4
  have hS4_final :
      ‖∑ m ∈ dyad j, (vaughanCoeffB U m : ℂ) *
        ∑ k ∈ Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
          ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))‖ ^ 4 ≤
      (C_II * (P : ℝ) ^ ((999 : ℝ) / 1000)) ^ 4 := by
    have hP4_exp : ((P : ℝ) ^ ((999 : ℝ) / 1000)) ^ 4 = (P : ℝ) ^ ((3996 : ℝ) / 1000) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hP_pos.le]; norm_num
    have hrearr4 :
        8 * (M : ℝ) ^ 2 * Bw ^ 4 * Bc ^ 4 *
          (4 * (M : ℝ) ^ 2 * (K : ℝ) ^ 2 + 2 * (K : ℝ) ^ 4 * (M : ℝ) +
            40 * (K : ℝ) ^ 2 * Cd' ^ 2 * ((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
              (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) =
        (8 * Bw ^ 4 * Bc ^ 4) *
          ((M : ℝ) ^ 2 * (4 * (M : ℝ) ^ 2 * (K : ℝ) ^ 2) +
           (M : ℝ) ^ 2 * (2 * (K : ℝ) ^ 4 * (M : ℝ)) +
           (M : ℝ) ^ 2 * (40 * (K : ℝ) ^ 2 * Cd' ^ 2 *
             ((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
               (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))))) := by ring
    calc ‖∑ m ∈ dyad j, (vaughanCoeffB U m : ℂ) *
            ∑ k ∈ Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
              ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))‖ ^ 4
        ≤ (8 * Bw ^ 4 * Bc ^ 4) *
            (1624 * C_d ^ 2 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (3 : ℝ) / 5000)) := by
          refine h4.trans ?_
          rw [hrearr4]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 12992 * C_d ^ 6 * C_log ^ 5 *
            ((P : ℝ) ^ ((8 : ℝ) / 5000) * (P : ℝ) ^ ((639 : ℝ) / 160 + (3 : ℝ) / 5000)) := by
          rw [hBwBc4]; ring
      _ = 12992 * C_d ^ 6 * C_log ^ 5 * (P : ℝ) ^ ((8 : ℝ) / 5000 + ((639 : ℝ) / 160 + (3 : ℝ) / 5000)) := by
          rw [← Real.rpow_add hP_pos]
      _ ≤ 100000 * C_d ^ 6 * C_log ^ 5 * (P : ℝ) ^ ((3996 : ℝ) / 1000) := by
          have hexp := Real.rpow_le_rpow_of_exponent_le hP_ge1
            (show (8 : ℝ) / 5000 + ((639 : ℝ) / 160 + (3 : ℝ) / 5000) ≤ 3996 / 1000 by norm_num)
          have hnn : 0 ≤ C_d ^ 6 * C_log ^ 5 := by positivity
          have hnnP : 0 ≤ (P : ℝ) ^ ((3996 : ℝ) / 1000) := Real.rpow_nonneg hP_pos.le _
          nlinarith only [hexp, hnn, hnnP]
      _ ≤ C_II ^ 4 * (P : ℝ) ^ ((3996 : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_right hCII_pow4 (Real.rpow_nonneg hP_pos.le _)
      _ = (C_II * (P : ℝ) ^ ((999 : ℝ) / 1000)) ^ 4 := by rw [mul_pow, hP4_exp]
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hS4_final

private lemma minorArc_S3_helper_linear (P U q : ℕ) (a : ℤ) (α γ C_d C_log : ℝ)
    (hP1 : 1 ≤ P) (hP_pos : (0 : ℝ) < (P : ℝ)) (hP_ge1 : (1 : ℝ) ≤ (P : ℝ))
    (hU1 : 1 ≤ U) (hU_ge_half : (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 160) ≤ (U : ℝ))
    (hq1 : 1 ≤ q) (hqpos : (0 : ℝ) < (q : ℝ)) (hcop : Int.gcd a q = 1)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (hq_ge : (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32) ≤ (q : ℝ))
    (hq_le : (q : ℝ) ≤ 6 * (P : ℝ) ^ ((63 : ℝ) / 32))
    (hCd_ge1 : (1 : ℝ) ≤ C_d) (hClog_ge1 : (1 : ℝ) ≤ C_log)
    (hlogP : 1 + Real.log (P : ℝ) ≤ C_log * (P : ℝ) ^ ((1 : ℝ) / 5000))
    (hlogq : 1 + Real.log (q : ℝ) ≤ C_log * (P : ℝ) ^ ((1 : ℝ) / 5000))
    (hdiv_bound : ∀ r : ℕ, 1 ≤ r → r ≤ 4 * P ^ 2 →
      (r.divisors.card : ℝ) ≤ C_d * (P : ℝ) ^ ((1 : ℝ) / 5000)) :
    ‖∑ m ∈ Icc (U + 1) (P / U), (vaughanCoeffB U m : ℂ) *
      ∑ k ∈ Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
        ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))‖ ≤
      4 * C_log * ((100000 * C_d ^ 6 * C_log ^ 5) ^ ((1 : ℝ) / 4) + 1) * (P : ℝ) ^ ((1999 : ℝ) / 2000) := by
  let C_II : ℝ := (100000 * C_d ^ 6 * C_log ^ 5) ^ ((1 : ℝ) / 4) + 1
  have hCII_pos : 0 < C_II := by dsimp only [C_II]; positivity
  let S3 : ℂ := ∑ m ∈ Icc (U + 1) (P / U), (vaughanCoeffB U m : ℂ) *
    ∑ k ∈ Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
      ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))
  change ‖S3‖ ≤ 4 * C_log * C_II * (P : ℝ) ^ ((1999 : ℝ) / 2000)
  let dyad : ℕ → Finset ℕ := fun j => Icc (max (U + 1) (2 ^ j)) (min (P / U) (2 ^ (j + 1) - 1))
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (Nat.log 2 P + 1)) : Set ℕ) dyad := by
    intro i _ j _ hij
    change Disjoint (dyad i) (dyad j)
    rw [Finset.disjoint_left]
    intro m hmi hmj
    obtain ⟨hmi1, hmi2⟩ := mem_Icc.mp hmi
    obtain ⟨hmj1, hmj2⟩ := mem_Icc.mp hmj
    have hi1 : 2 ^ i ≤ m := (le_max_right _ _).trans hmi1
    have hi2 : m ≤ 2 ^ (i + 1) - 1 := hmi2.trans (min_le_right _ _)
    have hj1 : 2 ^ j ≤ m := (le_max_right _ _).trans hmj1
    have hj2 : m ≤ 2 ^ (j + 1) - 1 := hmj2.trans (min_le_right _ _)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
      have hpos : 0 < 2 ^ (i + 1) := by positivity
      omega
    · have hpow : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hgt
      have hpos : 0 < 2 ^ (j + 1) := by positivity
      omega
  have hbiU : (Finset.range (Nat.log 2 P + 1)).biUnion dyad = Icc (U + 1) (P / U) := by
    ext m
    simp only [mem_biUnion, mem_range, mem_Icc, dyad]
    constructor
    · rintro ⟨j, _, hm1, hm2⟩
      exact ⟨(le_max_left _ _).trans hm1, hm2.trans (min_le_left _ _)⟩
    · rintro ⟨hmU, hmPU⟩
      have hm1 : 1 ≤ m := by omega
      have hmP : m ≤ P := hmPU.trans (Nat.div_le_self P U)
      refine ⟨Nat.log 2 m, Nat.lt_succ_of_le (Nat.log_mono_right hmP), ?_, ?_⟩
      · exact max_le hmU (Nat.pow_log_le_self 2 (by omega))
      · refine le_min hmPU ?_
        have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
        omega
  have hS3_decomp : S3 = ∑ j ∈ Finset.range (Nat.log 2 P + 1),
      ∑ m ∈ dyad j, (vaughanCoeffB U m : ℂ) *
        ∑ k ∈ Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
          ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ)) := by
    dsimp only [S3]
    rw [← hbiU, Finset.sum_biUnion hdisj]
  have hblock : ∀ j ∈ Finset.range (Nat.log 2 P + 1),
      ‖∑ m ∈ dyad j, (vaughanCoeffB U m : ℂ) *
        ∑ k ∈ Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
          ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))‖ ≤ C_II * (P : ℝ) ^ ((999 : ℝ) / 1000) :=
    fun j _ => minorArc_typeII_block_helper_linear P U q j a α γ C_d C_log hP1 hP_pos hP_ge1 hU1 hU_ge_half
      hq1 hqpos hcop happrox hq_ge hq_le hCd_ge1 hClog_ge1 hlogP hlogq hdiv_bound
  have hlog2_le : ((Nat.log 2 P + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (P : ℝ)) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 P) ≤ (P : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlg
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
      linarith
    push_cast
    nlinarith only [hlg, hlog2_ge]
  calc ‖S3‖
      ≤ ∑ j ∈ Finset.range (Nat.log 2 P + 1),
          ‖∑ m ∈ dyad j, (vaughanCoeffB U m : ℂ) *
            ∑ k ∈ Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
              ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))‖ := by
        rw [hS3_decomp]; exact norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (Nat.log 2 P + 1), (C_II * (P : ℝ) ^ ((999 : ℝ) / 1000)) :=
        Finset.sum_le_sum hblock
    _ = ((Nat.log 2 P + 1 : ℕ) : ℝ) * (C_II * (P : ℝ) ^ ((999 : ℝ) / 1000)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 * (1 + Real.log (P : ℝ))) * (C_II * (P : ℝ) ^ ((999 : ℝ) / 1000)) :=
        mul_le_mul_of_nonneg_right hlog2_le (by positivity)
    _ ≤ (2 * (C_log * (P : ℝ) ^ ((1 : ℝ) / 5000))) * (C_II * (P : ℝ) ^ ((999 : ℝ) / 1000)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2 * C_log * C_II * ((P : ℝ) ^ ((1 : ℝ) / 5000) * (P : ℝ) ^ ((999 : ℝ) / 1000)) := by ring
    _ = 2 * C_log * C_II * (P : ℝ) ^ ((1 : ℝ) / 5000 + (999 : ℝ) / 1000) := by
        rw [← Real.rpow_add hP_pos]
    _ ≤ 4 * C_log * C_II * (P : ℝ) ^ ((1999 : ℝ) / 2000) := by
        have hexp := Real.rpow_le_rpow_of_exponent_le hP_ge1
          (show (1 : ℝ) / 5000 + (999 : ℝ) / 1000 ≤ 1999 / 2000 by norm_num)
        have hnn : 0 ≤ C_log * C_II := by positivity
        have hnnP : 0 ≤ (P : ℝ) ^ ((1999 : ℝ) / 2000) := Real.rpow_nonneg hP_pos.le _
        nlinarith only [hexp, hnn, hnnP]

def huaApproximant (P : ℕ) (α : ℝ) : Prop :=
  ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ Int.gcd a q = 1 ∧
    |α-(a:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ)^2 ∧
    (1/2:ℝ)*(P:ℝ)^((1:ℝ)/32) ≤ q ∧ (q:ℝ) ≤ 6*(P:ℝ)^((63:ℝ)/32)

private theorem minorArc_T_sum_either :
    ∃ C_min : ℝ, ∃ P₀ : ℕ, 0 < C_min ∧ 100 ≤ P₀ ∧
      ∀ (N : ℕ), P₀ ^ 2 ≤ N →
        let P := Nat.sqrt N
        let Q := Nat.floor ((P : ℝ) ^ ((1 : ℝ) / 32))
        ∀ α, (α ∈ minorSet Q N ∨ huaApproximant P α) → ∀ γ : ℝ,
          ‖T_sum_linear P α γ‖ ≤ C_min * (P : ℝ) ^ ((1999 : ℝ) / 2000) ∧
          ∀ M : ℕ, 1 ≤ M → (M:ℝ) ≤ (P:ℝ)^((1:ℝ)/160) →
            ∀ A B : ℕ → ℕ, (∀ d∈Icc 1 M, 1≤A d ∧ B d ≤ P/d) →
            (∑ d ∈ Icc 1 M, ‖∑ k ∈ Icc (A d) (B d),
               ePhase (α * ((d*k:ℕ):ℝ)^2 + γ * ((d*k:ℕ):ℝ))‖) ≤
              C_min*(P:ℝ)^((998:ℝ)/1000) := by
  obtain ⟨C_div, hCdiv_pos, hCdiv⟩ := card_divisors_le_rpow ((1 : ℝ) / 10000) (by norm_num)
  have hCdiv_ge1 : (1 : ℝ) ≤ C_div := by simpa using hCdiv 1 le_rfl
  let C_log : ℝ := 100000
  let C_d : ℝ := 2 * C_div
  have hCd_ge1 : (1 : ℝ) ≤ C_d := by dsimp only [C_d]; linarith
  have hClog_ge1 : (1 : ℝ) ≤ C_log := by dsimp only [C_log]; norm_num
  let P₀ : ℕ := 16 ^ 80
  have hP0_100 : 100 ≤ P₀ :=
    le_trans (by norm_num : 100 ≤ 16 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  
  let C_I : ℝ := Real.sqrt (1000 * C_d * C_log) + 1
  let C_II : ℝ := (100000 * C_d ^ 6 * C_log ^ 5) ^ ((1 : ℝ) / 4) + 1
  let C_min : ℝ := 4 + 2 * C_log * C_I + 4 * C_log * C_II
  have hCI_pos : 0 < C_I := by dsimp only [C_I]; positivity
  have hCII_pos : 0 < C_II := by dsimp only [C_II]; positivity
  have hCmin_pos : 0 < C_min := by
    dsimp only [C_min, C_log]; positivity
  refine ⟨C_min, P₀, hCmin_pos, hP0_100, fun N hN => ?_⟩
  dsimp only
  set P : ℕ := Nat.sqrt N
  set Q : ℕ := Nat.floor ((P : ℝ) ^ ((1 : ℝ) / 32))
  have hP_ge : P₀ ≤ P := by
    dsimp only [P]
    exact Nat.le_sqrt.mpr (by simpa [sq] using hN)
  have hP100 : 100 ≤ P := hP0_100.trans hP_ge
  have hP1 : 1 ≤ P := by omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
  have hP_ge4 : (4 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 4 ≤ P by omega)
  have hN_le : (N : ℝ) ≤ 2 * (P : ℝ) ^ 2 := by
    have h1 : N < (P + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt N
      simpa [P, sq] using this
    have h1R : (N : ℝ) ≤ ((P : ℝ) + 1) ^ 2 := by exact_mod_cast h1.le
    nlinarith only [h1R, hP_ge4]
  have hP2_le_N : P ^ 2 ≤ N := by simpa [P, sq] using Nat.sqrt_le N
  
  have hP160 : (4 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 160) := by
    have hge : (16 : ℝ) ^ (80 : ℕ) ≤ (P : ℝ) := by
      dsimp only [P₀] at hP_ge
      exact_mod_cast hP_ge
    have h1 : (4 : ℝ) = ((16 : ℝ) ^ (80 : ℕ)) ^ ((1 : ℝ) / 160) := by
      rw [← Real.rpow_natCast (16 : ℝ) 80, ← Real.rpow_mul (by norm_num)]
      have hexp : ((80 : ℕ) : ℝ) * ((1 : ℝ) / 160) = (1 : ℝ) / 2 := by norm_num
      rw [hexp, ← Real.sqrt_eq_rpow]
      norm_num
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) hge (by norm_num)
  have hP32 : (4 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 32) := by
    have h1 : (P : ℝ) ^ ((1 : ℝ) / 160) ≤ (P : ℝ) ^ ((1 : ℝ) / 32) :=
      Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
    linarith
  have hQ_ge_half : (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32) ≤ (Q : ℝ) := by
    have hfl : (P : ℝ) ^ ((1 : ℝ) / 32) - 1 < (Q : ℝ) := by
      linarith [Nat.lt_floor_add_one ((P : ℝ) ^ ((1 : ℝ) / 32))]
    linarith
  have hQ_le : (Q : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 32) :=
    Nat.floor_le (Real.rpow_nonneg hP_pos.le _)
  have hQ1 : 1 ≤ Q := by
    have : (1 : ℝ) ≤ (Q : ℝ) := by linarith
    exact_mod_cast this
  have hQN : 2 * Q ^ 2 < N := by
    have hQ2 : (Q : ℝ) ^ 2 ≤ (P : ℝ) ^ ((1 : ℝ) / 16) := by
      calc (Q : ℝ) ^ 2 ≤ ((P : ℝ) ^ ((1 : ℝ) / 32)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 2
        _ = (P : ℝ) ^ ((1 : ℝ) / 16) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hP_pos.le]; norm_num
    have hlt : 2 * (P : ℝ) ^ ((1 : ℝ) / 16) < (P : ℝ) ^ 2 := by
      have h1 : (P : ℝ) ^ ((1 : ℝ) / 16) ≤ (P : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
      rw [Real.rpow_one] at h1
      have hP4 : (4 : ℝ) ≤ (P : ℝ) := by
        calc (4 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 32) := hP32
          _ ≤ (P : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
          _ = (P : ℝ) := Real.rpow_one _
      nlinarith only [h1, hP4]
    have h2Q2 : (2 * Q ^ 2 : ℝ) < (P ^ 2 : ℝ) := by nlinarith only [hQ2, hlt]
    have hnat : 2 * Q ^ 2 < P ^ 2 := by exact_mod_cast h2Q2
    exact lt_of_lt_of_le hnat hP2_le_N
  
  set U : ℕ := Nat.floor ((P : ℝ) ^ ((1 : ℝ) / 160))
  have hU_ge_half : (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 160) ≤ (U : ℝ) := by
    linarith [Nat.lt_floor_add_one ((P : ℝ) ^ ((1 : ℝ) / 160))]
  have hU_le : (U : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 160) :=
    Nat.floor_le (Real.rpow_nonneg hP_pos.le _)
  have hU1 : 1 ≤ U := by
    have : (1 : ℝ) ≤ (U : ℝ) := by linarith
    exact_mod_cast this
  have hUV_le_rpow : ((U * U : ℕ) : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 80) := by
    push_cast
    calc (U : ℝ) * (U : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 160) * (P : ℝ) ^ ((1 : ℝ) / 160) :=
          mul_le_mul hU_le hU_le (Nat.cast_nonneg U) (Real.rpow_nonneg hP_pos.le _)
      _ = (P : ℝ) ^ ((1 : ℝ) / 80) := by rw [← Real.rpow_add hP_pos]; norm_num
  have hUVP : U * U ≤ P := by
    have h1 : ((U * U : ℕ) : ℝ) ≤ (P : ℝ) :=
      hUV_le_rpow.trans ((Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)).trans_eq (Real.rpow_one _))
    exact_mod_cast h1
  
  have hlog_bound : ∀ Y : ℝ, 1 ≤ Y → Y ≤ 4 * (P : ℝ) ^ 2 →
      1 + Real.log Y ≤ C_log * (P : ℝ) ^ ((1 : ℝ) / 5000) := by
    intro Y hY1 hYle
    have hYpos : 0 < Y := by linarith
    have h1 := huaLinear_log_le_rpow_div (ε := (1 : ℝ) / 10000) (x := Y) (by norm_num) hYpos
    have hYrpow : Y ^ ((1 : ℝ) / 10000) ≤ 2 * (P : ℝ) ^ ((1 : ℝ) / 5000) := by
      calc Y ^ ((1 : ℝ) / 10000) ≤ (4 * (P : ℝ) ^ 2) ^ ((1 : ℝ) / 10000) :=
            Real.rpow_le_rpow hYpos.le hYle (by norm_num)
        _ = (4 : ℝ) ^ ((1 : ℝ) / 10000) * ((P : ℝ) ^ 2) ^ ((1 : ℝ) / 10000) :=
            Real.mul_rpow (by norm_num) (sq_nonneg _)
        _ ≤ 2 * (P : ℝ) ^ ((1 : ℝ) / 5000) := by
            have h4 : (4 : ℝ) ^ ((1 : ℝ) / 10000) ≤ 2 := by
              calc (4 : ℝ) ^ ((1 : ℝ) / 10000) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := by rw [← Real.sqrt_eq_rpow]; norm_num
            have hP2r : ((P : ℝ) ^ 2) ^ ((1 : ℝ) / 10000) = (P : ℝ) ^ ((1 : ℝ) / 5000) := by
              rw [← Real.rpow_natCast (P : ℝ) 2, ← Real.rpow_mul hP_pos.le]; norm_num
            rw [hP2r]
            exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hP_pos.le _)
    have h1le : (1 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 5000) := Real.one_le_rpow hP_ge1 (by norm_num)
    dsimp only [C_log]
    linarith
  have hdiv_bound : ∀ r : ℕ, 1 ≤ r → r ≤ 4 * P ^ 2 →
      (r.divisors.card : ℝ) ≤ C_d * (P : ℝ) ^ ((1 : ℝ) / 5000) := by
    intro r hr1 hrle
    have hrR_le : (r : ℝ) ≤ 4 * (P : ℝ) ^ 2 := by exact_mod_cast hrle
    have h1 := hCdiv r hr1
    have hrpow : (r : ℝ) ^ ((1 : ℝ) / 10000) ≤ 2 * (P : ℝ) ^ ((1 : ℝ) / 5000) := by
      calc (r : ℝ) ^ ((1 : ℝ) / 10000) ≤ (4 * (P : ℝ) ^ 2) ^ ((1 : ℝ) / 10000) :=
            Real.rpow_le_rpow (Nat.cast_nonneg r) hrR_le (by norm_num)
        _ = (4 : ℝ) ^ ((1 : ℝ) / 10000) * ((P : ℝ) ^ 2) ^ ((1 : ℝ) / 10000) :=
            Real.mul_rpow (by norm_num) (sq_nonneg _)
        _ ≤ 2 * (P : ℝ) ^ ((1 : ℝ) / 5000) := by
            have h4 : (4 : ℝ) ^ ((1 : ℝ) / 10000) ≤ 2 := by
              calc (4 : ℝ) ^ ((1 : ℝ) / 10000) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := by rw [← Real.sqrt_eq_rpow]; norm_num
            have hP2r : ((P : ℝ) ^ 2) ^ ((1 : ℝ) / 10000) = (P : ℝ) ^ ((1 : ℝ) / 5000) := by
              rw [← Real.rpow_natCast (P : ℝ) 2, ← Real.rpow_mul hP_pos.le]; norm_num
            rw [hP2r]
            exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hP_pos.le _)
    dsimp only [C_d]
    calc (r.divisors.card : ℝ) ≤ C_div * (r : ℝ) ^ ((1 : ℝ) / 10000) := h1
      _ ≤ C_div * (2 * (P : ℝ) ^ ((1 : ℝ) / 5000)) := mul_le_mul_of_nonneg_left hrpow hCdiv_pos.le
      _ = 2 * C_div * (P : ℝ) ^ ((1 : ℝ) / 5000) := by ring
  
  intro α hα γ
  have ha : huaApproximant P α := by
    rcases hα with hα | hg
    ·
      obtain ⟨q, a, hQq, hqR, hcop, happrox⟩ := minorSet_diophantine Q N hQ1 hQN hα
      have hq1 : 1 ≤ q := by omega
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hq_ge : (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32) ≤ (q : ℝ) := by
        have : (Q : ℝ) ≤ (q : ℝ) := by exact_mod_cast hQq.le
        linarith
      have hq_le : (q : ℝ) ≤ 6 * (P : ℝ) ^ ((63 : ℝ) / 32) := by
        have h1 : (q : ℝ) ≤ (N : ℝ) / (Q : ℝ) + 1 := by
          have hdiv : ((N / Q : ℕ) : ℝ) ≤ (N : ℝ) / (Q : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast (show 0 < Q by omega) : (0 : ℝ) < (Q : ℝ))]
            exact_mod_cast Nat.div_mul_le_self N Q
          have hqR' : (q : ℝ) ≤ ((N / Q : ℕ) : ℝ) + 1 := by exact_mod_cast hqR
          linarith
        have hNQ : (N : ℝ) / (Q : ℝ) ≤ 4 * (P : ℝ) ^ ((63 : ℝ) / 32) := by
          have hQpos' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
          rw [div_le_iff₀ hQpos']
          have hmul : (P : ℝ) ^ ((63 : ℝ) / 32) * (P : ℝ) ^ ((1 : ℝ) / 32) = (P : ℝ) ^ 2 := by
            rw [← Real.rpow_add hP_pos]; norm_num
          calc (N : ℝ) ≤ 2 * (P : ℝ) ^ 2 := hN_le
            _ = 4 * (P : ℝ) ^ ((63 : ℝ) / 32) * ((1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32)) := by
                rw [← hmul]; ring
            _ ≤ 4 * (P : ℝ) ^ ((63 : ℝ) / 32) * (Q : ℝ) :=
                mul_le_mul_of_nonneg_left hQ_ge_half (by positivity)
        have h1le : (1 : ℝ) ≤ (P : ℝ) ^ ((63 : ℝ) / 32) := Real.one_le_rpow hP_ge1 (by norm_num)
        linarith
      exact ⟨q,a,hq1,hcop,happrox,hq_ge,hq_le⟩
    · exact hg
  obtain ⟨q,a,hq1,hcop,happrox,hq_ge,hq_le⟩ := ha
  have hqpos : 0 < (q:ℝ) := by exact_mod_cast hq1
  have hq_le_4P2 : (q : ℝ) ≤ 4 * (P : ℝ) ^ 2 := by
    have hP32_4 : (4 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 32) := hP32
    have hmul : (P : ℝ) ^ ((63 : ℝ) / 32) * (P : ℝ) ^ ((1 : ℝ) / 32) = (P : ℝ) ^ 2 := by
      rw [← Real.rpow_add hP_pos]; norm_num
    nlinarith only [hq_le, hP32_4, hmul, Real.rpow_nonneg hP_pos.le ((63 : ℝ) / 32)]
  have hlogP : 1 + Real.log (P : ℝ) ≤ C_log * (P : ℝ) ^ ((1 : ℝ) / 5000) :=
    hlog_bound (P : ℝ) hP_ge1 (by nlinarith only [hP_ge1])
  have hlogq : 1 + Real.log (q : ℝ) ≤ C_log * (P : ℝ) ^ ((1 : ℝ) / 5000) :=
    hlog_bound (q : ℝ) (by exact_mod_cast hq1) hq_le_4P2
  have hlogP_nn : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg hP_ge1
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
  have hTypeI_any : ∀ (M : ℕ) (_hM1 : 1 ≤ M) (hMle : M ≤ U * U) (A B : ℕ → ℕ)
      (_hAB : ∀ m ∈ Icc 1 M, 1 ≤ A m ∧ B m ≤ P / m),
      (∑ m ∈ Icc 1 M, ‖∑ k ∈ Icc (A m) (B m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))‖) ≤
        C_I * (P : ℝ) ^ ((998 : ℝ) / 1000) :=
    fun M hM1 hMle A B hAB => minorArc_typeI_helper_linear P U q a α γ C_d C_log hP1 hP_pos hP_ge1
      hUV_le_rpow hUVP hq1 hqpos hcop happrox hq_ge hq_le hCd_ge1 hClog_ge1 hlogP hlogq
      hdiv_bound M hM1 hMle A B hAB
  have hTypeI_all : ∀ M : ℕ, 1 ≤ M → (M:ℝ) ≤ (P:ℝ)^((1:ℝ)/160) →
            ∀ A B : ℕ → ℕ, (∀ d∈Icc 1 M, 1≤A d ∧ B d ≤ P/d) →
            (∑ d ∈ Icc 1 M, ‖∑ k ∈ Icc (A d) (B d),
               ePhase (α * ((d*k:ℕ):ℝ)^2 + γ * ((d*k:ℕ):ℝ))‖) ≤
              C_min*(P:ℝ)^((998:ℝ)/1000) := by
    intro M hM hMpow A B hAB
    have hmU : M≤U := Nat.le_floor hMpow
    have hmain := hTypeI_any M hM (hmU.trans (Nat.le_mul_self U)) A B hAB
    have hCI : C_I ≤ C_min := by
      dsimp only [C_min]
      nlinarith only [hCI_pos,hCII_pos,hClog_ge1,
        mul_nonneg (sub_nonneg.mpr hClog_ge1) hCI_pos.le,
        mul_nonneg (zero_le_one.trans hClog_ge1) hCII_pos.le]
    exact hmain.trans (mul_le_mul_of_nonneg_right hCI (by positivity))
  refine ⟨?_,hTypeI_all⟩
  
  rw [vaughan_identity_T_sum_linear P U U hU1 hU1 hUVP α γ]
  let S0 : ℂ := ∑ n ∈ Icc 1 U, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2 + γ * (n : ℝ))
  let S1 : ℂ := ∑ d ∈ Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
    ∑ k ∈ Icc 1 (P / d), (Real.log (k : ℝ) : ℂ) * ePhase (α * ((d * k : ℕ) : ℝ) ^ 2 + γ * ((d * k : ℕ) : ℝ))
  let S2 : ℂ := ∑ m ∈ Icc 1 (U * U), (vaughanCoeffA U U m : ℂ) *
    ∑ k ∈ Icc 1 (P / m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))
  let S3 : ℂ := ∑ m ∈ Icc (U + 1) (P / U), (vaughanCoeffB U m : ℂ) *
    ∑ k ∈ Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
      ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))
  change ‖S0 + S1 - S2 - S3‖ ≤ C_min * (P : ℝ) ^ ((1999 : ℝ) / 2000)
  have htri_all : ‖S0 + S1 - S2 - S3‖ ≤ ‖S0‖ + ‖S1‖ + ‖S2‖ + ‖S3‖ := by
    have h1 := norm_sub_le (S0 + S1 - S2) S3
    have h2 := norm_sub_le (S0 + S1) S2
    have h3 := norm_add_le S0 S1
    linarith
  
  have hS0 : ‖S0‖ ≤ 4 * (P : ℝ) ^ ((1999 : ℝ) / 2000) := by
    have h1 : ‖S0‖ ≤ (U : ℝ) * Real.log (P : ℝ) := by
      calc ‖S0‖ ≤ ∑ n ∈ Icc 1 U, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2 + γ * (n : ℝ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _n ∈ Icc 1 U, Real.log (P : ℝ) := by
            refine Finset.sum_le_sum (fun n hn => ?_)
            rw [norm_mul, norm_ePhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hnP : n ≤ P := (mem_Icc.mp hn).2.trans ((Nat.le_mul_self U).trans hUVP)
            exact ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn).1) (by exact_mod_cast hnP))
        _ = (U : ℝ) * Real.log (P : ℝ) := by simp [Nat.card_Icc]
    have hlog_le_half : Real.log (P : ℝ) ≤ 2 * (P : ℝ) ^ ((1 : ℝ) / 2) := by
      have := huaLinear_log_le_rpow_div (ε := (1 : ℝ) / 2) (x := (P : ℝ)) (by norm_num) hP_pos
      linarith
    calc ‖S0‖ ≤ (P : ℝ) ^ ((1 : ℝ) / 160) * (2 * (P : ℝ) ^ ((1 : ℝ) / 2)) :=
          h1.trans (mul_le_mul hU_le hlog_le_half hlogP_nn (Real.rpow_nonneg hP_pos.le _))
      _ = 2 * (P : ℝ) ^ ((81 : ℝ) / 160) := by
          rw [mul_left_comm, ← Real.rpow_add hP_pos]; norm_num
      _ ≤ 4 * (P : ℝ) ^ ((1999 : ℝ) / 2000) := by
          have := Real.rpow_le_rpow_of_exponent_le hP_ge1 (show (81 : ℝ) / 160 ≤ 1999 / 2000 by norm_num)
          linarith [Real.rpow_nonneg hP_pos.le ((1999 : ℝ) / 2000)]

  have hS1 : ‖S1‖ ≤ C_log * C_I * (P : ℝ) ^ ((1999 : ℝ) / 2000) := by
    have hlog_tel_R : (∑ j ∈ Icc 1 (P - 1), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ))) =
        Real.log (P : ℝ) := by
      have hgen : ∀ n : ℕ, 1 ≤ n →
          (∑ j ∈ Icc 1 (n - 1), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ))) = Real.log (n : ℝ) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hsplit : Icc 1 (m + 1 - 1) = insert m (Icc 1 (m - 1)) := by
            ext j; simp only [mem_Icc, mem_insert]; omega
          have hnot : m ∉ Icc 1 (m - 1) := by simp only [mem_Icc]; omega
          rw [hsplit, Finset.sum_insert hnot, ih]
          push_cast; ring
      exact hgen P hP1
    have hinner_d : ∀ d ∈ Icc 1 U,
        ‖∑ k ∈ Icc 1 (P / d), (Real.log (k : ℝ) : ℂ) * ePhase (α * ((d * k : ℕ) : ℝ) ^ 2 + γ * ((d * k : ℕ) : ℝ))‖ ≤
          ∑ j ∈ Icc 1 (P - 1), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) *
            ‖∑ k ∈ Icc (j + 1) (P / d), ePhase (α * ((d * k : ℕ) : ℝ) ^ 2 + γ * ((d * k : ℕ) : ℝ))‖ := by
      intro d _
      rw [huaLinear_sum_log_mul_eq_abel (P / d) (fun k => ePhase (α * ((d * k : ℕ) : ℝ) ^ 2 + γ * ((d * k : ℕ) : ℝ)))]
      have hpad : (∑ j ∈ Icc 1 (P / d - 1),
            ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) *
              ∑ k ∈ Icc (j + 1) (P / d), ePhase (α * ((d * k : ℕ) : ℝ) ^ 2 + γ * ((d * k : ℕ) : ℝ))) =
          ∑ j ∈ Icc 1 (P - 1),
            ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) *
              ∑ k ∈ Icc (j + 1) (P / d), ePhase (α * ((d * k : ℕ) : ℝ) ^ 2 + γ * ((d * k : ℕ) : ℝ)) := by
        refine Finset.sum_subset (Icc_subset_Icc le_rfl (Nat.sub_le_sub_right (Nat.div_le_self P d) 1)) ?_
        intro j hj hnot
        have hjgt : P / d ≤ j := by
          simp only [mem_Icc] at hj hnot
          omega
        have hemp : Icc (j + 1) (P / d) = ∅ := by
          ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty, mul_zero]
      rw [hpad]
      calc ‖∑ j ∈ Icc 1 (P - 1),
              ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) *
                ∑ k ∈ Icc (j + 1) (P / d), ePhase (α * ((d * k : ℕ) : ℝ) ^ 2 + γ * ((d * k : ℕ) : ℝ))‖
          ≤ ∑ j ∈ Icc 1 (P - 1),
              ‖((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) *
                ∑ k ∈ Icc (j + 1) (P / d), ePhase (α * ((d * k : ℕ) : ℝ) ^ 2 + γ * ((d * k : ℕ) : ℝ))‖ := norm_sum_le _ _
        _ = ∑ j ∈ Icc 1 (P - 1),
              (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) *
                ‖∑ k ∈ Icc (j + 1) (P / d), ePhase (α * ((d * k : ℕ) : ℝ) ^ 2 + γ * ((d * k : ℕ) : ℝ))‖ := by
            refine Finset.sum_congr rfl (fun j hj => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
            have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
            have hle : Real.log (j : ℝ) ≤ Real.log ((j + 1 : ℕ) : ℝ) :=
              Real.log_le_log (by exact_mod_cast (show 0 < j by omega)) (by exact_mod_cast (by omega : j ≤ j + 1))
            linarith
    have hnorm_mu : ∀ d : ℕ, ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
      intro d
      by_cases hsq : Squarefree d
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      · simp [ArithmeticFunction.moebius, hsq]
    have hS1_step : ‖S1‖ ≤ Real.log (P : ℝ) * (C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)) := by
      calc ‖S1‖
          ≤ ∑ d ∈ Icc 1 U, ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
              ∑ k ∈ Icc 1 (P / d), (Real.log (k : ℝ) : ℂ) * ePhase (α * ((d * k : ℕ) : ℝ) ^ 2 + γ * ((d * k : ℕ) : ℝ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ d ∈ Icc 1 U, ∑ j ∈ Icc 1 (P - 1),
              (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) *
                ‖∑ k ∈ Icc (j + 1) (P / d), ePhase (α * ((d * k : ℕ) : ℝ) ^ 2 + γ * ((d * k : ℕ) : ℝ))‖ := by
            refine Finset.sum_le_sum (fun d hd => ?_)
            rw [norm_mul]
            calc ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ *
                    ‖∑ k ∈ Icc 1 (P / d), (Real.log (k : ℝ) : ℂ) * ePhase (α * ((d * k : ℕ) : ℝ) ^ 2 + γ * ((d * k : ℕ) : ℝ))‖
                ≤ 1 * ‖∑ k ∈ Icc 1 (P / d), (Real.log (k : ℝ) : ℂ) * ePhase (α * ((d * k : ℕ) : ℝ) ^ 2 + γ * ((d * k : ℕ) : ℝ))‖ :=
                  mul_le_mul_of_nonneg_right (hnorm_mu d) (norm_nonneg _)
              _ = ‖∑ k ∈ Icc 1 (P / d), (Real.log (k : ℝ) : ℂ) * ePhase (α * ((d * k : ℕ) : ℝ) ^ 2 + γ * ((d * k : ℕ) : ℝ))‖ :=
                  one_mul _
              _ ≤ _ := hinner_d d hd
        _ = ∑ j ∈ Icc 1 (P - 1), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) *
              ∑ d ∈ Icc 1 U, ‖∑ k ∈ Icc (j + 1) (P / d), ePhase (α * ((d * k : ℕ) : ℝ) ^ 2 + γ * ((d * k : ℕ) : ℝ))‖ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
        _ ≤ ∑ j ∈ Icc 1 (P - 1), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) *
              (C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)) := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            have hdiff_nn : 0 ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) := by
              have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
              have hle : Real.log (j : ℝ) ≤ Real.log ((j + 1 : ℕ) : ℝ) :=
                Real.log_le_log (by exact_mod_cast (show 0 < j by omega))
                  (by exact_mod_cast (by omega : j ≤ j + 1))
              linarith
            refine mul_le_mul_of_nonneg_left ?_ hdiff_nn
            exact hTypeI_any U hU1 (Nat.le_mul_self U) (fun _ => j + 1) (fun d => P / d)
              (fun _ _ => ⟨by omega, le_rfl⟩)
        _ = (∑ j ∈ Icc 1 (P - 1), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ))) *
              (C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)) := (Finset.sum_mul _ _ _).symm
        _ = Real.log (P : ℝ) * (C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)) := by rw [hlog_tel_R]
    calc ‖S1‖ ≤ (C_log * (P : ℝ) ^ ((1 : ℝ) / 5000)) * (C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)) :=
          hS1_step.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = C_log * C_I * ((P : ℝ) ^ ((1 : ℝ) / 5000) * (P : ℝ) ^ ((998 : ℝ) / 1000)) := by ring
      _ = C_log * C_I * (P : ℝ) ^ ((1 : ℝ) / 5000 + (998 : ℝ) / 1000) := by rw [← Real.rpow_add hP_pos]
      _ ≤ C_log * C_I * (P : ℝ) ^ ((1999 : ℝ) / 2000) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)) (by positivity)
  
  have hS2 : ‖S2‖ ≤ C_log * C_I * (P : ℝ) ^ ((1999 : ℝ) / 2000) := by
    have hS2_step : ‖S2‖ ≤ Real.log (P : ℝ) * (C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)) := by
      calc ‖S2‖
          ≤ ∑ m ∈ Icc 1 (U * U), ‖(vaughanCoeffA U U m : ℂ) *
              ∑ k ∈ Icc 1 (P / m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Icc 1 (U * U), Real.log (P : ℝ) *
              ‖∑ k ∈ Icc 1 (P / m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))‖ := by
            refine Finset.sum_le_sum (fun m hm => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
            have hmP : m ≤ P := (mem_Icc.mp hm).2.trans hUVP
            have hcm : |vaughanCoeffA U U m| ≤ Real.log (P : ℝ) :=
              (abs_vaughanCoeffA_le U U m).trans
                (Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hmP))
            exact mul_le_mul_of_nonneg_right hcm (norm_nonneg _)
        _ = Real.log (P : ℝ) * ∑ m ∈ Icc 1 (U * U),
              ‖∑ k ∈ Icc 1 (P / m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ Real.log (P : ℝ) * (C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)) :=
            mul_le_mul_of_nonneg_left
              (hTypeI_any (U * U) (Nat.mul_pos hU1 hU1) le_rfl (fun _ => 1) (fun m => P / m)
                (fun _ _ => ⟨le_rfl, le_rfl⟩)) hlogP_nn
    calc ‖S2‖ ≤ (C_log * (P : ℝ) ^ ((1 : ℝ) / 5000)) * (C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)) :=
          hS2_step.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = C_log * C_I * ((P : ℝ) ^ ((1 : ℝ) / 5000) * (P : ℝ) ^ ((998 : ℝ) / 1000)) := by ring
      _ = C_log * C_I * (P : ℝ) ^ ((1 : ℝ) / 5000 + (998 : ℝ) / 1000) := by rw [← Real.rpow_add hP_pos]
      _ ≤ C_log * C_I * (P : ℝ) ^ ((1999 : ℝ) / 2000) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)) (by positivity)
  
  have hS3 : ‖S3‖ ≤ 4 * C_log * C_II * (P : ℝ) ^ ((1999 : ℝ) / 2000) :=
    minorArc_S3_helper_linear P U q a α γ C_d C_log hP1 hP_pos hP_ge1 hU1 hU_ge_half
      hq1 hqpos hcop happrox hq_ge hq_le hCd_ge1 hClog_ge1 hlogP hlogq hdiv_bound
  have hfinal : ‖S0‖ + ‖S1‖ + ‖S2‖ + ‖S3‖ ≤ C_min * (P : ℝ) ^ ((1999 : ℝ) / 2000) := by
    dsimp only [C_min]
    linarith
  exact htri_all.trans hfinal

theorem minorArc_T_sum_bound_linear :
    ∃ C_min : ℝ, ∃ P₀ : ℕ, 0 < C_min ∧ 100 ≤ P₀ ∧
      ∀ (N : ℕ), P₀ ^ 2 ≤ N →
        let P := Nat.sqrt N
        let Q := Nat.floor ((P : ℝ) ^ ((1 : ℝ) / 32))
        ∀ α ∈ minorSet Q N, ∀ γ : ℝ,
          ‖T_sum_linear P α γ‖ ≤ C_min * (P : ℝ) ^ ((1999 : ℝ) / 2000) := by
  obtain ⟨C,P₀,hC,hP₀,h⟩ := minorArc_T_sum_either
  exact ⟨C,P₀,hC,hP₀,fun N hN α ha γ => (h N hN α (Or.inl ha) γ).1⟩

theorem minorArc_T_sum_of_approximant :
    ∃ C : ℝ, ∃ P₀ : ℕ, 0<C ∧ 100≤P₀ ∧ ∀ P ≥ P₀, ∀ α γ : ℝ,
      huaApproximant P α → ‖T_sum_linear P α γ‖ ≤ C*(P:ℝ)^((1999:ℝ)/2000) := by
  obtain ⟨C,P₀,hC,hP₀,h⟩ := minorArc_T_sum_either
  refine ⟨C,P₀,hC,hP₀,fun P hP α γ ha => ?_⟩
  have he : P₀^2 ≤ P^2 := Nat.pow_le_pow_left hP _
  have e := h (P^2) he α (Or.inr (by simpa only [Nat.pow_two,Nat.sqrt_eq] using ha)) γ
  simpa only [Nat.pow_two,Nat.sqrt_eq] using e.1

theorem typeI_window_sum_of_approximant :
    ∃ C : ℝ, ∃ P₀ : ℕ, 0<C ∧ 100≤P₀ ∧ ∀ P ≥ P₀, ∀ α γ : ℝ, huaApproximant P α →
      ∀ M : ℕ, 1 ≤ M → (M:ℝ) ≤ (P:ℝ)^((1:ℝ)/160) →
            ∀ A B : ℕ → ℕ, (∀ d∈Icc 1 M, 1≤A d ∧ B d ≤ P/d) →
            (∑ d ∈ Icc 1 M, ‖∑ k ∈ Icc (A d) (B d),
               ePhase (α * ((d*k:ℕ):ℝ)^2 + γ * ((d*k:ℕ):ℝ))‖) ≤
              C*(P:ℝ)^((998:ℝ)/1000) := by
  obtain ⟨C,P₀,hC,hP₀,h⟩ := minorArc_T_sum_either
  refine ⟨C,P₀,hC,hP₀,fun P hP α γ ha => ?_⟩
  have e := h (P^2) (Nat.pow_le_pow_left hP 2) α
    (Or.inr (by simpa only [Nat.sqrt_eq'] using ha)) γ
  simpa only [Nat.sqrt_eq'] using e.2

theorem typeI_single_window_of_approximant :
    ∃ C : ℝ, ∃ P₀ : ℕ, 0<C ∧ 100≤P₀ ∧ ∀ P ≥ P₀, ∀ α γ : ℝ, huaApproximant P α →
      ∀ d : ℕ, 1≤d → (d:ℝ)≤(P:ℝ)^((1:ℝ)/160) →
      ∀ l u : ℕ, 1≤l → u≤P/d →
      ‖∑ k ∈ Icc l u, ePhase (α*((d*k:ℕ):ℝ)^2 + γ*((d*k:ℕ):ℝ))‖ ≤
        C*(P:ℝ)^((998:ℝ)/1000) := by
  obtain ⟨C,P₀,hC,hP₀,hs⟩ := typeI_window_sum_of_approximant
  refine ⟨C,P₀,hC,hP₀,?_⟩
  intro P hP α γ ha d hd hdle l u hl hu
  let B (m : ℕ) := if m=d then u else 0
  have hb (m : ℕ) (_ : m∈Icc 1 d) : 1≤l ∧ B m ≤ P/m := by
    refine ⟨hl,?_⟩
    by_cases e : m=d
    · simpa only [e,B,ite_true] using hu
    · simp [B,e]
  have hm := hs P hP α γ ha d hd hdle (fun _ => l) B hb
  apply le_trans _ hm
  have hh := single_le_sum (s:=Icc 1 d)
    (f:=fun m => ‖∑ k ∈ Icc l (B m),ePhase (α*((m*k:ℕ):ℝ)^2+γ*((m*k:ℕ):ℝ))‖)
    (fun i _ => norm_nonneg _) (mem_Icc.mpr ⟨hd,le_rfl⟩)
  simpa only [B,ite_true] using hh

end
end Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
end
