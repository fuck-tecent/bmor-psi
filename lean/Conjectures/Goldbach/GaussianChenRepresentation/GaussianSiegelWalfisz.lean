import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianCharacters
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianPNT
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianLFunctions
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianSiegel

open scoped BigOperators Classical FourierTransform
open Complex Real MeasureTheory Filter Topology

namespace GaussianChen

noncomputable section

/-! ### Part 1: Small-power upper bounds along `Re(s) ≥ 1` -/

/-- Uniform small-power upper bounds for `gLFunction χ`, `deriv (gLFunction χ)`, and
the principal series `LSeries (gDirCoeff 1)` along `1 ≤ Re(s)` and `‖s‖ + 2 ≤ 4 * (|t| + 2)`. -/
private lemma gLine_upper_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (t : ℝ),
      (∀ (χ : GaussianChar d), IsEvenChar χ → χ ≠ 1 → ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
        ‖gLFunction χ s‖ ≤ K * (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ ε ∧
        ‖deriv (gLFunction χ) s‖ ≤ K * (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ ε) ∧
      (∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
        ‖LSeries (gDirCoeff (1 : GaussianChar d)) s‖ ≤
          K * (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ ε * (1 + 1 / ‖s - 1‖)) := by
  have hε4 : 0 < ε / 4 := by linarith only [hε]
  have hε4_le : ε / 4 ≤ 1 / 4 := by linarith only [hε1]
  obtain ⟨K1, hK1_pos, hK1⟩ := gLFunction_norm_small_power hε4 hε4_le
  obtain ⟨K2, hK2_pos, hK2⟩ := deriv_gLFunction_norm_small_power hε4 hε4_le
  obtain ⟨Ce, hCe_pos, hCe⟩ := norm_gEulerFactor_le_rpow (ε := ε / 2) (by linarith only [hε])
  obtain ⟨Kz, hKz_ge1, hKz⟩ := OAI.LargePrimeGaps.zetaRegular_bounds (ε := ε / 4) hε4 (by linarith only [hε1])
  obtain ⟨Kc, hKc_ge1, hKc⟩ := OAI.LargePrimeGaps.character_line_bounds (ε := ε / 4) hε4 (by linarith only [hε1])
  let K : ℝ := 1 + K1 * (16 : ℝ) ^ (ε / 2) + K2 * (16 : ℝ) ^ (ε / 2) +
    Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2)
  have hK_ge1 : 1 ≤ K := by
    have h1 : 0 ≤ K1 * (16 : ℝ) ^ (ε / 2) := by positivity
    have h2 : 0 ≤ K2 * (16 : ℝ) ^ (ε / 2) := by positivity
    have h3 : 0 ≤ Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2) := by positivity
    dsimp only [K]; linarith only [h1, h2, h3]
  refine ⟨K, hK_ge1, fun d hd t => ⟨?_, ?_⟩⟩
  · intro χ he hχ s hs hnorm
    have hd_nn : (0 : ℝ) ≤ gnorm d := Nat.cast_nonneg _
    have hd2_ge1 : (1 : ℝ) ≤ (gnorm d : ℝ) + 2 := by linarith only [hd_nn]
    have ht2_ge1 : (1 : ℝ) ≤ |t| + 2 := by linarith only [abs_nonneg t]
    have hprod_ge1 : (1 : ℝ) ≤ ((gnorm d : ℝ) + 2) * (|t| + 2) :=
      one_le_mul_of_one_le_of_one_le hd2_ge1 ht2_ge1
    have hsq : (gnorm d : ℝ) * (‖s‖ + 2) ^ 2 ≤ 16 * (((gnorm d : ℝ) + 2) * (|t| + 2) ^ 2) := by
      have h1 : (‖s‖ + 2) ^ 2 ≤ 16 * (|t| + 2) ^ 2 := by nlinarith only [hnorm, norm_nonneg s, abs_nonneg t]
      have h2 : (gnorm d : ℝ) ≤ (gnorm d : ℝ) + 2 := by linarith only
      have h3 : (gnorm d : ℝ) * (‖s‖ + 2) ^ 2 ≤ ((gnorm d : ℝ) + 2) * (16 * (|t| + 2) ^ 2) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
      linarith only [h3]
    have hpow_step : ((gnorm d : ℝ) * (‖s‖ + 2) ^ 2) ^ (2 * (ε / 4)) ≤
        (16 : ℝ) ^ (ε / 2) * (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ ε := by
      rw [show 2 * (ε / 4) = ε / 2 by ring]
      calc ((gnorm d : ℝ) * (‖s‖ + 2) ^ 2) ^ (ε / 2)
          ≤ (16 * (((gnorm d : ℝ) + 2) * (|t| + 2) ^ 2)) ^ (ε / 2) :=
            Real.rpow_le_rpow (by positivity) hsq (by positivity)
        _ = (16 : ℝ) ^ (ε / 2) * (((gnorm d : ℝ) + 2) ^ (ε / 2) * ((|t| + 2) ^ 2) ^ (ε / 2)) := by
            rw [Real.mul_rpow (by norm_num) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]
        _ = (16 : ℝ) ^ (ε / 2) * (((gnorm d : ℝ) + 2) ^ (ε / 2) * (|t| + 2) ^ ε) := by
            rw [← Real.rpow_natCast (|t| + 2) 2, ← Real.rpow_mul (by positivity)]
            congr 3; push_cast; ring
        _ ≤ (16 : ℝ) ^ (ε / 2) * (((gnorm d : ℝ) + 2) ^ ε * (|t| + 2) ^ ε) := by
            have hle : ((gnorm d : ℝ) + 2) ^ (ε / 2) ≤ ((gnorm d : ℝ) + 2) ^ ε :=
              Real.rpow_le_rpow_of_exponent_le hd2_ge1 (by linarith only [hε])
            gcongr
        _ = (16 : ℝ) ^ (ε / 2) * (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ ε := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
    constructor
    · have hb := hK1 d hd χ he hχ s (by linarith only [hs, hε4])
      have hK1_le : K1 * (16 : ℝ) ^ (ε / 2) ≤ K := by
        have h2 : 0 ≤ K2 * (16 : ℝ) ^ (ε / 2) := by positivity
        have h3 : 0 ≤ Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2) := by positivity
        dsimp only [K]; linarith only [h2, h3]
      calc ‖gLFunction χ s‖
          ≤ K1 * ((gnorm d : ℝ) * (‖s‖ + 2) ^ 2) ^ (2 * (ε / 4)) := hb
        _ ≤ K1 * ((16 : ℝ) ^ (ε / 2) * (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ ε) :=
            mul_le_mul_of_nonneg_left hpow_step hK1_pos.le
        _ = (K1 * (16 : ℝ) ^ (ε / 2)) * (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ ε := by ring
        _ ≤ K * (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ ε :=
            mul_le_mul_of_nonneg_right hK1_le (by positivity)
    · have hb := hK2 d hd χ he hχ s (by linarith only [hs, hε4])
      have hK2_le : K2 * (16 : ℝ) ^ (ε / 2) ≤ K := by
        have h1 : 0 ≤ K1 * (16 : ℝ) ^ (ε / 2) := by positivity
        have h3 : 0 ≤ Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2) := by positivity
        dsimp only [K]; linarith only [h1, h3]
      calc ‖deriv (gLFunction χ) s‖
          ≤ K2 * ((gnorm d : ℝ) * (‖s‖ + 2) ^ 2) ^ (2 * (ε / 4)) := hb
        _ ≤ K2 * ((16 : ℝ) ^ (ε / 2) * (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ ε) :=
            mul_le_mul_of_nonneg_left hpow_step hK2_pos.le
        _ = (K2 * (16 : ℝ) ^ (ε / 2)) * (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ ε := by ring
        _ ≤ K * (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ ε :=
            mul_le_mul_of_nonneg_right hK2_le (by positivity)
  · intro s hs hnorm
    have hd_nn : (0 : ℝ) ≤ gnorm d := Nat.cast_nonneg _
    have hd2_ge1 : (1 : ℝ) ≤ (gnorm d : ℝ) + 2 := by linarith only [hd_nn]
    have ht2_ge1 : (1 : ℝ) ≤ |t| + 2 := by linarith only [abs_nonneg t]
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
    have hs0 : 0 < s.re := by linarith only [hs]
    rw [LSeries_gDirCoeff_one_eq_eulerFactor_mul_gZeta hd hs, gZeta,
      show riemannZeta s = OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1) from by
        have h := OAI.LargePrimeGaps.zetaRegular_eq hs0 hs1
        linear_combination -h,
      norm_mul, norm_mul]
    have hE := hCe d hd s hs0.le
    have hC : ‖chi4.LFunction s‖ ≤ Kc * (6 * (|t| + 2)) ^ (ε / 2) := by
      have h := (hKc 4 chi4 t).1 s hs.le hnorm
      rw [OAI.LargePrimeGaps.characterRegular_eq_nonprincipal chi4_ne_one hs0] at h
      have h6 : ((4 : ℕ) : ℝ) + 2 = 6 := by norm_num
      rw [h6, show 2 * (ε / 4) = ε / 2 by ring] at h
      exact h
    have hZ : ‖OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1)‖ ≤
        Kz * (4 * (|t| + 2)) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) := by
      have hz0 := (hKz s (by linarith only [hs, hε4])).1
      rw [show 2 * (ε / 4) = ε / 2 by ring] at hz0
      have hz1 : ‖OAI.LargePrimeGaps.zetaRegular s‖ ≤ Kz * (4 * (|t| + 2)) ^ (ε / 2) :=
        hz0.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hnorm (by positivity)) (by linarith only [hKz_ge1]))
      have hge1 : 1 ≤ Kz * (4 * (|t| + 2)) ^ (ε / 2) :=
        one_le_mul_of_one_le_of_one_le hKz_ge1
          (Real.one_le_rpow (by linarith only [abs_nonneg t]) (by positivity))
      calc ‖OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1)‖
          ≤ ‖OAI.LargePrimeGaps.zetaRegular s‖ + ‖1 / (s - 1)‖ := norm_add_le _ _
        _ = ‖OAI.LargePrimeGaps.zetaRegular s‖ + 1 / ‖s - 1‖ := by rw [norm_div, norm_one]
        _ ≤ Kz * (4 * (|t| + 2)) ^ (ε / 2) + 1 / ‖s - 1‖ := (add_le_add hz1 le_rfl)
        _ ≤ Kz * (4 * (|t| + 2)) ^ (ε / 2) + Kz * (4 * (|t| + 2)) ^ (ε / 2) * (1 / ‖s - 1‖) := by
            have hinv : 0 ≤ 1 / ‖s - 1‖ := by positivity
            nlinarith only [hge1, hinv]
        _ = Kz * (4 * (|t| + 2)) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) := by ring
    have hmul : ‖gEulerFactor d s‖ * (‖OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1)‖ * ‖chi4.LFunction s‖) ≤
        (Ce * (gnorm d : ℝ) ^ (ε / 2)) *
          ((Kz * (4 * (|t| + 2)) ^ (ε / 2) * (1 + 1 / ‖s - 1‖)) *
            (Kc * (6 * (|t| + 2)) ^ (ε / 2))) :=
      mul_le_mul hE (mul_le_mul hZ hC (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    have hK_le : Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2) ≤ K := by
      have h1 : 0 ≤ K1 * (16 : ℝ) ^ (ε / 2) := by positivity
      have h2 : 0 ≤ K2 * (16 : ℝ) ^ (ε / 2) := by positivity
      dsimp only [K]; linarith only [h1, h2]
    have hpow_d : (gnorm d : ℝ) ^ (ε / 2) ≤ ((gnorm d : ℝ) + 2) ^ ε :=
      (Real.rpow_le_rpow hd_nn (by linarith only) (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hd2_ge1 (by linarith only [hε]))
    have hpow_t : (4 * (|t| + 2)) ^ (ε / 2) * (6 * (|t| + 2)) ^ (ε / 2) =
        (24 : ℝ) ^ (ε / 2) * (|t| + 2) ^ ε := by
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
        show (4 : ℝ) ^ (ε / 2) * (|t| + 2) ^ (ε / 2) * ((6 : ℝ) ^ (ε / 2) * (|t| + 2) ^ (ε / 2)) =
          ((4 : ℝ) ^ (ε / 2) * (6 : ℝ) ^ (ε / 2)) * ((|t| + 2) ^ (ε / 2) * (|t| + 2) ^ (ε / 2)) by ring,
        ← Real.mul_rpow (by norm_num) (by norm_num), ← Real.rpow_add (by positivity)]
      norm_num
    calc ‖gEulerFactor d s‖ * (‖OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1)‖ * ‖chi4.LFunction s‖)
        ≤ (Ce * (gnorm d : ℝ) ^ (ε / 2)) *
            ((Kz * (4 * (|t| + 2)) ^ (ε / 2) * (1 + 1 / ‖s - 1‖)) *
              (Kc * (6 * (|t| + 2)) ^ (ε / 2))) := hmul
      _ = (Ce * Kc * Kz) * ((4 * (|t| + 2)) ^ (ε / 2) * (6 * (|t| + 2)) ^ (ε / 2)) *
            (gnorm d : ℝ) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) := by ring
      _ = (Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2)) * ((gnorm d : ℝ) ^ (ε / 2) * (|t| + 2) ^ ε) *
            (1 + 1 / ‖s - 1‖) := by rw [hpow_t]; ring
      _ ≤ K * (((gnorm d : ℝ) + 2) ^ ε * (|t| + 2) ^ ε) * (1 + 1 / ‖s - 1‖) := by
          have h1 : (Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2)) * ((gnorm d : ℝ) ^ (ε / 2) * (|t| + 2) ^ ε) ≤
              K * (((gnorm d : ℝ) + 2) ^ ε * (|t| + 2) ^ ε) :=
            mul_le_mul hK_le (mul_le_mul_of_nonneg_right hpow_d (by positivity))
              (by positivity) (by linarith only [hK_ge1])
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = K * (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ ε * (1 + 1 / ‖s - 1‖) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]

/-! ### Part 2: Vertical line and strip lower bounds on `1 ≤ σ ≤ 2` -/

private lemma gLine_lipschitz {f : ℂ → ℂ} {t D : ℝ}
    (hf : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
    (hzn : ‖z‖ + 2 ≤ 4 * (|t| + 2)) (hwn : ‖w‖ + 2 ≤ 4 * (|t| + 2)) :
    ‖f z - f w‖ ≤ D * ‖z - w‖ := by
  let S : Set ℂ := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4 * (|t| + 2) - 2)
  have hS : Convex ℝ S := (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := S) (fun s hs => hf s hs.1) ?_ hS
    ⟨hw, by simp [Metric.mem_closedBall, dist_zero_right]; linarith only [hwn]⟩
    ⟨hz, by simp [Metric.mem_closedBall, dist_zero_right]; linarith only [hzn]⟩
  intro s hs
  exact hb s hs.1 (by have := hs.2; simp only [Metric.mem_closedBall, dist_zero_right] at this; linarith only [this])

private lemma gNonprincipal_line_lower_aux {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) (hχ : χ ≠ 1) {t c K P : ℝ} (hc : 0 < c) (_hc1 : c ≤ 1)
    (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hnp : ∀ ψ : GaussianChar d, IsEvenChar ψ → ψ ≠ 1 → ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
      ‖gLFunction ψ s‖ ≤ K * P ∧ ‖deriv (gLFunction ψ) s‖ ≤ K * P)
    (hpr : ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
      ‖LSeries (gDirCoeff (1 : GaussianChar d)) s‖ ≤ K * P * (1 + 1 / ‖s - 1‖))
    (hsi : χ ^ 2 = 1 → c / P ≤ ‖gLFunction χ 1‖) :
    min (c / 2) (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9 ≤ ‖gLFunction χ (1 + I * t)‖ := by
  have hK0 : 0 < K := by linarith only [hK]
  have hP0 : 0 < P := by linarith only [hP]
  have hKP : 1 ≤ K * P := one_le_mul_of_one_le_of_one_le hK hP
  have hf_diff : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ (gLFunction χ) s :=
    fun s hs => gLFunction_differentiableAt hd he hχ (by linarith only [hs])
  have hf_deriv : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv (gLFunction χ) s‖ ≤ K * P :=
    fun s hs hn => (hnp χ he hχ s hs hn).2
  have hn0 : ‖(1 : ℂ) + I * t‖ + 2 ≤ 4 * (|t| + 2) := by
    simpa using OAI.LargePrimeGaps.line_sample_norm (t := t) (u := t) (δ := 0) le_rfl zero_le_one
      (by linarith only [abs_nonneg t])
  have hn1 : ‖(1 : ℂ)‖ + 2 ≤ 4 * (|t| + 2) := by norm_num; linarith only [abs_nonneg t]
  by_cases hsmall : χ ^ 2 = 1 ∧ |t| ≤ c / (2 * K * P ^ 2)
  · have hdiff := gLine_lipschitz hf_diff hf_deriv (z := 1) (w := 1 + I * t)
      (by simp) (by simp) hn1 hn0
    have hnorm : ‖(1 : ℂ) - (1 + I * t)‖ = |t| := by
      rw [show (1 : ℂ) - (1 + I * t) = -(I * t) by ring, norm_neg, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm] at hdiff
    have hdiff' : ‖gLFunction χ 1 - gLFunction χ (1 + I * t)‖ ≤ c / (2 * P) := by
      calc ‖gLFunction χ 1 - gLFunction χ (1 + I * t)‖
          ≤ K * P * |t| := hdiff
        _ ≤ K * P * (c / (2 * K * P ^ 2)) := mul_le_mul_of_nonneg_left hsmall.2 (by positivity)
        _ = c / (2 * P) := by field_simp [hK0.ne', hP0.ne']
    have hval : c / (2 * P) ≤ ‖gLFunction χ (1 + I * t)‖ := by
      have htri := norm_add_le (gLFunction χ 1 - gLFunction χ (1 + I * t)) (gLFunction χ (1 + I * t))
      rw [sub_add_cancel] at htri
      have hsi' := hsi hsmall.1
      have heq : c / P = 2 * (c / (2 * P)) := by ring
      rw [heq] at hsi'
      linarith only [htri, hdiff', hsi']
    have hP9 : P ≤ P ^ 9 := by simpa using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 9 by norm_num)
    calc min (c / 2) (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9
        ≤ (c / 2) / P ^ 9 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (c / 2) / P := div_le_div_of_nonneg_left (by positivity) hP0 hP9
      _ = c / (2 * P) := by ring
      _ ≤ ‖gLFunction χ (1 + I * t)‖ := hval
  · have hE_ge1 : 1 ≤ (K + K ^ 2 / c) * P ^ 3 :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hK, div_pos (pow_pos hK0 2) hc]) (one_le_pow₀ hP)
    have hLo : 1 / (256 * (K * P) ^ 6 * ((K + K ^ 2 / c) * P ^ 3)) ≤ ‖gLFunction χ (1 + I * t)‖ := by
      refine OAI.LargePrimeGaps.three_four_one_lower (norm_nonneg _) hKP hE_ge1 fun δ hδ hδ1 => ?_
      have hrδ : ((1 : ℂ) + δ + I * t).re = 1 + δ := by simp
      have hrδ2 : ((1 : ℂ) + δ + 2 * I * t).re = 1 + δ := by simp
      have hnδ := OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := t)
        (by linarith only [abs_nonneg t])
      have hnδ2 : ‖(1 : ℂ) + δ + 2 * I * t‖ + 2 ≤ 4 * (|t| + 2) := by
        simpa only [show I * ((2 * t : ℝ) : ℂ) = 2 * I * t by push_cast; ring] using
          OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := 2 * t) (by rw [abs_mul]; norm_num)
      have hL0 : ‖LSeries (gDirCoeff (1 : GaussianChar d)) ((1 + δ : ℝ) : ℂ)‖ ≤ 2 * (K * P) / δ := by
        have hn : ‖(1 : ℂ) + δ‖ + 2 ≤ 4 * (|t| + 2) := by
          simpa using OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := 0) (by simp)
        have h1 := hpr (1 + δ) (by simp; linarith only [hδ]) hn
        have hden : ‖(1 : ℂ) + δ - 1‖ = δ := by
          simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
        rw [hden] at h1
        have hcast : ((1 + δ : ℝ) : ℂ) = (1 : ℂ) + δ := by push_cast; ring
        rw [hcast]
        refine h1.trans ?_
        have h12 : 1 + 1 / δ ≤ 2 / δ := by
          rw [le_div_iff₀ hδ, add_mul, one_mul, one_div_mul_cancel hδ.ne']
          linarith only [hδ1]
        calc K * P * (1 + 1 / δ) ≤ K * P * (2 / δ) := mul_le_mul_of_nonneg_left h12 (by positivity)
          _ = 2 * (K * P) / δ := by ring
      have hLχ : ‖LSeries (gDirCoeff χ) (((1 + δ : ℝ) : ℂ) + I * t)‖ ≤
          ‖gLFunction χ (1 + I * t)‖ + (K * P) * δ := by
        have hcast : ((1 + δ : ℝ) : ℂ) + I * t = (1 : ℂ) + δ + I * t := by push_cast; ring
        rw [hcast, ← gLFunction_eq_LSeries hd (by rw [hrδ]; linarith only [hδ])]
        have hl := gLine_lipschitz hf_diff hf_deriv (z := 1 + δ + I * t) (w := 1 + I * t)
          (by rw [hrδ]; linarith only [hδ]) (by simp) hnδ hn0
        have hden : ‖(1 : ℂ) + δ + I * t - (1 + I * t)‖ = δ := by
          rw [show (1 : ℂ) + δ + I * t - (1 + I * t) = (δ : ℂ) by ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
        rw [hden] at hl
        have ht := norm_add_le (gLFunction χ (1 + δ + I * t) - gLFunction χ (1 + I * t))
          (gLFunction χ (1 + I * t))
        rw [sub_add_cancel] at ht
        linarith only [ht, hl]
      have hL2 : ‖LSeries (gDirCoeff (χ ^ 2)) (((1 + δ : ℝ) : ℂ) + 2 * I * t)‖ ≤
          (K + K ^ 2 / c) * P ^ 3 := by
        have hcast : ((1 + δ : ℝ) : ℂ) + 2 * I * t = (1 : ℂ) + δ + 2 * I * t := by push_cast; ring
        rw [hcast]
        have hP3 : P ≤ P ^ 3 := by simpa using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 3 by norm_num)
        by_cases hχ2 : χ ^ 2 = 1
        · rw [hχ2]
          have ht : c / (2 * K * P ^ 2) < |t| := lt_of_not_ge fun ht => hsmall ⟨hχ2, ht⟩
          have ht0 : 0 < |t| := lt_trans (by positivity : 0 < c / (2 * K * P ^ 2)) ht
          have h1 := hpr (1 + δ + 2 * I * t) (by rw [hrδ2]; linarith only [hδ]) hnδ2
          have hn : 2 * |t| ≤ ‖(1 : ℂ) + δ + 2 * I * t - 1‖ := by
            have h := Complex.abs_im_le_norm ((1 : ℂ) + δ + 2 * I * t - 1)
            simpa [abs_mul] using h
          have hfrac : 1 / ‖(1 : ℂ) + δ + 2 * I * t - 1‖ ≤ K * P ^ 2 / c := by
            refine (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < 2 * |t|) hn).trans ?_
            rw [div_le_iff₀ (by positivity : 0 < 2 * |t|)]
            have ht' := (div_lt_iff₀ (by positivity : 0 < 2 * K * P ^ 2)).1 ht
            rw [div_mul_eq_mul_div, le_div_iff₀ hc]
            nlinarith only [ht', hc]
          calc ‖LSeries (gDirCoeff (1 : GaussianChar d)) (1 + δ + 2 * I * t)‖
              ≤ K * P * (1 + 1 / ‖(1 : ℂ) + δ + 2 * I * t - 1‖) := h1
            _ ≤ K * P * (1 + K * P ^ 2 / c) :=
                mul_le_mul_of_nonneg_left (add_le_add le_rfl hfrac) (by positivity)
            _ = K * P + (K ^ 2 / c) * P ^ 3 := by ring
            _ ≤ K * P ^ 3 + (K ^ 2 / c) * P ^ 3 :=
                (add_le_add (mul_le_mul_of_nonneg_left hP3 hK0.le) le_rfl)
            _ = (K + K ^ 2 / c) * P ^ 3 := by ring
        · have he2 : IsEvenChar (χ ^ 2) := by rw [sq]; exact isEvenChar_mul he he
          rw [← gLFunction_eq_LSeries hd (by rw [hrδ2]; linarith only [hδ])]
          have h1 := (hnp (χ ^ 2) he2 hχ2 (1 + δ + 2 * I * t) (by rw [hrδ2]; linarith only [hδ]) hnδ2).1
          have hKc_nn : 0 ≤ (K ^ 2 / c) * P ^ 3 := by positivity
          have hKP3 : K * P ≤ K * P ^ 3 := mul_le_mul_of_nonneg_left hP3 hK0.le
          linarith only [h1, hKP3, hKc_nn]
      have hprod := gLSeries_three_four_one hd he (by linarith only [hδ] : 1 < 1 + δ) t
      exact hprod.trans (by gcongr)
    calc min (c / 2) (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9
        ≤ (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1 / (256 * (K * P) ^ 6 * ((K + K ^ 2 / c) * P ^ 3)) := by
            field_simp [hK0.ne', hP0.ne', hc.ne']
      _ ≤ ‖gLFunction χ (1 + I * t)‖ := hLo

/-- Vertical line lower bound on `Re(s) = 1` for primitive even nonprincipal Hecke characters. -/
lemma gLFunction_line_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : GaussianInt), IsPrimary d → ∀ (χ : GaussianChar d),
      gIsPrimitive χ → IsEvenChar χ → χ ≠ 1 → ∀ t : ℝ,
        c * (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ (-ε) ≤ ‖gLFunction χ (1 + I * t)‖ := by
  obtain ⟨K, hK, hup⟩ := gLine_upper_bounds (ε := ε / 9) (by linarith only [hε]) (by linarith only [hε1])
  obtain ⟨c0, hc0, hsiegel⟩ := gLFunction_quadratic_siegel (ε := ε / 9)
    (by linarith only [hε]) (by linarith only [hε1])
  let c : ℝ := min c0 1
  have hc : 0 < c := lt_min hc0 zero_lt_one
  have hc1 : c ≤ 1 := min_le_right _ _
  have hK0 : 0 < K := by linarith only [hK]
  let c' : ℝ := min (c / 2) (1 / (256 * K ^ 6 * (K + K ^ 2 / c)))
  have hc' : 0 < c' := by dsimp only [c']; positivity
  refine ⟨c', hc', fun d hp χ hprim he hχ t => ?_⟩
  have hd : d ≠ 0 := isPrimary_ne_zero hp
  let X : ℝ := ((gnorm d : ℝ) + 2) * (|t| + 2)
  let P : ℝ := X ^ (ε / 9)
  have hX1 : 1 ≤ X := by
    dsimp only [X]
    nlinarith only [Nat.cast_nonneg (α := ℝ) (gnorm d), abs_nonneg t]
  have hX0 : 0 < X := by linarith only [hX1]
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 (by positivity)
  have hsi : χ ^ 2 = 1 → c / P ≤ ‖gLFunction χ 1‖ := by
    intro hsq
    have h1 := hsiegel d hp χ hprim he hχ hsq
    have hdX : (gnorm d : ℝ) + 1 ≤ X := by
      dsimp only [X]
      nlinarith only [Nat.cast_nonneg (α := ℝ) (gnorm d), abs_nonneg t]
    have hpow : X ^ (-(ε / 9)) ≤ ((gnorm d : ℝ) + 1) ^ (-(ε / 9)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hdX (by linarith only [hε])
    calc c / P = c * X ^ (-(ε / 9)) := by dsimp only [P]; rw [Real.rpow_neg hX0.le, div_eq_mul_inv]
      _ ≤ c0 * X ^ (-(ε / 9)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hX0.le _)
      _ ≤ c0 * ((gnorm d : ℝ) + 1) ^ (-(ε / 9)) := mul_le_mul_of_nonneg_left hpow hc0.le
      _ ≤ ‖gLFunction χ 1‖ := h1
  have haux := gNonprincipal_line_lower_aux hd he hχ hc hc1 hK hP1
    (hup d hd t).1 (hup d hd t).2 hsi
  have hP9 : P ^ 9 = X ^ ε := by
    dsimp only [P]
    rw [← Real.rpow_mul_natCast hX0.le]
    congr 1; push_cast; ring
  rw [hP9] at haux
  change c' * X ^ (-ε) ≤ ‖gLFunction χ (1 + I * t)‖
  dsimp only [c']
  simpa only [Real.rpow_neg hX0.le, div_eq_mul_inv] using haux

private lemma gInterior_lower {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) (_hχ : χ ≠ 1) {t K P δ : ℝ} (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hnp : ∀ ψ : GaussianChar d, IsEvenChar ψ → ψ ≠ 1 → ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
      ‖gLFunction ψ s‖ ≤ K * P ∧ ‖deriv (gLFunction ψ) s‖ ≤ K * P)
    (hpr : ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
      ‖LSeries (gDirCoeff (1 : GaussianChar d)) s‖ ≤ K * P * (1 + 1 / ‖s - 1‖)) :
    δ / (2 * K * P) ≤ ‖gLFunction χ (1 + δ + I * t)‖ := by
  have hKP : 1 ≤ K * P := one_le_mul_of_one_le_of_one_le hK hP
  have hKP0 : 0 < K * P := by linarith only [hKP]
  have hb : ∀ (ψ : GaussianChar d), IsEvenChar ψ → ∀ u : ℝ, |u| ≤ 2 * |t| →
      ‖LSeries (gDirCoeff ψ) ((1 + δ : ℝ) + I * u)‖ ≤ 2 * K * P / δ := by
    intro ψ hψe u hu
    have hcast : ((1 + δ : ℝ) : ℂ) + I * u = (1 : ℂ) + δ + I * u := by push_cast; ring
    have hre : ((1 : ℂ) + δ + I * u).re = 1 + δ := by simp
    have hnorm := OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 hu
    rw [hcast]
    by_cases hψ1 : ψ = 1
    · rw [hψ1]
      have h1 := hpr (1 + δ + I * u) (by rw [hre]; linarith only [hδ]) hnorm
      have hn : δ ≤ ‖(1 : ℂ) + δ + I * u - 1‖ := by simpa using Complex.re_le_norm ((1 : ℂ) + δ + I * u - 1)
      have hfrac : 1 / ‖(1 : ℂ) + δ + I * u - 1‖ ≤ 1 / δ :=
        div_le_div_of_nonneg_left zero_le_one hδ hn
      have h12 : 1 + 1 / δ ≤ 2 / δ := by
        rw [le_div_iff₀ hδ, add_mul, one_mul, one_div_mul_cancel hδ.ne']; linarith only [hδ1]
      calc ‖LSeries (gDirCoeff (1 : GaussianChar d)) (1 + δ + I * u)‖
          ≤ K * P * (1 + 1 / ‖(1 : ℂ) + δ + I * u - 1‖) := h1
        _ ≤ K * P * (1 + 1 / δ) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hfrac) hKP0.le
        _ ≤ K * P * (2 / δ) := mul_le_mul_of_nonneg_left h12 hKP0.le
        _ = 2 * K * P / δ := by ring
    · rw [← gLFunction_eq_LSeries hd (by rw [hre]; linarith only [hδ])]
      have h1 := (hnp ψ hψe hψ1 (1 + δ + I * u) (by rw [hre]; linarith only [hδ]) hnorm).1
      have h2 : K * P ≤ 2 * K * P / δ := by
        rw [le_div_iff₀ hδ]; nlinarith only [hδ1, hKP0]
      exact h1.trans h2
  have h0 : ‖LSeries (gDirCoeff (1 : GaussianChar d)) ((1 + δ : ℝ) : ℂ)‖ ≤ 2 * K * P / δ := by
    simpa using hb (1 : GaussianChar d) isEvenChar_one 0 (by simp)
  have h2 : ‖LSeries (gDirCoeff (χ ^ 2)) (((1 + δ : ℝ) : ℂ) + 2 * I * t)‖ ≤ 2 * K * P / δ := by
    have he2 : IsEvenChar (χ ^ 2) := by rw [sq]; exact isEvenChar_mul he he
    simpa only [show I * ((2 * t : ℝ) : ℂ) = 2 * I * t by push_cast; ring] using
      hb (χ ^ 2) he2 (2 * t) (by rw [abs_mul]; norm_num)
  have hprod := gLSeries_three_four_one hd he (by linarith only [hδ] : 1 < 1 + δ) t
  have hcast : ((1 + δ : ℝ) : ℂ) + I * t = (1 : ℂ) + δ + I * t := by push_cast; ring
  rw [hcast] at hprod
  rw [← gLFunction_eq_LSeries hd (χ := χ) (by simp; linarith only [hδ])] at hprod
  have hu : 1 ≤ (2 * K * P / δ) ^ 3 * ‖gLFunction χ (1 + δ + I * t)‖ ^ 4 * (2 * K * P / δ) :=
    hprod.trans (by gcongr)
  have hp : (1 : ℝ) ^ 4 ≤ ((2 * K * P / δ) * ‖gLFunction χ (1 + δ + I * t)‖) ^ 4 := by
    convert hu using 1 <;> ring
  have hv := le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) hp
  rw [div_le_iff₀ (by positivity : 0 < 2 * K * P)]
  have heq : (2 * K * P / δ) * ‖gLFunction χ (1 + δ + I * t)‖ =
      ‖gLFunction χ (1 + δ + I * t)‖ * (2 * K * P) / δ := by ring
  rw [heq] at hv
  simpa only [one_mul] using (le_div_iff₀ hδ).1 hv

private lemma gNonprincipal_strip_lower_aux {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) (hχ : χ ≠ 1) {t c K P δ : ℝ} (hc : 0 < c) (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hnp : ∀ ψ : GaussianChar d, IsEvenChar ψ → ψ ≠ 1 → ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
      ‖gLFunction ψ s‖ ≤ K * P ∧ ‖deriv (gLFunction ψ) s‖ ≤ K * P)
    (hpr : ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
      ‖LSeries (gDirCoeff (1 : GaussianChar d)) s‖ ≤ K * P * (1 + 1 / ‖s - 1‖))
    (hl : c / P ≤ ‖gLFunction χ (1 + I * t)‖) :
    (c / (4 * K ^ 2)) / P ^ 3 ≤ ‖gLFunction χ (1 + δ + I * t)‖ := by
  have hK0 : 0 < K := by linarith only [hK]
  have hP0 : 0 < P := by linarith only [hP]
  by_cases hnear : δ ≤ c / (2 * K * P ^ 2)
  · have hn0 : ‖(1 : ℂ) + I * t‖ + 2 ≤ 4 * (|t| + 2) := by
      simpa using OAI.LargePrimeGaps.line_sample_norm (t := t) (u := t) (δ := 0) le_rfl zero_le_one
        (by linarith only [abs_nonneg t])
    have hnδ := OAI.LargePrimeGaps.line_sample_norm hδ hδ1 (t := t) (u := t)
      (by linarith only [abs_nonneg t])
    have hdif := gLine_lipschitz
      (fun s hs => gLFunction_differentiableAt hd he hχ (by linarith only [hs]))
      (fun s hs hn => (hnp χ he hχ s hs hn).2)
      (z := 1 + I * t) (w := 1 + δ + I * t) (by simp) (by simp; linarith only [hδ]) hn0 hnδ
    have hnorm : ‖(1 : ℂ) + I * t - (1 + δ + I * t)‖ = δ := by
      rw [show (1 : ℂ) + I * t - (1 + δ + I * t) = -(δ : ℂ) by ring, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖gLFunction χ (1 + I * t) - gLFunction χ (1 + δ + I * t)‖ ≤ c / (2 * P) := by
      calc ‖gLFunction χ (1 + I * t) - gLFunction χ (1 + δ + I * t)‖
          ≤ K * P * δ := hdif
        _ ≤ K * P * (c / (2 * K * P ^ 2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = c / (2 * P) := by field_simp [hK0.ne', hP0.ne']
    have htri := norm_add_le (gLFunction χ (1 + I * t) - gLFunction χ (1 + δ + I * t))
      (gLFunction χ (1 + δ + I * t))
    rw [sub_add_cancel] at htri
    have hva : c / (2 * P) ≤ ‖gLFunction χ (1 + δ + I * t)‖ := by
      have heq : c / P = 2 * (c / (2 * P)) := by ring
      rw [heq] at hl
      linarith only [htri, hdb, hl]
    refine le_trans ?_ hva
    rw [div_div]
    refine div_le_div_of_nonneg_left hc.le (by positivity) ?_
    have hP3 : P ≤ P ^ 3 := by simpa using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 3 by norm_num)
    have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
    have h1 : 2 * P ≤ 4 * K ^ 2 * P := by nlinarith only [hK2, hP0]
    have h2 : 4 * K ^ 2 * P ≤ 4 * K ^ 2 * P ^ 3 :=
      mul_le_mul_of_nonneg_left hP3 (by positivity)
    linarith only [h1, h2]
  · have hδ0 : 0 < δ := lt_trans (by positivity : 0 < c / (2 * K * P ^ 2)) (lt_of_not_ge hnear)
    refine le_trans ?_ (gInterior_lower hd he hχ hK hP hδ0 hδ1 hnp hpr)
    calc (c / (4 * K ^ 2)) / P ^ 3 = (c / (2 * K * P ^ 2)) / (2 * K * P) := by
          field_simp [hK0.ne', hP0.ne']; ring
      _ ≤ δ / (2 * K * P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)

/-- Uniform strip lower bound on `1 ≤ σ ≤ 2` for primitive even nonprincipal Hecke characters. -/
theorem gLFunction_strip_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : GaussianInt), IsPrimary d → ∀ (χ : GaussianChar d),
      gIsPrimitive χ → IsEvenChar χ → χ ≠ 1 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        c * (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ (-ε) ≤ ‖gLFunction χ ((σ : ℂ) + I * t)‖ := by
  obtain ⟨K, hK, hup⟩ := gLine_upper_bounds (ε := ε / 3) (by linarith only [hε]) (by linarith only [hε1])
  obtain ⟨c, hc, hline⟩ := gLFunction_line_lower (ε := ε / 3) (by linarith only [hε]) (by linarith only [hε1])
  have hK0 : 0 < K := by linarith only [hK]
  refine ⟨c / (4 * K ^ 2), by positivity, fun d hp χ hprim he hχ σ t hσ hσ2 => ?_⟩
  have hd : d ≠ 0 := isPrimary_ne_zero hp
  let X : ℝ := ((gnorm d : ℝ) + 2) * (|t| + 2)
  let P : ℝ := X ^ (ε / 3)
  have hX1 : 1 ≤ X := by dsimp only [X]; nlinarith only [Nat.cast_nonneg (α := ℝ) (gnorm d), abs_nonneg t]
  have hX0 : 0 < X := by linarith only [hX1]
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 (by positivity)
  have hl : c / P ≤ ‖gLFunction χ (1 + I * t)‖ := by
    have h := hline d hp χ hprim he hχ t
    change c * X ^ (-(ε / 3)) ≤ _ at h
    simpa only [P, Real.rpow_neg hX0.le, div_eq_mul_inv] using h
  have hb := gNonprincipal_strip_lower_aux hd he hχ hc hK hP1 (δ := σ - 1)
    (by linarith only [hσ]) (by linarith only [hσ2]) (hup d hd t).1 (hup d hd t).2 hl
  have hP3 : P ^ 3 = X ^ ε := by
    dsimp only [P]; rw [← Real.rpow_mul_natCast hX0.le]; congr 1; push_cast; ring
  have hs : (1 : ℂ) + ((σ - 1 : ℝ) : ℂ) + I * t = (σ : ℂ) + I * t := by push_cast; ring
  rw [hP3, hs] at hb
  change (c / (4 * K ^ 2)) * X ^ (-ε) ≤ ‖gLFunction χ ((σ : ℂ) + I * t)‖
  simpa only [Real.rpow_neg hX0.le, div_eq_mul_inv] using hb

/-- Nonvanishing of `gLFunction χ` on `Re(s) ≥ 1` for primitive even `χ ≠ 1`. -/
lemma gLFunction_ne_zero_of_one_le_re {d : GaussianInt} (hp : IsPrimary d)
    {χ : GaussianChar d} (hprim : gIsPrimitive χ) (he : IsEvenChar χ) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 ≤ s.re) : gLFunction χ s ≠ 0 := by
  have hd : d ≠ 0 := isPrimary_ne_zero hp
  by_cases hs2 : s.re ≤ 2
  · obtain ⟨c, hc, hstrip⟩ := gLFunction_strip_lower (ε := 1) zero_lt_one le_rfl
    have h := hstrip d hp χ hprim he hχ s.re s.im hs hs2
    have hseq : (s.re : ℂ) + I * (s.im : ℂ) = s := by
      apply Complex.ext <;> simp
    rw [hseq] at h
    have hpos : 0 < ‖gLFunction χ s‖ := lt_of_lt_of_le (by positivity) h
    exact norm_pos_iff.1 hpos
  · push Not at hs2
    rw [gLFunction_eq_LSeries hd (by linarith only [hs2])]
    exact LSeries_gDirCoeff_ne_zero hd he (by linarith only [hs2])

lemma gLogRiesz_analyticAt {d : GaussianInt} (hp : IsPrimary d)
    {χ : GaussianChar d} (hprim : gIsPrimitive χ) (he : IsEvenChar χ) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 ≤ s.re) : AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (gLFunction χ)) s := by
  have hd : d ≠ 0 := isPrimary_ne_zero hp
  have hf : AnalyticAt ℂ (gLFunction χ) s := gLFunction_analyticAt hd he hχ (by linarith only [hs])
  have hne : gLFunction χ s ≠ 0 := gLFunction_ne_zero_of_one_le_re hp hprim he hχ hs
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  have hs1 : s + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith only [this, hs]
  unfold OAI.LargePrimeGaps.logRiesz
  exact ((hf.deriv.neg.div hf hne).div (analyticAt_id.mul (analyticAt_id.add analyticAt_const))
    (mul_ne_zero hs0 hs1))

/-! ### Part 3: `logRiesz` derivative decay, Mellin inversion, and unsmoothing -/

lemma gLogRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : GaussianInt), IsPrimary d → ∀ (χ : GaussianChar d),
      gIsPrimitive χ → IsEvenChar χ → χ ≠ 1 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (gLFunction χ)) ((σ : ℂ) + I * t)‖ ≤
          D * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  let ε : ℝ := 1 / (4 * ((n + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    linarith only [hn]
  obtain ⟨c, hc, hl⟩ := gLFunction_strip_lower hε hε1
  obtain ⟨K0, hK0, hb⟩ := deriv_gLFunction_norm_small_power (ε := ε / 4)
    (by linarith only [hε]) (by linarith only [hε1])
  let K : ℝ := K0 * (9 : ℝ) ^ (ε / 2)
  have hK : 0 < K := by dsimp only [K]; positivity
  let rad : ℝ := min (min (1 / 4 : ℝ) (ε / 8)) (c / (2 * K))
  have hrad : 0 < rad := by dsimp only [rad]; positivity
  have hrad1 : rad ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hradε : rad ≤ (ε / 2) / 4 := by
    have h : rad ≤ ε / 8 := (min_le_left (min (1 / 4 : ℝ) (ε / 8)) (c / (2 * K))).trans
      (min_le_right (1 / 4 : ℝ) (ε / 8))
    linarith only [h]
  have hKrad : K * rad ≤ c / 2 := by
    have h : rad ≤ c / (2 * K) := min_le_right _ _
    calc K * rad ≤ K * (c / (2 * K)) := mul_le_mul_of_nonneg_left h hK.le
      _ = c / 2 := by field_simp [hK.ne']
  let D : ℝ := (n.factorial : ℝ) * (32 * K / c) / rad ^ n
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, fun d hp χ hprim he hχ σ t hσ hσ2 => ?_⟩
  have hd : d ≠ 0 := isPrimary_ne_zero hp
  let X : ℝ := ((gnorm d : ℝ) + 2) * (|t| + 2)
  let P : ℝ := X ^ ε
  have hX1 : 1 ≤ X := by dsimp only [X]; nlinarith only [Nat.cast_nonneg (α := ℝ) (gnorm d), abs_nonneg t]
  have hX0 : 0 < X := by linarith only [hX1]
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 hε.le
  have hlow : c * 1 / P ≤ ‖gLFunction χ ((σ : ℂ) + I * t)‖ := by
    have h := hl d hp χ hprim he hχ σ t hσ hσ2
    change c * X ^ (-ε) ≤ _ at h
    simpa only [P, mul_one, Real.rpow_neg hX0.le, div_eq_mul_inv] using h
  have hbound : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      ‖deriv (gLFunction χ) w‖ ≤ K * 1 * P := by
    intro w hw
    obtain ⟨hre, hnorm⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hw
    have hw_re : 1 - (ε / 4) / 2 ≤ w.re := by linarith only [hre]
    have h := hb d hd χ he hχ w hw_re
    rw [show 2 * (ε / 4) = ε / 2 by ring] at h
    have hd_nn : (0 : ℝ) ≤ gnorm d := Nat.cast_nonneg _
    have hsq : (gnorm d : ℝ) * (‖w‖ + 2) ^ 2 ≤ 9 * (((gnorm d : ℝ) + 2) * (|t| + 2) ^ 2) := by
      have h1 : (‖w‖ + 2) ^ 2 ≤ 9 * (|t| + 2) ^ 2 := by nlinarith only [hnorm, norm_nonneg w, abs_nonneg t]
      have h2 : (gnorm d : ℝ) ≤ (gnorm d : ℝ) + 2 := by linarith only
      have h3 : (gnorm d : ℝ) * (‖w‖ + 2) ^ 2 ≤ ((gnorm d : ℝ) + 2) * (9 * (|t| + 2) ^ 2) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
      linarith only [h3]
    have hd2_ge1 : (1 : ℝ) ≤ (gnorm d : ℝ) + 2 := by linarith only [hd_nn]
    calc ‖deriv (gLFunction χ) w‖
        ≤ K0 * ((gnorm d : ℝ) * (‖w‖ + 2) ^ 2) ^ (ε / 2) := h
      _ ≤ K0 * (9 * (((gnorm d : ℝ) + 2) * (|t| + 2) ^ 2)) ^ (ε / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsq (by positivity)) hK0.le
      _ = K * (((gnorm d : ℝ) + 2) ^ (ε / 2) * ((|t| + 2) ^ 2) ^ (ε / 2)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
          dsimp only [K]; ring
      _ = K * (((gnorm d : ℝ) + 2) ^ (ε / 2) * (|t| + 2) ^ ε) := by
          rw [← Real.rpow_natCast (|t| + 2) 2, ← Real.rpow_mul (by positivity)]
          congr 3; push_cast; ring
      _ ≤ K * (((gnorm d : ℝ) + 2) ^ ε * (|t| + 2) ^ ε) := by
          have hle : ((gnorm d : ℝ) + 2) ^ (ε / 2) ≤ ((gnorm d : ℝ) + 2) ^ ε :=
            Real.rpow_le_rpow_of_exponent_le hd2_ge1 (by linarith only [hε])
          gcongr
      _ = K * 1 * P := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; dsimp only [P, X]; ring
  have han : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2), AnalyticAt ℂ (gLFunction χ) w := by
    intro w hw
    obtain ⟨hre, _⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hw
    exact gLFunction_analyticAt hd he hχ (by linarith only [hre, hε1])
  have hh := OAI.LargePrimeGaps.logRiesz_power_bound n hP1 zero_lt_one hc hK hrad hrad1 hKrad
    (by simpa using hσ) han hbound hlow
  have he_eq : ε * ((2 * n + 2 : ℕ) : ℝ) = 1 / 2 := by
    dsimp only [ε]; push_cast; field_simp; ring
  have hpow : P ^ (2 * n + 2) = X ^ (1 / 2 : ℝ) := by
    dsimp only [P]; rw [← Real.rpow_mul_natCast hX0.le, he_eq]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at hh
  change ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (gLFunction χ)) ((σ : ℂ) + I * t)‖ ≤
    D * P ^ (2 * n + 2) / (|t| + 2) ^ 2 at hh
  rw [hpow] at hh
  refine hh.trans_eq ?_
  dsimp only [X]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : 0 ≤ |t| + 2)]
  have ht : (|t| + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (3 / 2 : ℝ) = (|t| + 2) ^ 2 := by
    rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num]
    norm_num
  field_simp
  rw [← ht]

private def gLogRieszVertical {d : GaussianInt} (χ : GaussianChar d) (σ t : ℝ) : ℂ :=
  OAI.LargePrimeGaps.logRiesz (gLFunction χ) ((σ : ℂ) + 2 * Real.pi * t * I)

private lemma gLogRieszVertical_contDiff {d : GaussianInt} (hp : IsPrimary d)
    {χ : GaussianChar d} (hprim : gIsPrimitive χ) (he : IsEvenChar χ) (hχ : χ ≠ 1)
    {σ : ℝ} (hσ : 1 ≤ σ) : ContDiff ℝ ⊤ (gLogRieszVertical χ σ) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (gLFunction χ))
      ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := fun t =>
    gLogRiesz_analyticAt hp hprim he hχ (by simp; exact hσ)
  convert OAI.LargePrimeGaps.vertical_contDiff h using 1
  ext t; dsimp only [gLogRieszVertical]; congr 1; ring

private lemma gLogRieszVertical_iteratedDeriv {d : GaussianInt} (hp : IsPrimary d)
    {χ : GaussianChar d} (hprim : gIsPrimitive χ) (he : IsEvenChar χ) (hχ : χ ≠ 1)
    {σ : ℝ} (hσ : 1 ≤ σ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (gLogRieszVertical χ σ) t =
      ((2 : ℂ) * Real.pi * I) ^ n *
        iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (gLFunction χ)) ((σ : ℂ) + 2 * Real.pi * t * I) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (gLFunction χ))
      ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := fun t =>
    gLogRiesz_analyticAt hp hprim he hχ (by simp; exact hσ)
  have heq : gLogRieszVertical χ σ =
      fun t : ℝ => OAI.LargePrimeGaps.logRiesz (gLFunction χ) ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := by
    ext t; dsimp only [gLogRieszVertical]; congr 1; ring
  simpa only [heq, mul_assoc, mul_comm, mul_left_comm] using
    congrFun (OAI.LargePrimeGaps.vertical_iteratedDeriv h n) t

private lemma gLogRieszVertical_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : GaussianInt), IsPrimary d → ∀ (χ : GaussianChar d),
      gIsPrimitive χ → IsEvenChar χ → χ ≠ 1 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (gLogRieszVertical χ σ) t‖ ≤
          (D * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ)) * OAI.LargePrimeGaps.decayMajorant t := by
  obtain ⟨D, hD, hb⟩ := gLogRiesz_bound n
  refine ⟨(2 * Real.pi) ^ n * D, by positivity, fun d hp χ hprim he hχ σ t hσ hσ2 => ?_⟩
  have heq : (σ : ℂ) + 2 * Real.pi * t * I = (σ : ℂ) + I * ((2 * Real.pi * t : ℝ) : ℂ) := by
    push_cast; ring
  rw [gLogRieszVertical_iteratedDeriv hp hprim he hχ hσ n t, norm_mul, norm_pow, heq]
  have hc : ‖(2 : ℂ) * Real.pi * I‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
  rw [hc]
  have ht : (|2 * Real.pi * t| + 2) ^ (-(3 / 2 : ℝ)) ≤ OAI.LargePrimeGaps.decayMajorant t := by
    dsimp only [OAI.LargePrimeGaps.decayMajorant]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    norm_num
    nlinarith only [abs_nonneg t, Real.pi_gt_three]
  calc (2 * Real.pi) ^ n *
        ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (gLFunction χ)) ((σ : ℂ) + I * ((2 * Real.pi * t : ℝ) : ℂ))‖
      ≤ (2 * Real.pi) ^ n * (D * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * (|2 * Real.pi * t| + 2) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hb d hp χ hprim he hχ σ (2 * Real.pi * t) hσ hσ2) (by positivity)
    _ ≤ (2 * Real.pi) ^ n * (D * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * OAI.LargePrimeGaps.decayMajorant t) := by
        gcongr
    _ = ((2 * Real.pi) ^ n * D * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ)) * OAI.LargePrimeGaps.decayMajorant t := by
        ring

private lemma gLogRieszVertical_integrable {d : GaussianInt} (hp : IsPrimary d)
    {χ : GaussianChar d} (hprim : gIsPrimitive χ) (he : IsEvenChar χ) (hχ : χ ≠ 1)
    {σ : ℝ} (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2) (n : ℕ) :
    Integrable (iteratedDeriv n (gLogRieszVertical χ σ)) := by
  obtain ⟨D, _hD, hb⟩ := gLogRieszVertical_bound n
  exact OAI.LargePrimeGaps.integrable_of_decay_bound
    ((gLogRieszVertical_contDiff hp hprim he hχ hσ).continuous_iteratedDeriv n (by simp))
    (hb d hp χ hprim he hχ σ · hσ hσ2)

private lemma gLogRiesz_mellinInv_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : GaussianInt), IsPrimary d → ∀ (χ : GaussianChar d),
      gIsPrimitive χ → IsEvenChar χ → χ ≠ 1 → ∀ σ x : ℝ, 1 ≤ σ → σ ≤ 2 → 1 < x →
        ‖mellinInv σ (OAI.LargePrimeGaps.logRiesz (gLFunction χ)) (1 / x)‖ ≤
          D * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * x ^ σ / (Real.log x) ^ n := by
  obtain ⟨D, hD, hb⟩ := gLogRieszVertical_bound n
  let J : ℝ := ∫ t, OAI.LargePrimeGaps.decayMajorant t
  refine ⟨D * (|J| + 1), by dsimp only [J]; positivity, fun d hp χ hprim he hχ σ x hσ hσ2 hx => ?_⟩
  have hx0 : 0 < x := by linarith only [hx]
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hi := gLogRieszVertical_integrable hp hprim he hχ hσ hσ2
  have hg := gLogRieszVertical_contDiff hp hprim he hχ hσ
  have hb' : (∫ t, ‖iteratedDeriv n (gLogRieszVertical χ σ) t‖) ≤
      D * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * J :=
    OAI.LargePrimeGaps.integral_norm_le_of_decay_bound
      (hg.continuous_iteratedDeriv n (by simp)) (hb d hp χ hprim he hχ σ · hσ hσ2)
  have hf := OAI.LargePrimeGaps.fourierInv_decay hg hi n hb' (u := Real.log x)
    (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ _ (one_div_pos.2 hx0), norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.2 hx0)]
  have heq : -(Real.log (1 / x)) = Real.log x := by simp
  rw [heq]
  change (1 / x) ^ (-σ) * ‖𝓕⁻ (gLogRieszVertical χ σ) (Real.log x)‖ ≤ _
  rw [one_div, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, neg_neg]
  have hJ : J ≤ |J| + 1 := by linarith only [le_abs_self J]
  have hfac : 0 ≤ D * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) := by positivity
  calc x ^ σ * ‖𝓕⁻ (gLogRieszVertical χ σ) (Real.log x)‖
      ≤ x ^ σ * (D * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * J / |Real.log x| ^ n) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ x ^ σ * (D * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * (|J| + 1) / (Real.log x) ^ n) := by
        rw [abs_of_pos hlog]; gcongr
    _ = D * (|J| + 1) * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * x ^ σ / (Real.log x) ^ n := by ring

private lemma gPrimeRiesz_mellinInv {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    OAI.LargePrimeGaps.rieszSum (gPrimeCoeff χ) x =
      mellinInv σ (OAI.LargePrimeGaps.logRiesz (gLFunction χ)) (1 / x) := by
  have hf_eq : ∀ t : ℝ,
      LSeries (gPrimeCoeff χ) ((σ : ℂ) + t * I) / (((σ : ℂ) + t * I) * (((σ : ℂ) + t * I) + 1)) =
        OAI.LargePrimeGaps.logRiesz (gLFunction χ) ((σ : ℂ) + t * I) := by
    intro t
    have hre : (1 : ℝ) < ((σ : ℂ) + t * I).re := by simp [hσ]
    have hev : gLFunction χ =ᶠ[𝓝 ((σ : ℂ) + t * I)] LSeries (gDirCoeff χ) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show ((σ : ℂ) + t * I) ∈ {z : ℂ | (1 : ℝ) < z.re} from hre)] with z hz
      exact gLFunction_eq_LSeries hd hz
    dsimp only [OAI.LargePrimeGaps.logRiesz]
    rw [hev.deriv_eq, gLFunction_eq_LSeries hd hre, LSeries_gPrimeCoeff_eq_neg_logDeriv hd he hre]
  rw [← OAI.LargePrimeGaps.rieszSum_mellinInv hσ.le hx (gPrimeCoeff χ)
    (LSeriesSummable_gPrimeCoeff hd χ (by simpa using hσ))]
  unfold mellinInv
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [hf_eq t]

private lemma gPrimeWeighted_error_bound (a : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : GaussianInt), IsPrimary d → ∀ (χ : GaussianChar d),
      gIsPrimitive χ → IsEvenChar χ → χ ≠ 1 → ∀ x : ℝ, 1 < x → 1 ≤ Real.log x →
        ‖OAI.LargePrimeGaps.weightedPrefix (gPrimeCoeff χ) x‖ ≤
          D * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-a) := by
  obtain ⟨D, hD, hb⟩ := gLogRiesz_mellinInv_bound ⌈a⌉₊
  refine ⟨D * Real.exp 1, by positivity, fun d hp χ hprim he hχ x hx hL => ?_⟩
  have hd : d ≠ 0 := isPrimary_ne_zero hp
  have hx0 : 0 < x := by linarith only [hx]
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hσ : 1 < 1 + 1 / Real.log x := by linarith only [one_div_pos.2 hlog]
  have hσ2 : 1 + 1 / Real.log x ≤ 2 := by
    have : 1 / Real.log x ≤ 1 := (div_le_one hlog).2 hL
    linarith only [this]
  rw [OAI.LargePrimeGaps.weightedPrefix_eq_mul_rieszSum _ hx0,
    gPrimeRiesz_mellinInv hd he hσ hx0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hx0]
  calc x * ‖mellinInv (1 + 1 / Real.log x) (OAI.LargePrimeGaps.logRiesz (gLFunction χ)) (1 / x)‖
      ≤ x * (D * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * x ^ (1 + 1 / Real.log x) / (Real.log x) ^ ⌈a⌉₊) :=
        mul_le_mul_of_nonneg_left (hb d hp χ hprim he hχ _ x hσ.le hσ2 hx) hx0.le
    _ = D * Real.exp 1 * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-(⌈a⌉₊ : ℝ)) := by
        rw [OAI.LargePrimeGaps.rpow_one_add_inv_log hx, Real.rpow_neg hlog.le, Real.rpow_natCast]
        ring
    _ ≤ D * Real.exp 1 * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-a) := by
        have hn : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
        gcongr

private lemma sum_gPrimaryBall_gLambda_eq_sum_gPrimeCoeff {d : GaussianInt} (χ : GaussianChar d) (X : ℕ) :
    ∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z =
      ∑ n ∈ Finset.Ioc 0 X, gPrimeCoeff χ n := by
  rw [sum_gPrimaryBall_eq_sum_norm X (fun z => (gLambda z : ℂ) * gCharEval χ z)]
  have hI : Finset.Icc 1 X = Finset.Ioc 0 X := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hI]
  rfl

/-- **Gaussian Siegel–Walfisz Theorem (primitive nonprincipal characters)**:
for all `A, B > 0`, there exists `C > 0` such that for every `X ≥ 2`, every primary `d` with
`gnorm d ≤ (log X)^B`, and every primitive even nonprincipal `χ` mod `d`,
`‖∑_{z ∈ gPrimaryBall X} Λ(z) χ(z)‖ ≤ C * X / (log X)^A`. -/
theorem gaussian_siegel_walfisz_primitive (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), IsPrimary d → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
        ∀ (χ : GaussianChar d), gIsPrimitive χ → IsEvenChar χ → χ ≠ 1 →
          ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z‖ ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨D, hD, hb⟩ := gPrimeWeighted_error_bound (B + 2 * A + 2)
  obtain ⟨Cpsi, hCpsi, hpsi⟩ := gPsi_error 1 zero_lt_one
  have hev := (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (2 * A + 2) zero_lt_one).and
    (eventually_ge_atTop (Real.exp 1))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 3 ⌈X0⌉₊
  let Csmall : ℝ := (1 + Cpsi / Real.log 2) * (Real.log (N0 : ℝ)) ^ A
  let Cbig : ℝ := 15 * D + 8
  refine ⟨max Csmall Cbig, lt_of_lt_of_le (by dsimp only [Cbig]; positivity) (le_max_right _ _), ?_⟩
  intro X hX d hp hd_le χ hprim he hχ
  have hd : d ≠ 0 := isPrimary_ne_zero hp
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · -- Absorb small X ≤ N0 via trivial bound ≤ gPsi X
    have htriv : ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z‖ ≤ gPsi X := by
      calc ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z‖
          ≤ ∑ z ∈ gPrimaryBall X, ‖(gLambda z : ℂ) * gCharEval χ z‖ := norm_sum_le _ _
        _ ≤ ∑ z ∈ gPrimaryBall X, gLambda z := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg z)]
            exact mul_le_of_le_one_right (gLambda_nonneg z) (norm_gCharEval_le_one hd χ z)
        _ = gPsi X := rfl
    have hpsiX : gPsi X ≤ (1 + Cpsi / Real.log 2) * (X : ℝ) := by
      have h1 := (abs_le.1 (hpsi X hX)).2
      rw [Real.rpow_one] at h1
      have hlog2 : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
      have hdiv : Cpsi * (X : ℝ) / Real.log (X : ℝ) ≤ (Cpsi / Real.log 2) * (X : ℝ) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by norm_num)) hlog2
      linarith only [h1, hdiv]
    have hlog_le : (Real.log (X : ℝ)) ^ A ≤ (Real.log (N0 : ℝ)) ^ A :=
      Real.rpow_le_rpow hlogX_pos.le (Real.log_le_log hXpos (by exact_mod_cast hsmall)) hA.le
    calc ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z‖
        ≤ (1 + Cpsi / Real.log 2) * (X : ℝ) := htriv.trans hpsiX
      _ = ((1 + Cpsi / Real.log 2) * (Real.log (X : ℝ)) ^ A) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          field_simp [(Real.rpow_pos_of_pos hlogX_pos A).ne']
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hXpos.le) (by positivity)
          dsimp only [Csmall]
          have h1 : 0 < 1 + Cpsi / Real.log 2 := by
            have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
          exact mul_le_mul_of_nonneg_left hlog_le h1.le
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le) (by positivity)
  · push Not at hsmall
    have hX_ge_X0 : X0 ≤ (X : ℝ) := by
      have h1 : (⌈X0⌉₊ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast le_max_right 3 ⌈X0⌉₊
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      linarith only [Nat.le_ceil X0, h1, h2]
    obtain ⟨hpower, hexp1⟩ := hX0 (X : ℝ) hX_ge_X0
    rw [Real.rpow_one] at hpower
    have hL1 : 1 ≤ Real.log (X : ℝ) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp1
    let x : ℝ := (X : ℝ)
    let L : ℝ := Real.log x
    let K : ℝ := A + 2
    let a : ℝ := B + 2 * A + 2
    let Q : ℝ := ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ)
    let h : ℝ := x / L ^ K
    have hx1 : 1 < x := by dsimp only [x]; exact_mod_cast (by omega : 1 < X)
    have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    have hKpos : 0 < K := by dsimp only [K]; linarith only [hA]
    have hapos : 0 < a := by dsimp only [a]; linarith only [hA, hB]
    have hpK : 0 < L ^ K := Real.rpow_pos_of_pos hL0 K
    have hh0 : 0 < h := div_pos hXpos hpK
    have hK1 : 1 ≤ L ^ K := Real.one_le_rpow hL1 hKpos.le
    have hhx : h ≤ x := div_le_self hXpos.le hK1
    have hKh : L ^ K ≤ x :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (show K ≤ 2 * A + 2 by dsimp only [K]; linarith only [hA])).trans hpower
    have hh1 : 1 ≤ h := (le_div_iff₀ hpK).2 (by simpa using hKh)
    have hy : 1 < x + h := by linarith only [hx1, hh0]
    have hy2 : x + h ≤ 2 * x := by linarith only [hhx]
    have hLy : L ≤ Real.log (x + h) := Real.log_le_log hXpos (by linarith only [hh0])
    have hLy1 : 1 ≤ Real.log (x + h) := hL1.trans hLy
    have hx2 : 2 ≤ x := by dsimp only [x]; exact_mod_cast hX
    have hLy2 : Real.log (x + h) ≤ 2 * L := by
      calc Real.log (x + h) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith only [hx1, hh0])
            (by nlinarith only [hx2, hy2])
        _ = 2 * L := by rw [Real.log_pow]; dsimp only [L]; norm_num
    have hQ_le : Q ≤ 3 * L ^ B := by
      have hq2 : 1 ≤ (gnorm d : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) (gnorm d)]
      have hqpow : Q ≤ (gnorm d : ℝ) + 2 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hq2 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
      have hLB : 1 ≤ L ^ B := Real.one_le_rpow hL1 hB.le
      linarith only [hqpow, hd_le, hLB]
    have hEx : ‖OAI.LargePrimeGaps.weightedPrefix (gPrimeCoeff χ) x‖ ≤ D * Q * x ^ 2 * L ^ (-a) :=
      hb d hp χ hprim he hχ x hx1 hL1
    have hEy : ‖OAI.LargePrimeGaps.weightedPrefix (gPrimeCoeff χ) (x + h)‖ ≤ 4 * D * Q * x ^ 2 * L ^ (-a) := by
      calc ‖OAI.LargePrimeGaps.weightedPrefix (gPrimeCoeff χ) (x + h)‖
          ≤ D * Q * (x + h) ^ 2 * (Real.log (x + h)) ^ (-a) := hb d hp χ hprim he hχ (x + h) hy hLy1
        _ ≤ D * Q * (2 * x) ^ 2 * L ^ (-a) := by
            refine mul_le_mul ?_ (Real.rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.2 hapos.le))
              (by positivity) (by positivity)
            gcongr
        _ = 4 * D * Q * x ^ 2 * L ^ (-a) := by ring
    have hcoeff : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖gPrimeCoeff χ n‖ ≤ 4 * L := by
      intro n hn
      have hn0 : 0 < (n : ℝ) := by
        have := (Finset.mem_Ioc.1 hn).1
        exact_mod_cast (by omega : 0 < n)
      have hnx : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith only [hXpos, hh0])).1 (Finset.mem_Ioc.1 hn).2
      have h1 := norm_gPrimeCoeff_le hd χ n
      have h2 : Real.log (n : ℝ) ≤ 2 * L := (Real.log_le_log hn0 hnx).trans hLy2
      linarith only [h1, h2]
    have hu := OAI.LargePrimeGaps.prefix_unsmoothing hXpos.le hh0 (show 0 ≤ 4 * L by positivity)
      (gPrimeCoeff χ) 0 hcoeff
    simp only [zero_mul, sub_zero, norm_zero, zero_div, add_zero, Nat.floor_natCast] at hu
    rw [sum_gPrimaryBall_gLambda_eq_sum_gPrimeCoeff χ X]
    have htail : (h + 1) * (4 * L) ≤ 8 * x * L ^ (-A) := by
      have h1 : (h + 1) * (4 * L) ≤ 8 * h * L := by nlinarith only [hh1, hL0]
      have h2 : 8 * h * L = 8 * x * L ^ (-(A + 1)) := by
        dsimp only [h, K]
        rw [div_eq_mul_inv, ← Real.rpow_neg hL0.le]
        calc 8 * (x * L ^ (-(A + 2))) * L = 8 * x * (L ^ (-(A + 2)) * L ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = 8 * x * L ^ (-(A + 1)) := by rw [← Real.rpow_add hL0]; congr 2; ring
      have h3 : L ^ (-(A + 1)) ≤ L ^ (-A) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only)
      calc (h + 1) * (4 * L) ≤ 8 * x * L ^ (-(A + 1)) := h2 ▸ h1
        _ ≤ 8 * x * L ^ (-A) := mul_le_mul_of_nonneg_left h3 (by positivity)
    have herr : (‖OAI.LargePrimeGaps.weightedPrefix (gPrimeCoeff χ) (x + h)‖ +
        ‖OAI.LargePrimeGaps.weightedPrefix (gPrimeCoeff χ) x‖) / h ≤ 15 * D * x * L ^ (-A) := by
      calc (‖OAI.LargePrimeGaps.weightedPrefix (gPrimeCoeff χ) (x + h)‖ +
            ‖OAI.LargePrimeGaps.weightedPrefix (gPrimeCoeff χ) x‖) / h
          ≤ (5 * D * Q * x ^ 2 * L ^ (-a)) / h := by
            refine div_le_div_of_nonneg_right ?_ hh0.le
            linarith only [hEx, hEy]
        _ ≤ (5 * D * (3 * L ^ B) * x ^ 2 * L ^ (-a)) / h := by gcongr
        _ = 15 * D * x * (L ^ B * L ^ (-a) * L ^ K) := by
            dsimp only [h]; field_simp [hXpos.ne', hpK.ne']; ring
        _ = 15 * D * x * L ^ (-A) := by
            rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
            congr 2; dsimp only [a, K]; ring
    calc ‖∑ n ∈ Finset.Ioc 0 X, gPrimeCoeff χ n‖
        ≤ (‖OAI.LargePrimeGaps.weightedPrefix (gPrimeCoeff χ) (x + h)‖ +
            ‖OAI.LargePrimeGaps.weightedPrefix (gPrimeCoeff χ) x‖) / h + (h + 1) * (4 * L) := hu
      _ ≤ 15 * D * x * L ^ (-A) + 8 * x * L ^ (-A) := (add_le_add herr htail)
      _ = Cbig * x / L ^ A := by
          dsimp only [Cbig]; rw [Real.rpow_neg hL0.le, div_eq_mul_inv]; ring
      _ ≤ max Csmall Cbig * x / L ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le) (by positivity)

/-! ### Part 4: Reduction from general characters to primitive, principal character, and APs -/

/-- Prime-power contribution from elements non-coprime to `d`. -/
lemma sum_gPrimaryBall_gLambda_not_coprime_le {d : GaussianInt} (hd : d ≠ 0) {X : ℕ} (hX : 2 ≤ X) :
    ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z ≤
      4 * Real.log ((gnorm d : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2 := by
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.exp_one_lt_d9
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith only [h, hsq, Real.exp_pos (1 / 2 : ℝ)]
    have hlog := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at hlog
  -- Count of primary prime factors of d is ≤ log (gnorm d + 1) / log 2
  have hcard_pf : ((gPrimeFactors d).card : ℝ) ≤ Real.log ((gnorm d : ℝ) + 1) / Real.log 2 := by
    have h2pow : (2 : ℕ) ^ (gPrimeFactors d).card ≤ gnorm d := by
      have h1 : ∏ p ∈ gPrimeFactors d, 2 ≤ ∏ p ∈ gPrimeFactors d, gnorm p ^ gVal d p := by
        refine Finset.prod_le_prod fun p hp => ?_
        have h2 := gnorm_prime_ge_two (mem_gPrimeFactors.1 hp).2.1.2
        have hv : 1 ≤ gVal d p := (gVal_pos_iff hd (mem_gPrimeFactors.1 hp).2.1.2).2 (mem_gPrimeFactors.1 hp).2.2
        calc 2 ≤ gnorm p := h2
          _ = gnorm p ^ 1 := (pow_one _).symm
          _ ≤ gnorm p ^ gVal d p := Nat.pow_le_pow_right (by omega) hv
      rw [Finset.prod_const, ← gnorm_eq_prod_gPrimeFactors hd] at h1
      exact h1
    have h2r : (2 : ℝ) ^ (gPrimeFactors d).card ≤ (gnorm d : ℝ) + 1 := by
      have : (2 : ℝ) ^ (gPrimeFactors d).card ≤ (gnorm d : ℝ) := by exact_mod_cast h2pow
      linarith only [this]
    have hlog := Real.log_le_log (by positivity) h2r
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hlog2_pos).2 hlog
  -- Every z with gLambda z ≠ 0 and ¬ IsCoprime z d is primary (p^k) for some p ∈ gPrimeFactors d
  let K : ℕ := Nat.log 2 X
  let imgSet : Finset GaussianInt :=
    (gPrimeFactors d).biUnion fun p => (Finset.Icc 1 K).image fun k => primary (p ^ k)
  have hsub : ((gPrimaryBall X).filter (fun z => ¬ IsCoprime z d)).filter (fun z => gLambda z ≠ 0) ⊆
      imgSet := by
    intro z hz
    rcases Finset.mem_filter.1 hz with ⟨hz1, hlam⟩
    rcases Finset.mem_filter.1 hz1 with ⟨hzB, hncop⟩
    rcases mem_gPrimaryBall.1 hzB with ⟨hzp, hzn⟩
    -- Since gLambda z ≠ 0, there exists p ∈ gPrimeFactors z with z = primary (p ^ gVal z p)
    have hexp : ∃ p ∈ gPrimeFactors z, z = primary (p ^ gVal z p) := by
      by_contra h
      push Not at h
      apply hlam
      unfold gLambda
      exact Finset.sum_eq_zero fun p hp => by simp [h p hp]
    rcases hexp with ⟨p, hp_mem, hz_eq⟩
    have hpp := (mem_gPrimeFactors.1 hp_mem).2.1
    have hk_pos : 1 ≤ gVal z p := (gVal_pos_iff (isPrimary_ne_zero hzp) hpp.2).2 (mem_gPrimeFactors.1 hp_mem).2.2
    -- Since ¬ IsCoprime z d and z ~ p^k, p must divide d
    have hpd : p ∣ d := by
      by_contra hndvd
      have hcop_p : IsCoprime p d := (hpp.2.coprime_iff_not_dvd).2 hndvd
      have hcop_pow : IsCoprime (p ^ gVal z p) d := hcop_p.pow_left
      have hcop_z : IsCoprime z d := by
        rw [hz_eq]
        rcases primary_associated (p ^ gVal z p) with ⟨u, hu⟩
        rw [← hu] at hcop_pow
        exact hcop_pow.of_mul_left_left
      exact hncop hcop_z
    have hp_d : p ∈ gPrimeFactors d := mem_gPrimeFactors.2 ⟨hd, hpp, hpd⟩
    have hk_le : gVal z p ≤ K := by
      have h2p : 2 ≤ gnorm p := gnorm_prime_ge_two hpp.2
      have h2k : 2 ^ gVal z p ≤ X := by
        calc 2 ^ gVal z p ≤ gnorm p ^ gVal z p := Nat.pow_le_pow_left h2p _
          _ = gnorm z := by conv_rhs => rw [hz_eq, gnorm_primary, gnorm_pow]
          _ ≤ X := hzn
      exact Nat.le_log_of_pow_le (by norm_num) h2k
    exact Finset.mem_biUnion.2 ⟨p, hp_d, Finset.mem_image.2 ⟨gVal z p, Finset.mem_Icc.2 ⟨hk_pos, hk_le⟩, hz_eq.symm⟩⟩
  have hsum_eq : ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z =
      ∑ z ∈ ((gPrimaryBall X).filter (fun z => ¬ IsCoprime z d)).filter (fun z => gLambda z ≠ 0), gLambda z := by
    rw [Finset.sum_filter (p := fun z => gLambda z ≠ 0)]
    refine Finset.sum_congr rfl fun z _ => by by_cases h : gLambda z = 0 <;> simp [h]
  have hK_le : (K : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := by
    have h2K : (2 : ℝ) ^ K ≤ (X : ℝ) := by
      have := Nat.pow_log_le_self 2 (by omega : X ≠ 0)
      exact_mod_cast this
    have hlog := Real.log_le_log (by positivity) h2K
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hlog2_pos).2 hlog
  have hcard_img : (imgSet.card : ℝ) ≤ (Real.log ((gnorm d : ℝ) + 1) / Real.log 2) * (Real.log (X : ℝ) / Real.log 2) := by
    have h1 : imgSet.card ≤ ∑ p ∈ gPrimeFactors d, ((Finset.Icc 1 K).image fun k => primary (p ^ k)).card :=
      Finset.card_biUnion_le
    have h2 : ∑ p ∈ gPrimeFactors d, ((Finset.Icc 1 K).image fun k => primary (p ^ k)).card ≤
        (gPrimeFactors d).card * K := by
      calc ∑ p ∈ gPrimeFactors d, ((Finset.Icc 1 K).image fun k => primary (p ^ k)).card
          ≤ ∑ _p ∈ gPrimeFactors d, (Finset.Icc 1 K).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = (gPrimeFactors d).card * K := by simp
    have h12 : (imgSet.card : ℝ) ≤ ((gPrimeFactors d).card : ℝ) * (K : ℝ) := by
      exact_mod_cast h1.trans h2
    have hlog_d_nn : 0 ≤ Real.log ((gnorm d : ℝ) + 1) :=
      Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (gnorm d)])
    exact h12.trans (mul_le_mul hcard_pf hK_le (Nat.cast_nonneg _) (div_nonneg hlog_d_nn hlog2_pos.le))
  have hterm_le : ∀ z ∈ ((gPrimaryBall X).filter (fun z => ¬ IsCoprime z d)).filter (fun z => gLambda z ≠ 0),
      gLambda z ≤ Real.log (X : ℝ) := by
    intro z hz
    have hzB := (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).1
    have hzp := (mem_gPrimaryBall.1 hzB).1
    have hzn := (mem_gPrimaryBall.1 hzB).2
    have hgn_pos : (0 : ℝ) < gnorm z := by exact_mod_cast (gnorm_pos_iff z).2 (isPrimary_ne_zero hzp)
    exact (gLambda_le_log_gnorm (isPrimary_ne_zero hzp)).trans
      (Real.log_le_log hgn_pos (by exact_mod_cast hzn))
  have hcard_sub : ((((gPrimaryBall X).filter (fun z => ¬ IsCoprime z d)).filter (fun z => gLambda z ≠ 0)).card : ℝ) ≤
      (imgSet.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have hinv2 : (Real.log 2)⁻¹ * (Real.log 2)⁻¹ ≤ 4 := by
    have h1 : (Real.log 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hlog2_pos (by norm_num)]; linarith only [hlog2_ge]
    have h0 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.2 hlog2_pos.le
    nlinarith only [h1, h0]
  calc ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z
      = ∑ z ∈ ((gPrimaryBall X).filter (fun z => ¬ IsCoprime z d)).filter (fun z => gLambda z ≠ 0), gLambda z := hsum_eq
    _ ≤ ∑ _z ∈ ((gPrimaryBall X).filter (fun z => ¬ IsCoprime z d)).filter (fun z => gLambda z ≠ 0), Real.log (X : ℝ) :=
        Finset.sum_le_sum hterm_le
    _ = ((((gPrimaryBall X).filter (fun z => ¬ IsCoprime z d)).filter (fun z => gLambda z ≠ 0)).card : ℝ) * Real.log (X : ℝ) := by
        simp
    _ ≤ (imgSet.card : ℝ) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hcard_sub hlogX_pos.le
    _ ≤ ((Real.log ((gnorm d : ℝ) + 1) / Real.log 2) * (Real.log (X : ℝ) / Real.log 2)) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right hcard_img hlogX_pos.le
    _ = ((Real.log 2)⁻¹ * (Real.log 2)⁻¹) * (Real.log ((gnorm d : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    _ ≤ 4 * (Real.log ((gnorm d : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2) := by
        have hnn : 0 ≤ Real.log ((gnorm d : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2 := by
          have : (1 : ℝ) ≤ (gnorm d : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) (gnorm d)]
          have := Real.log_nonneg this
          positivity
        exact mul_le_mul_of_nonneg_right hinv2 hnn
    _ = 4 * Real.log ((gnorm d : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2 := by ring

/-- Helper: bound `4 * log (gnorm d + 1) * (log X)^2` by `C * X / (log X)^A` when `gnorm d ≤ (log X)^B`. -/
private lemma not_coprime_error_le_log_saving (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ (d : GaussianInt), d ≠ 0 →
      (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
      4 * Real.log ((gnorm d : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2 ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  have hev := (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (A + B + 3) zero_lt_one).and
    (eventually_ge_atTop (Real.exp 1))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 3 ⌈X0⌉₊
  let Csmall : ℝ := 4 * ((Real.log (N0 : ℝ)) ^ B + 1) * (Real.log (N0 : ℝ)) ^ (A + 2)
  refine ⟨max Csmall 8, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8) (le_max_right _ _), ?_⟩
  intro X hX d _hd hd_le
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hXge2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith only [hXge2])
  have hlog_d : Real.log ((gnorm d : ℝ) + 1) ≤ (Real.log (X : ℝ)) ^ B + 1 := by
    have h1 : Real.log ((gnorm d : ℝ) + 1) ≤ (gnorm d : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (gnorm d : ℝ) + 1)
      linarith only [this]
    linarith only [h1, hd_le]
  by_cases hsmall : X ≤ N0
  · have hlog_le : Real.log (X : ℝ) ≤ Real.log (N0 : ℝ) :=
      Real.log_le_log hXpos (by exact_mod_cast hsmall)
    have hpowB : (Real.log (X : ℝ)) ^ B ≤ (Real.log (N0 : ℝ)) ^ B :=
      Real.rpow_le_rpow hlogX_pos.le hlog_le hB.le
    have hpowA2 : (Real.log (X : ℝ)) ^ (A + 2) ≤ (Real.log (N0 : ℝ)) ^ (A + 2) :=
      Real.rpow_le_rpow hlogX_pos.le hlog_le (by linarith only [hA])
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogX_pos A)]
    have hcombine : (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A = (Real.log (X : ℝ)) ^ (A + 2) := by
      rw [← Real.rpow_natCast (Real.log (X : ℝ)) 2, ← Real.rpow_add hlogX_pos]; congr 1; push_cast; ring
    calc 4 * Real.log ((gnorm d : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A
        = 4 * Real.log ((gnorm d : ℝ) + 1) * (Real.log (X : ℝ)) ^ (A + 2) := by
          rw [mul_assoc (4 * _), hcombine]
      _ ≤ 4 * ((Real.log (N0 : ℝ)) ^ B + 1) * (Real.log (N0 : ℝ)) ^ (A + 2) := by
          have h1 : Real.log ((gnorm d : ℝ) + 1) ≤ (Real.log (N0 : ℝ)) ^ B + 1 := by linarith only [hlog_d, hpowB]
          have h2 : 0 ≤ Real.log ((gnorm d : ℝ) + 1) :=
            Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (gnorm d)])
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hpowA2 (by positivity) (by positivity)
      _ = Csmall := rfl
      _ ≤ max Csmall 8 * (X : ℝ) := by
          have h1 : Csmall ≤ max Csmall 8 := le_max_left _ _
          have h2 : (1 : ℝ) ≤ (X : ℝ) := by linarith only [hXge2]
          nlinarith only [h1, h2, show (0 : ℝ) < max Csmall 8 from lt_of_lt_of_le (by norm_num) (le_max_right _ _)]
  · push Not at hsmall
    have hX_ge_X0 : X0 ≤ (X : ℝ) := by
      have h1 : (⌈X0⌉₊ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast le_max_right 3 ⌈X0⌉₊
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      linarith only [Nat.le_ceil X0, h1, h2]
    obtain ⟨hpow, hexp1⟩ := hX0 (X : ℝ) hX_ge_X0
    rw [Real.rpow_one] at hpow
    have hL1 : 1 ≤ Real.log (X : ℝ) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp1
    have hLB1 : 1 ≤ (Real.log (X : ℝ)) ^ B := Real.one_le_rpow hL1 hB.le
    have hlog_d' : Real.log ((gnorm d : ℝ) + 1) ≤ 2 * (Real.log (X : ℝ)) ^ B := by
      linarith only [hlog_d, hLB1]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogX_pos A)]
    have hcomb : (Real.log (X : ℝ)) ^ B * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A ≤
        (Real.log (X : ℝ)) ^ (A + B + 3) := by
      rw [← Real.rpow_natCast (Real.log (X : ℝ)) 2, ← Real.rpow_add hlogX_pos, ← Real.rpow_add hlogX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith only)
    calc 4 * Real.log ((gnorm d : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A
        ≤ 4 * (2 * (Real.log (X : ℝ)) ^ B) * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A := by
          gcongr
      _ = 8 * ((Real.log (X : ℝ)) ^ B * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A) := by ring
      _ ≤ 8 * (Real.log (X : ℝ)) ^ (A + B + 3) := mul_le_mul_of_nonneg_left hcomb (by norm_num)
      _ ≤ 8 * (X : ℝ) := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ max Csmall 8 * (X : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le

/-- **Gaussian Siegel–Walfisz Theorem (all nonprincipal even characters)**:
holds for any nonzero `d` (not necessarily primary) and any nonprincipal even `χ ≠ 1` mod `d`. -/
theorem gaussian_siegel_walfisz_nonprincipal (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
        ∀ (χ : GaussianChar d), IsEvenChar χ → χ ≠ 1 →
          ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z‖ ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨C1, hC1, hprim_sw⟩ := gaussian_siegel_walfisz_primitive A B hA hB
  obtain ⟨C2, hC2, herr⟩ := not_coprime_error_le_log_saving A B hA hB
  refine ⟨C1 + 2 * C2, by positivity, fun X hX d hd hd_le χ he hχ => ?_⟩
  let c := gConductor hd χ
  have hc_prim : IsPrimary c := gConductor_isPrimary hd χ
  have hc_dvd : c ∣ d := gConductor_dvd hd χ
  have hc_le : (gnorm c : ℝ) ≤ (Real.log (X : ℝ)) ^ B :=
    (show (gnorm c : ℝ) ≤ gnorm d by exact_mod_cast gnorm_le_of_dvd hd hc_dvd).trans hd_le
  let χs := gPrimitiveChar hd χ
  have hχs_prim : gIsPrimitive χs := gPrimitiveChar_isPrimitive hd χ
  have hχs_even : IsEvenChar χs := gPrimitiveChar_isEven hd he
  have hχs_ne1 : χs ≠ 1 := by
    intro h1
    apply hχ
    change gPrimitiveChar hd χ = 1 at h1
    rw [eq_gChangeLevel_gPrimitiveChar hd χ, h1, gChangeLevel_one]
  -- Compare ∑ gLambda z * χ z with ∑ gLambda z * χs z
  have hdiff : ‖(∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z) -
      (∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χs z)‖ ≤
      2 * ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ z ∈ gPrimaryBall X, ((gLambda z : ℂ) * gCharEval χ z - (gLambda z : ℂ) * gCharEval χs z)‖
        ≤ ∑ z ∈ gPrimaryBall X, ‖(gLambda z : ℂ) * gCharEval χ z - (gLambda z : ℂ) * gCharEval χs z‖ :=
          norm_sum_le _ _
      _ = ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d),
            ‖(gLambda z : ℂ) * gCharEval χ z - (gLambda z : ℂ) * gCharEval χs z‖ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hcop : IsCoprime z d
          · rw [ite_eq_right (not_not.2 hcop), ← gPrimitiveChar_eval_of_isCoprime hd χ hcop, sub_self, norm_zero]
          · rw [ite_eq_left hcop]
      _ ≤ ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), (2 * gLambda z) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg z)]
          have hsub : ‖gCharEval χ z - gCharEval χs z‖ ≤ 2 := by
            have h1 := norm_gCharEval_le_one hd χ z
            have h2 := norm_gCharEval_le_one (gConductor_ne_zero hd χ) χs z
            exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
          linarith only [mul_le_mul_of_nonneg_left hsub (gLambda_nonneg z)]
      _ = 2 * ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z := by
          rw [← Finset.mul_sum]
  have htri := norm_add_le
    ((∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z) -
      (∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χs z))
    (∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χs z)
  rw [sub_add_cancel] at htri
  have h1 := hprim_sw X hX c hc_prim hc_le χs hχs_prim hχs_even hχs_ne1
  have h2 := (sum_gPrimaryBall_gLambda_not_coprime_le hd hX).trans (herr X hX d hd hd_le)
  have hlog_nn : 0 ≤ (Real.log (X : ℝ)) ^ A := by
    have : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    positivity
  calc ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z‖
      ≤ 2 * (C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ A) + C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
        linarith only [htri, hdiff, h1, h2]
    _ = (C1 + 2 * C2) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring

/-- **Gaussian Siegel–Walfisz Theorem (principal character)**. -/
theorem gaussian_siegel_walfisz_principal (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
        |(∑ z ∈ gPrimaryBall X, if IsCoprime z d then gLambda z else 0) - (X : ℝ)| ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨C1, hC1, hpsi⟩ := gPsi_error A hA
  obtain ⟨C2, hC2, herr⟩ := not_coprime_error_le_log_saving A B hA hB
  refine ⟨C1 + C2, by positivity, fun X hX d hd hd_le => ?_⟩
  have hsplit : gPsi X = (∑ z ∈ gPrimaryBall X, if IsCoprime z d then gLambda z else 0) +
      ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z := by
    unfold gPsi
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by by_cases h : IsCoprime z d <;> simp [h]
  have h1 := hpsi X hX
  have h2 := (sum_gPrimaryBall_gLambda_not_coprime_le hd hX).trans (herr X hX d hd hd_le)
  have hnn : 0 ≤ ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z :=
    Finset.sum_nonneg fun z _ => gLambda_nonneg z
  have habs : |(∑ z ∈ gPrimaryBall X, if IsCoprime z d then gLambda z else 0) - (X : ℝ)| ≤
      |gPsi X - (X : ℝ)| + ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z := by
    rw [abs_le]
    have h1' := abs_le.1 h1
    constructor <;> linarith only [hsplit, h1'.1, h1'.2, hnn, le_abs_self (gPsi X - (X : ℝ)),
      neg_le_abs (gPsi X - (X : ℝ))]
  calc |(∑ z ∈ gPrimaryBall X, if IsCoprime z d then gLambda z else 0) - (X : ℝ)|
      ≤ C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ A + C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
        linarith only [habs, h1, h2]
    _ = (C1 + C2) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring

/-- **Gaussian Siegel–Walfisz Theorem in arithmetic progressions (`gLambda` on `gBallPos X`)**. -/
theorem gaussian_siegel_walfisz_gLambda_ap (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
        ∀ a : GaussianInt, IsCoprime a d →
          |(∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a), gLambda (primary z)) -
              4 * (X : ℝ) / (gPhi d : ℝ)| ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨Cnp, hCnp, hnp⟩ := gaussian_siegel_walfisz_nonprincipal A B hA hB
  obtain ⟨Cpr, hCpr, hpr⟩ := gaussian_siegel_walfisz_principal A B hA hB
  refine ⟨4 * (Cpr + Cnp), by positivity, fun X hX d hd hd_le a hacop => ?_⟩
  let _ : Fintype (GMod d) := fintypeGMod hd
  let _ : Fintype (GaussianChar d) := fintypeGaussianChar hd
  have hphi_pos : (0 : ℝ) < (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd
  have hphi_ne : (gPhi d : ℂ) ≠ 0 := by exact_mod_cast (gPhi_pos hd).ne'
  have hau : IsUnit (gModMk d a) := isUnit_gModMk_iff.2 hacop
  -- Character orthogonality on gBallPos X
  have horth : ((∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a), gLambda (primary z) : ℝ) : ℂ) =
      ((gPhi d : ℂ)⁻¹) * ∑ χ : GaussianChar d, (χ (gModMk d a))⁻¹ *
        ∑ z ∈ gBallPos X, (gLambda (primary z) : ℂ) * gCharEval χ z := by
    rw [Finset.mul_sum]
    have hswap : ∑ χ : GaussianChar d, (gPhi d : ℂ)⁻¹ * ((χ (gModMk d a))⁻¹ *
          ∑ z ∈ gBallPos X, (gLambda (primary z) : ℂ) * gCharEval χ z) =
        ∑ z ∈ gBallPos X, (gLambda (primary z) : ℂ) *
          ((gPhi d : ℂ)⁻¹ * ∑ χ : GaussianChar d, (χ (gModMk d a))⁻¹ * χ (gModMk d z)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      refine Finset.sum_congr rfl fun χ _ => by unfold gCharEval; ring
    have hinv_eq : ∀ χ : GaussianChar d, (χ (gModMk d a))⁻¹ = χ⁻¹ (gModMk d a) := by
      intro χ
      have hmul : χ (gModMk d a) * χ⁻¹ (gModMk d a) = 1 := by
        rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hau]
      have hne : χ (gModMk d a) ≠ 0 := (MulChar.apply_ne_zero_iff).2 hau
      exact mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne, hmul])
    rw [hswap, Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp_rw [hinv_eq]
    rw [sum_gaussianChar_inv_mul hd hau (gModMk d z)]
    by_cases hmz : gModMk d z = gModMk d a
    · rw [ite_eq_left hmz, ite_eq_left hmz.symm, inv_mul_cancel₀ hphi_ne, mul_one]
    · rw [ite_eq_right hmz, ite_eq_right (Ne.symm hmz), mul_zero, mul_zero]
  -- Evaluate each character sum on gBallPos X: 0 if ¬ IsEvenChar χ, else 4 * primary sum
  have hball_char : ∀ χ : GaussianChar d,
      ∑ z ∈ gBallPos X, (gLambda (primary z) : ℂ) * gCharEval χ z =
        if IsEvenChar χ then 4 * ∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z else 0 := by
    intro χ
    by_cases he : IsEvenChar χ
    · rw [ite_eq_left he, sum_gBallPos_eq_sum_units_primary]
      have hcongr : ∀ u ∈ gUnits,
          ∑ z ∈ gPrimaryBall X, (gLambda (primary (u * z)) : ℂ) * gCharEval χ (u * z) =
            ∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z := by
        intro u hu
        have hu' := (mem_gUnits_iff u).1 hu
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [primary_mul_unit hu', primary_eq_self (mem_gPrimaryBall.1 hz).1,
          gCharEval_mul, isEvenChar_unit he hu', one_mul]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_gUnits, nsmul_eq_mul]; norm_num
    · rw [ite_eq_right he]
      have hgi_u : IsUnit gi := (mem_gUnits_iff gi).1 (by simp [gUnits])
      exact sum_gBallPos_eq_zero_of_not_even he X (fun z => (gLambda (primary z) : ℂ))
        (fun z => by rw [primary_mul_unit hgi_u])
  -- Split off χ = 1
  have hmain_eq : ((∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a), gLambda (primary z) : ℝ) : ℂ) -
      ((4 * (X : ℝ) / (gPhi d : ℝ) : ℝ) : ℂ) =
      (gPhi d : ℂ)⁻¹ * (4 * (((∑ z ∈ gPrimaryBall X, if IsCoprime z d then gLambda z else 0 : ℝ) : ℂ) - (X : ℂ)) +
        ∑ χ ∈ Finset.univ.filter (fun χ : GaussianChar d => IsEvenChar χ ∧ χ ≠ 1),
          (χ (gModMk d a))⁻¹ * (4 * ∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z)) := by
    rw [horth]
    have hsplit_sum : ∑ χ : GaussianChar d, (χ (gModMk d a))⁻¹ *
          ∑ z ∈ gBallPos X, (gLambda (primary z) : ℂ) * gCharEval χ z =
        4 * ((∑ z ∈ gPrimaryBall X, if IsCoprime z d then gLambda z else 0 : ℝ) : ℂ) +
        ∑ χ ∈ Finset.univ.filter (fun χ : GaussianChar d => IsEvenChar χ ∧ χ ≠ 1),
          (χ (gModMk d a))⁻¹ * (4 * ∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z) := by
      have h1_mem : (1 : GaussianChar d) ∈ (Finset.univ : Finset (GaussianChar d)) := Finset.mem_univ 1
      rw [← Finset.add_sum_erase _ _ h1_mem]
      have h1_term : ((1 : GaussianChar d) (gModMk d a))⁻¹ *
            ∑ z ∈ gBallPos X, (gLambda (primary z) : ℂ) * gCharEval (1 : GaussianChar d) z =
          4 * ((∑ z ∈ gPrimaryBall X, if IsCoprime z d then gLambda z else 0 : ℝ) : ℂ) := by
        rw [MulChar.one_apply hau, inv_one, one_mul, hball_char 1, ite_eq_left isEvenChar_one]
        congr 1
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hcop : IsCoprime z d
        · rw [ite_eq_left hcop]
          unfold gCharEval
          rw [MulChar.one_apply (isUnit_gModMk_iff.2 hcop), mul_one]
        · rw [ite_eq_right hcop, gCharEval_eq_zero_of_not_isCoprime _ hcop, mul_zero, Complex.ofReal_zero]
      rw [h1_term]
      congr 1
      rw [Finset.sum_filter]
      have herase : Finset.univ.erase (1 : GaussianChar d) =
          Finset.univ.filter (fun χ : GaussianChar d => χ ≠ 1) := by
        ext χ; simp
      rw [herase, Finset.sum_filter]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [hball_char χ]
      by_cases hne : χ ≠ 1
      · by_cases he : IsEvenChar χ
        · simp [hne, he]
        · simp [hne, he]
      · simp [hne]
    rw [hsplit_sum]
    push_cast
    field_simp [hphi_ne]
    ring
  have hnorm_eq : |(∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a), gLambda (primary z)) -
      4 * (X : ℝ) / (gPhi d : ℝ)| =
      ‖((∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a), gLambda (primary z) : ℝ) : ℂ) -
        ((4 * (X : ℝ) / (gPhi d : ℝ) : ℝ) : ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hmain_eq, norm_mul, norm_inv, Complex.norm_natCast]
  have h1 := hpr X hX d hd hd_le
  have hnorm_pr : ‖4 * (((∑ z ∈ gPrimaryBall X, if IsCoprime z d then gLambda z else 0 : ℝ) : ℂ) - (X : ℂ))‖ ≤
      4 * (Cpr * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
    rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have hnorm_np : ‖∑ χ ∈ Finset.univ.filter (fun χ : GaussianChar d => IsEvenChar χ ∧ χ ≠ 1),
        (χ (gModMk d a))⁻¹ * (4 * ∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z)‖ ≤
      (gPhi d : ℝ) * (4 * (Cnp * (X : ℝ) / (Real.log (X : ℝ)) ^ A)) := by
    have hcard_le : ((Finset.univ.filter (fun χ : GaussianChar d => IsEvenChar χ ∧ χ ≠ 1)).card : ℝ) ≤ (gPhi d : ℝ) := by
      have hle : (Finset.univ.filter (fun χ : GaussianChar d => IsEvenChar χ ∧ χ ≠ 1)).card ≤
          Fintype.card (GaussianChar d) := Finset.card_filter_le _ _
      rw [card_gaussianChar hd] at hle
      exact_mod_cast hle
    calc ‖∑ χ ∈ Finset.univ.filter (fun χ : GaussianChar d => IsEvenChar χ ∧ χ ≠ 1),
            (χ (gModMk d a))⁻¹ * (4 * ∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z)‖
        ≤ ∑ χ ∈ Finset.univ.filter (fun χ : GaussianChar d => IsEvenChar χ ∧ χ ≠ 1),
            ‖(χ (gModMk d a))⁻¹ * (4 * ∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _χ ∈ Finset.univ.filter (fun χ : GaussianChar d => IsEvenChar χ ∧ χ ≠ 1),
            (4 * (Cnp * (X : ℝ) / (Real.log (X : ℝ)) ^ A)) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          rcases (Finset.mem_filter.1 hχ).2 with ⟨he, hne⟩
          rw [norm_mul, norm_inv, norm_gChar_apply hd χ (gModMk d a), ite_eq_left hau, inv_one, one_mul,
            norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
          exact mul_le_mul_of_nonneg_left (hnp X hX d hd hd_le χ he hne) (by norm_num)
      _ = ((Finset.univ.filter (fun χ : GaussianChar d => IsEvenChar χ ∧ χ ≠ 1)).card : ℝ) *
            (4 * (Cnp * (X : ℝ) / (Real.log (X : ℝ)) ^ A)) := by simp
      _ ≤ (gPhi d : ℝ) * (4 * (Cnp * (X : ℝ) / (Real.log (X : ℝ)) ^ A)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
  have hphi_ge1 : (1 : ℝ) ≤ (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd
  have htri := norm_add_le
    (4 * (((∑ z ∈ gPrimaryBall X, if IsCoprime z d then gLambda z else 0 : ℝ) : ℂ) - (X : ℂ)))
    (∑ χ ∈ Finset.univ.filter (fun χ : GaussianChar d => IsEvenChar χ ∧ χ ≠ 1),
      (χ (gModMk d a))⁻¹ * (4 * ∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z))
  have hsum_bd : 4 * (Cpr * (X : ℝ) / (Real.log (X : ℝ)) ^ A) +
      (gPhi d : ℝ) * (4 * (Cnp * (X : ℝ) / (Real.log (X : ℝ)) ^ A)) ≤
      (gPhi d : ℝ) * (4 * (Cpr + Cnp) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
    have hnn : 0 ≤ 4 * (Cpr * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by positivity
    have hmul : 4 * (Cpr * (X : ℝ) / (Real.log (X : ℝ)) ^ A) ≤
        (gPhi d : ℝ) * (4 * (Cpr * (X : ℝ) / (Real.log (X : ℝ)) ^ A)) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hphi_ge1 hnn
    calc 4 * (Cpr * (X : ℝ) / (Real.log (X : ℝ)) ^ A) +
          (gPhi d : ℝ) * (4 * (Cnp * (X : ℝ) / (Real.log (X : ℝ)) ^ A))
        ≤ (gPhi d : ℝ) * (4 * (Cpr * (X : ℝ) / (Real.log (X : ℝ)) ^ A)) +
            (gPhi d : ℝ) * (4 * (Cnp * (X : ℝ) / (Real.log (X : ℝ)) ^ A)) :=
          (add_le_add hmul le_rfl)
      _ = (gPhi d : ℝ) * (4 * (Cpr + Cnp) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by ring
  calc (gPhi d : ℝ)⁻¹ * ‖4 * (((∑ z ∈ gPrimaryBall X, if IsCoprime z d then gLambda z else 0 : ℝ) : ℂ) - (X : ℂ)) +
          ∑ χ ∈ Finset.univ.filter (fun χ : GaussianChar d => IsEvenChar χ ∧ χ ≠ 1),
            (χ (gModMk d a))⁻¹ * (4 * ∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z)‖
      ≤ (gPhi d : ℝ)⁻¹ * ((gPhi d : ℝ) * (4 * (Cpr + Cnp) * (X : ℝ) / (Real.log (X : ℝ)) ^ A)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith only [htri, hnorm_pr, hnorm_np, hsum_bd]
    _ = 4 * (Cpr + Cnp) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := inv_mul_cancel_left₀ hphi_pos.ne' _

/-- **Gaussian Siegel–Walfisz Theorem for primes in arithmetic progressions (`gPrimeBall X`)**. -/
theorem gaussian_siegel_walfisz_primeBall (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
        ∀ a : GaussianInt, IsCoprime a d →
          |(∑ p ∈ (gPrimeBall X).filter (fun p => gModMk d p = gModMk d a), Real.log (gnorm p : ℝ)) -
              4 * (X : ℝ) / (gPhi d : ℝ)| ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨C1, hC1, hap⟩ := gaussian_siegel_walfisz_gLambda_ap A B hA hB
  have hev := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (A + 2) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 3 ⌈X0⌉₊
  let C2 : ℝ := max 160 (160 * (Real.log (N0 : ℝ)) ^ (A + 2))
  refine ⟨C1 + C2, by dsimp only [C2]; positivity, fun X hX d hd hd_le a hacop => ?_⟩
  have hsub : (gPrimeBall X).filter (fun p => gModMk d p = gModMk d a) ⊆
      (gBallPos X).filter (fun z => gModMk d z = gModMk d a) := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpP, hmod⟩
    rcases mem_gPrimeBall.1 hpP with ⟨hpr, hgn⟩
    exact Finset.mem_filter.2 ⟨mem_gBallPos.2 ⟨hpr.ne_zero, hgn⟩, hmod⟩
  have hprime_eq : ∑ p ∈ (gPrimeBall X).filter (fun p => gModMk d p = gModMk d a), Real.log (gnorm p : ℝ) =
      ∑ p ∈ (gPrimeBall X).filter (fun p => gModMk d p = gModMk d a), gLambda (primary p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := (mem_gPrimeBall.1 (Finset.mem_filter.1 hp).1).1
    rw [gLambda_prime (isPrimaryPrime_primary hpr), gnorm_primary]
  have hdiff_ge0 : 0 ≤ (∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a), gLambda (primary z)) -
      ∑ p ∈ (gPrimeBall X).filter (fun p => gModMk d p = gModMk d a), Real.log (gnorm p : ℝ) := by
    rw [hprime_eq, sub_nonneg]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => gLambda_nonneg _
  have hdiff_le : (∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a), gLambda (primary z)) -
      ∑ p ∈ (gPrimeBall X).filter (fun p => gModMk d p = gModMk d a), Real.log (gnorm p : ℝ) ≤
      160 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    rw [hprime_eq, ← Finset.sum_sdiff_eq_sub hsub]
    have hsub2 : ((gBallPos X).filter (fun z => gModMk d z = gModMk d a)) \
        ((gPrimeBall X).filter (fun p => gModMk d p = gModMk d a)) ⊆
        gBallPos X \ gPrimeBall X := by
      intro z hz
      rcases Finset.mem_sdiff.1 hz with ⟨hz1, hz2⟩
      rcases Finset.mem_filter.1 hz1 with ⟨hzB, hmod⟩
      refine Finset.mem_sdiff.2 ⟨hzB, fun hP => hz2 (Finset.mem_filter.2 ⟨hP, hmod⟩)⟩
    have hle1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z => gLambda (primary z))
      hsub2 fun z _ _ => gLambda_nonneg _
    have hball_diff : ∑ z ∈ gBallPos X \ gPrimeBall X, gLambda (primary z) = 4 * (gPsi X - gTheta X) := by
      have hPsub : gPrimeBall X ⊆ gBallPos X := fun p hp =>
        mem_gBallPos.2 ⟨(mem_gPrimeBall.1 hp).1.ne_zero, (mem_gPrimeBall.1 hp).2⟩
      rw [Finset.sum_sdiff_eq_sub hPsub, sum_gBallPos_eq_sum_units_primary]
      have hL : ∑ u ∈ gUnits, ∑ a ∈ gPrimaryBall X, gLambda (primary (u * a)) = 4 * gPsi X := by
        have hc : ∀ u ∈ gUnits, ∑ a ∈ gPrimaryBall X, gLambda (primary (u * a)) = gPsi X := by
          intro u hu
          unfold gPsi
          refine Finset.sum_congr rfl fun a ha => by
            rw [primary_mul_unit ((mem_gUnits_iff u).1 hu), primary_eq_self (mem_gPrimaryBall.1 ha).1]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, card_gUnits, nsmul_eq_mul]; norm_num
      have hR : ∑ p ∈ gPrimeBall X, gLambda (primary p) = 4 * gTheta X := by
        have h1 : ∑ p ∈ gPrimeBall X, gLambda (primary p) =
            ∑ z ∈ gBallPos X, if Prime z then gLambda (primary z) else 0 := by
          rw [← Finset.sum_filter]
          congr 1; ext z
          simp only [Finset.mem_filter, mem_gPrimeBall, mem_gBallPos]
          exact ⟨fun ⟨hp, hn⟩ => ⟨⟨hp.ne_zero, hn⟩, hp⟩, fun ⟨⟨_, hn⟩, hp⟩ => ⟨hp, hn⟩⟩
        rw [h1, sum_gBallPos_eq_sum_units_primary]
        have hc : ∀ u ∈ gUnits, ∑ a ∈ gPrimaryBall X, (if Prime (u * a) then gLambda (primary (u * a)) else 0) =
            gTheta X := by
          intro u hu
          have hu' := (mem_gUnits_iff u).1 hu
          unfold gTheta
          have hf : gPrimaryPrimes X = (gPrimaryBall X).filter Prime := by
            ext a; simp only [mem_gPrimaryPrimes, Finset.mem_filter, mem_gPrimaryBall, IsPrimaryPrime]
            tauto
          rw [hf, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hpr_iff : Prime (u * a) ↔ Prime a := by
            rcases hu' with ⟨v, rfl⟩
            exact (Associated.prime_iff ⟨v⁻¹, by rw [mul_comm, ← mul_assoc]; simp⟩)
          rw [primary_mul_unit hu', primary_eq_self (mem_gPrimaryBall.1 ha).1]
          by_cases hpa : Prime a
          · rw [ite_eq_left (hpr_iff.2 hpa), ite_eq_left hpa,
              gLambda_prime ⟨(mem_gPrimaryBall.1 ha).1, hpa⟩]
          · rw [ite_eq_right (fun h => hpa (hpr_iff.1 h)), ite_eq_right hpa]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, card_gUnits, nsmul_eq_mul]; norm_num
      rw [hL, hR]; ring
    rw [hball_diff] at hle1
    have hps := (gPsi_sub_gTheta_le X hX).2
    linarith only [hle1, hps]
  have hsqrt_bd : 160 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤
      C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogX_pos A)]
    have hcomb : (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A = (Real.log (X : ℝ)) ^ (A + 2) := by
      rw [← Real.rpow_natCast (Real.log (X : ℝ)) 2, ← Real.rpow_add hlogX_pos]; congr 1; push_cast; ring
    have hsqrt_le_X : Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hXpos.le]
    by_cases hsmall : X ≤ N0
    · have hlog_le : (Real.log (X : ℝ)) ^ (A + 2) ≤ (Real.log (N0 : ℝ)) ^ (A + 2) :=
        Real.rpow_le_rpow hlogX_pos.le (Real.log_le_log hXpos (by exact_mod_cast hsmall)) (by linarith only [hA])
      have hsqX : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
        rw [Real.sqrt_le_iff]
        have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
        exact ⟨hXpos.le, by nlinarith only [hX1]⟩
      calc 160 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A
          = 160 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 2) := by
            rw [mul_assoc (160 * _), hcomb]
        _ ≤ 160 * (X : ℝ) * (Real.log (N0 : ℝ)) ^ (A + 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsqX (by norm_num)) hlog_le (by positivity) (by positivity)
        _ = (160 * (Real.log (N0 : ℝ)) ^ (A + 2)) * (X : ℝ) := by ring
        _ ≤ C2 * (X : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le
    · push Not at hsmall
      have hX_ge_X0 : X0 ≤ (X : ℝ) := by
        have h1 : (⌈X0⌉₊ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast le_max_right 3 ⌈X0⌉₊
        have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
        linarith only [Nat.le_ceil X0, h1, h2]
      have hpow := hX0 (X : ℝ) hX_ge_X0
      calc 160 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A
          = 160 * (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 2)) := by
            rw [mul_assoc (160 * _), hcomb]; ring
        _ ≤ 160 * (Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)) (by norm_num)
        _ = 160 * (X : ℝ) := by rw [hsqrt_le_X]
        _ ≤ C2 * (X : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le
  have h1 := hap X hX d hd hd_le a hacop
  have htri : |(∑ p ∈ (gPrimeBall X).filter (fun p => gModMk d p = gModMk d a), Real.log (gnorm p : ℝ)) -
        4 * (X : ℝ) / (gPhi d : ℝ)| ≤
      |(∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a), gLambda (primary z)) -
        4 * (X : ℝ) / (gPhi d : ℝ)| +
      ((∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a), gLambda (primary z)) -
        ∑ p ∈ (gPrimeBall X).filter (fun p => gModMk d p = gModMk d a), Real.log (gnorm p : ℝ)) := by
    rw [abs_le]
    let u : ℝ := (∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a), gLambda (primary z)) -
      4 * (X : ℝ) / (gPhi d : ℝ)
    constructor <;> linarith only [hdiff_ge0, le_abs_self u, neg_le_abs u]
  calc |(∑ p ∈ (gPrimeBall X).filter (fun p => gModMk d p = gModMk d a), Real.log (gnorm p : ℝ)) -
          4 * (X : ℝ) / (gPhi d : ℝ)|
      ≤ C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ A + C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
        linarith only [htri, h1, hdiff_le, hsqrt_bd]
    _ = (C1 + C2) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring

end

end GaussianChen
