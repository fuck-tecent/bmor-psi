import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.PNT
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.Siegel

/-
Adapted from Conjectures.Goldbach.AgfHighdegShanksSevenMitsuiTpTernaryTheorem.SiegelWalfisz
in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
-/

/-! Uniform zero-free / line-lower / Riesz-smoothing / Siegel-Walfisz estimate
for all nonprincipal Hecke ideal characters of `K7 = ℚ(ζ_7)^+` (combining `SWLine`,
`SWDerivative`, `SWRiesz`, `SiegelWalfisz`). -/

open NumberField Complex Real MeasureTheory Filter Topology CMGold
open scoped Classical FourierTransform

noncomputable section

namespace Shanks7

/-- Dichotomy for the square of an ideal character of `K7`: either `ξ^2` itself has
a `DirBound`, or `ξ` comes from a sign-twisted real quadratic character `(d, χ, e)`. -/
def ModeSquareR7 (ξ : Ideal (𝓞 K7) →*₀ ℂ) (δ D : ℝ) : Prop :=
  (∃ ξ₂ : Ideal (𝓞 K7) →*₀ ℂ, (∀ I, ‖ξ₂ I‖ ≤ 1) ∧
    (∀ I, ξ₂ I = ξ I ^ 2) ∧ DirBound ξ₂ δ D) ∨
  ∃ (d : 𝓞 K7) (_ : d ≠ 0), (nrm d : ℝ) ≤ D ∧
    ∃ (χ : QChar d) (e : InfinitePlace K7 → Bool),
      (χ ≠ 1 ∨ e ≠ fun _ => false) ∧ χ ^ 2 = 1 ∧
      ∀ x : 𝓞 K7, x ≠ 0 → ξ (spanI x) = qCharEval χ x * sgnChar e (emb x)

def SWEstimateR7 (δ : ℝ) : Prop :=
  ∀ B : ℝ, 0 < B → ∃ A : ℝ, 0 < A ∧
    ∀ X : ℕ, 2 ≤ X → ∀ D : ℝ, 1 ≤ D →
      ∀ ξ : Ideal (𝓞 K7) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) →
        DirBound ξ δ D → ModeSquareR7 ξ δ D →
        ‖∑ I ∈ idealBall K7 X, (vm I : ℂ) * ξ I‖ ≤
          A * D * (X : ℝ) / (Real.log (X : ℝ)) ^ B

structure LineReady7 (δ D : ℝ) (ξ : Ideal (𝓞 K7) →*₀ ℂ) : Prop where
  one_le : 1 ≤ D
  norm_le : ∀ I, ‖ξ I‖ ≤ 1
  bound : DirBound ξ δ D
  square : (∃ ξ₂ : Ideal (𝓞 K7) →*₀ ℂ, (∀ I, ‖ξ₂ I‖ ≤ 1) ∧
    (∀ I, ξ₂ I = ξ I ^ 2) ∧ DirBound ξ₂ δ D) ∨
    ∃ r : RealRay7, r.Primitive ∧ r.size ≤ D ∧ ξ = r.ξ

private def PoleBound7 (g : ℂ → ℂ) (t R : ℝ) : Prop :=
  ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
    ‖g s‖ ≤ R * (1 + 1 / ‖s - 1‖)

private structure LineBounds7 (f g Z : ℂ → ℂ) (t R : ℝ) : Prop where
  diff : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ f s
  deriv_le : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv f s‖ ≤ R
  first : PoleBound7 Z t R
  second : PoleBound7 g t R
  product : ∀ σ : ℝ, 1 < σ →
    1 ≤ ‖Z (σ : ℂ)‖ ^ 3 * ‖f ((σ : ℂ) + I * t)‖ ^ 4 * ‖g ((σ : ℂ) + 2 * I * t)‖

private lemma PoleBound7.eval {g : ℂ → ℂ} {t R u δ : ℝ} (hb : PoleBound7 g t R)
    (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hu : |u| ≤ 2 * |t|) :
    ‖g (((1 + δ : ℝ) : ℂ) + I * u)‖ ≤ 2 * R / δ := by
  have hcast : ((1 + δ : ℝ) : ℂ) + I * u = (1 : ℂ) + δ + I * u := by push_cast; ring
  rw [hcast]
  have hs : 1 < ((1 : ℂ) + δ + I * u).re := by simp; linarith only [hδ]
  have hn : δ ≤ ‖(1 : ℂ) + δ + I * u - 1‖ := by
    simpa using Complex.re_le_norm ((1 : ℂ) + δ + I * u - 1)
  have hfrac : 1 / ‖(1 : ℂ) + δ + I * u - 1‖ ≤ 1 / δ :=
    div_le_div_of_nonneg_left zero_le_one hδ hn
  have h12 : 1 + 1 / δ ≤ 2 / δ := by
    rw [le_div_iff₀ hδ, add_mul, one_mul, one_div_mul_cancel hδ.ne']; linarith only [hδ1]
  refine (hb _ hs (OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 hu)).trans ?_
  exact (mul_le_mul_of_nonneg_left ((add_le_add le_rfl hfrac).trans h12) hR.le).trans_eq (by ring)

private lemma qLine_lipschitz7 {f : ℂ → ℂ} {t D : ℝ}
    (hf : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
    (hzn : ‖z‖ + 2 ≤ 4 * (|t| + 2)) (hwn : ‖w‖ + 2 ≤ 4 * (|t| + 2)) :
    ‖f z - f w‖ ≤ D * ‖z - w‖ := by
  let S : Set ℂ := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4 * (|t| + 2) - 2)
  have hS : Convex ℝ S := (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := S) (fun s hs => hf s hs.1) ?_ hS
    ⟨hw, by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [hwn]⟩
    ⟨hz, by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [hzn]⟩
  intro s hs
  exact hb s hs.1 (by have := hs.2; simp only [Metric.mem_closedBall, dist_zero_right] at this; linarith only [this])

set_option maxHeartbeats 500000 in
private lemma qNonprincipal_line_lower_aux7 {f g Z : ℂ → ℂ} {t c K P : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hb : LineBounds7 f g Z t (K * P))
    (hsi : c / P ≤ ‖f 1‖ ∨
      ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖g s‖ ≤ K * P) :
    min (c / 2) (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9 ≤ ‖f (1 + I * t)‖ := by
  have hK0 : 0 < K := by linarith only [hK]
  have hP0 : 0 < P := by linarith only [hP]
  have hKP : 1 ≤ K * P := one_le_mul_of_one_le_of_one_le hK hP
  have hn0 : ‖(1 : ℂ) + I * t‖ + 2 ≤ 4 * (|t| + 2) := by
    simpa using OAI.LargePrimeGaps.line_sample_norm (t := t) (u := t) (δ := 0) le_rfl zero_le_one
      (by linarith only [abs_nonneg t])
  have hn1 : ‖(1 : ℂ)‖ + 2 ≤ 4 * (|t| + 2) := by norm_num; linarith only [abs_nonneg t]
  by_cases hsmall : c / P ≤ ‖f 1‖ ∧ |t| ≤ c / (2 * K * P ^ 2)
  · have hdiff := qLine_lipschitz7 hb.diff hb.deriv_le (z := 1) (w := 1 + I * t)
      (by simp) (by simp) hn1 hn0
    have hnorm : ‖(1 : ℂ) - (1 + I * t)‖ = |t| := by
      rw [show (1 : ℂ) - (1 + I * t) = -(I * t) by ring, norm_neg, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm] at hdiff
    have hdiff' : ‖f 1 - f (1 + I * t)‖ ≤ c / (2 * P) := by
      calc ‖f 1 - f (1 + I * t)‖ ≤ K * P * |t| := hdiff
        _ ≤ K * P * (c / (2 * K * P ^ 2)) := mul_le_mul_of_nonneg_left hsmall.2 (by positivity)
        _ = c / (2 * P) := by field_simp [hK0.ne', hP0.ne']
    have hval : c / (2 * P) ≤ ‖f (1 + I * t)‖ := by
      have htri := norm_add_le (f 1 - f (1 + I * t)) (f (1 + I * t))
      rw [sub_add_cancel] at htri
      have hsi' := hsmall.1
      rw [show c / P = 2 * (c / (2 * P)) by ring] at hsi'
      linarith only [htri, hdiff', hsi']
    have hP9 : P ≤ P ^ 9 := by simpa using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 9 by norm_num)
    calc min (c / 2) (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9
        ≤ (c / 2) / P ^ 9 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (c / 2) / P := div_le_div_of_nonneg_left (by positivity) hP0 hP9
      _ = c / (2 * P) := by ring
      _ ≤ ‖f (1 + I * t)‖ := hval
  · have hE_ge1 : 1 ≤ (K + K ^ 2 / c) * P ^ 3 :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hK, div_pos (pow_pos hK0 2) hc]) (one_le_pow₀ hP)
    have hLo : 1 / (256 * (K * P) ^ 6 * ((K + K ^ 2 / c) * P ^ 3)) ≤ ‖f (1 + I * t)‖ := by
      refine OAI.LargePrimeGaps.three_four_one_lower (norm_nonneg _) hKP hE_ge1 fun δ hδ hδ1 => ?_
      have hrδ : ((1 : ℂ) + δ + I * t).re = 1 + δ := by simp
      have hrδ2 : ((1 : ℂ) + δ + 2 * I * t).re = 1 + δ := by simp
      have hnδ := OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := t)
        (by linarith only [abs_nonneg t])
      have hnδ2 : ‖(1 : ℂ) + δ + 2 * I * t‖ + 2 ≤ 4 * (|t| + 2) := by
        simpa only [show I * ((2 * t : ℝ) : ℂ) = 2 * I * t by push_cast; ring] using
          OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := 2 * t) (by rw [abs_mul]; norm_num)
      have hL0 : ‖Z ((1 + δ : ℝ) : ℂ)‖ ≤ 2 * (K * P) / δ := by
        simpa using hb.first.eval (u := 0) (zero_lt_one.trans_le hKP) hδ hδ1 (by simp)
      have hLχ : ‖f (((1 + δ : ℝ) : ℂ) + I * t)‖ ≤ ‖f (1 + I * t)‖ + (K * P) * δ := by
        have hcast : ((1 + δ : ℝ) : ℂ) + I * t = (1 : ℂ) + δ + I * t := by push_cast; ring
        rw [hcast]
        have hl := qLine_lipschitz7 hb.diff hb.deriv_le (z := 1 + δ + I * t) (w := 1 + I * t)
          (by rw [hrδ]; linarith only [hδ]) (by simp) hnδ hn0
        have hden : ‖(1 : ℂ) + δ + I * t - (1 + I * t)‖ = δ := by
          rw [show (1 : ℂ) + δ + I * t - (1 + I * t) = (δ : ℂ) by ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
        rw [hden] at hl
        have ht := norm_add_le (f (1 + δ + I * t) - f (1 + I * t)) (f (1 + I * t))
        rw [sub_add_cancel] at ht
        linarith only [ht, hl]
      have hL2 : ‖g (((1 + δ : ℝ) : ℂ) + 2 * I * t)‖ ≤ (K + K ^ 2 / c) * P ^ 3 := by
        have hcast : ((1 + δ : ℝ) : ℂ) + 2 * I * t = (1 : ℂ) + δ + 2 * I * t := by push_cast; ring
        rw [hcast]
        have hP3 : P ≤ P ^ 3 := by simpa using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 3 by norm_num)
        rcases hsi with hχ2 | hsec
        · have ht : c / (2 * K * P ^ 2) < |t| := lt_of_not_ge fun ht => hsmall ⟨hχ2, ht⟩
          have h1 := hb.second (1 + δ + 2 * I * t) (by rw [hrδ2]; linarith only [hδ]) hnδ2
          have hn : 2 * |t| ≤ ‖(1 : ℂ) + δ + 2 * I * t - 1‖ := by
            simpa [abs_mul] using Complex.abs_im_le_norm ((1 : ℂ) + δ + 2 * I * t - 1)
          have htpos : 0 < 2 * |t| := by
            have : 0 < |t| := lt_trans (by positivity) ht
            linarith
          have hfrac : 1 / ‖(1 : ℂ) + δ + 2 * I * t - 1‖ ≤ K * P ^ 2 / c := by
            refine (div_le_div_of_nonneg_left zero_le_one htpos hn).trans ?_
            rw [div_le_iff₀ htpos]
            have ht' := (div_lt_iff₀ (by positivity : 0 < 2 * K * P ^ 2)).1 ht
            rw [div_mul_eq_mul_div, le_div_iff₀ hc]; nlinarith only [ht', hc]
          calc ‖g (1 + δ + 2 * I * t)‖
              ≤ K * P * (1 + 1 / ‖(1 : ℂ) + δ + 2 * I * t - 1‖) := h1
            _ ≤ K * P * (1 + K * P ^ 2 / c) :=
                mul_le_mul_of_nonneg_left (add_le_add le_rfl hfrac) (by positivity)
            _ = K * P + (K ^ 2 / c) * P ^ 3 := by ring
            _ ≤ K * P ^ 3 + (K ^ 2 / c) * P ^ 3 := by
                exact add_le_add (mul_le_mul_of_nonneg_left hP3 hK0.le) le_rfl
            _ = (K + K ^ 2 / c) * P ^ 3 := by ring
        · have h1 := hsec (1 + δ + 2 * I * t) (by rw [hrδ2]; linarith only [hδ]) hnδ2
          have hKc_nn : 0 ≤ (K ^ 2 / c) * P ^ 3 := by positivity
          have hKP3 : K * P ≤ K * P ^ 3 := mul_le_mul_of_nonneg_left hP3 hK0.le
          linarith only [h1, hKP3, hKc_nn]
      have hprod := hb.product (1 + δ) (by linarith only [hδ])
      exact hprod.trans (by gcongr)
    calc min (c / 2) (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9
        ≤ (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1 / (256 * (K * P) ^ 6 * ((K + K ^ 2 / c) * P ^ 3)) := by
            field_simp [hK0.ne', hP0.ne', hc.ne']
      _ ≤ ‖f (1 + I * t)‖ := hLo

private lemma qInterior_lower7 {f g Z : ℂ → ℂ} {t K P δ : ℝ} (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hb : LineBounds7 f g Z t (K * P)) :
    δ / (2 * K * P) ≤ ‖f (1 + δ + I * t)‖ := by
  have hKP : 1 ≤ K * P := one_le_mul_of_one_le_of_one_le hK hP
  have hKP0 := zero_lt_one.trans_le hKP
  have h0 : ‖Z ((1 + δ : ℝ) : ℂ)‖ ≤ 2 * K * P / δ := by
    simpa only [Complex.ofReal_zero, mul_zero, add_zero, mul_assoc] using
      hb.first.eval (u := 0) hKP0 hδ hδ1 (by simp)
  have h2 : ‖g (((1 + δ : ℝ) : ℂ) + 2 * I * t)‖ ≤ 2 * K * P / δ := by
    rw [mul_assoc (2 : ℝ) K P]
    simpa only [show I * ((2 * t : ℝ) : ℂ) = 2 * I * t by push_cast; ring] using
      hb.second.eval (u := 2 * t) hKP0 hδ hδ1 (by rw [abs_mul]; norm_num)
  have hprod := hb.product (1 + δ) (by linarith only [hδ])
  have hcast : ((1 + δ : ℝ) : ℂ) + I * t = (1 : ℂ) + δ + I * t := by push_cast; ring
  rw [hcast] at hprod
  have hu : 1 ≤ (2 * K * P / δ) ^ 3 * ‖f (1 + δ + I * t)‖ ^ 4 * (2 * K * P / δ) :=
    hprod.trans (by gcongr)
  have hp : (1 : ℝ) ^ 4 ≤ ((2 * K * P / δ) * ‖f (1 + δ + I * t)‖) ^ 4 := by
    convert hu using 1 <;> ring
  have hv := le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) hp
  rw [div_le_iff₀ (by positivity : 0 < 2 * K * P)]
  have heq : (2 * K * P / δ) * ‖f (1 + δ + I * t)‖ =
      ‖f (1 + δ + I * t)‖ * (2 * K * P) / δ := by ring
  rw [heq] at hv
  simpa only [one_mul] using (le_div_iff₀ hδ).1 hv

private lemma qNonprincipal_strip_lower_aux7 {f g Z : ℂ → ℂ} {t c K P δ : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hP : 1 ≤ P) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hb : LineBounds7 f g Z t (K * P)) (hl : c / P ≤ ‖f (1 + I * t)‖) :
    (c / (4 * K ^ 2)) / P ^ 3 ≤ ‖f (1 + δ + I * t)‖ := by
  have hK0 : 0 < K := by linarith only [hK]
  have hP0 : 0 < P := by linarith only [hP]
  by_cases hnear : δ ≤ c / (2 * K * P ^ 2)
  · have hn0 : ‖(1 : ℂ) + I * t‖ + 2 ≤ 4 * (|t| + 2) := by
      simpa using OAI.LargePrimeGaps.line_sample_norm (t := t) (u := t) (δ := 0) le_rfl zero_le_one
        (by linarith only [abs_nonneg t])
    have hnδ := OAI.LargePrimeGaps.line_sample_norm hδ hδ1 (t := t) (u := t)
      (by linarith only [abs_nonneg t])
    have hdif := qLine_lipschitz7 hb.diff hb.deriv_le
      (z := 1 + I * t) (w := 1 + δ + I * t) (by simp) (by simp; linarith only [hδ]) hn0 hnδ
    have hnorm : ‖(1 : ℂ) + I * t - (1 + δ + I * t)‖ = δ := by
      rw [show (1 : ℂ) + I * t - (1 + δ + I * t) = -(δ : ℂ) by ring, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖f (1 + I * t) - f (1 + δ + I * t)‖ ≤ c / (2 * P) := by
      calc ‖f (1 + I * t) - f (1 + δ + I * t)‖ ≤ K * P * δ := hdif
        _ ≤ K * P * (c / (2 * K * P ^ 2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = c / (2 * P) := by field_simp [hK0.ne', hP0.ne']
    have htri := norm_add_le (f (1 + I * t) - f (1 + δ + I * t)) (f (1 + δ + I * t))
    rw [sub_add_cancel] at htri
    have hva : c / (2 * P) ≤ ‖f (1 + δ + I * t)‖ := by
      rw [show c / P = 2 * (c / (2 * P)) by ring] at hl
      linarith only [htri, hdb, hl]
    refine le_trans ?_ hva
    rw [div_div]
    refine div_le_div_of_nonneg_left hc.le (by positivity) ?_
    have hP3 : P ≤ P ^ 3 := by simpa using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 3 by norm_num)
    have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
    have h1 : 2 * P ≤ 4 * K ^ 2 * P := by nlinarith only [hK2, hP0]
    have h2 : 4 * K ^ 2 * P ≤ 4 * K ^ 2 * P ^ 3 := mul_le_mul_of_nonneg_left hP3 (by positivity)
    linarith only [h1, h2]
  · have hδ0 : 0 < δ := lt_trans (by positivity : 0 < c / (2 * K * P ^ 2)) (lt_of_not_ge hnear)
    refine le_trans ?_ (qInterior_lower7 hK hP hδ0 hδ1 hb)
    calc (c / (4 * K ^ 2)) / P ^ 3 = (c / (2 * K * P ^ 2)) / (2 * K * P) := by
          field_simp [hK0.ne', hP0.ne']; ring
      _ ≤ δ / (2 * K * P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)

private lemma principal_upper7 {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, 1 < s.re →
      ‖shanksZeta s‖ ≤ B * (‖s‖ + 2) ^ ε * (1 + 1 / ‖s - 1‖) := by
  obtain ⟨B, hB, hb⟩ := shanksFactor_norm_small_power (ε := ε / 2)
    (by positivity) (by linarith only [hε'])
  obtain ⟨Z, hZ, hz⟩ := OAI.LargePrimeGaps.zetaRegular_bounds (ε := ε / 4)
    (by positivity) (by linarith only [hε'])
  have hZpos := zero_lt_one.trans_le hZ
  refine ⟨Z * B, by positivity, ?_⟩
  intro s hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hreg := (hz s (by linarith only [hs, hε])).1
  rw [show 2 * (ε / 4) = ε / 2 by ring] at hreg
  have hge : 1 ≤ Z * (‖s‖ + 2) ^ (ε / 2) :=
    one_le_mul_of_one_le_of_one_le hZ
      (Real.one_le_rpow (by linarith only [norm_nonneg s]) (by positivity))
  have hζ : ‖riemannZeta s‖ ≤ Z * (‖s‖ + 2) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) := by
    rw [show riemannZeta s = OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1) from by
      have h := OAI.LargePrimeGaps.zetaRegular_eq (zero_lt_one.trans hs) hs1
      linear_combination -h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_one, mul_add, mul_one]
    exact add_le_add hreg (le_mul_of_one_le_left (by positivity) hge)
  rw [shanksZeta, norm_mul]
  refine (mul_le_mul hζ (hb s hs.le) (norm_nonneg _) (by positivity)).trans_eq ?_
  calc Z * (‖s‖ + 2) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) * (B * (‖s‖ + 2) ^ (ε / 2))
      = Z * B * ((‖s‖ + 2) ^ (ε / 2) * (‖s‖ + 2) ^ (ε / 2)) * (1 + 1 / ‖s - 1‖) := by ring
    _ = _ := by rw [← Real.rpow_add (by positivity), add_halves]

private lemma sample_scale7 {D ε : ℝ} (hD : 1 ≤ D) (hε : 0 < ε) (t : ℝ) {s : ℂ}
    (hn : ‖s‖ + 2 ≤ 4 * (|t| + 2)) :
    (D * (‖s‖ + 2)) ^ ε ≤ (4 : ℝ) ^ ε * (D * (|t| + 2)) ^ ε := by
  have hD0 := zero_lt_one.trans_le hD
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hε.le
  exact (mul_le_mul_of_nonneg_left hn hD0.le).trans_eq (by ring)

private lemma qLine_upper_bounds7 {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ D : ℝ, 1 ≤ D → ∀ t : ℝ,
      (∀ ξ : Ideal (𝓞 K7) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) → DirBound ξ δ D →
        ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
          ‖qLFunction ξ s‖ ≤ A * (D * (|t| + 2)) ^ ε ∧
          ‖deriv (qLFunction ξ) s‖ ≤ A * (D * (|t| + 2)) ^ ε) ∧
      PoleBound7 shanksZeta t (A * (D * (|t| + 2)) ^ ε) := by
  obtain ⟨U, η, hU, hη, hu⟩ := deriv_qLFunction_norm_small_power K7 hδ hδ' hε hε'
  obtain ⟨B, hB, hb⟩ := principal_upper7 hε hε'
  let A := max 1 (max (U * 4 ^ ε) (B * 4 ^ ε))
  refine ⟨A, le_max_left _ _, ?_⟩
  intro D hD t
  have ha {W : ℝ} (hW : 0 < W) (hW' : W * 4 ^ ε ≤ A) {s : ℂ}
      (hn : ‖s‖ + 2 ≤ 4 * (|t| + 2)) :
      W * (D * (‖s‖ + 2)) ^ ε ≤ A * (D * (|t| + 2)) ^ ε := by
    refine (mul_le_mul_of_nonneg_left (sample_scale7 hD hε t hn) hW.le).trans ?_
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hW' (by positivity)
  constructor
  · intro ξ hξ hd s hs hn
    have h := hu ξ hξ hD hd s (by linarith only [hs, hη])
    have h' := ha hU ((le_max_left _ _).trans (le_max_right _ _)) hn
    exact ⟨h.1.trans h', h.2.trans h'⟩
  · intro s hs hn
    refine (hb s hs).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine le_trans ?_ (ha hB ((le_max_right _ _).trans (le_max_right _ _)) hn)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (le_mul_of_one_le_left (by positivity) hD) hε.le) hB.le

private lemma three_four_one7 {ξ ξ₂ : Ideal (𝓞 K7) →*₀ ℂ}
    (hξ : ∀ I, ‖ξ I‖ ≤ 1) (hξ₂ : ∀ I, ‖ξ₂ I‖ ≤ 1)
    (hsq : ∀ I, ξ I ≠ 0 → ξ₂ I = ξ I ^ 2) (t σ : ℝ) (hσ : 1 < σ) :
    1 ≤ ‖shanksZeta (σ : ℂ)‖ ^ 3 * ‖qLFunction ξ ((σ : ℂ) + I * t)‖ ^ 4 *
      ‖LSeries (qDirCoeff ξ₂) ((σ : ℂ) + 2 * I * t)‖ := by
  rw [← LSeries_qRepCount_eq_shanksZeta (by simpa using hσ),
    qLFunction_eq_LSeries hξ (by simp; linarith only [hσ])]
  exact qLSeries_three_four_one hξ hξ₂ hsq hσ t

private lemma qLine_family7 {δ C ε : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBoundR K7 δ C M) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ A c : ℝ, 1 ≤ A ∧ 0 < c ∧ ∀ D ξ, LineReady7 δ D ξ → ∀ t : ℝ,
      ∃ g : ℂ → ℂ, LineBounds7 (qLFunction ξ) g shanksZeta t (A * (D * (|t| + 2)) ^ ε) ∧
      (c / (D * (|t| + 2)) ^ ε ≤ ‖qLFunction ξ 1‖ ∨
        ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
          ‖g s‖ ≤ A * (D * (|t| + 2)) ^ ε) := by
  obtain ⟨A, hA, hup⟩ := qLine_upper_bounds7 hδ hδ' hε hε'
  obtain ⟨c, hc, hl⟩ := RealRay7.qLFunction_quadratic_siegel7 hδ hδ' hC hray hε hε'
  refine ⟨A, c, hA, hc, ?_⟩
  intro D ξ h t
  have hD := h.one_le
  have hX : 1 ≤ D * (|t| + 2) := one_le_mul_of_one_le_of_one_le hD (by linarith only [abs_nonneg t])
  have hXpos := zero_lt_one.trans_le hX
  obtain ⟨hmode, hpr⟩ := hup D hD t
  have hdiff : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ (qLFunction ξ) s :=
    fun _ hs => qLFunction_differentiableAt hδ hδ' hD h.bound (by linarith only [hs, hδ])
  have hderiv : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
      ‖deriv (qLFunction ξ) s‖ ≤ A * (D * (|t| + 2)) ^ ε :=
    fun s hs hn => (hmode ξ h.norm_le h.bound s hs hn).2
  rcases h.square with ⟨ξ₂, hξ₂, hsq, hb₂⟩ | ⟨r, hr, hsize, rfl⟩
  · have hsec : ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
        ‖LSeries (qDirCoeff ξ₂) s‖ ≤ A * (D * (|t| + 2)) ^ ε := by
      intro s hs hn
      rw [← qLFunction_eq_LSeries hξ₂ hs]
      exact (hmode ξ₂ hξ₂ hb₂ s hs.le hn).1
    refine ⟨LSeries (qDirCoeff ξ₂), ⟨hdiff, hderiv, hpr, ?_,
      three_four_one7 h.norm_le hξ₂ (fun I _ => hsq I) t⟩, Or.inr hsec⟩
    intro s hs hn
    exact (hsec s hs hn).trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (by positivity)))
  · have hsq : ∀ I, r.ξ I ≠ 0 → idealOne K7 I = r.ξ I ^ 2 := by
      intro I hI
      have hn : I ≠ 0 := fun he => hI (he ▸ map_zero _)
      rw [idealOne_apply hn]
      rcases r.values I with he | he | he
      · exact (hI he).elim
      · rw [he, one_pow]
      · rw [he, neg_sq, one_pow]
    refine ⟨shanksZeta, ⟨hdiff, hderiv, hpr, hpr, ?_⟩, Or.inl ?_⟩
    · intro σ hσ
      have h3 := three_four_one7 r.norm_le_one (norm_idealOne_le_one (K := K7)) hsq t σ hσ
      rw [qDirCoeff_idealOne, LSeries_qRepCount_eq_shanksZeta (by simp; linarith only [hσ])] at h3
      exact h3
    · have hsize' := hsize.trans (le_mul_of_one_le_right (zero_lt_one.trans_le hD).le
        (by linarith only [abs_nonneg t] : 1 ≤ |t| + 2))
      rw [div_eq_mul_inv, ← Real.rpow_neg hXpos.le]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos r.size_pos
        hsize' (neg_nonpos.mpr hε.le)) hc.le).trans (hl r hr)

private lemma qLFunction_line_lower7 {δ C ε : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 1 ≤ C) (hray : RayBoundR K7 δ C M) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ D ξ, LineReady7 δ D ξ → ∀ t : ℝ,
      c * (D * (|t| + 2)) ^ (-ε) ≤ ‖qLFunction ξ (1 + I * t)‖ := by
  obtain ⟨A, c, hA, hc, hb⟩ := qLine_family7 hδ hδ' hC hray (ε := ε / 9)
    (by positivity) (by linarith only [hε'])
  have hApos := zero_lt_one.trans_le hA
  refine ⟨min (c / 2) (1 / (256 * A ^ 6 * (A + A ^ 2 / c))), by positivity, ?_⟩
  intro D ξ h t
  obtain ⟨g, hg, hsi⟩ := hb D ξ h t
  have hX : 1 ≤ D * (|t| + 2) := one_le_mul_of_one_le_of_one_le h.one_le (by linarith only [abs_nonneg t])
  have hXpos := zero_lt_one.trans_le hX
  have hp : 1 ≤ (D * (|t| + 2)) ^ (ε / 9) := Real.one_le_rpow hX (by positivity)
  have hl := qNonprincipal_line_lower_aux7 hc hA hp hg hsi
  have heq : ((D * (|t| + 2)) ^ (ε / 9)) ^ 9 = (D * (|t| + 2)) ^ ε := by
    rw [← Real.rpow_mul_natCast hXpos.le]; congr 1; push_cast; ring
  rw [heq] at hl
  simpa only [Real.rpow_neg hXpos.le, div_eq_mul_inv] using hl

private lemma qLFunction_strip_lower7 {δ C ε : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 1 ≤ C) (hray : RayBoundR K7 δ C M) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ D ξ, LineReady7 δ D ξ → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      c * (D * (|t| + 2)) ^ (-ε) ≤ ‖qLFunction ξ ((σ : ℂ) + I * t)‖ := by
  obtain ⟨A, _, hA, _, hb⟩ := qLine_family7 hδ hδ' hC hray (ε := ε / 3)
    (by positivity) (by linarith only [hε'])
  obtain ⟨c, hc, hline⟩ := qLFunction_line_lower7 hδ hδ' hC hray (ε := ε / 3)
    (by positivity) (by linarith only [hε'])
  have hApos := zero_lt_one.trans_le hA
  refine ⟨c / (4 * A ^ 2), by positivity, ?_⟩
  intro D ξ h σ t hσ hσ'
  obtain ⟨g, hg, _⟩ := hb D ξ h t
  have hX : 1 ≤ D * (|t| + 2) := one_le_mul_of_one_le_of_one_le h.one_le (by linarith only [abs_nonneg t])
  have hXpos := zero_lt_one.trans_le hX
  have hp : 1 ≤ (D * (|t| + 2)) ^ (ε / 3) := Real.one_le_rpow hX (by positivity)
  have hl : c / (D * (|t| + 2)) ^ (ε / 3) ≤ ‖qLFunction ξ (1 + I * t)‖ := by
    simpa only [Real.rpow_neg hXpos.le, div_eq_mul_inv] using hline D ξ h t
  have haux := qNonprincipal_strip_lower_aux7 hc hA hp (δ := σ - 1)
    (by linarith only [hσ]) (by linarith only [hσ']) hg hl
  have heq : ((D * (|t| + 2)) ^ (ε / 3)) ^ 3 = (D * (|t| + 2)) ^ ε := by
    rw [← Real.rpow_mul_natCast hXpos.le]; congr 1; push_cast; ring
  have hs : (1 : ℂ) + ((σ - 1 : ℝ) : ℂ) + I * t = (σ : ℂ) + I * t := by push_cast; ring
  rw [heq, hs] at haux
  simpa only [Real.rpow_neg hXpos.le, div_eq_mul_inv] using haux

private lemma qLogRiesz_analyticAt7 {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 1 ≤ C) (hray : RayBoundR K7 δ C M) (D : ℝ) (ξ : Ideal (𝓞 K7) →*₀ ℂ)
    (h : LineReady7 δ D ξ) (s : ℂ) (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) s := by
  have hf := qLFunction_analyticAt hδ hδ' h.one_le h.bound (s := s) (by linarith only [hδ, hs])
  have hne : qLFunction ξ s ≠ 0 := by
    rcases hs.eq_or_lt with hs | hs
    · obtain ⟨c, hc, hline⟩ := qLFunction_line_lower7 hδ hδ' hC hray zero_lt_one le_rfl
      have h0 := hline D ξ h s.im
      rw [show (1 : ℂ) + I * (s.im : ℂ) = s from Complex.ext (by simp [← hs]) (by simp)] at h0
      have hDpos := zero_lt_one.trans_le h.one_le
      exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h0)
    · rw [qLFunction_eq_LSeries h.norm_le hs]
      exact LSeries_qDirCoeff_ne_zero h.norm_le hs
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s + 1 ≠ 0 := fun he => by
    have := congrArg Complex.re he; simp at this; linarith only [this, hs]
  unfold OAI.LargePrimeGaps.logRiesz
  exact ((hf.deriv.neg.div hf hne).div (analyticAt_id.mul (analyticAt_id.add analyticAt_const))
    (mul_ne_zero hs0 hs1))

private lemma qLogRiesz_bound7 {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBoundR K7 δ C M) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ D ξ, LineReady7 δ D ξ → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) ((σ : ℂ) + I * t)‖ ≤
        A * D ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  let ε : ℝ := 1 / (4 * ((n + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]; rw [div_le_one (by positivity)]
    have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    linarith only [hn]
  obtain ⟨c, hc, hl⟩ := qLFunction_strip_lower7 hδ hδ' hC hray hε hε1
  obtain ⟨U, η, hU, hη, hu⟩ := deriv_qLFunction_norm_small_power K7 hδ hδ' hε hε1
  let B := U * 3 ^ ε
  have hB : 0 < B := by unfold B; positivity
  let rad := min (min (1 / 4 : ℝ) (min δ η / 4)) (c / (2 * B))
  have hrad : 0 < rad := by unfold rad; positivity
  have hrad1 : rad ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hrad' : rad ≤ min δ η / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hBrad : B * rad ≤ c / 2 := by
    calc B * rad ≤ B * (c / (2 * B)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le
      _ = c / 2 := by field_simp
  let A := (n.factorial : ℝ) * (32 * B / c) / rad ^ n
  refine ⟨A, by unfold A; positivity, ?_⟩
  intro D ξ h σ t hσ hσ2
  have hD := h.one_le
  have hDpos := zero_lt_one.trans_le hD
  let X := D * (|t| + 2)
  let P := X ^ ε
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hD (by linarith only [abs_nonneg t])
  have hX0 := zero_lt_one.trans_le hX1
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 hε.le
  have hlow : c * 1 / P ≤ ‖qLFunction ξ ((σ : ℂ) + I * t)‖ := by
    have h' := hl D ξ h σ t hσ hσ2
    change c * X ^ (-ε) ≤ _ at h'
    simpa only [P, mul_one, Real.rpow_neg hX0.le, div_eq_mul_inv] using h'
  have hbound : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      ‖deriv (qLFunction ξ) w‖ ≤ B * 1 * P := by
    intro w hw
    obtain ⟨hre, hnorm⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hrad' hw
    have hw_re : 1 - η ≤ w.re := by linarith only [hre, hη, min_le_right δ η]
    refine (hu ξ h.norm_le hD h.bound w hw_re).2.trans ?_
    have hbase : D * (‖w‖ + 2) ≤ 3 * X :=
      (mul_le_mul_of_nonneg_left hnorm hDpos.le).trans_eq (by unfold X; ring)
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase hε.le)
      hU.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hX0.le, ← mul_assoc, mul_one]
  have han : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      AnalyticAt ℂ (qLFunction ξ) w := by
    intro w hw
    obtain ⟨hre, _⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hrad' hw
    exact qLFunction_analyticAt hδ hδ' hD h.bound (by linarith only [hre, hδ, min_le_left δ η])
  have hh := OAI.LargePrimeGaps.logRiesz_power_bound n hP1 zero_lt_one hc hB hrad hrad1 hBrad
    (by simpa using hσ) han hbound hlow
  have he_eq : ε * ((2 * n + 2 : ℕ) : ℝ) = 1 / 2 := by
    dsimp only [ε]; push_cast; field_simp; ring
  have hpow : P ^ (2 * n + 2) = X ^ (1 / 2 : ℝ) := by
    dsimp only [P]; rw [← Real.rpow_mul_natCast hX0.le, he_eq]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at hh
  change ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) ((σ : ℂ) + I * t)‖ ≤
    A * P ^ (2 * n + 2) / (|t| + 2) ^ 2 at hh
  rw [hpow] at hh
  refine hh.trans_eq ?_
  dsimp only [X]
  rw [Real.mul_rpow hDpos.le (by positivity), Real.rpow_neg (by positivity : 0 ≤ |t| + 2)]
  have ht : (|t| + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (3 / 2 : ℝ) = (|t| + 2) ^ 2 := by
    rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num]; norm_num
  field_simp; rw [← ht]; ring

private def qLogRieszVertical7 (ξ : Ideal (𝓞 K7) →*₀ ℂ) (σ t : ℝ) : ℂ :=
  OAI.LargePrimeGaps.logRiesz (qLFunction ξ) ((σ : ℂ) + 2 * Real.pi * t * I)

private lemma shanks_weightedPrefix_bound {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 1 ≤ C) (hray : RayBoundR K7 δ C M) (A B : ℝ) (_hA : 0 < A) (_hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ T ξ, LineReady7 δ T ξ → 1 ≤ T →
      ∀ x : ℝ, 1 < x → 1 ≤ Real.log x →
        ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) x‖ ≤
          D * T ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-(A + 2 * B + 2)) := by
  have hv_cd : ∀ {T ξ}, LineReady7 δ T ξ → ∀ {σ : ℝ}, 1 ≤ σ →
      ContDiff ℝ ⊤ (qLogRieszVertical7 ξ σ) := by
    intro T ξ hξ σ hσ
    have h : ∀ t : ℝ, AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (qLFunction ξ))
        ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := fun t =>
      qLogRiesz_analyticAt7 hδ hδ' hC hray T ξ hξ _ (by simp; exact hσ)
    convert OAI.LargePrimeGaps.vertical_contDiff h using 1
    ext t; dsimp only [qLogRieszVertical7]; congr 1; ring
  have hv_id : ∀ {T ξ}, LineReady7 δ T ξ → ∀ {σ : ℝ}, 1 ≤ σ → ∀ n t,
      iteratedDeriv n (qLogRieszVertical7 ξ σ) t =
        ((2 : ℂ) * Real.pi * I) ^ n *
          iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) ((σ : ℂ) + 2 * Real.pi * t * I) := by
    intro T ξ hξ σ hσ n t
    have h : ∀ t : ℝ, AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (qLFunction ξ))
        ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := fun t =>
      qLogRiesz_analyticAt7 hδ hδ' hC hray T ξ hξ _ (by simp; exact hσ)
    have heq : qLogRieszVertical7 ξ σ =
        fun t : ℝ => OAI.LargePrimeGaps.logRiesz (qLFunction ξ) ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := by
      ext t; dsimp only [qLogRieszVertical7]; congr 1; ring
    simpa only [heq, mul_assoc, mul_comm, mul_left_comm] using
      congrFun (OAI.LargePrimeGaps.vertical_iteratedDeriv h n) t
  have hv_bd : ∀ n : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ T ξ, LineReady7 δ T ξ → 1 ≤ T →
      ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (qLogRieszVertical7 ξ σ) t‖ ≤
          (D * T ^ (1 / 2 : ℝ)) * OAI.LargePrimeGaps.decayMajorant t := by
    intro n
    obtain ⟨D, hD, hb⟩ := qLogRiesz_bound7 hδ hδ' hC hray n
    refine ⟨(2 * Real.pi) ^ n * D, by positivity, fun T ξ hξ hT σ t hσ hσ2 => ?_⟩
    have heq : (σ : ℂ) + 2 * Real.pi * t * I = (σ : ℂ) + I * ((2 * Real.pi * t : ℝ) : ℂ) := by
      push_cast; ring
    rw [hv_id hξ hσ n t, norm_mul, norm_pow, heq,
      show ‖(2 : ℂ) * Real.pi * I‖ = 2 * Real.pi by simp [abs_of_pos Real.pi_pos]]
    have ht : (|2 * Real.pi * t| + 2) ^ (-(3 / 2 : ℝ)) ≤ OAI.LargePrimeGaps.decayMajorant t := by
      dsimp only [OAI.LargePrimeGaps.decayMajorant]
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]; norm_num
      nlinarith only [abs_nonneg t, Real.pi_gt_three]
    calc (2 * Real.pi) ^ n *
          ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction ξ))
            ((σ : ℂ) + I * ((2 * Real.pi * t : ℝ) : ℂ))‖
        ≤ (2 * Real.pi) ^ n * (D * T ^ (1 / 2 : ℝ) * (|2 * Real.pi * t| + 2) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hb T ξ hξ σ (2 * Real.pi * t) hσ hσ2) (by positivity)
      _ ≤ (2 * Real.pi) ^ n * (D * T ^ (1 / 2 : ℝ) * OAI.LargePrimeGaps.decayMajorant t) := by gcongr
      _ = ((2 * Real.pi) ^ n * D * T ^ (1 / 2 : ℝ)) * OAI.LargePrimeGaps.decayMajorant t := by ring
  let n := ⌈A + 2 * B + 2⌉₊
  obtain ⟨D0, hD0, hb0⟩ := hv_bd n
  let J : ℝ := ∫ t, OAI.LargePrimeGaps.decayMajorant t
  refine ⟨D0 * (|J| + 1) * Real.exp 1, by dsimp [J]; positivity, fun T ξ hξ hT x hx hL => ?_⟩
  have hx0 : 0 < x := by linarith only [hx]
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hσ : 1 < 1 + 1 / Real.log x := by linarith only [one_div_pos.2 hlog]
  have hσ2 : 1 + 1 / Real.log x ≤ 2 := by
    have : 1 / Real.log x ≤ 1 := (div_le_one hlog).2 hL
    linarith only [this]
  have hmellin : OAI.LargePrimeGaps.rieszSum (qPrimeCoeff ξ) x =
      mellinInv (1 + 1 / Real.log x) (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) (1 / x) := by
    have hf_eq : ∀ t : ℝ,
        LSeries (qPrimeCoeff ξ) (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I) /
          ((((1 + 1 / Real.log x : ℝ) : ℂ) + t * I) * ((((1 + 1 / Real.log x : ℝ) : ℂ) + t * I) + 1)) =
          OAI.LargePrimeGaps.logRiesz (qLFunction ξ) (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I) := by
      intro t
      have hre : (1 : ℝ) < (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I).re := by simp; exact hlog
      have hev : qLFunction ξ =ᶠ[𝓝 (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)] LSeries (qDirCoeff ξ) := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I) ∈ {z : ℂ | (1 : ℝ) < z.re} from hre)] with z hz
        exact qLFunction_eq_LSeries hξ.norm_le hz
      dsimp only [OAI.LargePrimeGaps.logRiesz]
      rw [hev.deriv_eq, qLFunction_eq_LSeries hξ.norm_le hre, LSeries_qPrimeCoeff_eq_neg_logDeriv hξ.norm_le hre]
    rw [← OAI.LargePrimeGaps.rieszSum_mellinInv hσ.le hx0 (qPrimeCoeff ξ)
      (LSeriesSummable_qPrimeCoeff hξ.norm_le (by simpa using hσ))]
    unfold mellinInv; congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_); dsimp only; rw [hf_eq t]
  have hi : ∀ k : ℕ, Integrable (iteratedDeriv k (qLogRieszVertical7 ξ (1 + 1 / Real.log x))) := by
    intro k; obtain ⟨Dk, _, hbk⟩ := hv_bd k
    exact OAI.LargePrimeGaps.integrable_of_decay_bound
      ((hv_cd hξ hσ.le).continuous_iteratedDeriv k (by simp))
      (hbk T ξ hξ hT (1 + 1 / Real.log x) · hσ.le hσ2)
  have hg := hv_cd hξ hσ.le
  have hb' : (∫ t, ‖iteratedDeriv n (qLogRieszVertical7 ξ (1 + 1 / Real.log x)) t‖) ≤
      D0 * T ^ (1 / 2 : ℝ) * J :=
    OAI.LargePrimeGaps.integral_norm_le_of_decay_bound
      (hg.continuous_iteratedDeriv n (by simp)) (hb0 T ξ hξ hT (1 + 1 / Real.log x) · hσ.le hσ2)
  have hf := OAI.LargePrimeGaps.fourierInv_decay hg hi n hb' (u := Real.log x) (by rwa [abs_of_pos hlog])
  have hmi : ‖mellinInv (1 + 1 / Real.log x) (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) (1 / x)‖ ≤
      D0 * (|J| + 1) * T ^ (1 / 2 : ℝ) * x ^ (1 + 1 / Real.log x) / (Real.log x) ^ n := by
    rw [mellinInv_eq_fourierInv (1 + 1 / Real.log x) _ (one_div_pos.2 hx0), norm_smul,
      Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.2 hx0)]
    have heq : -(Real.log (1 / x)) = Real.log x := by simp
    rw [heq]
    change (1 / x) ^ (-(1 + 1 / Real.log x)) * ‖𝓕⁻ (qLogRieszVertical7 ξ (1 + 1 / Real.log x)) (Real.log x)‖ ≤ _
    rw [one_div, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, neg_neg]
    have hJ : J ≤ |J| + 1 := by linarith only [le_abs_self J]
    have hfac : 0 ≤ D0 * T ^ (1 / 2 : ℝ) := by positivity
    calc x ^ (1 + 1 / Real.log x) * ‖𝓕⁻ (qLogRieszVertical7 ξ (1 + 1 / Real.log x)) (Real.log x)‖
        ≤ x ^ (1 + 1 / Real.log x) * (D0 * T ^ (1 / 2 : ℝ) * J / |Real.log x| ^ n) :=
          mul_le_mul_of_nonneg_left hf (by positivity)
      _ ≤ x ^ (1 + 1 / Real.log x) * (D0 * T ^ (1 / 2 : ℝ) * (|J| + 1) / (Real.log x) ^ n) := by
          rw [abs_of_pos hlog]; gcongr
      _ = D0 * (|J| + 1) * T ^ (1 / 2 : ℝ) * x ^ (1 + 1 / Real.log x) / (Real.log x) ^ n := by ring
  rw [OAI.LargePrimeGaps.weightedPrefix_eq_mul_rieszSum _ hx0, hmellin, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hx0]
  calc x * ‖mellinInv (1 + 1 / Real.log x) (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) (1 / x)‖
      ≤ x * (D0 * (|J| + 1) * T ^ (1 / 2 : ℝ) * x ^ (1 + 1 / Real.log x) / (Real.log x) ^ n) :=
        mul_le_mul_of_nonneg_left hmi hx0.le
    _ = D0 * (|J| + 1) * Real.exp 1 * T ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-(n : ℝ)) := by
        rw [OAI.LargePrimeGaps.rpow_one_add_inv_log hx, Real.rpow_neg hlog.le, Real.rpow_natCast]; ring
    _ ≤ D0 * (|J| + 1) * Real.exp 1 * T ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-(A + 2 * B + 2)) := by
        have hn : A + 2 * B + 2 ≤ (n : ℝ) := Nat.le_ceil _
        gcongr

private lemma shanks_sw_of_riesz {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 1 ≤ C) (hray : RayBoundR K7 δ C M) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ K0 : ℝ, 0 < K0 ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ D ξ, LineReady7 δ D ξ → 1 ≤ D → D ≤ (Real.log (X : ℝ)) ^ A →
        ‖∑ I ∈ idealBall K7 X, (vm I : ℂ) * ξ I‖ ≤ K0 * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨D, hD, hb⟩ := shanks_weightedPrefix_bound hδ hδ' hC hray A B hA hB
  obtain ⟨Cpsi, hCpsi, hpsi⟩ := shanks_prime_ideal_theorem 1 zero_lt_one
  have hev := (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (2 * B + 2) zero_lt_one).and
    (eventually_ge_atTop (Real.exp 1))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 3 ⌈X0⌉₊
  let Csmall : ℝ := (1 + Cpsi / Real.log 2) * (Real.log (N0 : ℝ)) ^ B
  let Cbig : ℝ := 5 * D + 4 * (deg K7 : ℝ)
  refine ⟨max Csmall Cbig, lt_of_lt_of_le (by dsimp only [Cbig]; positivity) (le_max_right _ _), ?_⟩
  intro X hX T ξ hξ hT hT_le
  have hnormξ := hξ.norm_le
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · have htriv : ‖∑ z ∈ idealBall K7 X, (vm z : ℂ) * ξ z‖ ≤ ∑ z ∈ idealBall K7 X, vm z := by
      calc ‖∑ z ∈ idealBall K7 X, (vm z : ℂ) * ξ z‖
          ≤ ∑ z ∈ idealBall K7 X, ‖(vm z : ℂ) * ξ z‖ := norm_sum_le _ _
        _ ≤ ∑ z ∈ idealBall K7 X, vm z := Finset.sum_le_sum fun z _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vm_nonneg z)]
            exact mul_le_of_le_one_right (vm_nonneg z) (hnormξ z)
    have hpsiX : ∑ z ∈ idealBall K7 X, vm z ≤ (1 + Cpsi / Real.log 2) * (X : ℝ) := by
      have h1 := (abs_le.1 (hpsi X hX)).2; rw [Real.rpow_one] at h1
      have hlog2 : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
      have hdiv : Cpsi * (X : ℝ) / Real.log (X : ℝ) ≤ (Cpsi / Real.log 2) * (X : ℝ) := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by norm_num)) hlog2
      linarith only [h1, hdiv]
    have hlog_le : (Real.log (X : ℝ)) ^ B ≤ (Real.log (N0 : ℝ)) ^ B :=
      Real.rpow_le_rpow hlogX_pos.le (Real.log_le_log hXpos (by exact_mod_cast hsmall)) hB.le
    calc ‖∑ z ∈ idealBall K7 X, (vm z : ℂ) * ξ z‖
        ≤ (1 + Cpsi / Real.log 2) * (X : ℝ) := htriv.trans hpsiX
      _ = ((1 + Cpsi / Real.log 2) * (Real.log (X : ℝ)) ^ B) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          field_simp [(Real.rpow_pos_of_pos hlogX_pos B).ne']
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hXpos.le) (by positivity)
          dsimp only [Csmall]
          have h1 : 0 < 1 + Cpsi / Real.log 2 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
          exact mul_le_mul_of_nonneg_left hlog_le h1.le
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le) (by positivity)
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
    let k : ℝ := B + 2
    let a : ℝ := A + 2 * B + 2
    let Q : ℝ := T ^ (1 / 2 : ℝ)
    let h : ℝ := x / L ^ k
    have hx1 : 1 < x := by dsimp only [x]; exact_mod_cast (by omega : 1 < X)
    have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    have hKpos : 0 < k := by dsimp only [k]; linarith only [hB]
    have hapos : 0 < a := by dsimp only [a]; linarith only [hA, hB]
    have hpK : 0 < L ^ k := Real.rpow_pos_of_pos hL0 k
    have hh0 : 0 < h := div_pos hXpos hpK
    have hK1 : 1 ≤ L ^ k := Real.one_le_rpow hL1 hKpos.le
    have hhx : h ≤ x := div_le_self hXpos.le hK1
    have hKh : L ^ k ≤ x :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (show k ≤ 2 * B + 2 by dsimp only [k]; linarith only [hB])).trans hpower
    have hh1 : 1 ≤ h := (le_div_iff₀ hpK).2 (by simpa using hKh)
    have hy : 1 < x + h := by linarith only [hx1, hh0]
    have hy2 : x + h ≤ 2 * x := by linarith only [hhx]
    have hLy : L ≤ Real.log (x + h) := Real.log_le_log hXpos (by linarith only [hh0])
    have hLy1 : 1 ≤ Real.log (x + h) := hL1.trans hLy
    have hx2 : 2 ≤ x := by dsimp only [x]; exact_mod_cast hX
    have hLy2 : Real.log (x + h) ≤ 2 * L := by
      calc Real.log (x + h) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith only [hx1, hh0]) (by nlinarith only [hx2, hy2])
        _ = 2 * L := by rw [Real.log_pow]; dsimp only [L]; norm_num
    have hQ_le : Q ≤ L ^ A := by
      have hq : Q ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
      rw [Real.rpow_one] at hq; exact hq.trans hT_le
    have hEx : ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) x‖ ≤ D * Q * x ^ 2 * L ^ (-a) :=
      hb T ξ hξ hT x hx1 hL1
    have hEy : ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) (x + h)‖ ≤ 4 * D * Q * x ^ 2 * L ^ (-a) := by
      calc ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) (x + h)‖
          ≤ D * Q * (x + h) ^ 2 * (Real.log (x + h)) ^ (-a) := hb T ξ hξ hT (x + h) hy hLy1
        _ ≤ D * Q * (2 * x) ^ 2 * L ^ (-a) := by
            refine mul_le_mul ?_ (Real.rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.2 hapos.le))
              (by positivity) (by positivity)
            gcongr
        _ = 4 * D * Q * x ^ 2 * L ^ (-a) := by ring
    have hcoeff : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖qPrimeCoeff ξ n‖ ≤ 2 * (deg K7 : ℝ) * L := by
      intro n hn
      have hn0 : 0 < (n : ℝ) := by have := (Finset.mem_Ioc.1 hn).1; exact_mod_cast (by omega : 0 < n)
      have hnx : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith only [hXpos, hh0])).1 (Finset.mem_Ioc.1 hn).2
      have h1 := norm_qPrimeCoeff_le hnormξ n
      have h2 : Real.log (n : ℝ) ≤ 2 * L := (Real.log_le_log hn0 hnx).trans hLy2
      linarith only [h1, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (deg K7))]
    have hu := OAI.LargePrimeGaps.prefix_unsmoothing hXpos.le hh0 (show 0 ≤ 2 * (deg K7 : ℝ) * L by positivity)
      (qPrimeCoeff ξ) 0 hcoeff
    simp only [zero_mul, sub_zero, norm_zero, zero_div, add_zero, Nat.floor_natCast] at hu
    have hsum_eq : ∑ J ∈ idealBall K7 X, (vm J : ℂ) * ξ J = ∑ n ∈ Finset.Ioc 0 X, qPrimeCoeff ξ n := by
      rw [sum_idealBall_eq_sum_norm, show Finset.Icc 1 X = Finset.Ioc 0 X from Finset.Icc_succ_left_eq_Ioc _ _]; rfl
    rw [hsum_eq]
    have htail : (h + 1) * (2 * (deg K7 : ℝ) * L) ≤ 4 * (deg K7 : ℝ) * x * L ^ (-B) := by
      have h1 : (h + 1) * (2 * (deg K7 : ℝ) * L) ≤ 4 * (deg K7 : ℝ) * h * L := by
        linarith only [mul_le_mul_of_nonneg_right hh1 (show 0 ≤ (deg K7 : ℝ) * L by positivity)]
      have h2 : 4 * (deg K7 : ℝ) * h * L = 4 * (deg K7 : ℝ) * x * L ^ (-(B + 1)) := by
        dsimp only [h, k]; rw [div_eq_mul_inv, ← Real.rpow_neg hL0.le]
        calc 4 * (deg K7 : ℝ) * (x * L ^ (-(B + 2))) * L = 4 * (deg K7 : ℝ) * x * (L ^ (-(B + 2)) * L ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = 4 * (deg K7 : ℝ) * x * L ^ (-(B + 1)) := by rw [← Real.rpow_add hL0]; congr 2; ring
      have h3 : L ^ (-(B + 1)) ≤ L ^ (-B) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only)
      calc (h + 1) * (2 * (deg K7 : ℝ) * L) ≤ 4 * (deg K7 : ℝ) * x * L ^ (-(B + 1)) := h2 ▸ h1
        _ ≤ 4 * (deg K7 : ℝ) * x * L ^ (-B) := mul_le_mul_of_nonneg_left h3 (by positivity)
    have herr : (‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) (x + h)‖ +
        ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) x‖) / h ≤ 5 * D * x * L ^ (-B) := by
      calc (‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) (x + h)‖ +
            ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) x‖) / h
          ≤ (5 * D * Q * x ^ 2 * L ^ (-a)) / h := div_le_div_of_nonneg_right (by linarith only [hEx, hEy]) hh0.le
        _ ≤ (5 * D * (L ^ A) * x ^ 2 * L ^ (-a)) / h := by gcongr
        _ = 5 * D * x * (L ^ A * L ^ (-a) * L ^ k) := by dsimp only [h]; field_simp [hXpos.ne', hpK.ne']
        _ = 5 * D * x * L ^ (-B) := by
            rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 2; dsimp only [a, k]; ring
    calc ‖∑ n ∈ Finset.Ioc 0 X, qPrimeCoeff ξ n‖
        ≤ (‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) (x + h)‖ +
            ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) x‖) / h + (h + 1) * (2 * (deg K7 : ℝ) * L) := hu
      _ ≤ 5 * D * x * L ^ (-B) + 4 * (deg K7 : ℝ) * x * L ^ (-B) := add_le_add herr htail
      _ = Cbig * x / L ^ B := by dsimp only [Cbig]; rw [Real.rpow_neg hL0.le, div_eq_mul_inv]; ring
      _ ≤ max Csmall Cbig * x / L ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le) (by positivity)

/-- Uniform Siegel-Walfisz estimate for all nonprincipal Hecke modes on `K7`. -/
theorem shanks_siegel_walfisz_psi {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 1 ≤ C) (hray : RayBoundR K7 δ C M) : SWEstimateR7 δ := by
  intro B hB
  obtain ⟨Cpsi, hCpsi, hpit⟩ := shanks_prime_ideal_theorem 1 zero_lt_one
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let V : ℝ := 1 + Cpsi / Real.log 2
  have hV : 0 < V := by unfold V; positivity
  have hu : ∀ X : ℕ, 2 ≤ X → ∀ ξ : Ideal (𝓞 K7) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) →
      ‖∑ I ∈ idealBall K7 X, (vm I : ℂ) * ξ I‖ ≤ V * X := by
    intro X hX ξ hξ
    have h1 := (abs_le.1 (hpit X hX)).2; rw [Real.rpow_one] at h1
    have hlog : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
    have hdiv : Cpsi * (X : ℝ) / Real.log (X : ℝ) ≤ (Cpsi / Real.log 2) * (X : ℝ) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_left (by positivity) h₂ hlog
    calc ‖∑ I ∈ idealBall K7 X, (vm I : ℂ) * ξ I‖
        ≤ ∑ I ∈ idealBall K7 X, ‖(vm I : ℂ) * ξ I‖ := norm_sum_le _ _
      _ ≤ ∑ I ∈ idealBall K7 X, vm I := Finset.sum_le_sum fun I _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vm_nonneg I)]
          exact mul_le_of_le_one_right (vm_nonneg I) (hξ I)
      _ ≤ V * X := by unfold V; linarith only [h1, hdiv]
  obtain ⟨E, hE, hbad⟩ := not_coprime_error7 B hB
  obtain ⟨U, hU, hmain⟩ := shanks_sw_of_riesz hδ hδ' hC hray
    (1 + B * ((M : ℝ) + 1)) B (by positivity) hB
  have hC0 := zero_lt_one.trans_le hC
  let A := max (V * C ^ B) (U + 2 * E)
  refine ⟨A, (show 0 < V * C ^ B by positivity).trans_le (le_max_left _ _), ?_⟩
  intro X hX D hD ξ hξ hb hsq
  have hLpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hD0 := zero_lt_one.trans_le hD
  by_cases hbig : C ≤ Real.log (X : ℝ) ∧ D ≤ (Real.log (X : ℝ)) ^ B
  · obtain ⟨hL, hD'⟩ := hbig
    have hL1 := hC.trans hL
    have hL0 := zero_lt_one.trans_le hL1
    have hred : ∃ T ψ, LineReady7 δ T ψ ∧
        T ≤ (Real.log (X : ℝ)) ^ (1 + B * ((M : ℝ) + 1)) ∧
        ‖(∑ I ∈ idealBall K7 X, (vm I : ℂ) * ξ I) -
          ∑ I ∈ idealBall K7 X, (vm I : ℂ) * ψ I‖ ≤
        (2 * E) * D * X / (Real.log (X : ℝ)) ^ B := by
      rcases hsq with hsec | ⟨d, hd, hsize, χ, e, hnt, hχ₂, heval⟩
      · refine ⟨D, ξ, ⟨hD, hξ, hb, Or.inl hsec⟩, hD'.trans ?_, ?_⟩
        · apply Real.rpow_le_rpow_of_exponent_le hL1
          nlinarith only [mul_nonneg hB.le (Nat.cast_nonneg (α := ℝ) M)]
        · rw [sub_self, norm_zero]; positivity
      · obtain ⟨r, hr, rfl⟩ := RealRay7.of_eval hd χ hχ₂ e hnt heval
        have hrD : r.size ≤ D := hr.trans_le hsize
        have hrL := r.size_primitive_le.trans (hrD.trans hD')
        have hprim_lr : LineReady7 δ (C * r.primitive.size ^ (M + 1)) r.primitive.ξ := by
          have hpow : r.primitive.size ^ M ≤ r.primitive.size ^ (M + 1) :=
            pow_le_pow_right₀ r.primitive.one_le_size (Nat.le_succ M)
          have hle : r.primitive.size ≤ C * r.primitive.size ^ (M + 1) := by
            have h : r.primitive.size ≤ r.primitive.size ^ (M + 1) := by
              simpa only [pow_one] using pow_le_pow_right₀ r.primitive.one_le_size
                (Nat.succ_le_succ (Nat.zero_le M))
            exact h.trans (le_mul_of_one_le_left (r.primitive.size_pos.le.trans h) hC)
          refine ⟨r.primitive.size_pow hC, r.primitive.norm_le_one, ?_,
            Or.inr ⟨r.primitive, r.primitive_isPrimitive, hle, rfl⟩⟩
          intro N hN
          exact (r.primitive.dirBound hray N hN).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC0.le) (by positivity))
        refine ⟨_, _, hprim_lr, ?_, ?_⟩
        · rw [Real.rpow_add hL0, Real.rpow_one,
            show (M : ℝ) + 1 = ((M + 1 : ℕ) : ℝ) by push_cast; rfl,
            Real.rpow_mul_natCast hL0.le]
          exact mul_le_mul hL (pow_le_pow_left₀ r.primitive.size_pos.le hrL _)
            (pow_nonneg r.primitive.size_pos.le _) hL0.le
        · have hdiff : ‖(∑ I ∈ idealBall K7 X, (vm I : ℂ) * r.ξ I) -
              ∑ I ∈ idealBall K7 X, (vm I : ℂ) * r.primitive.ξ I‖ ≤
              2 * ∑ I ∈ (idealBall K7 X).filter (fun I => ¬ IsCoprime I (spanI r.d)), vm I := by
            rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.mul_sum]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
            by_cases h : IsCoprime I (spanI r.d)
            · simp [h, r.eq_primitive I h]
            rw [ite_eq_left h, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (vm_nonneg I), mul_comm 2]
            refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (vm_nonneg I)
            linarith only [r.norm_le_one I, r.primitive.norm_le_one I]
          refine hdiff.trans ((mul_le_mul_of_nonneg_left (hbad X hX r.d r.hd) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_)
          calc 2 * (E * nrm r.d * X / (Real.log (X : ℝ)) ^ B)
              = 2 * E * r.size * X / (Real.log (X : ℝ)) ^ B := by unfold RealRay7.size; ring
            _ ≤ _ := by gcongr
    obtain ⟨T, ψ, hψ, hTle, hdiff⟩ := hred
    have hm := hmain X hX T ψ hψ hψ.one_le hTle
    have htri := norm_add_le ((∑ I ∈ idealBall K7 X, (vm I : ℂ) * ξ I) -
      ∑ I ∈ idealBall K7 X, (vm I : ℂ) * ψ I) (∑ I ∈ idealBall K7 X, (vm I : ℂ) * ψ I)
    rw [sub_add_cancel] at htri
    refine htri.trans ((add_le_add hdiff hm).trans ?_)
    have hUD : U * (X : ℝ) / (Real.log (X : ℝ)) ^ B ≤ U * D * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hU.le hD)
        (Nat.cast_nonneg _)) (by positivity)
    have hsum : (2 * E) * D * X / (Real.log (X : ℝ)) ^ B + U * D * X / (Real.log (X : ℝ)) ^ B =
        (U + 2 * E) * D * X / (Real.log (X : ℝ)) ^ B := by ring
    refine (add_le_add le_rfl hUD).trans (hsum ▸ div_le_div_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hD0.le)
      (Nat.cast_nonneg _)
  · refine (hu X hX ξ hξ).trans ?_
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos B)]
    by_cases hL : Real.log (X : ℝ) < C
    · have hp : (Real.log (X : ℝ)) ^ B ≤ C ^ B := Real.rpow_le_rpow hLpos.le hL.le hB.le
      calc V * X * (Real.log (X : ℝ)) ^ B ≤ V * X * C ^ B :=
            mul_le_mul_of_nonneg_left hp (by positivity)
        _ = (V * C ^ B) * X := by ring
        _ ≤ (V * C ^ B) * D * X := by
            rw [mul_assoc (V * C ^ B)]
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _) hD) (by positivity)
        _ ≤ A * D * X := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hD0.le)
            (Nat.cast_nonneg _)
    · have hDgt : (Real.log (X : ℝ)) ^ B < D := by
        push Not at hbig
        exact hbig (not_lt.mp hL)
      have hVC : V ≤ A :=
        (le_mul_of_one_le_right hV.le (Real.one_le_rpow hC hB.le)).trans (le_max_left _ _)
      calc V * X * (Real.log (X : ℝ)) ^ B ≤ V * X * D :=
            mul_le_mul_of_nonneg_left hDgt.le (by positivity)
        _ = V * D * X := by ring
        _ ≤ A * D * X := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hVC hD0.le)
            (Nat.cast_nonneg _)

end Shanks7
end
