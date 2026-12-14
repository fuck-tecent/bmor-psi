import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.MajorArcs
import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.LocalDensities
import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.SingularIntegral
import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.MinorArcs
import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.SectorPrimes
import Mathlib

section

namespace GaussianFive
open Finset Real Filter
open scoped Classical
noncomputable section

theorem model_lower {z : GaussianInt} (hz : Admissible z) {κ : ℝ} (hκ : 0 < κ)
    {A : ℕ} (hA : 20 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ W : GaussianInt, ∀ [NeZero W],
      ‖(z:ℂ)‖ + 20 * (X:ℝ)^2 < ‖(W:ℂ)‖ →
      c * ‖(W:ℂ)‖^2 * (X:ℝ)^6 / log X^20 ≤
        (modelSum κ X (smallX X) z W (log X^A) (log X^A / (X:ℝ)^2)).re := by
  obtain ⟨c,hc,hh⟩ := arch_lower z A hA
  obtain ⟨d,hd,ht⟩ := singular_lower hz A (by omega)
  refine ⟨κ^5*d*c,by positivity,?_⟩
  filter_upwards [hh,ht,log_large 1] with X h1 h2 hL
  intro W inst hW
  let Q := log X^A
  let δ := Q / (X:ℝ)^2
  have hr : (truncSeries z Q).im = 0 := assocCoeff_sum_real z _
  have hv : d ≤ (truncSeries z Q).re := h2
  have hu : c * ‖(W:ℂ)‖^2 * (X:ℝ)^6 / log X^20 ≤ (centralSum X (smallX X) z W δ).re :=
    h1 W hW
  have he : (modelSum κ X (smallX X) z W Q δ).re =
      κ^5 * (truncSeries z Q).re * (centralSum X (smallX X) z W δ).re := by
    rw [modelSum, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hr]
    ring
  change _ ≤ (modelSum κ X (smallX X) z W Q δ).re
  rw [he]
  have hd' : 0 < (truncSeries z Q).re := hd.trans_le hv
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left hv (pow_nonneg hκ.le 5)) hu
    (by positivity) (by positivity))
  exact le_of_eq (by ring)

theorem beats_error {C c W X L : ℝ} (hc : 0 < c) (hW : 0 < W) (hx : 0 < X)
    (hL : 1 ≤ L) (h : C / c + 1 ≤ L) :
    C * W^2 * X^6 / L^33 < c * W^2 * X^6 / L^20 := by
  have hl : 0 < L := by linarith
  have hp : L ≤ L^13 := by simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 13)
  have h' : C < L^13 * c := (div_lt_iff₀ hc).mp (by linarith)
  field_simp
  <;> linarith

theorem represent_of_estimates {z : GaussianInt} (hz : Admissible z) {A : ℕ} (hA : 20 ≤ A)
    {κ K : ℝ} (hκ : 0 < κ) (hs : RectSW κ) (hK : 0 < K) (hm : MinorEstimate A K) :
    Represents z := by
  obtain ⟨c,hc,hl⟩ := model_lower hz hκ hA
  obtain ⟨C,hC,he⟩ := approximation hκ (major_estimate hs) hK hm z
  obtain ⟨X,h1,h2,h3,h4,h5,h6⟩ :=
    (hl.and (he.and (smallX_props.and ((log_large 1).and
      ((log_large (C/c+1)).and (eventually_ge_atTop (1:ℕ))))))).exists
  have hx : 0 < (X:ℝ) := by exact_mod_cast h6
  obtain ⟨W,hw,hW,hh⟩ := cover_above (log X^A) (‖(z:ℂ)‖ + 20 * (X:ℝ)^2)
  letI : NeZero W := ⟨hw⟩
  have hW' : 0 < ‖(W:ℂ)‖ := norm_pos_iff.mpr (gaussian_cast_ne_zero hw)
  have hb := h1 W hW
  have hd := h2 W hh (by linarith [norm_nonneg (z:ℂ),sq_nonneg (X:ℝ)])
  have ha := beats_error hc hW' hx h4 h5
  apply extract h3.2.1 hW
  change FullGrid W X z ≠ 0
  intro h
  rw [h, zero_sub, norm_neg] at hd
  exact (lt_irrefl _) (lt_of_le_of_lt (hb.trans ((Complex.re_le_norm _).trans hd)) ha)

theorem suffices_admissible {z : GaussianInt} (hz : Admissible z) : Represents z := by
  obtain ⟨κ,hκ,hs⟩ := gaussian_rectSW
  have ht : ∃ (A : ℕ) (K : ℝ), 20 ≤ A ∧ 0 < K ∧ MinorEstimate A K :=
    ⟨50 * 1024, 433, by norm_num, by norm_num, Minor.minor_fixed⟩
  obtain ⟨A,K,hA,hK,hm⟩ := ht
  exact represent_of_estimates hz hA hκ hs hK hm

end
end GaussianFive

end

section

theorem Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture : (by
  classical
  exact ∀ z : GaussianInt,
    (∃ p₁ p₂ p₃ p₄ p₅ : GaussianInt,
      Prime p₁ ∧ Prime p₂ ∧ Prime p₃ ∧ Prime p₄ ∧ Prime p₅ ∧
      Odd (p₁.re + p₁.im) ∧ Odd (p₂.re + p₂.im) ∧ Odd (p₃.re + p₃.im) ∧
      Odd (p₄.re + p₄.im) ∧ Odd (p₅.re + p₅.im) ∧
      p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 = z) ↔
    (Odd z.re ∧ (4 : ℤ) ∣ z.im)) := by
  intro z
  constructor
  · rintro ⟨p₁,p₂,p₃,p₄,p₅,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,he⟩
    exact GaussianFive.necessary h₁ h₂ h₃ h₄ h₅ he
  · exact GaussianFive.suffices_admissible

end
