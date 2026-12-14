import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev010
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev017
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev018
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev019
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.Cited.MatveevProp52 -/
section
open NumberField Height Real

namespace Matveev

theorem matveev_53 {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ) (x : K) (ℓ : ℂ)
    (hℓ : Complex.exp ℓ = σ x) (hℓ0 : ℓ ≠ 0) :
    1 / max (logHeight₁ x) ‖ℓ‖ ≤
      1.5 * Module.finrank ℚ K * log (exp 1 * Module.finrank ℚ K) :=
  MahlerBound.one_div_max_le σ x ℓ hℓ hℓ0

end Matveev
end

/- Matveev.Cited.MatveevSiegel -/
section
open NumberField Real

namespace Matveev

theorem matveev_lemma131 {K : Type*} [Field K] [NumberField K] {I J : Type*} [Fintype I]
    [Fintype J] (hIJ : Fintype.card I < Fintype.card J) (a : I → J → K) (q : J → ℝ)
    (hq : ∀ j, 0 < q j) :
    ∃ p : J → K, p ≠ 0 ∧ (∀ i, ∑ j, a i j * p j = 0) ∧
      wLen (fun j ↦ (q j)⁻¹) p ^ (1 / (Module.finrank ℚ K : ℝ)) ≤
        √(Fintype.card J : ℝ) * |(discr K : ℝ)| ^ (1 / (2 * (Module.finrank ℚ K : ℝ))) *
          ((∏ j, q j)⁻¹ * ∏ i, max ((∏ j, q j) ^ (1 / (Fintype.card J : ℝ)))
              (wLen q (a i) ^ (1 / (Module.finrank ℚ K : ℝ)))) ^
            (1 / ((Fintype.card J : ℝ) - Fintype.card I)) :=
  SiegelBV.siegel_weighted hIJ a q hq

end Matveev
end

/- Matveev.Cited.RosserSchoenfeld -/
section
namespace Matveev

theorem rosser_schoenfeld_psi (n : ℕ) : Chebyshev.psi n ≤ 1.03883 * n :=
  RS12.psi_le_of_finite (fun m hm ↦ PsiFinite.psi_finite m (hm.trans (by norm_num))) n

end Matveev
end

/- Matveev.Extrap -/
section
open Finset

namespace Matveev

lemma abs_apPt_le (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : k < X) :
    |apPt X δ k| ≤ ((X : ℝ) - 1) / 2 * δ :=
  abs_le.mpr ⟨neg_le_apPt X hδ hk, apPt_le_max X hδ hk⟩

theorem extrap_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) (X T : ℕ) (hX : 1 ≤ X) {δ : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 2) {z z₀ R B E : ℝ} (hz : ∀ k < X, z ≠ apPt X δ k)
    (hzz : |z| ≤ z₀) (hz₀ : (X : ℝ) / 2 * δ ≤ z₀) (hR : z₀ < R)
    (hB : ∀ ζ : ℂ, ‖ζ‖ = R → ‖f ζ‖ ≤ B)
    (hE : ∀ k < X, ∀ τ ≤ T, ‖iteratedDeriv τ f (apPt X δ k : ℂ)‖ / τ.factorial ≤ E) :
    ‖f z‖ ≤ R / (R - z₀) * ((z₀ / R) ^ (X * (T + 1)) * B) +
      X * (T + 1) * (E * (2 * Real.exp 1 * z₀ / (δ * X)) ^ (X * (T + 1))) := by
  have hne : (range X).Nonempty := nonempty_range_iff.mpr (by omega)
  set m := (range X).inf' hne fun j ↦ |z - apPt X δ j| with hm
  set r := 1 / 2 * min δ m with hr
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
  have hz₀pos : 0 < z₀ := lt_of_lt_of_le (by positivity) hz₀
  have hRpos : 0 < R := hz₀pos.trans hR
  have hm0 : 0 < m := by
    rw [hm, lt_inf'_iff]
    intro j hj
    exact abs_pos.mpr (sub_ne_zero.mpr (hz j (mem_range.mp hj)))
  have hr0 : 0 < r := by rw [hr]; exact mul_pos (by norm_num) (lt_min hδ hm0)
  have hrδ : r ≤ δ / 2 := by rw [hr]; linarith [min_le_left δ m]
  have hr1 : r ≤ 1 := by linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB R (by simp [abs_of_pos hRpos]))
  have hzn : ‖(z : ℂ)‖ = |z| := Complex.norm_real z
  
  set B₁ := (z₀ / R) ^ (X * (T + 1)) * B with hB₁def
  set B₂ := (2 * Real.exp 1 * z₀ / (δ * X)) ^ (X * (T + 1)) with hB₂def
  have hB₁ : ∀ ζ : ℂ, ‖ζ‖ = R →
      ‖apPc X δ z ^ (T + 1)‖ * ‖f ζ‖ ≤ B₁ * ‖apPc X δ ζ ^ (T + 1)‖ := by
    intro ζ hζ
    have h := norm_apP_le X hδ hzz hz₀ (hζ ▸ hR.le) hz₀pos
    rw [hζ] at h
    have hp : ‖apPc X δ z ^ (T + 1)‖ ≤ (z₀ / R) ^ (X * (T + 1)) * ‖apPc X δ ζ ^ (T + 1)‖ := by
      rw [norm_pow, norm_pow, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h _
    calc ‖apPc X δ z ^ (T + 1)‖ * ‖f ζ‖
        ≤ ((z₀ / R) ^ (X * (T + 1)) * ‖apPc X δ ζ ^ (T + 1)‖) * B :=
          mul_le_mul hp (hB ζ hζ) (norm_nonneg _) (by positivity)
      _ = B₁ * ‖apPc X δ ζ ^ (T + 1)‖ := by rw [hB₁def]; ring
  have hB₂ : ∀ k < X, ∀ ξ : ℂ, ‖ξ - (apPt X δ k : ℂ)‖ = r →
      ‖apPc X δ z ^ (T + 1)‖ ≤ B₂ * ‖apPc X δ ξ ^ (T + 1)‖ := by
    intro k hk ξ hξ
    have h := lemma161_small_circle X hX hδ hz k hk hξ
    have hmax : max |z| ((X : ℝ) / 2 * δ) ≤ z₀ := max_le hzz hz₀
    have hc : 2 * Real.exp 1 * max |z| ((X : ℝ) / 2 * δ) / (δ * X) ≤
        2 * Real.exp 1 * z₀ / (δ * X) := by
      gcongr
    have h' : ‖apPc X δ (z : ℂ)‖ ≤ (2 * Real.exp 1 * z₀ / (δ * X)) ^ X * ‖apPc X δ ξ‖ :=
      h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc _) (norm_nonneg _))
    rw [hB₂def, norm_pow, norm_pow, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h' _
  have hdisc : ∀ k < X, |apPt X δ k| + r < R := by
    intro k hk
    have := abs_apPt_le X hδ hk
    nlinarith
  have hzk : ∀ k < X, 2 * r ≤ ‖(z : ℂ) - (apPt X δ k : ℂ)‖ := by
    intro k hk
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 : m ≤ |z - apPt X δ k| := inf'_le _ (mem_range.mpr hk)
    rw [hr]; linarith [min_le_right δ m]
  have hmain := interp_bound hf X T hδ hr0 hrδ (by rw [hzn]; linarith) hdisc hzk hB₁ hB₂
  have hB₂0 : 0 ≤ B₂ := by positivity
  
  have h1 : R / (R - ‖(z : ℂ)‖) * B₁ ≤ R / (R - z₀) * B₁ := by
    have hB₁0 : 0 ≤ B₁ := by positivity
    refine mul_le_mul_of_nonneg_right ?_ hB₁0
    rw [hzn]
    exact div_le_div_of_nonneg_left hRpos.le (by linarith) (by linarith)
  
  have h2 : ∑ k ∈ range X, ∑ τ ∈ range (T + 1),
      ‖iteratedDeriv τ f (apPt X δ k : ℂ)‖ / τ.factorial * r ^ τ * B₂ ≤
      X * (T + 1) * (E * B₂) := by
    have : ∑ k ∈ range X, ∑ τ ∈ range (T + 1),
        ‖iteratedDeriv τ f (apPt X δ k : ℂ)‖ / τ.factorial * r ^ τ * B₂ ≤
        ∑ k ∈ range X, ∑ τ ∈ range (T + 1), E * B₂ := by
      refine sum_le_sum fun k hk ↦ sum_le_sum fun τ hτ ↦ ?_
      have hjet := hE k (mem_range.mp hk) τ (Nat.lt_succ_iff.mp (mem_range.mp hτ))
      have hrt : r ^ τ ≤ 1 := pow_le_one₀ hr0.le hr1
      have hnn : 0 ≤ ‖iteratedDeriv τ f (apPt X δ k : ℂ)‖ / τ.factorial := by positivity
      refine mul_le_mul_of_nonneg_right ?_ hB₂0
      calc ‖iteratedDeriv τ f (apPt X δ k : ℂ)‖ / τ.factorial * r ^ τ
          ≤ ‖iteratedDeriv τ f (apPt X δ k : ℂ)‖ / τ.factorial * 1 :=
            mul_le_mul_of_nonneg_left hrt hnn
        _ ≤ E := by rw [mul_one]; exact hjet
    refine this.trans (le_of_eq ?_)
    simp only [sum_const, card_range, nsmul_eq_mul]
    push_cast; ring
  linarith

end Matveev
end
