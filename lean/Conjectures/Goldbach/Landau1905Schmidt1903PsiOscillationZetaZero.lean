import Mathlib
import Main
import Conjectures.Goldbach.Littlewood1914PsiOscillationSignChanges

open Filter

namespace PsiOscillation

theorem bound_from_oscillation (f : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (osc : ∀ X : ℕ, 16 ≤ X → ∃ N : ℕ, X ≤ N ∧
      c * Real.sqrt N * Real.log (Real.log (Real.log N)) ≤ f N)
    (r ε : ℝ) (hr : r ≤ 1/2) (he : 0 < ε) (X₀ : ℕ) :
    ∃ N : ℕ, X₀ ≤ N ∧ 2 ≤ N ∧ (N : ℝ) ^ (r - ε) ≤ |f N| := by
  have ht := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually_ge_atTop c⁻¹)
  obtain ⟨N,hN,hf⟩ := osc (max (max X₀ 16) M) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hX : X₀ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have h16 : 16 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hlog : c⁻¹ ≤ Real.log (Real.log (Real.log N)) := hM N ((le_max_right _ _).trans hN)
  have hprod : 1 ≤ c * Real.log (Real.log (Real.log N)) := by
    calc 1 = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
         _ ≤ _ := mul_le_mul_of_nonneg_left hlog hc.le
  refine ⟨N,hX,by omega,?_⟩
  calc (N : ℝ) ^ (r-ε) ≤ (N : ℝ) ^ (1/2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
    _ = Real.sqrt N := (Real.sqrt_eq_rpow _).symm
    _ ≤ c * Real.sqrt N * Real.log (Real.log (Real.log N)) := by
      nlinarith only [mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (sub_nonneg.mpr hprod)]
    _ ≤ |f N| := hf.trans (le_abs_self _)

end PsiOscillation

/-- On the critical line, Littlewood's positive oscillations dominate the required power. -/
theorem Conjectures.Goldbach.Landau1905Schmidt1903PsiOscillationZetaZero :
    (letI := Classical.propDecidable;
∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 →
  ∀ ε : ℝ, 0 < ε →
    ∀ X0 : ℕ, ∃ N : ℕ, X0 ≤ N ∧ 2 ≤ N ∧
      ((N : ℝ) ^ (ρ.re - ε)) ≤
        |(Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ArithmeticFunction.vonMangoldt n)) - (N : ℝ)|) := by
  classical
  intro ρ h0 h1 hz ε he X
  have hline := Conjectures.Goldbach.Littlewood1914PsiOscillationSignChanges.rh_from_grh
    LFunction_eq_zero_re ρ h0 h1 hz
  obtain ⟨c,hc,h⟩ := Conjectures.Goldbach.Littlewood1914PsiOscillationSignChanges
  exact PsiOscillation.bound_from_oscillation
    (fun N => (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) - (N : ℝ))
    hc (fun Y hY => (h Y hY).1) ρ.re ε hline.le he X
