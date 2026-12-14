import Mathlib
namespace TF45

theorem absorb {c k e : ℝ} (hc : 0<c) (hk : 0<k) (he : 0≤e) (A C : ℝ) :
    ∃ B : ℝ, 0<B ∧ ∀ M H F r : ℝ, 0≤M → 0≤H → k/2 ≤ r → r ≤ 2*k →
      c*M-C ≤ A-r/2*H+r*F → (∀ b : ℝ, 0 < b → b*F ≤ e*(M+b^2)) →
      M ≤ B ∧ H ≤ B := by
  let b := 1+4*k*e/c
  have hb : 0<b := by unfold b; positivity
  have hbe : 2*k*e ≤ c/2*b := by
    unfold b
    field_simp
    linarith
  let D := |A+C+2*k*e*b|+1
  have hd : 0<D := by unfold D; positivity
  refine ⟨max (D/(c/2)) (D/(k/4)), lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  intro M H F r hm hh hr hr' hf ht
  have hrf : r*F ≤ c/2*M+2*k*e*b := by
    apply le_of_mul_le_mul_right _ hb
    have h1 := mul_le_mul_of_nonneg_left (ht b hb) (show 0≤r by linarith)
    have h2 := mul_le_mul_of_nonneg_right hr' (show 0≤e*(M+b^2) by positivity)
    have h3 := mul_le_mul_of_nonneg_right hbe hm
    linarith only [h1,h2,h3]
  have hb' : c/2*M+k/4*H ≤ D := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_right hr hh,hrf,hf,le_abs_self (A+C+2*k*e*b)]
  exact ⟨le_trans ((le_div_iff₀ (by positivity : 0<c/2)).mpr
    (by linarith only [hb',mul_nonneg hk.le hh])) (le_max_left _ _),
    le_trans ((le_div_iff₀ (by positivity : 0<k/4)).mpr
    (by linarith only [hb',mul_nonneg hc.le hm])) (le_max_right _ _)⟩
end TF45
