import Mathlib

namespace Conjectures.Goldbach.SynthB49DusartNthPrimeSandwichGapCeilingAux

theorem dusart (x pn pn1 : ℝ) (hx : 6 ≤ x)
    (h1 : x * (Real.log x + Real.log (Real.log x) - 1) < pn)
    (h3 : pn1 < (x + 1) * (Real.log (x + 1) + Real.log (Real.log (x + 1)))) :
    pn1 - pn < x + Real.log (x + 1) + Real.log (Real.log (x + 1)) + 1 + 1 / Real.log x := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hL1 : 0 < Real.log (x + 1) := Real.log_pos (by linarith)
  have a1 : Real.log (x + 1) - Real.log x ≤ 1 / x := by
    rw [← Real.log_div (by linarith) hx0.ne']
    have h := Real.log_le_sub_one_of_pos (show 0 < (x + 1) / x by positivity)
    have e : (x + 1) / x - 1 = 1 / x := by
      rw [add_div, div_self hx0.ne']
      ring
    linarith
  have a2 : Real.log (Real.log (x + 1)) - Real.log (Real.log x) ≤
      (Real.log (x + 1) - Real.log x) / Real.log x := by
    rw [← Real.log_div hL1.ne' hL.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hL1 hL)
    have e : Real.log (x + 1) / Real.log x - 1 = (Real.log (x + 1) - Real.log x) / Real.log x := by
      rw [sub_div, div_self hL.ne']
    linarith
  have hu : x * (Real.log (x + 1) - Real.log x) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left a1 hx0.le
    rwa [mul_one_div_cancel hx0.ne'] at h
  have hv : x * (Real.log (Real.log (x + 1)) - Real.log (Real.log x)) ≤ 1 / Real.log x := by
    have h := mul_le_mul_of_nonneg_left a2 hx0.le
    have e : x * ((Real.log (x + 1) - Real.log x) / Real.log x) =
        (x * (Real.log (x + 1) - Real.log x)) / Real.log x := by ring
    rw [e] at h
    have h' : (x * (Real.log (x + 1) - Real.log x)) / Real.log x ≤ 1 / Real.log x := by
      rw [div_le_div_iff₀ hL hL]
      nlinarith [mul_le_mul_of_nonneg_right hu hL.le]
    linarith
  nlinarith [hu, hv, h1, h3]

end Conjectures.Goldbach.SynthB49DusartNthPrimeSandwichGapCeilingAux

theorem Conjectures.Goldbach.SynthB49DusartNthPrimeSandwichGapCeiling : (letI := Classical.propDecidable;
∀ (n : ℕ) (pn pn1 : ℝ),
  6 ≤ n →
  ((n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - 1) < pn) →
  (pn < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) →
  (pn1 < ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) + Real.log (Real.log ((n : ℝ) + 1)))) →
  ((n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ))) - (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - 1) = (n : ℝ)) ∧
  (pn1 - pn < (n : ℝ) + Real.log ((n : ℝ) + 1) + Real.log (Real.log ((n : ℝ) + 1)) + 1 + 1 / Real.log (n : ℝ))) := by
  intro n pn pn1 hn h1 h2 h3
  refine ⟨by ring, ?_⟩
  exact Conjectures.Goldbach.SynthB49DusartNthPrimeSandwichGapCeilingAux.dusart (n : ℝ) pn pn1 (by exact_mod_cast hn) h1 h3
