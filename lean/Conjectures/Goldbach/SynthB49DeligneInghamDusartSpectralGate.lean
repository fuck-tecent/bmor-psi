import Mathlib

namespace Conjectures.Goldbach.SynthB49DeligneInghamDusartSpectralGateAux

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

end Conjectures.Goldbach.SynthB49DeligneInghamDusartSpectralGateAux

theorem Conjectures.Goldbach.SynthB49DeligneInghamDusartSpectralGate : (letI := Classical.propDecidable;
∀ (p n : ℕ) (tau_p T C4 I4 mu_V pn pn1 : ℝ),
  Nat.Prime p → 6 ≤ n → 2 ≤ T → 0 < C4 → 0 ≤ mu_V →
  (|tau_p| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2)) →
  (I4 ≤ C4 * T * (Real.log T) ^ 4) →
  ((T ^ ((1 : ℝ) / 4)) ^ 4 * mu_V ≤ I4) →
  ((n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - 1) < pn) →
  (pn1 < ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) + Real.log (Real.log ((n : ℝ) + 1)))) →
  let lam2 : ℝ := (tau_p / (p : ℝ) ^ ((11 : ℝ) / 2)) ^ 2 - 1;
  (-1 ≤ lam2 ∧ lam2 ≤ 3) ∧
  (mu_V ≤ C4 * (Real.log T) ^ 4) ∧
  (pn1 - pn < (n : ℝ) + Real.log ((n : ℝ) + 1) + Real.log (Real.log ((n : ℝ) + 1)) + 1 + 1 / Real.log (n : ℝ))) := by
  intro p n tau_p T C4 I4 mu_V pn pn1 hp hn hT hC hmu htau hI hV hpn hpn1 lam2
  have hT0 : 0 < T := by linarith
  have hP : 0 < (p : ℝ) ^ ((11 : ℝ) / 2) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have h1 : |tau_p / (p : ℝ) ^ ((11 : ℝ) / 2)| ≤ 2 := by
    rw [abs_div, abs_of_pos hP, div_le_iff₀ hP]
    exact htau
  have key : ∀ q : ℝ, |q| ≤ 2 → -1 ≤ q ^ 2 - 1 ∧ q ^ 2 - 1 ≤ 3 := by
    intro q hq
    have h2 := abs_le.mp hq
    exact ⟨by nlinarith [sq_nonneg q], by nlinarith⟩
  refine ⟨key _ h1, ?_, ?_⟩
  · have e : (T ^ ((1 : ℝ) / 4)) ^ 4 = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
      norm_num
    rw [e] at hV
    apply le_of_mul_le_mul_left _ hT0
    linarith [mul_comm T (C4 * Real.log T ^ 4), mul_assoc C4 T (Real.log T ^ 4), mul_assoc C4 (Real.log T ^ 4) T, mul_comm T (Real.log T ^ 4)]
  · exact Conjectures.Goldbach.SynthB49DeligneInghamDusartSpectralGateAux.dusart (n : ℝ) pn pn1 (by exact_mod_cast hn) hpn hpn1
