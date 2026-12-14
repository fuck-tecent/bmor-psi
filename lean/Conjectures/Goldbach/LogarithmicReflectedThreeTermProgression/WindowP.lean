import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.WindowFacts

/-! Fourier comparison of the pair kernels and the resulting progression counts. -/
noncomputable section
namespace ShortAP.Window
open Finset
open scoped BigOperators

variable {q : ℕ} [NeZero q] {σ : ℝ} {w f d : ZMod q → ℝ}

theorem P_l1 (hp : q.Prime) (hq : 2 < q)
    (hd : ∀ x, 0 ≤ d x) (hd' : ∀ x, d x ≤ 1) :
    (∑ ξ, ‖hat (P d) ξ‖) ≤ 1 := by
  rw [← sum_two_mul_eq hp hq (fun ξ => ‖hat (P d) ξ‖)]
  simp only [hat_P hp hq, norm_pow]
  rw [parseval]
  exact bounded_sq hd hd'

theorem P_sq (hp : q.Prime) (hq : 2 < q)
    (hEf : energy f ≤ 2^4) (hEd : energy d ≤ 1) :
    (𝔼 z, ((P f - P d) z)^2) ≤ 9 * Real.sqrt (energy (f-d)) := by
  rw [← parseval, ← sum_two_mul_eq hp hq (fun ξ => ‖hat (P f - P d) ξ‖^2)]
  rw [energy_eq] at hEf hEd
  have hEd' : (∑ ξ, ‖hat d ξ‖^4) ≤ (1:ℝ)^4 := by rwa [one_pow]
  have hsum := sum_two_four (by norm_num : (0:ℝ) ≤ 2) zero_le_one hEf hEd'
  calc
    _ ≤ ∑ ξ, ‖hat (f-d) ξ‖^2 * (‖hat f ξ‖ + ‖hat d ξ‖)^2 := by
      refine sum_le_sum fun ξ _ => ?_
      rw [hat_sub, hat_P hp hq, hat_P hp hq, hat_sub f d,
        show ∀ x y : ℂ, x^2 - y^2 = (x-y)*(x+y) by intro x y; ring, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _) (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_comm (9:ℝ)]
      apply sq_mix (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 9)
      · rw [Real.sq_sqrt (energy_nonneg _), energy_eq]
        simp only [← pow_mul, le_refl]
      · norm_num [← pow_mul] at hsum ⊢
        exact hsum

theorem ap_cost (hp : q.Prime) (hq : 2 < q) (hs : 0 ≤ σ) (hs' : σ ≤ 1)
    (hf : ∀ x, 0 ≤ f x) (hfw : ∀ x, f x ≤ w x)
    (hd : ∀ x, 0 ≤ d x) (hd' : ∀ x, d x ≤ 1)
    (hw : energy (Δ w) ≤ σ^4) (hg : ∀ ξ, ‖hat (f-d) ξ‖ ≤ σ)
    (hu : ∀ ξ, ‖hat (fun z => Δ w z * P f z) ξ‖ ≤ 4*σ) :
    (countAP d - countAP f)^2 ≤ 38*σ + 36*Real.sqrt (energy (f-d)) + 4*signedP w f := by
  have hEf := (energy_mono hf hfw).trans (energy_shift hs hs' hw)
  have hsq := P_sq hp hq hEf (bounded_energy hd hd')
  have hl1 := P_l1 hp hq hd hd'
  have hr : (∑ ξ, ‖hat (P f - P d - P f) ξ‖) ≤ 1 := by
    have hall (ξ : ZMod q) : ‖hat (P f - P d - P f) ξ‖ = ‖hat (P d) ξ‖ := by
      rw [hat_sub, hat_sub, sub_right_comm, sub_self, zero_sub, norm_neg]
    simp_rw [hall]
    exact hl1
  have hchange := signed_change (u := P f) (v := P f-P d) (M := 4) (L := 1)
    hs hw (by norm_num) zero_le_one hu hr
  let U := 𝔼 z, f z * (P f-P d) z
  let B := 𝔼 z, (f-d) z * P d z
  have hU : U^2 ≤ 2 * (𝔼 z, w z * ((P f-P d) z)^2) := by
    refine (weighted (f := f) (w := w) (P f-P d) (fun z => ?_)).trans ?_
    · rw [abs_of_nonneg (hf z)]
      exact hfw z
    · exact mul_le_mul_of_nonneg_right (density_le hs hs' hw)
        (expect_nonneg fun z _ => mul_nonneg ((hf z).trans (hfw z)) (sq_nonneg _))
  have hB : B^2 ≤ σ := by
    have h : |B| ≤ σ := by simpa only [mul_one] using pair_bound hs hg hl1
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
    simpa only [sq] using mul_le_of_le_one_right hs hs'
  have he : countAP d - countAP f = -(U+B) := by
    simp only [U, B, countAP, Pi.sub_apply, mul_sub, sub_mul, expect_sub_distrib]
    ring
  rw [he, neg_sq, signedP]
  nlinarith [sq_nonneg (U-B)]

end ShortAP.Window
