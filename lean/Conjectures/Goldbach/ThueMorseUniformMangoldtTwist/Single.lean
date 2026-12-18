import Mathlib
import Conjectures.Goldbach.ThueMorseUniformMangoldtTwist.Tools

/- Adapted from MauduitRivat2010SumOfDigitsPrimesGelfond in goldbach-proofs,
   Apache-2.0, revision c16c29f20. Uniform linear twist and explicit binary rates. -/
open scoped BigOperators
open Finset
namespace UniformTM
noncomputable section

/- The geometric estimate follows the single-divisor argument in Beal55DigitPhase.Twist,
   with the frequency incorporated into the Fourier coefficients. -/
lemma shifted_geom (Q M d : ℕ) (hq : 1 ≤ Q) (hm : 1 ≤ M)
    (hd : 1 ≤ d) (h : d*M ≤ Q) :
    ∑ x ∈ range Q, ‖∑ m ∈ range M, eAdd ((((d:ℤ) * x + 0 : ℤ) : ℝ)
        * m / (Q:ℝ))‖ ≤ 10 * ((Nat.log 2 (Q+1)+2 : ℕ) : ℝ) * Q := by
  have hg := linear_coset_sum_bound hq hm (d:ℤ) 0
  let g := Int.gcd d Q
  have hgd : g ≤ d := Nat.le_of_dvd hd (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (d:ℤ) Q))
  have hm' : (g:ℝ) * mainCosetTerm Q M g 0 ≤ (Q:ℝ) := by
    apply (mul_le_mul_of_nonneg_left (mainCosetTerm_le_M Q M g 0) (Nat.cast_nonneg g)).trans
    exact_mod_cast (show g*M ≤ Q from (Nat.mul_le_mul_right M hgd).trans h)
  have hlog : Real.log (Q:ℝ) ≤ ((Nat.log 2 (Q+1)+2 : ℕ):ℝ) := by
    have ht : (Q:ℝ) < (2:ℝ)^(Nat.log 2 (Q+1)+1) := by
      exact_mod_cast (Nat.lt_succ_self Q).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Q+1))
    have hl := Real.log_le_log (by positivity) ht.le
    rw [Real.log_pow] at hl
    push_cast at hl ⊢
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),Nat.cast_nonneg (α := ℝ) (Nat.log 2 (Q+1))]
  refine hg.trans ((add_le_add hm' (mul_le_mul_of_nonneg_left (add_le_add_right hlog 3)
    (Nat.cast_nonneg Q))).trans ?_)
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) Q) (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (Q+1)))]

lemma type1_single_bound {q : ℕ} (hq : 2 ≤ q) (α : ℝ) {lam d M : ℕ}
    (hd : 1 ≤ d) (hdM : d * M ≤ q ^ lam) (_hdQ : d ≤ q ^ lam)
    {C₂ η₂ : ℝ} (hC₂ : 0 ≤ C₂) (hη₂ : 0 < η₂)
    (hL2 : ∀ x : ℕ, ‖fHat q α lam x‖^2 ≤ C₂ * ((q^lam:ℕ):ℝ)^(-η₂)) :
    let Q := q ^ lam
    ‖∑ m ∈ range M, fDigit q α (d * m)‖ ≤
      10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * Real.sqrt C₂ * (Q : ℝ) *
        (Q : ℝ) ^ (-η₂ / 2) := by
  intro Q
  have hQpos : 0 < Q := pow_pos (by omega) lam
  have hQ1 : 1 ≤ Q := hQpos
  have hQposR : (0 : ℝ) < Q := by positivity
  have hQne : (Q : ℝ) ≠ 0 := ne_of_gt hQposR
  by_cases hM0 : M = 0
  · subst hM0
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    have : 0 ≤ (Q : ℝ) ^ (-η₂ / 2) := Real.rpow_nonneg (by positivity) _
    positivity
  have hM1 : 1 ≤ M := by omega
  have hMQ : M ≤ Q := by
    have hdM' : d * M ≤ Q := hdM
    nlinarith

  let G := fun x : ℕ => ∑ m ∈ range M, eAdd ((((d:ℤ) * x + 0 : ℤ) : ℝ) * m / (Q:ℝ))
  have he : ∑ m ∈ range M, fDigit q α (d*m) =
      ∑ x ∈ range Q, fHat q α lam x * G x := by
    simp only [G,mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun m hm => ?_
    have hlt := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (mem_range.mp hm) hd) hdM
    have hh : fDigit q α (d*m) = fTrunc q α lam (d*m) := by
      unfold fTrunc
      rw [Nat.mod_eq_of_lt hlt]

    rw [hh, fTrunc_eq_sum_fHat hq]
    refine sum_congr rfl fun x _ => ?_
    refine congrArg (_ * ·) (congrArg eAdd ?_)
    unfold Q
    push_cast
    ring
  have hb : ∀ x ∈ range Q, ‖fHat q α lam x‖ ≤ Real.sqrt C₂ * (Q:ℝ)^(-η₂/2) := by
    intro x hx

    have hs : ‖fHat q α lam x‖^2 ≤ C₂ * (Q:ℝ)^(-η₂) := hL2 x
    have hr : ((Q:ℝ)^(-η₂/2))^2 = (Q:ℝ)^(-η₂) := by
      rw [← Real.rpow_natCast ((Q:ℝ)^(-η₂/2)) 2, ← Real.rpow_mul (Nat.cast_nonneg Q)]
      congr 1;push_cast;ring
    have hsq : ‖fHat q α lam x‖ ≤ Real.sqrt C₂ * (Q:ℝ)^(-η₂/2) := by
      apply le_of_sq_le_sq _ (by positivity)
      rwa [mul_pow, Real.sq_sqrt hC₂,hr]
    exact hsq
  rw [he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ x ∈ range Q, (Real.sqrt C₂ * (Q:ℝ)^(-η₂/2)) * ‖G x‖ := by
      apply sum_le_sum
      intro x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left (shifted_geom Q M d hQ1 hM1 hd hdM)
        (by positivity : 0 ≤ Real.sqrt C₂ * (Q:ℝ)^(-η₂/2))).trans
      exact le_of_eq (by ring)

end
end UniformTM
