import Mathlib
import Conjectures.Erdos.Beal55DigitPhase.FourierDigits
import Conjectures.Erdos.Beal55DigitPhase.SumTools
open Finset
/- Adapted from Conjectures.Goldbach.MauduitRivat2010SumOfDigitsPrimesGelfond
   in goldbach-proofs at 9fa89c4cdf73341c84acc2a7f45eef5346152ebf (Apache-2.0).
   Reworked the single-divisor estimate using a lifted modulus. -/
namespace BealDigitMR
noncomputable section

def twist (j q : ℕ) (α : ℝ) (n : ℕ) := fDigit q α n * eAdd (j * (n : ℝ) / 60)

lemma norm_twist (j q : ℕ) (α : ℝ) (n : ℕ) : ‖twist j q α n‖ = 1 := by
  simp [twist,norm_fDigit,norm_eAdd]

lemma shifted_geom (Q M d j : ℕ) (hq : 1 ≤ Q) (hm : 1 ≤ M)
    (hd : 1 ≤ d) (h : d*M ≤ Q) :
    ∑ x ∈ range Q, ‖∑ m ∈ range M, eAdd ((((↑(60*d : ℕ) : ℤ) * x + ↑(j*d*Q) : ℤ) : ℝ)
        * m / ↑(60*Q : ℕ))‖ ≤ 6000 * ((Nat.log 2 (Q+1)+2 : ℕ) : ℝ) * Q := by
  let a : ℤ := ↑(60*d : ℕ)
  let b : ℤ := ↑(j*d*Q)
  let P := 60*Q
  have hp : 1 ≤ P := by unfold P;omega
  have hg := linear_coset_sum_bound hp hm a b
  let g := Int.gcd a P
  have hgd : g ≤ 60*d := by
    apply Nat.le_of_dvd (by omega)
    exact Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left a P)
  have hm' : (g:ℝ) * mainCosetTerm P M g b ≤ (P:ℝ) := by
    apply (mul_le_mul_of_nonneg_left (mainCosetTerm_le_M P M g b) (Nat.cast_nonneg g)).trans
    exact_mod_cast (show g*M ≤ P from (Nat.mul_le_mul_right M hgd).trans
      (by unfold P;rw [mul_assoc];exact Nat.mul_le_mul_left 60 h))
  have hlog : Real.log (P:ℝ) ≤ ((Nat.log 2 (Q+1)+2 : ℕ):ℝ) + 60 := by
    have he : (P:ℝ) = 60*(Q:ℝ) := by simp [P]
    rw [he,Real.log_mul (by norm_num) (by positivity)]
    have ht : (Q:ℝ) < (2:ℝ)^(Nat.log 2 (Q+1)+1) := by
      exact_mod_cast (Nat.lt_succ_self Q).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Q+1))
    have hl := Real.log_le_log (by positivity) ht.le
    rw [Real.log_pow] at hl
    push_cast at *
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<60),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),Nat.cast_nonneg (α := ℝ) (Nat.log 2 (Q+1))]
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (show Q ≤ P by unfold P;omega)) (fun _ _ _ => norm_nonneg _)) (hg.trans ?_)
  refine (add_le_add hm' (mul_le_mul_of_nonneg_left
    (add_le_add_right hlog 3) (Nat.cast_nonneg P))).trans ?_
  simp only [P,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) Q) (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (Q+1)))]
lemma type1_single_bound (j : ℕ) {q : ℕ} (hq : 2 ≤ q) (α : ℝ) {lam d M : ℕ}
    (hd : 1 ≤ d) (hdM : d * M ≤ q ^ lam) (_hdQ : d ≤ q ^ lam)
    {C₂ η₂ : ℝ} (hC₂ : 0 ≤ C₂) (hη₂ : 0 < η₂)
    (hL2 : ∀ (w h₀ : ℕ), w ∣ q ^ lam → 1 ≤ w →
      ∑ x ∈ (range (q ^ lam)).filter (fun x => x % w = h₀ % w),
        ‖fHat q α lam (x : ℤ)‖ ^ 2 ≤ C₂ * (w : ℝ) ^ (-η₂)) :
    let Q := q ^ lam
    ‖∑ m ∈ range M, twist j q α (d * m)‖ ≤
      6000 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * Real.sqrt C₂ * (Q : ℝ) *
        ((Q : ℝ) / (d : ℝ)) ^ (-η₂ / 2) := by
  intro Q
  have hQpos : 0 < Q := pow_pos (by omega) lam
  have hQ1 : 1 ≤ Q := hQpos
  have hQposR : (0 : ℝ) < Q := by positivity
  have hQne : (Q : ℝ) ≠ 0 := ne_of_gt hQposR
  by_cases hM0 : M = 0
  · subst hM0
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    have : 0 ≤ ((Q : ℝ) / (d : ℝ)) ^ (-η₂ / 2) := Real.rpow_nonneg (by positivity) _
    positivity
  have hM1 : 1 ≤ M := by omega
  have hMQ : M ≤ Q := by
    have hdM' : d * M ≤ Q := hdM
    nlinarith
  let G := fun x : ℕ => ∑ m ∈ range M, eAdd ((((↑(60*d : ℕ) : ℤ) * x + ↑(j*d*Q) : ℤ) : ℝ)
        * m / ↑(60*Q : ℕ))
  have he : ∑ m ∈ range M, twist j q α (d*m) =
      ∑ x ∈ range Q, fHat q α lam x * G x := by
    simp only [G,mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun m hm => ?_
    have hlt := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (mem_range.mp hm) hd) hdM
    have hh : fDigit q α (d*m) = fTrunc q α lam (d*m) := by
      unfold fTrunc
      rw [Nat.mod_eq_of_lt hlt]
    unfold twist
    rw [hh,fTrunc_eq_sum_fHat hq,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_assoc,← eAdd_add]
    congr 1
    unfold Q
    push_cast
    field_simp
    <;> ring
  have hb : ∀ x ∈ range Q, ‖fHat q α lam x‖ ≤ Real.sqrt C₂ * ((Q:ℝ)/d)^(-η₂/2) := by
    intro x hx
    have hs : ‖fHat q α lam x‖^2 ≤ C₂ * (Q:ℝ)^(-η₂) := by
      exact (single_le_sum (f := fun y : ℕ => ‖fHat q α lam y‖^2)
        (fun _ _ => sq_nonneg _) (mem_filter.mpr ⟨hx,rfl⟩ :
          x ∈ (range Q).filter (fun y => y % Q = x % Q))).trans (hL2 Q x dvd_rfl hQ1)
    have hr : ((Q:ℝ)^(-η₂/2))^2 = (Q:ℝ)^(-η₂) := by
      rw [← Real.rpow_natCast ((Q:ℝ)^(-η₂/2)) 2, ← Real.rpow_mul (Nat.cast_nonneg Q)]
      congr 1;push_cast;ring
    have hsq : ‖fHat q α lam x‖ ≤ Real.sqrt C₂ * (Q:ℝ)^(-η₂/2) := by
      apply le_of_sq_le_sq _ (by positivity)
      rwa [mul_pow, Real.sq_sqrt hC₂,hr]
    apply hsq.trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [show -η₂/2 = -(η₂/2) by ring, Real.rpow_neg (by positivity),Real.rpow_neg (by positivity)]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity)
      (div_le_self (by positivity) (by exact_mod_cast hd)) (by positivity))
  rw [he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ x ∈ range Q, (Real.sqrt C₂ * ((Q:ℝ)/d)^(-η₂/2)) * ‖G x‖ := by
      apply sum_le_sum
      intro x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left (shifted_geom Q M d j hQ1 hM1 hd hdM)
        (by positivity : 0 ≤ Real.sqrt C₂ * ((Q:ℝ)/d)^(-η₂/2))).trans
      exact le_of_eq (by ring)
end
end BealDigitMR
