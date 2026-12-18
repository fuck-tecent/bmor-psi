import Conjectures.TriangleLogSaving.X10.BaseX

namespace X10.Intp
open Finset

lemma den_fact (j : ℕ) :
    (∏ i ∈ range j, ((i:ℝ) + 1)) = j.factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_comm]

lemma den_prod (n j : ℕ) (hj : j ≤ n) :
    (∏ i ∈ (range (n+1)).erase j, |(j:ℝ) - i|) =
      (j.factorial:ℝ) * (n-j).factorial := by
  let f : ℕ → ℝ := fun i => if i = j then 1 else |(j:ℝ)-i|
  have h₁ : (∏ i ∈ range j, f i) = j.factorial := by
    rw [← prod_range_reflect,← den_fact]
    refine prod_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    have h : ((j - 1 - i:ℕ):ℝ) + i + 1 = j := by
      exact_mod_cast (by omega : j-1-i + i + 1 = j)
    rw [show f (j-1-i) = |(j:ℝ)-(j-1-i:ℕ)| from ite_eq_right (by omega)]
    rw [show (j:ℝ)-(j-1-i:ℕ) = (i:ℝ) + 1 by linarith only [h],
      abs_of_nonneg (by positivity)]
  have h₂ : (∏ i ∈ range (n-j), f (j+(i+1))) = (n-j).factorial := by
    rw [← den_fact]
    refine prod_congr rfl fun i _ => ?_
    unfold f
    rw [ite_eq_right (by omega : j+(i+1) ≠ j), abs_sub_comm, Nat.cast_add, add_sub_cancel_left,abs_of_nonneg (by positivity),Nat.cast_add,Nat.cast_one]
  have hf : f j = 1 := ite_eq_left rfl
  calc
    _ = ∏ i ∈ (range (n+1)).erase j, f i :=
      prod_congr rfl (fun i hi => (ite_eq_right (mem_erase.mp hi).1).symm)
    _ = ∏ i ∈ range (n+1), f i := by
      simpa only [hf,mul_one] using prod_erase_mul (range (n+1)) f
        (mem_range.mpr (by omega : j < n+1))
    _ = _ := by
      rw [show n+1 = j + (n-j+1) by omega, prod_range_add, prod_range_succ', add_zero, hf, h₁, h₂, mul_one]

lemma den_middle (q j : ℕ) (hj : j ≤ 2*q) :
    q.factorial^2 ≤ j.factorial * (2*q-j).factorial := by
  have hq : q ≤ 2*q := by omega
  have hc := Nat.choose_le_middle j (2*q)
  rw [show 2*q/2 = q by omega] at hc
  have h₁ := Nat.choose_mul_factorial_mul_factorial hq
  have h₂ := Nat.choose_mul_factorial_mul_factorial hj
  rw [show 2*q-q = q by omega, mul_assoc, ← sq] at h₁
  rw [mul_assoc] at h₂
  apply le_of_mul_le_mul_left _ (Nat.choose_pos hj)
  exact (Nat.mul_le_mul_right _ hc).trans_eq (h₁.trans h₂.symm)

theorem denominator (q j : ℕ) (hj : j ≤ 2*q) :
    |∏ i ∈ (range (2*q+1)).erase j, ((((j:ℝ)-q) - ((i:ℝ)-q))⁻¹)| ≤
      ((q.factorial:ℝ)^2)⁻¹ := by
  simp only [sub_sub_sub_cancel_right]
  rw [prod_inv_distrib,abs_inv,abs_prod,den_prod _ _ hj]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by exact_mod_cast den_middle q j hj)

end X10.Intp
