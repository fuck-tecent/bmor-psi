import Mathlib

open Finset

theorem Conjectures.TriangleLogSaving.A02a : (∀ (z w : ℕ → ℝ) (N : ℕ),
let E := fun n : ℕ => ∑ a ∈ Finset.Icc 1 n, z a
let C := fun n : ℕ => ∑ j ∈ Finset.range (n+1), E j * E (n-j)
(∀ n, N < n → w n = 0) →
  (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a), z a * z b * w (a+b)) =
  ∑ j ∈ Finset.range (N+1), C j * (w j - 2*w (j+1) + w (j+2))) := by
  intro z w N E C hw
  have abel (v : ℕ → ℝ) (hv : v (N+1) = 0) :
      (∑ j ∈ range (N+1), E j * (v j - v (j+1))) = ∑ a ∈ Icc 1 N, z a * v a := by
    have aux (n : ℕ) : (∑ j ∈ range (n+1), E j * (v j - v (j+1))) =
        (∑ a ∈ Icc 1 n, z a * v a) - E n * v (n+1) := by
      induction n with
      | zero => simp [E]
      | succ n ih =>
        have es : E (n+1) = E n + z (n+1) := sum_Icc_succ_top (by omega : 1 ≤ n+1) z
        rw [sum_range_succ, ih, sum_Icc_succ_top (by omega : 1 ≤ n+1), es]
        ring
    simpa only [hv, mul_zero, sub_zero] using aux N
  let d := fun n : ℕ => w n - w (n+1)
  let D := fun n : ℕ => d n - d (n+1)
  have vanish : ∀ n, N < n → D n = 0 := by
    intro n hn
    simp [D, d, hw n hn, hw (n+1) (by omega), hw (n+1+1) (by omega)]
  let F := fun a b => E a * E b * D (a+b)
  have rows : (∑ j ∈ range (N+1), C j * (w j - 2*w (j+1) + w (j+2))) =
      ∑ j ∈ range (N+1), ∑ a ∈ range (N+1), if a ≤ j then F a (j-a) else 0 := by
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have hr : (range (N+1)).filter (fun a => a ≤ j) = range (j+1) := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    rw [← sum_filter, hr]
    unfold C
    rw [sum_mul]
    apply sum_congr rfl
    intro a ha
    have ha' := mem_range.mp ha
    unfold F D d
    rw [show a+(j-a) = j by omega]
    ring
  have square : (∑ j ∈ range (N+1), ∑ a ∈ range (N+1), if a ≤ j then F a (j-a) else 0) =
      ∑ a ∈ range (N+1), ∑ b ∈ range (N+1), F a b := by
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    have ha' := mem_range.mp ha
    have hr : (range (N+1)).filter (fun j => a ≤ j) = Ico a (N+1) := by
      ext i
      simp only [mem_filter, mem_range, mem_Ico]
      tauto
    rw [← sum_filter, hr, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    apply sum_subset (range_mono (Nat.sub_le _ _))
    intro b hb hbn
    simp only [mem_range] at hb hbn
    simp only [F, vanish (a+b) (by omega), mul_zero]
  have first (a : ℕ) : (∑ b ∈ range (N+1), F a b) =
      ∑ b ∈ Icc 1 N, z b * E a * d (a+b) := by
    have aux := abel (fun b => E a * d (a+b)) (by
      simp only [d, hw (a+(N+1)) (by omega), hw (a+(N+1)+1) (by omega), sub_self, mul_zero])
    simp only [mul_assoc] at aux ⊢
    rw [← aux]
    apply sum_congr rfl
    intro b _
    unfold F D
    rw [Nat.add_assoc]
    ring
  have two (b : ℕ) : (∑ a ∈ range (N+1), z b * E a * d (a+b)) =
      ∑ a ∈ Icc 1 N, z a * z b * w (a+b) := by
    have aux := abel (fun a => z b * w (a+b)) (by
      simp only [hw (N+1+b) (by omega), mul_zero])
    simp only [mul_assoc] at aux ⊢
    rw [← aux]
    apply sum_congr rfl
    intro a _
    unfold d
    rw [show a+1+b = a+b+1 by omega]
    ring
  rw [rows, square]
  simp_rw [first]
  rw [sum_comm]
  simp_rw [two]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  apply sum_subset (Icc_subset_Icc le_rfl (Nat.sub_le _ _))
  intro b hb hnb
  simp only [mem_Icc] at hb hnb
  rw [hw (a+b) (by omega), mul_zero]
