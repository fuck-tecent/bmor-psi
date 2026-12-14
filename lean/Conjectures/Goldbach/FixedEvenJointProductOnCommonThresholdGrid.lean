import Mathlib
open Finset

theorem Conjectures.Goldbach.FixedEvenJointProductOnCommonThresholdGrid : (by
  classical
  exact ∀ (n M : ℕ) (S : Finset (Fin n)) (x y w : Fin n → ℝ) (h : ℝ),
    0 < h → (∀ i ∈ S, 0 ≤ x i ∧ 0 ≤ y i ∧ 0 ≤ w i ∧ x i * y i ≤ (M : ℝ) * h) →
    let U := ∑ i ∈ S, w i * (x i * y i)
    let V := h * ∑ m ∈ Finset.range M, ∑ i ∈ S.filter
      (fun i => (m : ℝ) * h < x i * y i), w i
    let C := ∑ i ∈ S, w i
    0 ≤ V - U ∧ V - U ≤ h * C) := by
  classical
  intro n M S x y w h hh hs U V C
  have eq : V = ∑ i ∈ S, w i * ((⌈x i * y i / h⌉₊ : ℝ) * h) := by
    unfold V
    simp only [sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hu := (hs i hi).2.2.2
    have hc : ⌈x i * y i / h⌉₊ ≤ M := Nat.ceil_le.mpr ((div_le_iff₀ hh).mpr hu)
    have e : ((range M).filter fun m : ℕ => (m:ℝ)*h < x i*y i) = range ⌈x i*y i/h⌉₊ := by
      ext m
      simp only [mem_filter,mem_range, ← lt_div_iff₀ hh, ← Nat.lt_ceil]
      exact and_iff_right_of_imp fun ht => lt_of_lt_of_le ht hc
    rw [← sum_filter,e,sum_const, card_range,nsmul_eq_mul]
    ring
  rw [eq]
  unfold U C
  rw [← sum_sub_distrib, mul_sum]
  constructor
  · refine sum_nonneg fun i hi => sub_nonneg.mpr ?_
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hh).mp (Nat.le_ceil _)) (hs i hi).2.2.1
  · refine sum_le_sum fun i hi => ?_
    obtain ⟨hx,hy,hw,_⟩ := hs i hi
    have hc := Nat.ceil_lt_add_one (show 0 ≤ x i * y i / h from div_nonneg (mul_nonneg hx hy) hh.le)
    have hu := mul_le_mul_of_nonneg_right hc.le hh.le
    rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hu
    nlinarith only [mul_le_mul_of_nonneg_left hu hw]
