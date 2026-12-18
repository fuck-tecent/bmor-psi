import Mathlib

open Finset

theorem Conjectures.TriangleLogSaving.D05a : (∃ C : ℝ, 0 < C ∧
  ∀ (x C1 C2 : ℝ) (Fend Iblock : ℕ → ℝ),
    4 ≤ x → 0 ≤ C1 → 0 ≤ C2 →
    let L : ℕ := ⌊Real.logb 2 (2 * x ^ 2)⌋₊
    (∀ m : ℕ, m ≤ L → 0 ≤ Fend m ∧ 0 ≤ Iblock m) →
    (∀ m : ℕ, m ≤ L → (2 : ℝ) ^ m < Real.exp (Real.rpow (Real.log x) (2 / 3 : ℝ)) →
      Fend m ≤ C1 * ((m + 1 : ℕ) : ℝ) ^ 2 ∧ Iblock m ≤ C1 * ((m + 1 : ℕ) : ℝ) ^ 2) →
    (∀ m : ℕ, m ≤ L → x ≤ (2 : ℝ) ^ m →
      Fend m ≤ C2 * Real.log x ∧ Iblock m ≤ C2 * Real.log x) →
    (∑ m ∈ (Finset.range (L + 1)).filter
        (fun m : ℕ => (2 : ℝ) ^ m < Real.exp (Real.rpow (Real.log x) (2 / 3 : ℝ)) ∨
                      x ≤ (2 : ℝ) ^ m),
      (Fend m + Iblock m))
      ≤ C * (C1 + C2) * (Real.log x) ^ 2) := by
  refine ⟨54, by norm_num, ?_⟩
  intro x A B F I hx ha hb L _ hlo hhi
  let t := Real.log x
  let r := t^(2/3:ℝ)
  have ht : 1 ≤ t := by
    unfold t
    linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num : (0:ℝ) < 3) (by linarith : 3 ≤ x)]
  have tp : 0 < t := by linarith
  have hr : 1 ≤ r := Real.one_le_rpow ht (by norm_num)
  have rp : 0 < r := by linarith
  have he : r^3 = t^2 := by
    unfold r
    rw [← Real.rpow_mul_natCast tp.le]
    norm_num
  have h2 : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2' : 0 < Real.log 2 := by linarith
  have hl : (L:ℝ)+1 ≤ 6*t := by
    unfold L Real.logb
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
    change ↑⌊(Real.log 2 + 2 * t) / Real.log 2⌋₊ + (1:ℝ) ≤ _
    apply (add_le_add (Nat.floor_le (by positivity)) le_rfl).trans
    rw [← le_sub_iff_add_le, div_le_iff₀ h2']
    nlinarith
  let S := (range (L+1)).filter
      (fun m : ℕ => (2:ℝ)^m < Real.exp r ∨ x ≤ (2:ℝ)^m)
  let J := ⌊3*r⌋₊
  have hc : ((S.filter (fun m => m < J)).card:ℝ) ≤ 3*r := by
    apply le_trans _ (Nat.floor_le (by positivity))
    have he' : S.filter (fun m => m < J) ⊆ range J :=
      fun _ h => mem_range.mpr (mem_filter.mp h).2
    exact_mod_cast (card_le_card he').trans_eq (card_range J)
  have hs : (S.card:ℝ) ≤ 6*t := by
    have he' : S ⊆ range (L+1) := filter_subset _ _
    apply le_trans _ hl
    exact_mod_cast (card_le_card he').trans_eq (card_range (L+1))
  let K := 2 * A * (3*r)^2
  have kp : 0 ≤ K := by unfold K; positivity
  have hw (m : ℕ) (hm : m ∈ S) :
      F m + I m ≤ (if m < J then K else 0) + 2 * B * t := by
    obtain ⟨hm', hh⟩ := mem_filter.mp hm
    have hm'' := Nat.le_of_lt_succ (mem_range.mp hm')
    rcases hh with h|h
    · have hg := Real.log_lt_log (by positivity) h
      rw [Real.log_pow, Real.log_exp] at hg
      have hi : ((m+1:ℕ):ℝ) ≤ 3*r := by
        rw [Nat.cast_add_one]
        nlinarith [show 0 ≤ (m:ℝ) by positivity]
      rw [ite_eq_left (show m < J from Nat.le_floor hi)]
      have hu := add_le_add (hlo m hm'' h).1 (hlo m hm'' h).2
      apply hu.trans
      apply le_add_of_le_of_nonneg _ (by positivity)
      unfold K
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 2) ha]
    · apply le_add_of_nonneg_of_le (by split <;> positivity)
      unfold t
      linarith [(hhi m hm'' h).1, (hhi m hm'' h).2]
  apply (sum_le_sum hw).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_right hc kp)
    (mul_le_mul_of_nonneg_right hs (by positivity))).trans
  unfold K
  change _ ≤ 54 * (A+B) * t^2
  linarith [congrArg (fun y => A*y) he, mul_nonneg hb (sq_nonneg t)]
