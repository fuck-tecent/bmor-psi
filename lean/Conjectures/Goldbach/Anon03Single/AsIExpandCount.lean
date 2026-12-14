import Conjectures.Goldbach.Anon03Single.AsIExpandDefs
import Conjectures.Goldbach.Anon03Single.AsITau

open Finset
open scoped Classical
namespace ASingle.TI

/- In a positive fibre each of the three coordinates divides the index.
   No coprimality among the three divisors is required for the estimate. -/
private lemma triple_count (A B : Finset ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ s ∈ A, ∑ d₁ ∈ B, ∑ d₂ ∈ B,
      if s*d₁*d₂ ∣ n then 2 * (n.divisors.card:ℝ) else 0) ≤
        2 * (n.divisors.card:ℝ)^4 := by
  let U := A ×ˢ B ×ˢ B
  let P := fun i : ℕ × ℕ × ℕ => i.1 * i.2.1 * i.2.2 ∣ n
  have hsub : U.filter P ⊆ n.divisors ×ˢ n.divisors ×ˢ n.divisors := by
    intro i hi
    have h : i.1 * i.2.1 * i.2.2 ∣ n := (mem_filter.mp hi).2
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    simp only [mem_product, Nat.mem_divisors, hn0, ne_eq, not_false_eq_true, and_true]
    exact ⟨dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) h,
      dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) h,
      dvd_trans (dvd_mul_left _ _) h⟩
  calc
    _ = ∑ i ∈ U.filter P, 2 * (n.divisors.card:ℝ) := by
      simp only [U, P, sum_filter, sum_product]
    _ ≤ ((n.divisors ×ˢ n.divisors ×ˢ n.divisors).card:ℝ) * (2 * n.divisors.card) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (by positivity)
    _ = _ := by
      rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul]
      ring

theorem expand_count {z S W h X : ℕ} (hX : 1 ≤ X) :
    (∑ n ∈ Icc 1 (X-1), ∑ s ∈ smooth z S h, ∑ d₁ ∈ rough z W h, ∑ d₂ ∈ rough z W h,
      if s*d₁*d₂ ∣ n then (if n ≤ S*W ∨ n ∈ tailSet z S X then 2*(n.divisors.card:ℝ)
        else 0) else 0)^2 ≤
      10 * (((S*W : ℕ):ℝ) + ((tailSet z S X).card:ℝ)) * (X:ℝ) * Lg X ^ 256 := by
  let T := (Icc 1 (X-1)).filter (fun n => n ≤ S*W ∨ n ∈ tailSet z S X)
  have hsub : T ⊆ Icc 1 (S*W) ∪ tailSet z S X := by
    intro n hn
    obtain ⟨hn, he⟩ := mem_filter.mp hn
    exact mem_union.mpr (he.imp_left fun h => mem_Icc.mpr ⟨(mem_Icc.mp hn).1, h⟩)
  have hc : (T.card:ℝ) ≤ ((S*W : ℕ):ℝ) + (tailSet z S X).card := by
    have hcd := (card_le_card hsub).trans (card_union_le _ _)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcd
    exact_mod_cast hcd
  have hm : (∑ n ∈ T, (n.divisors.card:ℝ)^8) ≤ (X:ℝ) * Lg X ^ 256 := by
    have hT : T ⊆ Icc 1 X :=
      (filter_subset _ _).trans (Icc_subset_Icc_right (Nat.sub_le _ _))
    exact (sum_le_sum_of_subset_of_nonneg hT fun _ _ _ => by positivity).trans (tau_sum 8 hX)
  calc
    _ ≤ (∑ n ∈ T, 2 * (n.divisors.card:ℝ)^4)^2 := by
      refine pow_le_pow_left₀ (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity) ?_ _
      unfold T
      rw [sum_filter]
      refine sum_le_sum fun n hn => ?_
      by_cases he : n ≤ S*W ∨ n ∈ tailSet z S X
      · simp only [ite_eq_left he]
        exact triple_count _ _ (mem_Icc.mp hn).1
      · simp [he]
    _ ≤ (T.card:ℝ) * ∑ n ∈ T, (2 * (n.divisors.card:ℝ)^4)^2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ (((S*W : ℕ):ℝ) + (tailSet z S X).card) * (10 * ((X:ℝ) * Lg X ^ 256)) := by
      simp only [mul_pow, ← pow_mul, ← mul_sum]
      exact mul_le_mul hc (mul_le_mul (by norm_num) hm
        (sum_nonneg fun _ _ => by positivity) (by norm_num))
        (by positivity) (by positivity)
    _ = _ := by ring

end ASingle.TI
