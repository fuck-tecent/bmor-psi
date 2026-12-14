import Mathlib

open Finset
noncomputable section
namespace FirstUnion.Seventeen

-- Telescoping as in Ogp14FirstUnion13.Part4Sieve, but applied to blocks of six.
private lemma block_sum (y : ℕ) (hy : 499 ≤ y) :
    (∑ k ∈ Ioc 499 y, 1 / ((k : ℝ) * (k - 1 : ℝ))) = 1 / 499 - 1 / y := by
  induction y, hy using Nat.le_induction with
  | base => simp
  | succ y hy ih =>
    rw [sum_Ioc_succ_top hy, ih]
    have h : 0 < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring

private lemma class_sum (y r : ℕ) (S : Finset ℕ)
    (h : ∀ n ∈ S, 3001 < n ∧ n ≤ y ∧ n % 6 = r) :
    (∑ n ∈ S, 1 / ((n : ℝ) * (n - 1 : ℝ))) ≤ 1 / 36 * (1 / 499) := by
  let f (k : ℕ) := 1 / ((k : ℝ) * (k - 1 : ℝ))
  have hi : Set.InjOn (fun n : ℕ => n / 6) S := by
    intro n hn m hm he
    have hn' := h n hn
    have hm' := h m hm
    change n / 6 = m / 6 at he
    omega
  have hsub : S.image (fun n => n / 6) ⊆ Ioc 499 (max 499 y) := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    have hn' := h n hn
    exact mem_Ioc.mpr (by omega)
  calc
    _ ≤ ∑ n ∈ S, 1 / 36 * f (n / 6) := by
      refine sum_le_sum fun n hn => ?_
      let k := n / 6
      have hn' := h n hn
      have hk : 500 ≤ (k : ℝ) := by exact_mod_cast (show 500 ≤ k by dsimp [k]; omega)
      have hl : 6 * (k : ℝ) ≤ n := by exact_mod_cast (show 6 * k ≤ n by dsimp [k]; omega)
      change _ ≤ 1 / 36 * (1 / ((k : ℝ) * (k - 1 : ℝ)))
      rw [one_div_mul_one_div]
      apply one_div_le_one_div_of_le
      · have : 0 < (k : ℝ) - 1 := by linarith
        positivity
      calc
        (36 : ℝ) * (k * ((k : ℝ) - 1)) = (6 * (k : ℝ)) * (6 * k - 6) := by ring
        _ ≤ _ := mul_le_mul hl (by linarith) (by linarith) (by positivity)
    _ = 1 / 36 * ∑ k ∈ S.image (fun n => n / 6), f k := by
      rw [sum_image hi, mul_sum]
    _ ≤ 1 / 36 * ∑ k ∈ Ioc 499 (max 499 y), f k := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub ?_) (by norm_num)
      intro k hk _
      have hl : (499 : ℝ) < k := by exact_mod_cast (mem_Ioc.mp hk).1
      have : 0 < (k : ℝ) - 1 := by linarith
      unfold f
      positivity
    _ ≤ _ := by
      unfold f
      rw [block_sum _ (le_max_left _ _)]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num)

theorem thin_series (y : ℕ) :
    (∑ n ∈ (Ioc 3001 y).filter Nat.Prime, 1 / ((n : ℝ) * (n - 1 : ℝ))) ≤ 1 / 8900 := by
  rw [← sum_filter_add_sum_filter_not _ (fun n : ℕ => n % 6 = 1)]
  refine (add_le_add (class_sum y 1 _ ?_) (class_sum y 5 _ ?_)).trans (by norm_num)
  · intro n hn
    obtain ⟨hm, hr⟩ := mem_filter.mp hn
    obtain ⟨hl, hu⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    exact ⟨hl, hu, hr⟩
  intro n hn
  obtain ⟨hm, hr⟩ := mem_filter.mp hn
  obtain ⟨hm', hp⟩ := mem_filter.mp hm
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hm'
  have h₂ : ¬ 2 ∣ n := by
    intro hd
    have := (Nat.dvd_prime hp).mp hd
    omega
  have h₃ : ¬ 3 ∣ n := by
    intro hd
    have := (Nat.dvd_prime hp).mp hd
    omega
  exact ⟨hl, hu, by omega⟩

end FirstUnion.Seventeen
