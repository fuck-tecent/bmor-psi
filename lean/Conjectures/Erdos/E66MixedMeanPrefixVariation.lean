import Mathlib

theorem Conjectures.Erdos.E66MixedMeanPrefixVariation : (by
  classical
  exact ∀ (T : ℕ) (P W : ℕ → ℝ) (b v : ℤ → ℝ) (D E : ℝ),
    0 ≤ D → 0 ≤ E →
    (∀ x : ℕ, x ≤ T → |∑ a ∈ Finset.range x, (P a - W a)| ≤ D) →
    (∀ y, |b y - v y| ≤ E) →
    ∀ n : ℤ,
      let V := ∑ a ∈ Finset.range T,
        |v (n - (a : ℤ)) - (if a + 1 < T then v (n - (a : ℤ) - 1) else 0)|
      |∑ a ∈ Finset.range T, (P a * b (n - (a : ℤ)) - W a * v (n - (a : ℤ)))| ≤
        E * (∑ a ∈ Finset.range T, |P a|) + D * V) := by
  intro T P W b v D E _ _ hp hb n
  let S (a : ℕ) := ∑ i ∈ Finset.range a, (P i - W i)
  let F (a : ℕ) := S a * (if a < T then v (n - (a : ℤ)) else 0)
  let d (a : ℕ) := v (n - (a : ℤ)) -
    (if a + 1 < T then v (n - (a : ℤ) - 1) else 0)
  let e (a : ℕ) := P a * (b (n - (a : ℤ)) - v (n - (a : ℤ)))
  have htel : (∑ a ∈ Finset.range T, (F (a + 1) - F a)) = 0 := by
    rw [Finset.sum_range_sub]
    simp [F, S]
  have heq : (∑ a ∈ Finset.range T,
      (P a * b (n - (a : ℤ)) - W a * v (n - (a : ℤ)))) =
      ∑ a ∈ Finset.range T, (e a + S (a + 1) * d a) := by
    refine Eq.trans ?_ ((congrArg (fun x : ℝ =>
      (∑ a ∈ Finset.range T, (e a + S (a + 1) * d a)) + x) htel).trans
        (add_zero _))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro a ha
    have hat := Finset.mem_range.mp ha
    have hs : S (a + 1) = S a + (P a - W a) := Finset.sum_range_succ _ _
    have hc : n - ((a + 1 : ℕ) : ℤ) = n - (a : ℤ) - 1 := by omega
    dsimp only [F, d, e]
    rw [ite_eq_left hat, hc, hs]
    ring
  change _ ≤ E * (∑ a ∈ Finset.range T, |P a|) + D * (∑ a ∈ Finset.range T, |d a|)
  rw [heq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro a ha
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · dsimp only [e]
    rw [abs_mul, mul_comm E]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hp (a + 1) (Finset.mem_range.mp ha)) (abs_nonneg _)
