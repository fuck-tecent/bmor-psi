import Mathlib

theorem Conjectures.EhMomentFrontier.EhTailRecovery : (by
  classical
  exact ∀ (s : Finset ℕ) (f : ℕ → ℝ) (M : ℝ), 0 < M →
    (∀ u : ℝ, 0 < u → u * ((s.filter (fun i => u ≤ f i)).card : ℝ) ≤ M) → ∀ k : ℕ, s.card ≤ 2^k →
    (∑ i ∈ s, f i) ≤ (1+(k:ℝ))*M) := by
  intro s f M hM htail k hk
  let t := fun j : ℕ => M / (2:ℝ)^j
  have tp (j : ℕ) : 0 < t j := by unfold t; positivity
  have h (j : ℕ) : (∑ i ∈ s, max 0 (f i - t j)) ≤ (j:ℝ)*M := by
    induction j with
    | zero =>
      have hi (i : ℕ) (hi : i ∈ s) : f i ≤ M := by
        by_contra! ht
        have hp := hM.trans ht
        have hc : (1:ℝ) ≤ ((s.filter (fun x => f i ≤ f x)).card : ℝ) := by
          have hm : i ∈ s.filter (fun x => f i ≤ f x) := Finset.mem_filter.mpr ⟨hi,le_rfl⟩
          exact_mod_cast (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨i,hm⟩))
        exact (not_le.mpr ht) ((le_mul_of_one_le_right hp.le hc).trans (htail _ hp))
      rw [Nat.cast_zero, zero_mul]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro i hh
      simpa [t] using max_eq_left (sub_nonpos.mpr (hi i hh))
    | succ j ih =>
      have hstep : t j = 2 * t (j+1) := by unfold t; rw [pow_succ]; field_simp
      rw [Nat.cast_succ, add_mul, one_mul]
      refine le_trans ?_ (add_le_add ih (htail _ (tp (j+1))))
      rw [mul_comm (t (j+1)), ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      have hp := tp (j+1)
      split_ifs <;> simp only [max_def] <;> split_ifs <;> linarith
  have hc : (∑ _i ∈ s, t k) ≤ M := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hkr : (s.card : ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hk
    refine (mul_le_mul_of_nonneg_right hkr (tp k).le).trans ?_
    unfold t
    exact le_of_eq (by field_simp)
  rw [add_mul,one_mul]
  refine le_trans ?_ (add_le_add hc (h k))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  linarith [le_max_right (0:ℝ) (f i-t k)]
