import Mathlib

theorem Conjectures.Goldbach.FixedEvenLocalFactorGoodTuples : (by
  classical
  exact ∀ (s : Finset ℕ) (A G : ℕ → ℝ) (C e B : ℝ) (r : ℕ),
    s.Nonempty → 0 < C → 0 < e → e < 1 →
    (∀ i ∈ s, 0 ≤ A i ∧ A i ≤ C * G i) →
    (∑ i ∈ s, |G i - 1|) / (s.card : ℝ) ≤ e →
    B ≤ (∑ i ∈ s, A i) / (s.card : ℝ) →
    let bad := s.filter (fun i => Real.sqrt e < |G i - 1|)
    let high := s.filter (fun i => |G i - 1| ≤ Real.sqrt e ∧ (1.3333347 : ℝ)^r * G i < A i)
    (∑ i ∈ bad, A i) / (s.card : ℝ) ≤ C * (Real.sqrt e + e) ∧
    (B - C * (Real.sqrt e + e) - (1.3333347 : ℝ)^r * (1 + Real.sqrt e)) /
      (C * (1 + Real.sqrt e)) ≤ (high.card : ℝ) / (s.card : ℝ)) := by
  classical
  intro s A G C e B r hs hc he _ ha hg hb bad high
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have ht := Real.sqrt_pos.2 he
  have hd := (div_le_iff₀ hn).1 hg
  have hbad : (∑ i ∈ bad, A i) / (s.card : ℝ) ≤ C * (Real.sqrt e + e) := by
    apply (div_le_iff₀ hn).2
    apply le_of_mul_le_mul_left _ ht
    calc
      _ = ∑ i ∈ s, Real.sqrt e * (if Real.sqrt e < |G i - 1| then A i else 0) := by
        rw [← Finset.mul_sum, ← Finset.sum_filter]
      _ ≤ ∑ i ∈ s, C * (1 + Real.sqrt e) * |G i - 1| := by
        apply Finset.sum_le_sum
        intro i hi
        split
        · rename_i h
          have hh : Real.sqrt e * G i ≤ (1 + Real.sqrt e) * |G i - 1| := by
            nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (G i - 1)) ht.le]
          nlinarith only [mul_le_mul_of_nonneg_left hh hc.le,
            mul_le_mul_of_nonneg_left (ha i hi).2 ht.le]
        · rw [mul_zero]; positivity
      _ ≤ C * (1 + Real.sqrt e) * (e * s.card) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by
        linear_combination -C * (s.card : ℝ) * Real.sq_sqrt he.le
  refine ⟨hbad, ?_⟩
  let q := (1.3333347 : ℝ)^r
  have hq : 0 < q := by unfold q; positivity
  have hsum := calc
    (∑ i ∈ s, A i) ≤ ∑ i ∈ s,
        ((if Real.sqrt e < |G i - 1| then A i else 0) + q * (1 + Real.sqrt e) +
        (if |G i - 1| ≤ Real.sqrt e ∧ q * G i < A i then C * (1 + Real.sqrt e) else 0)) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases h : |G i - 1| ≤ Real.sqrt e
      · have hu : G i ≤ 1 + Real.sqrt e := by linarith [le_abs_self (G i - 1)]
        rw [if_neg (not_lt.mpr h), zero_add]
        split
        · exact le_add_of_nonneg_of_le (by positivity)
            ((ha i hi).2.trans (mul_le_mul_of_nonneg_left hu hc.le))
        · rename_i hnot
          rw [add_zero]
          exact (le_of_not_gt (fun t => hnot ⟨h, t⟩)).trans
            (mul_le_mul_of_nonneg_left hu hq.le)
      · rw [if_pos (lt_of_not_ge h), if_neg (fun t => h t.1), add_zero]
        exact le_add_of_nonneg_right (by positivity)
    _ = (∑ i ∈ bad, A i) + (s.card : ℝ) * (q * (1 + Real.sqrt e)) +
          (high.card : ℝ) * (C * (1 + Real.sqrt e)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
        ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  apply (div_le_div_iff₀ (by positivity : 0 < C * (1 + Real.sqrt e)) hn).2
  unfold q at hsum
  linarith only [hsum, (le_div_iff₀ hn).1 hb, (div_le_iff₀ hn).1 hbad]
