import Mathlib

theorem Conjectures.PrimeCertificateComplexity.ChainCostSums : (by
  classical
  exact
    ∀ (n b k : ℕ) (s : ℕ → ℕ), 0 < k → s 0 ≤ b →
     ((∀ i < n, s (i+1) < s i) →
       n ≤ b ∧ (Finset.range (n+1)).sum (fun i => (s i)^k) ≤ (b+1)*b^k) ∧
     ((∀ i < n, 10 * s (i+1) ≤ 9 * s i) →
       (Finset.range (n+1)).sum s ≤ 10*b ∧
       (Finset.range (n+1)).sum (fun i => (s i)^k) ≤ 10*b^k)) := by
  classical
  intro n b k s hk hb
  constructor
  · intro hstep
    have hbound : ∀ i ≤ n, s i + i ≤ b := by
      intro i
      induction i with
      | zero =>
        intro _
        simpa using hb
      | succ i ih =>
        intro hi
        have hprev := ih (Nat.le_of_succ_le hi)
        have hdrop := hstep i (Nat.lt_of_succ_le hi)
        omega
    have hn : n ≤ b := by
      have h := hbound n le_rfl
      omega
    refine ⟨hn, ?_⟩
    calc
      (Finset.range (n + 1)).sum (fun i => s i ^ k) ≤
          (Finset.range (n + 1)).sum (fun _ => b ^ k) := by
        apply Finset.sum_le_sum
        intro i hi
        have h := hbound i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        exact Nat.pow_le_pow_left (by omega) k
      _ = (n + 1) * b ^ k := by simp
      _ ≤ (b + 1) * b ^ k := Nat.mul_le_mul_right _ (Nat.succ_le_succ hn)
  · intro hstep
    have hbudget : ∀ i ≤ n, (∑ j ∈ Finset.range (i + 1), s j) + 9 * s i ≤ 10 * b := by
      intro i
      induction i with
      | zero =>
        intro _
        change (∑ j ∈ Finset.range 1, s j) + 9 * s 0 ≤ 10 * b
        rw [Finset.sum_range_one]
        omega
      | succ i ih =>
        intro hi
        have hprev := ih (Nat.le_of_succ_le hi)
        have hdrop := hstep i (Nat.lt_of_succ_le hi)
        rw [Finset.sum_range_succ]
        omega
    have hsum : (Finset.range (n + 1)).sum s ≤ 10 * b := by
      have h := hbudget n le_rfl
      change (Finset.range (n + 1)).sum s + 9 * s n ≤ 10 * b at h
      omega
    have hbound : ∀ i ≤ n, s i ≤ b := by
      intro i
      induction i with
      | zero =>
        intro _
        exact hb
      | succ i ih =>
        intro hi
        have hprev := ih (Nat.le_of_succ_le hi)
        have hdrop := hstep i (Nat.lt_of_succ_le hi)
        omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    refine ⟨hsum, ?_⟩
    calc
      (Finset.range (n + 1)).sum (fun i => s i ^ (k + 1)) ≤
          (Finset.range (n + 1)).sum (fun i => s i * b ^ k) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [pow_succ, mul_comm (s i ^ k) (s i)]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (hbound i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) k)
      _ = ((Finset.range (n + 1)).sum s) * b ^ k := by rw [Finset.sum_mul]
      _ ≤ (10 * b) * b ^ k := Nat.mul_le_mul_right _ hsum
      _ = 10 * b ^ (k + 1) := by rw [pow_succ]; ac_rfl
