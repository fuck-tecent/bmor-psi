import Mathlib

theorem Conjectures.Goldbach.SynthB50EgzIterativeZeroSumPackingFloor : (letI := Classical.propDecidable;
∀ (n L : ℕ),
  2 ≤ n → 2 * n - 1 ≤ L →
  let m : ℕ := (L - (n - 1)) / n;
  (m * n ≤ L) ∧
  (L - m * n ≤ 2 * n - 2) ∧
  ((4 * n - 4 ≤ L) → L ≤ 2 * (m * n))) := by
  intro n L hn hL
  dsimp only
  set m : ℕ := (L - (n - 1)) / n with hm_def
  have hn1 : 1 ≤ n := by omega
  have hnm1 : n - 1 ≤ L := by omega
  have hnpos : 0 < n := by omega
  -- 除法-模等式
  have hdivmod : m * n + (L - (n - 1)) % n = L - (n - 1) := by
    rw [hm_def]
    exact Nat.div_add_mod' (L - (n - 1)) n
  have hmod_lt : (L - (n - 1)) % n < n := Nat.mod_lt _ hnpos
  -- 1) m*n ≤ L
  have h1 : m * n ≤ L := by omega
  -- 2) L - m*n ≤ 2n-2
  have h2 : L - m * n ≤ 2 * n - 2 := by
    -- L = m*n + mod + (n-1)
    have : L = m * n + ((L - (n - 1)) % n) + (n - 1) := by omega
    omega
  refine ⟨h1, h2, ?_⟩
  -- 3) 4n-4 ≤ L → L ≤ 2mn
  intro h4
  -- m*n ≥ 2n-2
  have hmn : 2 * n - 2 ≤ m * n := by
    -- (L-(n-1)) ≥ 3n-3, 所以 m = (L-(n-1))/n ≥ (3n-3)/n ≥ 2 (n≥3) 或 1 (n=2)
    have hLn : 3 * n - 3 ≤ L - (n - 1) := by omega
    -- 用除法单调性
    have hdiv3 : (3 * n - 3) / n ≤ m := by
      rw [hm_def]
      apply Nat.div_le_div_right
      omega
    -- (3n-3)/n ≥ 2n-2 除以 n... 简化：直接分 n=2 和 n≥3
    by_cases hn2 : n = 2
    · subst hn2; omega
    · have hn3 : 3 ≤ n := by omega
      have hdiv_ge : 2 ≤ m := by
        have h2le : 2 ≤ (3 * n - 3) / n := by
          rw [Nat.le_div_iff_mul_le hnpos]
          omega
        omega
      -- 2n-2 ≤ mn ⟺ 2n ≤ mn+2
      rw [Nat.sub_le_iff_le_add]
      have hmul : 2 * n ≤ m * n := by
        calc 2 * n = n * 2 := by ring
          _ ≤ n * m := Nat.mul_le_mul_left n hdiv_ge
          _ = m * n := by ring
      omega
  have hL_decomp : L = m * n + ((L - (n - 1)) % n) + (n - 1) := by omega
  omega
