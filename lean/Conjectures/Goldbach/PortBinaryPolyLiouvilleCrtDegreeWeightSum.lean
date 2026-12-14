import Mathlib

theorem Conjectures.Goldbach.PortBinaryPolyLiouvilleCrtDegreeWeightSum : (by
  classical
  exact
    ∀ L B : ℕ, ∃ A > (0 : ℝ), ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ((k + B + 1 : ℕ) : ℝ) ^ L *
        ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k ≤ A) := by
  intro L B
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (L + 1) * (1 / 2 : ℝ) ^ n) := by
    exact summable_pow_mul_geometric_of_norm_lt_one (L + 1)
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have hshift : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (L + 1) * (1 / 2 : ℝ) ^ n) := by
    have h1 := (summable_nat_add_iff
      (f := fun n : ℕ => (n : ℝ) ^ (L + 1) * (1 / 2 : ℝ) ^ n) 1).mpr hbase
    have h2 := h1.mul_left 2
    convert h2 using 1
    ext n
    push_cast
    rw [pow_succ]
    ring
  let A : ℝ := max 1 ((B + 1 : ℕ) ^ L *
    ∑' n : ℕ, ((n : ℝ) + 1) ^ (L + 1) * (1 / 2 : ℝ) ^ n)
  refine ⟨A, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun N => ?_⟩
  have hterm : ∀ k : ℕ,
      ((k + B + 1 : ℕ) : ℝ) ^ L * ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k ≤
        (B + 1 : ℕ) ^ L *
          (((k : ℝ) + 1) ^ (L + 1) * (1 / 2 : ℝ) ^ k) := by
    intro k
    have hle_nat : k + B + 1 ≤ (B + 1) * (k + 1) := by
      have h : (B + 1) * (k + 1) = k + B + 1 + B * k := by ring
      omega
    have hle : ((k + B + 1 : ℕ) : ℝ) ≤ ((B + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      have h : ((k + B + 1 : ℕ) : ℝ) ≤ (((B + 1) * (k + 1) : ℕ) : ℝ) :=
        (Nat.cast_le (α := ℝ)).mpr hle_nat
      push_cast at h ⊢
      linarith
    have hpow : ((k + B + 1 : ℕ) : ℝ) ^ L ≤
        (((B + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) ^ L :=
      pow_le_pow_left₀ (by positivity) hle L
    have hk1 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    have hr : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    calc
      ((k + B + 1 : ℕ) : ℝ) ^ L * ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k
          ≤ ((((B + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) ^ L * ((k + 1 : ℕ) : ℝ)) *
              (1 / 2 : ℝ) ^ k := by
            gcongr
      _ = (B + 1 : ℕ) ^ L * ((((k : ℝ) + 1) ^ (L + 1)) * (1 / 2 : ℝ) ^ k) := by
            push_cast
            rw [mul_pow, pow_succ]
            ring
  have hbound : ∑ k ∈ Finset.range N,
      ((k + B + 1 : ℕ) : ℝ) ^ L * ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k ≤
      ∑ k ∈ Finset.range N,
        (B + 1 : ℕ) ^ L * (((k : ℝ) + 1) ^ (L + 1) * (1 / 2 : ℝ) ^ k) :=
    Finset.sum_le_sum fun k _ => hterm k
  have hsummable : Summable (fun k : ℕ =>
      (B + 1 : ℕ) ^ L * (((k : ℝ) + 1) ^ (L + 1) * (1 / 2 : ℝ) ^ k)) :=
    hshift.mul_left _
  have htsum : ∑ k ∈ Finset.range N,
      (B + 1 : ℕ) ^ L * (((k : ℝ) + 1) ^ (L + 1) * (1 / 2 : ℝ) ^ k) ≤
      (B + 1 : ℕ) ^ L *
        ∑' n : ℕ, ((n : ℝ) + 1) ^ (L + 1) * (1 / 2 : ℝ) ^ n := by
    have h := hsummable.sum_le_tsum (Finset.range N) (fun k _ => by positivity)
    rwa [tsum_mul_left] at h
  exact hbound.trans (htsum.trans (le_max_right _ _))
