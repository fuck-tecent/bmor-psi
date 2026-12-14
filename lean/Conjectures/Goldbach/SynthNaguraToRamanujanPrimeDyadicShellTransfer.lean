import Mathlib

theorem Conjectures.Goldbach.SynthNaguraToRamanujanPrimeDyadicShellTransfer : (letI := Classical.propDecidable;
(((6 : ℝ) / 5) ^ 3 < 2 ∧ 2 < ((6 : ℝ) / 5) ^ 4) ∧ (∀ (pi_fn : ℝ → ℝ) (δ x₀ x : ℝ) (k : ℕ), 0 < δ → 0 < x₀ → 1 ≤ k → (1 + δ) ^ k ≤ 2 → 2 * x₀ ≤ x → Monotone pi_fn → (∀ y : ℝ, x₀ ≤ y → 1 ≤ pi_fn ((1 + δ) * y) - pi_fn y) → (k : ℝ) ≤ pi_fn x - pi_fn (x / 2))) := by
  letI := Classical.propDecidable
  constructor
  · norm_num
  · intro f δ x₀ x k hδ hx₀ hk hrk h2x₀ hmono hstep
    have hr : (0 : ℝ) < 1 + δ := by linarith
    have hx : 0 < x := by linarith
    have hr1 : (1 : ℝ) ≤ 1 + δ := by linarith
    have key : ∀ j : ℕ, (1 + δ) ^ j ≤ 2 → (j : ℝ) ≤ f x - f (x / (1 + δ) ^ j) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hj' : (1 + δ) ^ j ≤ 2 := by
          have hle : (1 + δ) ^ j ≤ (1 + δ) ^ (j + 1) := pow_le_pow_right₀ hr1 (Nat.le_succ j)
          linarith
        have ihj := ih hj'
        have hy : x₀ ≤ x / (1 + δ) ^ (j + 1) := by
          have hle : x / 2 ≤ x / (1 + δ) ^ (j + 1) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            nlinarith
          linarith
        have hstepy := hstep (x / (1 + δ) ^ (j + 1)) hy
        have heq : (1 + δ) * (x / (1 + δ) ^ (j + 1)) = x / (1 + δ) ^ j := by
          field_simp
          ring
        rw [heq] at hstepy
        have hcomb : (j : ℝ) + 1 ≤ f x - f (x / (1 + δ) ^ (j + 1)) := by linarith
        simpa [Nat.cast_succ] using hcomb
    have hkey := key k hrk
    have hge : x / 2 ≤ x / (1 + δ) ^ k := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have hmono2 : f (x / 2) ≤ f (x / (1 + δ) ^ k) := hmono hge
    linarith
