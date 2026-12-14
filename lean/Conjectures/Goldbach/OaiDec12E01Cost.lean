import Mathlib

-- OpenAI/math, Apache-2.0, revision 0a7d702ba7
-- BoundedSolution.lean, cost. Independent proof for the 4.36.0 port.
namespace Conjectures.Goldbach.OaiDec12E01Cost_aux

theorem exponent_bound {n q : ℕ} (h : n ≤ q) : n + n + 1 ≤ (q + 2)^4 := by
  calc
    _ ≤ (q + 2)^2 := by nlinarith
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

end Conjectures.Goldbach.OaiDec12E01Cost_aux

theorem Conjectures.Goldbach.OaiDec12E01Cost : (by
  classical
  exact
    let allowance := fun (q : ℕ) (H : ℝ) => (2 + q + H) ^ ((q + 2)^4)
    ∀ {n q : ℕ} (le : n ≤ q) {H : ℝ} (h : 0 ≤ H), let b := n.factorial * (⌊H⌋₊ + 1) ^ n
        (b : ℝ) ≤ allowance q H ∧ ((n * (1 * b) : ℕ) : ℝ) ≤ allowance q H) := by
  intro allowance n q le H h b
  let R : ℝ := 2 + q + H
  have hq : (n : ℝ) ≤ q := by exact_mod_cast le
  have hn : (n : ℝ) ≤ R := by unfold R; linarith
  have hr : 1 ≤ R := by unfold R; linarith
  have hf : (n.factorial : ℝ) ≤ R ^ n := by
    calc
      _ ≤ (n : ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hn n
  have ht : (⌊H⌋₊ : ℝ) + 1 ≤ R := by unfold R; linarith [Nat.floor_le h]
  have hb : (b : ℝ) ≤ R ^ (n + n) := by
    unfold b
    push_cast
    rw [pow_add]
    exact mul_le_mul hf (pow_le_pow_left₀ (by positivity) ht n) (by positivity)
      (pow_nonneg (by linarith) _)
  have ha : R ^ (n + n + 1) ≤ allowance q H :=
    pow_le_pow_right₀ hr (Conjectures.Goldbach.OaiDec12E01Cost_aux.exponent_bound le)
  refine ⟨hb.trans ((pow_le_pow_right₀ hr (Nat.le_succ _)).trans ha), ?_⟩
  refine le_trans ?_ ha
  rw [one_mul, Nat.cast_mul, pow_succ, mul_comm (n : ℝ)]
  exact mul_le_mul hb hn (by positivity) (pow_nonneg (by linarith) _)
