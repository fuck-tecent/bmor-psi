import Mathlib

-- Independent proof of the OnePlusOne result in Visio-Vanitas/buchstab-switching
-- at a477ae933c0384b8a8318d1736e60fd07f865898.
theorem Conjectures.Goldbach.PortLinnikFiniteShortIntervalBase : (by
  classical
  exact
    let goldbach : ℕ → Prop := fun N =>
        Even N ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q
    let empirical : Prop :=
      ∀ N : ℕ, 4 ≤ N → N ≤ 4 * 10 ^ 18 → Even N → goldbach N
    show Prop from empirical →
      ∀ (C X : ℝ), 2 ≤ C → 4 ≤ X → X < ((4 * 10 ^ 18 : ℕ) : ℝ) →
      ∃ N : ℕ, X ≤ (N : ℝ) ∧ (N : ℝ) ≤ X + C * (Real.log X) ^ 2 ∧ goldbach N) := by
  intro goldbach empirical _ emp C X hc hx hu
  let m := ⌈X / 2⌉₊
  have hlo : X ≤ (↑(m + m) : ℝ) := by
    rw [Nat.cast_add]
    linarith only [show X / 2 ≤ (m : ℝ) from Nat.le_ceil _]
  have hhi : (↑(m + m) : ℝ) ≤ X + 2 := by
    rw [Nat.cast_add]
    have h : (m : ℝ) < X / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith only [h]
  have hm : m ≤ 2 * 10 ^ 18 := by
    apply Nat.ceil_le.mpr
    push_cast at hu ⊢
    linarith only [hu]
  have hl : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith only [hx, Real.exp_one_lt_d9]
  have hc' := mul_le_mul hc (one_le_pow₀ hl (n := 2)) zero_le_one
    (by linarith : (0 : ℝ) ≤ C)
  refine ⟨m+m, hlo, by linarith only [hhi, hc'], emp _ ?_ (by omega) ⟨m,rfl⟩⟩
  exact_mod_cast (show (4 : ℝ) ≤ ↑(m+m) from hx.trans hlo)
