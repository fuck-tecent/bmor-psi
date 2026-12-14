import Mathlib

theorem Conjectures.Goldbach.BealBoxBridge : (by
  classical
  exact
    ∀ T : ℕ, (∀ x y z a b c : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → ¬ (∃ p : ℕ, Nat.Prime p ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z) → z^c ≤ T) →
    let M := max 3 T
    (∀ x y z a b c : ℕ, x ≤ M → y ≤ M → z ≤ M → a ≤ M → b ≤ M → c ≤ M → 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → (∃ p : ℕ, Nat.Prime p ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z)) → ∀ x y z a b c : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → (∃ p : ℕ, Nat.Prime p ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z)) := by
  intro T height M box x y z a b c hx hy hz ha hb hc eq
  by_contra primitive
  have bound : z^c ≤ M :=
    (height x y z a b c hx hy hz ha hb hc eq primitive).trans (le_max_right _ _)
  have reduce (u n : ℕ) (hu : 0 < u) (hn : 3 ≤ n) (h : u^n ≤ M) :
      u ≤ M ∧ ∃ k : ℕ, k ≤ M ∧ 3 ≤ k ∧ u^k = u^n := by
    refine ⟨(Nat.le_self_pow (by omega : n ≠ 0) u).trans h, ?_⟩
    by_cases e : u = 1
    · exact ⟨3, le_max_left _ _, le_rfl, by simp [e]⟩
    · exact ⟨n, (Nat.lt_pow_self (by omega : 1 < u)).le.trans h, hn, rfl⟩
  obtain ⟨bx, i, bi, hi, ei⟩ := reduce x a hx ha (by omega)
  obtain ⟨byy, j, bj, hj, ej⟩ := reduce y b hy hb (by omega)
  obtain ⟨bz, k, bk, hk, ek⟩ := reduce z c hz hc bound
  exact primitive (box x y z i j k bx byy bz bi bj bk hx hy hz hi hj hk
    (by rw [ei, ej, ek, eq]))
