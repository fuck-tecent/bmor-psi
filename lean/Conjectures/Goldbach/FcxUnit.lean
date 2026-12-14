import Mathlib

theorem Conjectures.Goldbach.FcxUnit : (by
  classical
  exact
    let sol := fun (x a y b z c : ℕ) =>
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c
    (∀ u v i j : ℕ, 2 ≤ u → 2 ≤ v → 2 ≤ i → 2 ≤ j → u^i = v^j + 1 → u = 3 ∧ v = 2 ∧ i = 2 ∧ j = 3) →
    ∀ x a y b z c : ℕ, sol x a y b z c → x = 1 → 7 ≤ a ∧ y = 2 ∧ b = 3 ∧ z = 3 ∧ c = 2) := by
  intro sol cat x a y b z c hs hx
  obtain ⟨_, hy, hz, _, hb, hc, h, _, _, eq⟩ := hs
  subst x
  rw [Nat.one_pow, Nat.add_comm] at eq
  have hz2 : 2 ≤ z := by
    apply Classical.byContradiction
    intro hbad
    have e : z = 1 := by omega
    rw [e, Nat.one_pow] at eq
    have hp : 0 < y^b := Nat.pow_pos hy
    omega
  have hy2 : 2 ≤ y := by
    apply Classical.byContradiction
    intro hbad
    have e : y = 1 := by omega
    rw [e, Nat.one_pow] at eq
    have h4 : 2^2 ≤ z^c :=
      Nat.le_trans (Nat.pow_le_pow_left hz2 2) (Nat.pow_le_pow_right hz hc)
    omega
  obtain ⟨rfl, rfl, rfl, rfl⟩ := cat z y c b hz2 hy2 hc hb eq.symm
  exact ⟨by omega, rfl, rfl, rfl, rfl⟩
