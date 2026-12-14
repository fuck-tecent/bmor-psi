import Mathlib

theorem Conjectures.Goldbach.FctMod : (by
  classical
  exact
    ∀ (m a b c : ℕ) (X Y Z : Finset ℕ), 1 < m →
    (∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, (i^a+j^b) % m ≠ k^c % m) →
    ∀ x y z : ℕ, x % m ∈ X → y % m ∈ Y → z % m ∈ Z → x^a+y^b ≠ z^c) := by
  intro m a b c X Y Z hm h x y z hx hy hz heq
  have h1 := h _ hx _ hy _ hz
  apply h1
  have hx' : (x % m)^a ≡ x^a [MOD m] := (Nat.mod_modEq x m).pow a
  have hy' : (y % m)^b ≡ y^b [MOD m] := (Nat.mod_modEq y m).pow b
  have hz' : (z % m)^c ≡ z^c [MOD m] := (Nat.mod_modEq z m).pow c
  have hs := hx'.add hy'
  unfold Nat.ModEq at hs hz'
  rw [hs, hz', heq]
