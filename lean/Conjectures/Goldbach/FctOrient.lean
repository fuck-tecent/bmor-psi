import Mathlib

theorem Conjectures.Goldbach.FctOrient : (by
  classical
  exact
    let cut := fun (j k : ℕ) =>
      ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
      (x^2+y^j=z^k ∨ x^2+z^k=y^j ∨ y^j+z^k=x^2) →
      max (x^2) (max (y^j) (z^k)) ≤ 902576261010649
    (∀ k : ℕ, 7 ≤ k → cut 3 k) →
    (∀ k : ℕ, 5 ≤ k → cut 4 k) →
    (∀ j k : ℕ, 5 ≤ j → j ≤ k → cut j k) →
    ∀ x a y b z c : ℕ, 1 < x → 1 < y → 1 < z → 2 ≤ a → 2 ≤ b → 2 ≤ c →
    a*b+b*c+c*a < a*b*c → Nat.Coprime x y → x^a ≤ y^b → x^a+y^b = z^c → 902576261010649 < z^c →
    (a = 2 ∨ b = 2 ∨ c = 2) → False) := by
  intro cut h3 h4 h5 x a y b z c hx hy hz ha hb hc h hxy _ he hl hs
  have ordered (j k : ℕ) (hj : 2 ≤ j) (hk : j ≤ k) (ht : 2*j+j*k+2*k < 2*j*k) : cut j k := by
    by_cases e : j = 2
    · subst j; omega
    by_cases f : j = 3
    · subst j; exact h3 k (by omega)
    by_cases g : j = 4
    · subst j; exact h4 k (by omega)
    exact h5 j k (by omega) hk
  have cp : Nat.Coprime (x^a) (y^b) := (hxy.pow_left a).pow_right b
  have hxz : Nat.Coprime x z := by
    rw [← Nat.coprime_pow_left_iff (show 0 < a by omega),
      ← Nat.coprime_pow_right_iff (show 0 < c by omega), ← he, Nat.coprime_self_add_right]
    exact cp
  have hyz : Nat.Coprime y z := by
    rw [← Nat.coprime_pow_left_iff (show 0 < b by omega),
      ← Nat.coprime_pow_right_iff (show 0 < c by omega), ← he, Nat.coprime_add_self_right]
    exact cp.symm
  rcases hs with rfl | rfl | rfl
  · rcases le_total b c with hk | hk
    · have bound := ordered b c hb hk (by nlinarith only [h]) x y z hx hy hz hxy hxz hyz (by omega)
      omega
    · have bound := ordered c b hc hk (by nlinarith only [h]) x z y hx hz hy hxz hxy hyz.symm (by omega)
      omega
  · rcases le_total a c with hk | hk
    · have bound := ordered a c ha hk (by nlinarith only [h]) y x z hy hx hz hxy.symm hyz hxz (by omega)
      omega
    · have bound := ordered c a hc hk (by nlinarith only [h]) y z x hy hz hx hyz hxy.symm hxz.symm (by omega)
      omega
  · rcases le_total a b with hk | hk
    · have bound := ordered a b ha hk (by nlinarith only [h]) z x y hz hx hy hxz.symm hyz.symm hxy (by omega)
      omega
    · have bound := ordered b a hb hk (by nlinarith only [h]) z y x hz hy hx hyz.symm hxz.symm hxy.symm (by omega)
      omega

