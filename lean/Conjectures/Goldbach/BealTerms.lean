import Mathlib

theorem Conjectures.Goldbach.BealTerms : (by
  classical
  exact
    ∀ x y z a b c : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → ¬ (∃ p : ℕ, Nat.Prime p ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z) → ({x^a,y^b,z^c} : Set ℕ).Pairwise Nat.Coprime) := by
  intro x y z a b c _ _ _ _ _ _ heq hprim
  have hxy : Nat.Coprime (x^a) (y^b) := by
    by_contra h
    obtain ⟨p, hp, hx, hy⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hz : p ∣ z^c := heq ▸ dvd_add hx hy
    exact hprim ⟨p, hp, hp.dvd_of_dvd_pow hx, hp.dvd_of_dvd_pow hy, hp.dvd_of_dvd_pow hz⟩
  have hxz : Nat.Coprime (x^a) (z^c) := by
    rw [← heq, Nat.coprime_self_add_right]
    exact hxy
  have hyz : Nat.Coprime (y^b) (z^c) := by
    rw [← heq, Nat.coprime_add_self_right]
    exact hxy.symm
  intro u hu v hv hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact (hne rfl).elim | exact hxy | exact hxy.symm | exact hxz |
      exact hxz.symm | exact hyz | exact hyz.symm
