import Mathlib

theorem Conjectures.Goldbach.NtqDetect : (by
  classical
  exact
    let d := fun m : ℕ => m.primeFactorsList.length - 1
    ∀ m : ℕ, 1 < m → Iff (d m = 0) m.Prime) := by
  intro d m hm
  change m.primeFactorsList.length - 1 = 0 ↔ m.Prime
  constructor
  · intro h
    have hn := (Nat.primeFactorsList_ne_nil m).mpr hm
    have hl : 0 < m.primeFactorsList.length := List.length_pos_iff.mpr hn
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp (show m.primeFactorsList.length = 1 by omega)
    have he := Nat.prod_primeFactorsList (n := m) (by omega)
    rw [hp, List.prod_singleton] at he
    exact Nat.prime_of_mem_primeFactorsList (n := m) (by rw [hp, he]; simp)
  · intro hp
    simp [Nat.primeFactorsList_prime hp]
