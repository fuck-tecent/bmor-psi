import Mathlib

theorem Conjectures.Goldbach.AcantRomanovG2 : (by
  classical
  exact ∀ n p k : ℕ, Odd n → p.Prime → 1 ≤ k → n=p+2^k → Odd p) := by
  intro n p k hn _ hk hnp
  rcases Nat.even_or_odd p with hp_even | hp_odd
  · exfalso
    have h2 : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    have hsum : Even n := hnp ▸ hp_even.add h2
    exact (Nat.not_even_iff_odd.mpr hn) hsum
  · exact hp_odd
