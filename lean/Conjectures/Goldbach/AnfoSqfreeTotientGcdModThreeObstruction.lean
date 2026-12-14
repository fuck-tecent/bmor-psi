import Mathlib

theorem Conjectures.Goldbach.AnfoSqfreeTotientGcdModThreeObstruction : (by
  classical
  exact
    (∀ n p q : ℕ, (2 * n) % 3 = 2 → p.Prime → q.Prime → 5 ≤ p → 5 ≤ q →
      p + q = 2 * n → 6 ∣ Nat.gcd (p - 1) (q - 1)) ∧
    (∀ n p q : ℕ, (2 * n) % 3 = 1 → p.Prime → q.Prime → 5 ≤ p → 5 ≤ q →
      p + q = 2 * n → 6 ∣ Nat.gcd (p + 1) (q + 1))) := by
  have residues (p : ℕ) (hp : p.Prime) (hle : 5 ≤ p) :
      p = 6 * (p / 6) + 1 ∨ p = 6 * (p / 6) + 5 := by
    have h2 : ¬ 2 ∣ p := by
      intro h
      have he := hp.eq_one_or_self_of_dvd 2 h
      omega
    have h3 : ¬ 3 ∣ p := by
      intro h
      have he := hp.eq_one_or_self_of_dvd 3 h
      omega
    omega
  constructor
  · intro n p q hm hp hq hpl hql hsum
    rcases residues p hp hpl with h₁ | h₁ <;>
      rcases residues q hq hql with h₂ | h₂
    · exact Nat.dvd_gcd ⟨p / 6, by omega⟩ ⟨q / 6, by omega⟩
    all_goals omega
  · intro n p q hm hp hq hpl hql hsum
    rcases residues p hp hpl with h₁ | h₁ <;>
      rcases residues q hq hql with h₂ | h₂
    · omega
    · omega
    · omega
    · exact Nat.dvd_gcd ⟨p / 6 + 1, by omega⟩ ⟨q / 6 + 1, by omega⟩
