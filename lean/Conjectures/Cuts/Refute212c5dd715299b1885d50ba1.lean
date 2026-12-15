import Mathlib

theorem Conjectures.Cuts.Refute212c5dd715299b1885d50ba1 : ¬ (by
  classical
  exact
    ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 3 ≤ p → p ≤ q → 4096 ≤ p + q →
      let B := (Nat.log 2 (p + q)) ^ 3
      let V := fun (t d : ℕ) => d ≤ q+t ∧ Nat.Prime (p+d) ∧ Nat.Prime (q+t-d)
      ∃ a b : ℕ, 2 ≤ a ∧ a < b ∧ b ≤ B ∧ V 6 a ∧ V 6 b ∧ V 12 (a+b)) := by
  intro h
  obtain ⟨a, b, ha, hab, hb, ⟨_, pa, qa⟩, ⟨_, pb, qb⟩, _, _, qc⟩ :=
    h 3 4093 (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  have bound : (Nat.log 2 (3 + 4093)) ^ 3 = 1728 := by decide
  rw [bound] at hb
  have avoid : ∀ n : ℕ, Nat.Prime n → 3 < n → ¬ 3 ∣ n := by
    intro n hn hl hd
    rcases hn.eq_one_or_self_of_dvd 3 hd with h1 | h2 <;> omega
  have residue : ∀ d : ℕ, 2 ≤ d → d ≤ 1728 → Nat.Prime (3+d) →
      Nat.Prime (4093+6-d) → d % 3 = 2 := by
    intro d hd hl hp hq
    have h₁ := avoid _ hp (by omega)
    have h₂ := avoid _ hq (by omega)
    omega
  have ra := residue a ha (by omega) pa qa
  have rb := residue b (by omega) hb pb qb
  exact avoid _ qc (by omega) (by omega)
