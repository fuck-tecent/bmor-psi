import Mathlib

theorem Conjectures.Goldbach.R20GoldbachGraphFiniteTruncationEquivalenceV2 :
    by
    classical
    exact ∀ (n : ℕ) (_ : 3 ≤ n),
      ((∀ v : ℕ, 6 ≤ v → v ≤ 2 * n → Even v →
        ∃ p q : ℕ, p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ p + q = v) →
       (∀ v : ℕ, 6 ≤ v → v ≤ 2 * n → Even v →
        ∃ b : ℕ, Even b ∧ b ≤ 2 * n ∧
          Odd ((v + b) / 2) ∧ ((v + b) / 2).Prime ∧
          Odd (Nat.dist v b / 2) ∧ (Nat.dist v b / 2).Prime)) := by
  intro n _ hG v h6 h2n hev
  obtain ⟨p, q, hp, hpo, hq, hqo, hpq⟩ := hG v h6 h2n hev
  subst hpq
  have hdist : ∀ a b : ℕ, Nat.dist a b = a - b + (b - a) := fun _ _ => rfl
  rcases le_total p q with hle | hle
  · have hd : Nat.dist p q = q - p := by rw [hdist]; omega
    have h1 : (p + q + (q - p)) / 2 = q := by omega
    have h2 : Nat.dist (p + q) (q - p) / 2 = p := by rw [hdist]; omega
    have hev' : Even (q - p) := by
      obtain ⟨a, ha⟩ := hpo
      obtain ⟨c, hc⟩ := hqo
      exact ⟨c - a, by omega⟩
    refine ⟨Nat.dist p q, ?_⟩
    rw [hd, h1, h2]
    exact ⟨hev', by omega, hqo, hq, hpo, hp⟩
  · have hd : Nat.dist p q = p - q := by rw [hdist]; omega
    have h1 : (p + q + (p - q)) / 2 = p := by omega
    have h2 : Nat.dist (p + q) (p - q) / 2 = q := by rw [hdist]; omega
    have hev' : Even (p - q) := by
      obtain ⟨a, ha⟩ := hpo
      obtain ⟨c, hc⟩ := hqo
      exact ⟨a - c, by omega⟩
    refine ⟨Nat.dist p q, ?_⟩
    rw [hd, h1, h2]
    exact ⟨hev', by omega, hpo, hp, hqo, hq⟩
