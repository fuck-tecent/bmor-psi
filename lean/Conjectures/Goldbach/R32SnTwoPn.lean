import Mathlib

theorem Conjectures.Goldbach.R32SnTwoPn : (by
    classical
    have pn : ℕ → ℕ := fun n => Nat.nth Nat.Prime (n - 1)
    have Sn : ℕ → AddSubmonoid ℕ := fun n =>
      AddSubmonoid.closure {q : ℕ | q.Prime ∧ pn n ≤ q}
    have f : ℕ → ℕ := fun n => sSup {m : ℕ | m ∉ (Sn n : Set ℕ)}
    have atom : ℕ → ℕ → Prop := fun n m => m ∈ (Sn n : Set ℕ) ∧ m ≠ 0 ∧
      ¬ ∃ a b : ℕ, a ∈ (Sn n : Set ℕ) ∧ b ∈ (Sn n : Set ℕ) ∧ a ≠ 0 ∧ b ≠ 0 ∧ a + b = m
    have u : ℕ → ℕ := fun n => sSup {m : ℕ | atom n m}
    have genus : ℕ → ℕ := fun n =>
      ((Finset.range (f n + 1)).filter (fun m : ℕ => m ∉ (Sn n : Set ℕ))).card
    have emb : ℕ → ℕ := fun n =>
      ((Finset.range (f n + pn n + 1)).filter (fun m : ℕ => atom n m)).card
    exact ∀ n : ℕ, 1 ≤ n → 2 * pn n ∈ (Sn n : Set ℕ)) := by
  dsimp only
  intro n _
  let p := Nat.nth Nat.Prime (n - 1)
  change 2 * p ∈ AddSubmonoid.closure {q : ℕ | q.Prime ∧ p ≤ q}
  have hp : p ∈ AddSubmonoid.closure {q : ℕ | q.Prime ∧ p ≤ q} :=
    AddSubmonoid.subset_closure (s := {q : ℕ | q.Prime ∧ p ≤ q}) ⟨Nat.prime_nth_prime _, le_rfl⟩
  rw [two_mul]
  exact add_mem hp hp
