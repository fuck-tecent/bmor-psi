import Mathlib

theorem Conjectures.Goldbach.AlpogeProbePowerBaseCongestion : (by
  classical
  exact
    ∀ N p : ℕ, p.Prime →
      ((Finset.Icc 1 (N-1)).filter fun x => (N-x).Prime ∧ ∃ k : ℕ, 2 ≤ k ∧ x=p^k).card ≤ Nat.log p N - 1) := by
  classical
  intro N p hp
  have hsub : ((Finset.Icc 1 (N - 1)).filter fun x => (N - x).Prime ∧ ∃ k : ℕ, 2 ≤ k ∧ x = p ^ k) ⊆
      (Finset.Icc 2 (Nat.log p N)).image (fun k => p ^ k) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hx ⊢
    rcases hx with ⟨⟨hx1, hxN⟩, _, k, hk2, rfl⟩
    have hlt : p ^ k < N := by omega
    have hk_le : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt hlt.le
    exact ⟨k, ⟨hk2, hk_le⟩, rfl⟩
  calc ((Finset.Icc 1 (N - 1)).filter fun x => (N - x).Prime ∧ ∃ k : ℕ, 2 ≤ k ∧ x = p ^ k).card
      ≤ ((Finset.Icc 2 (Nat.log p N)).image (fun k => p ^ k)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 2 (Nat.log p N)).card := Finset.card_image_le
    _ = Nat.log p N - 1 := by rw [Nat.card_Icc]; omega
