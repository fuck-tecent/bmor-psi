import Mathlib

theorem Conjectures.Goldbach.ExploreExceptionalSetShortIntervalExistenceThreshold : (letI := Classical.propDecidable;
∀ (X H : ℕ) (C δ : ℝ),
  4 ≤ X → 4 ≤ H → 0 ≤ C → 0 < δ → δ < 1 →
  (((Finset.Ioc X (X + H)).filter (fun N : ℕ =>
    2 ∣ N ∧ ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = N)).card : ℝ) ≤
    C * ((2 * (X : ℝ)) ^ δ) →
  2 * C * ((2 * (X : ℝ)) ^ δ) + 2 < (H : ℝ) →
  ∃ N ∈ Finset.Ioc X (X + H), 2 ∣ N ∧
    ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = N) := by
  classical
  intro X H C δ _ _ _ _ _ hcard hlen
  by_contra hn
  let B := (Finset.Ioc X (X + H)).filter (fun N : ℕ =>
    2 ∣ N ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = N)
  have hcount : H / 2 ≤ B.card := by
    simpa only [Finset.card_range] using
      (Finset.card_le_card_of_injOn (fun i : ℕ => 2 * (X / 2 + 1 + i))
        (s := Finset.range (H / 2)) (t := B)
        (by
          intro i hi
          have hi' := Finset.mem_range.mp hi
          have hI : 2 * (X / 2 + 1 + i) ∈ Finset.Ioc X (X + H) :=
            Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
          have he : 2 ∣ 2 * (X / 2 + 1 + i) := dvd_mul_right _ _
          exact Finset.mem_filter.mpr ⟨hI, he, fun hp => hn ⟨_, hI, he, hp⟩⟩)
        (by intro i _ j _ hij; dsimp at hij; omega))
  have hb : (B.card : ℝ) ≤ C * ((2 * (X : ℝ)) ^ δ) := by
    refine le_trans ?_ hcard
    apply le_of_eq
    congr 2
    ext N
    simp only [B, Finset.mem_filter]
  have hn' : H ≤ 2 * B.card + 1 := by omega
  have hr : (H : ℝ) ≤ 2 * (B.card : ℝ) + 1 := by exact_mod_cast hn'
  linarith
