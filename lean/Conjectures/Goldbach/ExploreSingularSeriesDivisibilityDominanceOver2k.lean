import Mathlib

theorem Conjectures.Goldbach.ExploreSingularSeriesDivisibilityDominanceOver2k : (letI := Classical.propDecidable;
∀ (N₁ N₂ : ℕ), 2 ≤ N₁ → 2 ≤ N₂ → 2 ∣ N₁ → N₁ ∣ N₂ →
  (∏ p ∈ N₁.primeFactors.filter (fun p : ℕ => 3 ≤ p), (((p : ℝ) - 1) / ((p : ℝ) - 2))) ≤
    (∏ p ∈ N₂.primeFactors.filter (fun p : ℕ => 3 ≤ p), (((p : ℝ) - 1) / ((p : ℝ) - 2)))) := by
  intro N₁ N₂ h1 h2 hd1 hd12
  have hN2 : N₂ ≠ 0 := by omega
  letI : (a : Prop) → Decidable a := Classical.propDecidable
  set S₁ := N₁.primeFactors.filter (fun p : ℕ => 3 ≤ p) with hS₁
  set S₂ := N₂.primeFactors.filter (fun p : ℕ => 3 ≤ p) with hS₂
  have hsub : S₁ ⊆ S₂ := by
    intro p hp
    simp only [hS₁, hS₂, Finset.mem_filter] at hp ⊢
    exact ⟨Nat.primeFactors_mono hd12 hN2 hp.1, hp.2⟩
  have hf : ∀ p ∈ S₂, 1 ≤ (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    intro p hp
    simp only [hS₂, Finset.mem_filter] at hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.2
    rw [one_le_div (by linarith)]
    linarith
  rw [← Finset.prod_sdiff hsub]
  have hA : 0 ≤ ∏ p ∈ S₁, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
    Finset.prod_nonneg fun p hp => by linarith [hf p (hsub hp)]
  have hB : 1 ≤ ∏ p ∈ S₂ \ S₁, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
    Finset.one_le_prod₀ fun p hp => hf p (Finset.sdiff_subset hp)
  exact le_mul_of_one_le_left hA hB
