import Mathlib

theorem Conjectures.Goldbach.R32GAlphaGeHalf : (by
    classical
    exact ∀ n : ℕ, 1 ≤ n →
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ (i + j).Prime) ∧
        (n + 1) / 2 ≤ S.card) := by
  intro n hn
  refine ⟨(Finset.range ((n + 1) / 2)).image (fun i => 2 * i + 1), ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have h1 : 1 ≤ 2 * i + 1 := by omega
    have h2 : 2 * i + 1 ≤ n := by omega
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  · intro x hx y hy hxy hprime
    simp only [Finset.mem_image, Finset.mem_range] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have heq : (2 * a + 1) + (2 * b + 1) = 2 * (a + b + 1) := by ring
    rw [heq] at hprime
    rcases hprime.eq_two_or_odd with h2 | hodd
    · omega
    · omega
  · rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      dsimp only at hab
      omega
