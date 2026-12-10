import Mathlib

theorem Conjectures.Goldbach.R32SdSqRatio : (by
    classical
    exact ∀ n : ℕ, 1 ≤ n →
      schnirelmannDensity {k : ℕ | IsSquare k} ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  classical
  intro n hn
  have hn0 : n ≠ 0 := by omega
  refine (schnirelmannDensity_le_div hn0).trans ?_
  gcongr
  -- card of squares in Ioc 0 n ≤ sqrt n + 1
  calc ((Finset.Ioc 0 n).filter (· ∈ {k : ℕ | IsSquare k})).card
      ≤ ((Finset.range (Nat.sqrt n + 1)).image (fun r => r * r)).card := by
        apply Finset.card_le_card
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_Ioc, Set.mem_setOf_eq] at hk
        obtain ⟨⟨_, hkn⟩, r, rfl⟩ := hk
        simp only [Finset.mem_image, Finset.mem_range]
        refine ⟨r, ?_, rfl⟩
        have : r ≤ Nat.sqrt n := Nat.le_sqrt.mpr hkn
        omega
    _ ≤ Nat.sqrt n + 1 := by
        refine Finset.card_image_le.trans ?_
        simp
