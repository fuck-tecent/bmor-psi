import Mathlib

theorem Conjectures.Goldbach.Gs05PeakExtraction : (by
  classical
  exact
    let D := fun h x y z : ℝ => y+z+(h-3)*x-x^2; ∀ n : ℕ, ∀ h : ℕ → ℝ, (∀ i < n, h i ∈ Set.Icc (0:ℝ) 2) → ∀ u : ℕ → ℝ, (∀ i < n, u i ∈ Set.Icc (0:ℝ) 1) → (∀ i < n, 0 ≤ D (h i) (u i) (u ((i+30) % n)) (u ((i+n-30) % n))) → (∃ i < n, 0 < u i) → ∃ j < n, 1 < h j) := by
  intro D n h _ u _ hD hp
  obtain ⟨i, hi, hui⟩ := hp
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range n) u
    ⟨i, Finset.mem_range.mpr hi⟩
  have hjn := Finset.mem_range.mp hj
  have huj := hui.trans_le (hmax i (Finset.mem_range.mpr hi))
  have hb (k : ℕ) : u (k % n) ≤ u j :=
    hmax _ (Finset.mem_range.mpr (Nat.mod_lt k hn))
  refine ⟨j, hjn, ?_⟩
  by_contra! hjh
  have hd := hD j hjn
  dsimp only [D] at hd
  nlinarith [hb (j + 30), hb (j + n - 30), mul_le_mul_of_nonneg_right hjh huj.le,
    sq_pos_of_pos huj]
