import Mathlib

theorem Conjectures.Goldbach.AlpogeWangPrimeBoxWallFreeConvexChamber : (by
  classical
  exact
    ∀ (k : ℕ) (W : Finset (Finset (Fin k) × ℚ)) (U : Set (Fin k → ℝ)),
      Convex ℝ U →
      (∀ x ∈ U, ∀ wall ∈ W, (∑ i ∈ wall.1, x i) ≠ (wall.2 : ℝ)) →
      ∀ x ∈ U, ∀ y ∈ U, ∀ wall ∈ W,
        ((∑ i ∈ wall.1, x i) < (wall.2 : ℝ)) ↔
          ((∑ i ∈ wall.1, y i) < (wall.2 : ℝ))) := by
  classical
  intro k W U hU hW x hx y hy wall hwall
  have key : ∀ t ∈ Set.Icc (0:ℝ) 1,
      (∑ i ∈ wall.1, ((1 - t) * x i + t * y i)) ≠ (wall.2 : ℝ) := by
    intro t ht
    have hmem : (1 - t) • x + t • y ∈ U :=
      hU hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    exact hW _ hmem wall hwall
  have hcont : Continuous (fun t : ℝ => ∑ i ∈ wall.1, ((1 - t) * x i + t * y i)) := by
    fun_prop
  constructor
  · intro hlt
    by_contra hge
    push_neg at hge
    have hmemI : (wall.2 : ℝ) ∈ Set.Icc
        ((fun t : ℝ => ∑ i ∈ wall.1, ((1 - t) * x i + t * y i)) 0)
        ((fun t : ℝ => ∑ i ∈ wall.1, ((1 - t) * x i + t * y i)) 1) := by
      rw [Set.mem_Icc]
      refine ⟨?_, ?_⟩
      · simpa using hlt.le
      · simpa using hge
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn hmemI
    exact key t ht hgt
  · intro hlt
    by_contra hge
    push_neg at hge
    have hmemI : (wall.2 : ℝ) ∈ Set.Icc
        ((fun t : ℝ => ∑ i ∈ wall.1, ((1 - t) * x i + t * y i)) 1)
        ((fun t : ℝ => ∑ i ∈ wall.1, ((1 - t) * x i + t * y i)) 0) := by
      rw [Set.mem_Icc]
      refine ⟨?_, ?_⟩
      · simpa using hlt.le
      · simpa using hge
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn hmemI
    exact key t ht hgt
