import Conjectures.Tfc.Width01

theorem Conjectures.Tfc.Width02 : (by
    classical
    exact ∀ {X : Type*} [TopologicalSpace X] [T2Space X] (K : Set X) (A h : X → ℝ), IsCompact K → K.Nonempty → ContinuousOn A K → ContinuousOn h K → ∀ m : ℝ, IsLeast (Set.image A K) m → ∃ l u : ℝ, IsLeast (Set.image h (K ∩ {x | A x = m})) l ∧ IsGreatest (Set.image h (K ∩ {x | A x = m})) u) := by
  exact @TfcWidth.width_02
