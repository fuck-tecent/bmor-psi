import Mathlib

theorem Conjectures.FiveFlow.OutwardCutSum : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    (∀ (r : E → ℤ) S, (∑ v ∈ S, ZI t h r v) = ∑ e ∈ Cut t h S, if t e ∈ S then r e else -r e)) := by
  classical
  intro V E _ _ _ _ t h
  dsimp only
  intro r S
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_sub_distrib]
  have ht : (∑ v ∈ S, if t e = v then r e else 0) = if t e ∈ S then r e else 0 := by
    simp
  have hh : (∑ v ∈ S, if h e = v then r e else 0) = if h e ∈ S then r e else 0 := by
    simp
  rw [ht, hh]
  by_cases h1 : t e ∈ S <;> by_cases h2 : h e ∈ S <;> simp [h1, h2]
