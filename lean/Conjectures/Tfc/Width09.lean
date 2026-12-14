import Mathlib.Topology.MetricSpace.Lipschitz

theorem Conjectures.Tfc.Width09 : (by
    classical
    exact ∀ (S : Set (Fin 5 → ℝ)), S.Nonempty → (∀ j : Fin 5, ∃ a : ℝ, ∀ x ∈ S, x j = a) → ∃ z : Fin 5 → ℝ, S = {z}) := by
  intro S hS hcoord
  obtain ⟨z, hz⟩ := hS
  refine ⟨z, Set.ext fun x => ?_⟩
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hx => ?_, fun hx => hx ▸ hz⟩
  ext j
  obtain ⟨a, ha⟩ := hcoord j
  rw [ha x hx, ha z hz]
