import Mathlib

theorem Conjectures.Goldbach.Gs06CoverCost : (by
  classical
  exact
    ∀ F : Finset (Finset ℕ), let U := F.biUnion (fun S => S)
    let d := fun i : ℕ => (F.filter (fun S => i∈S)).card
    ∀ T : Finset ℕ, (∀ S∈F, ¬ Disjoint S T) → F.card ≤ ∑ i∈T,d i) := by
  classical
  intro F U d T h
  let A := fun i : ℕ => F.filter (fun S => i ∈ S)
  have cover : F ⊆ T.biUnion A := by
    intro S hS
    obtain ⟨i, hiS, hiT⟩ := Finset.not_disjoint_iff.mp (h S hS)
    exact Finset.mem_biUnion.mpr ⟨i, hiT, Finset.mem_filter.mpr ⟨hS, hiS⟩⟩
  exact (Finset.card_le_card cover).trans (Finset.card_biUnion_le (s := T) (t := A))
