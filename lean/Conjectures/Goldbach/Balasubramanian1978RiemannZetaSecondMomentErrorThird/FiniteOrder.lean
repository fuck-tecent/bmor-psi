import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.GrowthOrder

/- Derived from TauCeti.Analysis.Complex.FiniteOrder at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
-/
section
open Complex Filter Asymptotics Bornology
namespace TauCeti
def IsFiniteOrder (f : ℂ → ℂ) : Prop := ∃ A : ℝ, OrderLE f A
variable {f g : ℂ → ℂ} {A : ℝ}
theorem OrderLE.isFiniteOrder (h : OrderLE f A) : IsFiniteOrder f := ⟨A, h⟩
namespace IsFiniteOrder
theorem add (hf : IsFiniteOrder f) (hg : IsFiniteOrder g) :
    IsFiniteOrder (fun z ↦ f z + g z) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ((hA.mono (le_max_left A B)).add (hB.mono (le_max_right A B))).isFiniteOrder
theorem mul (hf : IsFiniteOrder f) (hg : IsFiniteOrder g) :
    IsFiniteOrder (fun z ↦ f z * g z) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ((hA.mono (le_max_left A B)).mul (hB.mono (le_max_right A B))).isFiniteOrder
end IsFiniteOrder
end TauCeti
