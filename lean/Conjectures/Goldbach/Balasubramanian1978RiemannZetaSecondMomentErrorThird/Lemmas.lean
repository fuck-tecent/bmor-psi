import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/- Derived from TauCeti.Analysis.Asymptotics.Lemmas at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
-/
section
open Filter Topology
namespace Asymptotics
theorem IsBigO.comp_natFloor_rpow {E : Type*} [Norm E] {u : ℕ → E} {r : ℝ}
    (hu : u =O[atTop] fun n ↦ (n : ℝ) ^ r) :
    (fun t : ℝ ↦ u ⌊t⌋₊) =O[atTop] (· ^ r) := by
  have hmax : (fun t : ℝ ↦ max t 0) =ᶠ[atTop] fun t ↦ t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact max_eq_left ht
  have hequiv : (fun t : ℝ ↦ (⌊t⌋₊ : ℝ)) ~[atTop] fun t ↦ max t 0 :=
    isEquivalent_nat_floor.congr_right hmax.symm
  exact (hu.comp_tendsto tendsto_nat_floor_atTop).trans <|
    (hequiv.rpow fun _ ↦ le_max_right _ _).isBigO.congr' EventuallyEq.rfl
      (hmax.fun_comp fun t ↦ t ^ r)
end Asymptotics
namespace TauCeti
end TauCeti
