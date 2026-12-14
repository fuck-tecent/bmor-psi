import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauBuchstabFinitePartition.FiniteBuchstab

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanSwitchingCombinatorics.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauBuchstabFinitePartition : (∀ (I Ω R : Type) [AddCommMonoid R]
      (samples : Finset Ω) (weight : Ω → R) (bad : I → Ω → Bool) (required excluded : List I) (p : I),
      let S := fun req exc : List I =>
        ∑ x ∈ samples, if req.all (fun i => bad i x) && exc.all (fun i => !(bad i x))
          then weight x else 0
      S required excluded = S required (excluded ++ [p]) + S (p :: required) excluded) := by
  intro I Ω R _ samples weight bad required excluded p
  exact Landau.Port.split_siftedMass samples weight bad required excluded p
