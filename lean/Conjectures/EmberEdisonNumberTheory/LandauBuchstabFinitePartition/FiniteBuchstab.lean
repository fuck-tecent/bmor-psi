import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Independent proof of finite partition identities used for Landau switching.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanSwitchingCombinatorics.lean
-/

namespace Landau.Port

def siftedMass {I Ω R : Type*} [AddCommMonoid R] (samples : Finset Ω) (weight : Ω → R)
    (bad : I → Ω → Bool) (required excluded : List I) : R :=
  ∑ x ∈ samples, if required.all (fun i => bad i x) && excluded.all (fun i => !(bad i x))
    then weight x else 0

theorem split_siftedMass {I Ω R : Type*} [AddCommMonoid R] (samples : Finset Ω) (weight : Ω → R)
    (bad : I → Ω → Bool) (required excluded : List I) (p : I) :
    siftedMass samples weight bad required excluded =
    siftedMass samples weight bad required (excluded ++ [p]) +
    siftedMass samples weight bad (p :: required) excluded := by
  unfold siftedMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases ha : required.all (fun i => bad i x) <;>
    cases hb : excluded.all (fun i => !(bad i x)) <;>
    cases hc : bad p x <;> simp [List.all_append, ha, hb, hc]

def removedMass {I Ω R : Type*} [AddCommMonoid R] (samples : Finset Ω) (weight : Ω → R)
    (bad : I → Ω → Bool) (required : List I) : List I → List I → R
  | _, [] => 0
  | excluded, p :: rest => siftedMass samples weight bad (p :: required) excluded +
      removedMass samples weight bad required (excluded ++ [p]) rest

theorem split_siftedMass_many {I Ω R : Type*} [AddCommMonoid R] (samples : Finset Ω)
    (weight : Ω → R) (bad : I → Ω → Bool) (required excluded extra : List I) :
    siftedMass samples weight bad required excluded =
      siftedMass samples weight bad required (excluded ++ extra) +
        removedMass samples weight bad required excluded extra := by
  induction extra generalizing excluded with
  | nil => simp [removedMass]
  | cons p rest ih =>
    calc
      _ = siftedMass samples weight bad required (excluded ++ [p]) +
            siftedMass samples weight bad (p :: required) excluded :=
        split_siftedMass samples weight bad required excluded p
      _ = _ := by
        rw [ih (excluded ++ [p])]
        simp only [List.append_assoc, List.singleton_append, removedMass]
        ac_rfl

end Landau.Port
