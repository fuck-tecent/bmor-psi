import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
Copyright (c) 2019 Johannes Hölzl. All rights reserved.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch


namespace ValuativeDomination

open Module

section Basis

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

 






private lemma alt_basis (b : Basis ι R M) (f : M [⋀^ι]→ₗ[R] N) (v : ι → M) :
    f v = b.det v • f b := by
  let g := (LinearMap.toSpanSingleton R N (f b)).compAlternatingMap b.det
  have e : f = g := by
    refine b.ext_alternating (fun i h => ?_)
    let σ : Equiv.Perm ι := Equiv.ofBijective i (Finite.injective_iff_bijective.mp h)
    change f (b ∘ σ) = g (b ∘ σ)
    rw [f.map_perm, g.map_perm,
      show g b = f b from (show b.det b • f b = _ by rw [b.det_self, one_smul])]
  exact DFunLike.congr_fun e v

end Basis

variable {K I : Type} [Field K] [Fintype I]

 

lemma volume (O : ValuationSubring K)
    {M : Type} [AddCommGroup M] [Module O M]
    (ℓ : M [⋀^I]→ₗ[O] K) (u v : I → M) (hu : ℓ u ≠ 0)
    (hv : ∀ i, v i ∈ Submodule.span O (Set.range u)) :
    O.valuation (ℓ v) ≤ O.valuation (ℓ u) ∧
      (O.valuation (ℓ v) = O.valuation (ℓ u) →
        Submodule.span O (Set.range u) = Submodule.span O (Set.range v)) := by
  classical
  have hli : LinearIndependent O u := by
    by_contra h
    exact hu (ℓ.map_linearDependent _ h)
  let L := Submodule.span O (Set.range u)
  let b : Basis I O L := Basis.span hli
  let w : I → L := fun i => ⟨_, hv i⟩
  have eu : L.subtype ∘ b = u := by
    funext i
    rw [Function.comp_apply, Basis.span_apply]
    rfl
  have ev : L.subtype ∘ w = v := rfl
  have e : ℓ v = (b.det w : K) * ℓ u := by
    rw [← ev, ← eu]
    exact alt_basis b (ℓ.compLinearMap L.subtype) w
  rw [e, map_mul]
  refine ⟨mul_le_of_le_one_left' (O.valuation_le_one _), fun h => ?_⟩
  have hd : IsUnit (b.det w) :=
    (O.valuation_eq_one_iff _).mpr (mul_right_cancel₀ (O.valuation.pos_iff.mpr hu).ne'
      (h.trans (one_mul _).symm))
  rw [← ev, Set.range_comp, ← Submodule.map_span, (b.is_basis_iff_det.mpr hd).2,
    Submodule.map_subtype_top]

end ValuativeDomination
end OAI.NumberTheory.Vojta.Unbounded.Switch
