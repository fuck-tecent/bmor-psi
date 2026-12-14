import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part049Rational

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Groups.Affine.Independence
section

/-! Algebraic independence as a density condition. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set

variable {K : Type} [Field K] [Algebra K ℂ] {ι : Type}

/-- Algebraic independence of the coordinates of a point. -/
theorem ai_iff_zClosureOver {x : ι → ℂ} :
    AlgebraicIndependent K x ↔ zClosureOver K {x} = univ := by
  rw [algebraicIndependent_iff]
  constructor
  · intro h
    refine eq_univ_of_forall fun y =>
      (zInducing_id.mem_zClosureOver_iff_polynomial equivariantOver_id).mpr fun p hp => ?_
    rw [h p (hp x (mem_singleton _)), map_zero]
  · intro h p hp
    apply MvPolynomial.map_injective _ (algebraMap K ℂ).injective
    rw [map_zero]
    apply MvPolynomial.funext
    intro y
    rw [map_zero, MvPolynomial.eval_map]
    exact (zInducing_id.mem_zClosureOver_iff_polynomial equivariantOver_id).mp
      (h.ge (mem_univ y)) p (forall_eq.mpr hp)

variable {X Y : Type} [Preaffine X] [Preaffine Y] [HasSigma X] [HasSigma Y]
    [RationalFrame X] [RationalFrame Y] {s : Set X}

/-- Mapping a generic point by a regular map (defined on its locus). -/
theorem Regular.zClosureOver_eq_range {f : s → Y} (hf : Regular f)
    (he : RationalOn K f) {x : s} (hx : zClosureOver K {x.val} = s) :
    zClosureOver K {f x} = zClosure (range f) := by
  have hd : DefinedOver K s := hx ▸ definedOver_zClosureOver
  apply Subset.antisymm
  · exact zClosureOver_minimal (singleton_subset_iff.mpr (subset_zClosure (mem_range_self x)))
      zClosed_zClosure (hd.range he).zClosure
  · refine zClosure_minimal (range_subset_iff.mpr fun y => ?_) zClosed_zClosureOver
    apply hf.mapsTo_zClosureOver_on he hd (mapsTo_singleton.mpr (mem_singleton (f x)))
    rw [image_singleton, hx]
    exact y.prop

theorem Regular.zClosureOver_eq_image {f : X → Y} (hf : Regular f)
    (he : EquivariantOver K f) {x : X} (hx : zClosureOver K {x} = s) :
    zClosureOver K {f x} = zClosure (f '' s) := by
  have hm : x ∈ s := hx ▸ subset_zClosureOver (mem_singleton x)
  rw [← Set.range_domRestrict]
  exact (hf.restrict s).zClosureOver_eq_range (he.restrict s) (x := ⟨x, hm⟩) hx

end OAI.NumberTheory.Transcendence.Groups

end
end
