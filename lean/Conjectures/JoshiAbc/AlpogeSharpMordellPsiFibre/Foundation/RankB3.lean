import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankDefs

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinPluriformRank.B3 at 47fa4090b. -/

open AlgebraicGeometry CategoryTheory

namespace PsiFibrePluriRank

noncomputable section

theorem B3_one (k : Type) [Field k] (C : Scheme.{0}) [IsIntegral C] [Algebra k C.functionField] :
    Module.finrank k (regPluri k C 1) = Module.finrank k ↥(⨅ x : C, let A := (algebraMap (C.presheaf.stalk x) C.functionField).range;
      Submodule.span k {s : KaehlerDifferential k C.functionField | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k C.functionField u}
        : Submodule k (KaehlerDifferential k C.functionField)) := by
  set K := C.functionField
  let e0 : TensorPower K 1 (KaehlerDifferential k K) ≃ₗ[K] KaehlerDifferential k K :=
    PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => KaehlerDifferential k K) 0
  let e : TensorPower K 1 (KaehlerDifferential k K) ≃ₗ[k] KaehlerDifferential k K := e0.restrictScalars k
  have he : ∀ (c : K) (u : Fin 1 → K), e (c • PiTensorProduct.tprod K (fun j => KaehlerDifferential.D k K (u j)))
      = c • KaehlerDifferential.D k K (u 0) := by
    intro c u
    change e0 (c • _) = _
    rw [map_smul]
    simp [e0]
  rw [← LinearEquiv.finrank_map_eq e]
  suffices key : Submodule.map (e : TensorPower K 1 (KaehlerDifferential k K) →ₗ[k] KaehlerDifferential k K)
      (regPluri k C 1) = (⨅ x : C, Submodule.span k {s : KaehlerDifferential k K |
        ∃ c ∈ (algebraMap (C.presheaf.stalk x) K).range, ∃ u ∈ (algebraMap (C.presheaf.stalk x) K).range,
          s = c • KaehlerDifferential.D k K u}) by
    rw [key]
  unfold regPluri
  rw [Submodule.map_iInf _ e.injective]
  refine iInf_congr fun y => ?_
  rw [Submodule.map_span]
  congr 1
  ext s
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ω, ⟨c, hc, u, hu, rfl⟩, rfl⟩
    exact ⟨c, hc, u 0, hu 0, (he c u).symm ▸ rfl⟩
  · rintro ⟨c, hc, v, hv, rfl⟩
    exact ⟨_, ⟨c, hc, fun _ => v, fun _ => hv, rfl⟩, he c (fun _ => v)⟩

end

end PsiFibrePluriRank
