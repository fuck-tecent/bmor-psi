import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26Normalize
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.RingTheory.RingHom.FaithfullyFlat

open CategoryTheory AlgebraicGeometry GoldbachNode ParshinSmoothStalk ParshinNodeThickness

namespace ParshinThickness

private theorem specStalk_formallyUnramified {R : Type} [CommRing R] (p : PrimeSpectrum R) :
    (StructureSheaf.toStalk R p).hom.FormallyUnramified := by
  change (algebraMap R ((Spec.structureSheaf R).presheaf.stalk p)).FormallyUnramified
  exact RingHom.formallyUnramified_algebraMap.mpr (.of_isLocalization p.asIdeal.primeCompl)

theorem formallyEtale_global_chart {R : Type} [CommRing R] {W : Scheme.{0}}
    (v : W ⟶ Spec (.of R)) [Etale v] (w : W) :
    letI := (globalToStalk v w).toAlgebra
    Algebra.FormallyEtale R (W.presheaf.stalk w) := by
  let := (globalToStalk v w).toAlgebra
  apply Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mpr
  refine ⟨?_, formallySmooth v w⟩
  change (globalToStalk v w).FormallyUnramified
  rw [globalToStalk_eq]
  apply RingHom.FormallyUnramified.stableUnderComposition _ _ ?_ (FormallyUnramified.stalkMap v w)
  exact specStalk_formallyUnramified (v w)

/-- Contract the coordinate crossing ideal on an actual étale neighbourhood
to the original local base. This recovers the principal parameter ideal. -/
theorem parameter_ideal_on_etale_chart {A : Type} [CommRing A] {W : Scheme.{0}}
    (b : A) (v : W ⟶ Spec (.of (NodeRing b))) [Etale v] (w : W)
    (hc : coordinateCrossing b (v w)) (P : Ideal A) [P.IsPrime]
    (hp : P = (v w).asIdeal.comap (scalar b))
    (φ : Localization.AtPrime P →+* W.presheaf.stalk w)
    (hφ : ∀ a, φ (algebraMap A _ a) = globalToStalk v w (scalar b a)) :
    ((crossing b).map (globalToStalk v w)).comap φ = parameters (algebraMap A (Localization.AtPrime P) b) := by
  let qpoint : PrimeSpectrum (NodeRing b) := v w
  let q := qpoint.asIdeal
  have : q.IsPrime := (v w).isPrime
  let ρ := Localization.localRingHom P q (scalar b) hp
  have hρ := Localization.localRingHom_to_map P q (scalar b) hp
  let e := StructureSheaf.stalkIso (NodeRing b) qpoint
  let α := (v.stalkMap w).hom
  have hflat : α.FaithfullyFlat := by
    let := α.toAlgebra
    have : IsLocalHom (algebraMap ((Spec (.of (NodeRing b))).presheaf.stalk (v w)) (W.presheaf.stalk w)) :=
      inferInstanceAs (IsLocalHom (v.stalkMap w).hom)
    have : Module.Flat ((Spec (.of (NodeRing b))).presheaf.stalk (v w)) (W.presheaf.stalk w) :=
      Flat.stalkMap v w
    exact Module.FaithfullyFlat.of_flat_of_isLocalHom
  let β := α.comp e.toRingHom
  have hβ : β.FaithfullyFlat := RingHom.FaithfullyFlat.stableUnderComposition _ _
    (RingHom.FaithfullyFlat.of_bijective e.bijective) hflat
  have hβ' (a : NodeRing b) : β (algebraMap _ (Localization.AtPrime q) a) = globalToStalk v w a := by
    rw [globalToStalk_eq]
    exact congrArg α (e.commutes a)
  have comp : φ = β.comp ρ := by
    apply IsLocalization.ringHom_ext P.primeCompl
    apply RingHom.ext
    intro a
    change φ (algebraMap A _ a) = β (ρ (algebraMap A _ a))
    rw [hφ, show ρ (algebraMap A _ a) = _ from hρ a, hβ']
  have hs : globalToStalk v w = β.comp (algebraMap (NodeRing b) (Localization.AtPrime q)) :=
    RingHom.ext fun a => (hβ' a).symm
  rw [hs, ← Ideal.map_map, comp, ← Ideal.comap_comap]
  let := β.toAlgebra
  have : Module.FaithfullyFlat (Localization.AtPrime q) (W.presheaf.stalk w) := hβ
  rw [show β = algebraMap (Localization.AtPrime q) (W.presheaf.stalk w) from rfl,
    Ideal.comap_map_eq_self_of_faithfullyFlat]
  apply local_base_contraction b P q _ hp.le ρ hρ
  exact Ideal.span_le.mpr (Set.range_subset_iff.mpr hc)

end ParshinThickness
