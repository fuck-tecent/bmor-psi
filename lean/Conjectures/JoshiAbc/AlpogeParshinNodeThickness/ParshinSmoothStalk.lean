import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Spec (structureSheaf)

namespace ParshinSmoothStalk

universe u
variable {R S : Type u} [CommRing R] [CommRing S] {Y : Scheme.{u}}

noncomputable def globalToStalk (h : Y ⟶ Spec (.of R)) (z : Y) :
    R →+* Y.presheaf.stalk z :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ h.appTop ≫ Y.presheaf.germ ⊤ z trivial).hom

theorem globalToStalk_eq (h : Y ⟶ Spec (.of R)) (z : Y) :
    globalToStalk h z = (h.stalkMap z).hom.comp (StructureSheaf.toStalk R (h z)).hom := by
  change _ = ((StructureSheaf.toStalk R (h z)) ≫ h.stalkMap z).hom
  unfold globalToStalk
  change _ = (((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).presheaf.germ ⊤ (h z) trivial) ≫
    h.stalkMap z).hom
  rw [Category.assoc]
  exact congrArg (fun k => ((Scheme.ΓSpecIso (.of R)).inv ≫ k).hom)
    (h.germ_stalkMap ⊤ z trivial).symm

theorem comp_specMap (h : Y ⟶ Spec (.of S)) (i : R →+* S) (z : Y) :
    globalToStalk (h ≫ Spec.map (CommRingCat.ofHom i)) z = (globalToStalk h z).comp i := by
  unfold globalToStalk
  change _ = (CommRingCat.ofHom i ≫ _).hom
  apply congrArg CommRingCat.Hom.hom
  simp only [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_inv_naturality_assoc]

private theorem specStalk_formallySmooth (p : PrimeSpectrum R) :
    (StructureSheaf.toStalk R p).hom.FormallySmooth := by
  change (algebraMap R ((structureSheaf R).presheaf.stalk p)).FormallySmooth
  exact RingHom.formallySmooth_algebraMap.mpr <| Algebra.FormallySmooth.of_isLocalization
    p.asIdeal.primeCompl

theorem formallySmooth (h : Y ⟶ Spec (.of R)) [Smooth h] (z : Y) :
    (globalToStalk h z).FormallySmooth := by
  rw [globalToStalk_eq]
  apply RingHom.FormallySmooth.comp
  · exact specStalk_formallySmooth (h z)
  · exact (h.mem_smoothLocus (x := z)).mp (by rw [h.smoothLocus_eq_top]; trivial)

private theorem specStalk_mem (p : PrimeSpectrum R) (a : R) :
    ¬ IsUnit ((StructureSheaf.toStalk R p).hom a) ↔ a ∈ p.asIdeal := by
  change ¬ IsUnit (algebraMap R ((structureSheaf R).presheaf.stalk p) a) ↔ _
  rw [IsLocalization.AtPrime.isUnit_to_map_iff ((structureSheaf R).presheaf.stalk p) p.asIdeal a]
  simp

theorem mem_maximalIdeal_iff (h : Y ⟶ Spec (.of R)) (z : Y) (a : R) :
    globalToStalk h z a ∈ IsLocalRing.maximalIdeal _ ↔ a ∈ (h z).asIdeal := by
  rw [globalToStalk_eq]
  change (h.stalkMap z).hom ((StructureSheaf.toStalk R (h z)).hom a) ∈
    IsLocalRing.maximalIdeal _ ↔ _
  refine Iff.trans ?_ (specStalk_mem (h z) a)
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact not_congr (isUnit_map_iff (h.stalkMap z).hom _)

end ParshinSmoothStalk
