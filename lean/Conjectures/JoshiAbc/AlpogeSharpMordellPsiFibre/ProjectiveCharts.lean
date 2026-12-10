import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.ProjectiveModel
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

namespace PsiFibre

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open HomogeneousIdeal HomogeneousLocalization Graded

noncomputable section
universe u

abbrev grade (R : Type u) [CommRing R] := homogeneousSubmodule (Fin 2) R

local instance (R : Type u) [CommRing R] : GradedAlgebra (grade R) :=
  MvPolynomial.gradedAlgebra

def flipHom (R : Type u) [CommRing R] : grade R →+*ᵍ grade R where
  toRingHom := (rename (Equiv.swap (0 : Fin 2) 1)).toRingHom
  map_mem h := (mem_homogeneousSubmodule _ _).2
    (((mem_homogeneousSubmodule _ _).1 h).rename_isHomogeneous)

theorem flip_twice (R : Type u) [CommRing R] (v : MvPolynomial (Fin 2) R) :
    flipHom R (flipHom R v) = v := by
  change rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap 0 1) v) = v
  rw [rename_rename, show ((Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘ Equiv.swap 0 1) = id from
    funext fun i => Equiv.swap_apply_self _ _ _, rename_id]
  rfl

theorem flip_relevant (R : Type u) [CommRing R] :
    irrelevant (grade R) ≤ (irrelevant (grade R)).map (flipHom R) := by
  apply toIdeal_le_toIdeal_iff.mp
  apply (toIdeal_irrelevant_le _).mpr
  intro i hi v hv
  have hmem := mem_irrelevant_of_mem (grade R) hi ((flipHom R).map_mem hv)
  exact flip_twice R v ▸ Ideal.mem_map_of_mem (flipHom R).toRingHom hmem

def flipIso (R : Type u) [CommRing R] : Proj (grade R) ≅ Proj (grade R) := by
  let f := Proj.map (flipHom R) (flip_relevant R)
  have h : (flipHom R).comp (flipHom R) = GradedRingHom.id (grade R) :=
    DFunLike.ext _ _ (flip_twice R)
  have hf : f ≫ f = 𝟙 _ := by
    dsimp only [f]
    rw [← Proj.map_comp]
    have aux (a b : grade R →+*ᵍ grade R) (ha : _ ≤ (irrelevant (grade R)).map a)
        (hb : _ ≤ (irrelevant (grade R)).map b) (hab : a = b) :
        Proj.map a ha = Proj.map b hb := by cases hab; rfl
    exact (aux _ _ _ (by simp) h).trans Proj.map_id
  exact ⟨f, f, hf, hf⟩

abbrev baseLine (R : Type u) [CommRing R] := Proj (grade R)

def affineOpen (R : Type u) [CommRing R] (i : Fin 2) : (baseLine R).Opens :=
  Proj.basicOpen (grade R) (X i)

theorem binaryCover (R : Type u) [CommRing R] :
    affineOpen R 0 ⊔ affineOpen R 1 = ⊤ := by
  have h := Proj.iSup_basicOpen_eq_top' (grade R) (X : Fin 2 → MvPolynomial (Fin 2) R)
    (fun i => ⟨1, PsiFibreProjectiveSpace.X_mem_homogeneousSubmodule 1 R i⟩)
    (PsiFibreProjectiveSpace.adjoin_range_X_homogeneousSubmodule_zero 1 R)
  refine top_unique (h.ge.trans (iSup_le fun i => ?_))
  fin_cases i <;> first | exact le_sup_left | exact le_sup_right

theorem flip_open (R : Type u) [CommRing R] :
    (flipIso R).hom ⁻¹ᵁ affineOpen R 0 = affineOpen R 1 := by
  change Proj.basicOpen (grade R) (rename (Equiv.swap (0 : Fin 2) 1) (X 0)) = _
  rw [rename_X, Equiv.swap_apply_left]
  rfl

abbrev line (S : Scheme.{u}) := PsiFibreProjectiveSpace 1 S

def flipZ : PsiFibreProjectiveSpaceZ.{u} 1 ≅ PsiFibreProjectiveSpaceZ.{u} 1 := flipIso (ULift.{u} ℤ)

def flipOver (S : Scheme.{u}) : line S ⟶ line S :=
  pullback.lift (pullback.fst _ _) (PsiFibreProjectiveSpace.toProjectiveSpaceZ 1 S ≫
    flipZ.{u}.hom) (terminal.hom_ext _ _)

theorem flipOver_over (S : Scheme.{u}) : flipOver S ≫ line S ↘ S = line S ↘ S :=
  pullback.lift_fst _ _ _

theorem flipOver_base (S : Scheme.{u}) :
    flipOver S ≫ PsiFibreProjectiveSpace.toProjectiveSpaceZ 1 S =
      PsiFibreProjectiveSpace.toProjectiveSpaceZ 1 S ≫ flipZ.{u}.hom :=
  pullback.lift_snd _ _ _

theorem flipOver_sq (S : Scheme.{u}) : flipOver S ≫ flipOver S = 𝟙 _ := by
  apply pullback.hom_ext
  · change (flipOver S ≫ flipOver S) ≫ line S ↘ S = _
    simp only [Category.assoc, flipOver_over]
    rfl
  · change (flipOver S ≫ flipOver S) ≫ PsiFibreProjectiveSpace.toProjectiveSpaceZ 1 S = _
    rw [Category.assoc, flipOver_base, ← Category.assoc, flipOver_base, Category.assoc]
    change _ ≫ flipZ.{u}.inv ≫ flipZ.{u}.hom = _
    simp only [Iso.inv_hom_id]; exact (Category.comp_id _).trans (Category.id_comp _).symm

def flipOverIso (S : Scheme.{u}) : line S ≅ line S :=
  ⟨flipOver S, flipOver S, flipOver_sq S, flipOver_sq S⟩

end
end PsiFibre
