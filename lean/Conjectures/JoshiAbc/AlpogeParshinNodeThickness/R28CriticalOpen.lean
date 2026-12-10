import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R28CriticalRetraction
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R28Coordinates

open Algebra MvPolynomial
open scoped TensorProduct

namespace ParshinThickness.Critical

variable {A E T : Type} [CommRing A] [CommRing E] [CommRing T] [Algebra E T]

noncomputable abbrev intoAway (t : T) : T →+* Localization.Away t := algebraMap T _

noncomputable def openSection (s : T →ₐ[E] E) (t : T) (ht : IsUnit (s t)) :
    Localization.Away t →ₐ[E] E := IsLocalization.Away.liftAlgHom t ht

@[simp] theorem openSection_algebraMap (s : T →ₐ[E] E) (t : T) (ht : IsUnit (s t)) (x : T) :
    openSection s t ht (algebraMap T _ x) = s x := IsLocalization.Away.lift_eq t ht x

theorem openSection_ker (s : T →ₐ[E] E) (t : T) (ht : IsUnit (s t)) :
    RingHom.ker (openSection s t ht).toRingHom =
      (RingHom.ker s.toRingHom).map (algebraMap T (Localization.Away t)) := by
  let I := RingHom.ker (openSection s t ht).toRingHom
  have he : I.under T = RingHom.ker s.toRingHom := by
    ext x
    change openSection s t ht (algebraMap T _ x) = 0 ↔ s x = 0
    rw [openSection_algebraMap]
  exact (IsLocalization.map_under (.powers t) _ I).symm.trans (congrArg (Ideal.map _) he)

theorem openSection_ker_pow (s : T →ₐ[E] E) (t : T) (ht : IsUnit (s t)) (n : ℕ) :
    (RingHom.ker (openSection s t ht).toRingHom)^n =
      ((RingHom.ker s.toRingHom)^n).map (algebraMap T (Localization.Away t)) := by
  rw [openSection_ker, Ideal.map_pow]

variable [Algebra A E] [Algebra A T] [IsScalarTower A E T]
variable {k : Type} [Field k] [Algebra A k]

noncomputable def openFieldPoint (s : T →ₐ[E] E) (e : E →ₐ[A] k) (t : T) (ht : IsUnit (s t)) :
    Localization.Away t →ₐ[A] k := e.comp ((openSection s t ht).restrictScalars A)

@[simp] theorem openFieldPoint_algebraMap (s : T →ₐ[E] E) (e : E →ₐ[A] k) (t : T)
    (ht : IsUnit (s t)) (x : T) :
    openFieldPoint s e t ht (algebraMap T _ x) = e (s x) := by
  change e (openSection s t ht _) = _
  rw [openSection_algebraMap]

section Model
variable {B : Type} [CommRing B] [Algebra A B] {n : ℕ}
variable (P : Presentation A B (Fin (n+1+1)) (Fin (n+1)))
  (i : Fin (n+1)) (a : Fin (n+1+1)) (j : Fin (n+1))

noncomputable abbrev TensorSurface :=
  CriticalBase27 P i a j ⊗[A] Surface.LocalSurface P i a j

noncomputable abbrev modelCenter (u : Fin 2) : TensorSurface P i a j :=
  centered (criticalSurface27 P i a j) (Surface.planeCoords P i a j u)

noncomputable abbrev modelCoordinate (u : Fin 2) : TensorSurface P i a j :=
  (1 : CriticalBase27 P i a j) ⊗ₜ[A] Surface.planeCoords P i a j u

theorem model_sectionCoordinates : Surface.sectionCoordinates (ModelRetraction P i a j)
    (modelCoordinate P i a j) = Ideal.span (Set.range (modelCenter P i a j)) := by
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext l
  change (1 : CriticalBase27 P i a j) ⊗ₜ[A] _ - algebraMap _ _ (retraction _ (1 ⊗ₜ[A] _)) = _
  rw [retraction_tmul, one_mul]
  rfl

theorem model_section_kernel_on_open
    [FinitePresentation (CriticalBase27 P i a j) (TensorSurface P i a j)]
    (hu : RingHom.FormallyUnramified (R := MvPolynomial (Fin 2) (CriticalBase27 P i a j))
      (S := TensorSurface P i a j) (aeval (R := CriticalBase27 P i a j) (modelCoordinate P i a j)).toRingHom) :
    ∃ t : TensorSurface P i a j, ∃ ht : ModelRetraction P i a j t = 1,
      RingHom.ker (openSection (ModelRetraction P i a j) t (ht ▸ isUnit_one)).toRingHom =
      (Ideal.span (Set.range (modelCenter P i a j))).map (intoAway t) := by
  obtain ⟨t,ht,hm⟩ := Surface.section_ideal_on_principal_open _ hu (ModelRetraction P i a j)
  refine ⟨t,ht,?_⟩
  rw [openSection_ker, ← model_sectionCoordinates]
  exact hm

theorem original_point_on_open (q : B →ₐ[A] k) (hm : ∀ l, q (maximalMinor P l) = 0)
    (hu : IsUnit ((curveJacobian27 P q).submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det)
    (hun : FormallyUnramified A (B ⧸ Ideal.span (Set.range (maximalMinor P))))
    (t : TensorSurface P i a j) (ht : IsUnit (ModelRetraction P i a j t)) :
    ∃ e : CriticalBase27 P i a j →ₐ[A] k,
      ∀ p : P.Ring, openFieldPoint (ModelRetraction P i a j) e t ht
        (intoAway t
          ((1 : CriticalBase27 P i a j) ⊗ₜ[A] (algebraMap (Surface.Ambient P i)
            (Surface.LocalSurface P i a j) (Ideal.Quotient.mk _ p)))) = q ((aeval P.val) p) := by
  obtain ⟨e,he⟩ := lift_field_point P i a j q hm hu hun
  refine ⟨e,fun p => ?_⟩
  rw [openFieldPoint_algebraMap]
  exact he p

end Model
end ParshinThickness.Critical
