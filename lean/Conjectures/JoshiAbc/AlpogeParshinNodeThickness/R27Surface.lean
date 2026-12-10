import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Sec26CriticalLocus
import Mathlib.RingTheory.Localization.Algebra

open Algebra MvPolynomial

namespace ParshinThickness.Surface

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {n : ℕ} (P : Presentation A B (Fin (n+1+1)) (Fin (n+1))) (i : Fin (n+1))

abbrev retained := P.relation ∘ i.succAbove
noncomputable abbrev ideal := Ideal.span (Set.range (retained P i))
abbrev Ambient := P.Ring ⧸ ideal P i
noncomputable abbrev equation : Ambient P i := Ideal.Quotient.mk _ (P.relation i)

private theorem retained_le : ideal P i ≤ RingHom.ker (aeval P.val) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact P.aeval_val_relation _

noncomputable def toCurve : Ambient P i →ₐ[A] B :=
  Ideal.Quotient.liftₐ _ (aeval P.val) (fun x hx => retained_le P i hx)

@[simp] theorem toCurve_mk (p : P.Ring) :
    toCurve P i (Ideal.Quotient.mk _ p) = aeval P.val p := rfl

theorem toCurve_surj : Function.Surjective (toCurve P i) := by
  intro x
  obtain ⟨p,e⟩ := P.aeval_val_surjective x
  exact ⟨Ideal.Quotient.mk _ p,e⟩

theorem toCurve_ker :
    RingHom.ker (toCurve P i).toRingHom = Ideal.span {equation P i} := by
  rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk (ideal P i))
    Ideal.Quotient.mk_surjective (RingHom.ker (toCurve P i).toRingHom), RingHom.comap_ker]
  change (RingHom.ker (aeval P.val)).map _ = _
  rw [← P.ker_eq_ker_aeval_val, ← P.span_range_relation_eq_ker, Ideal.map_span]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    by_cases e : j = i
    · subst j
      exact Ideal.subset_span (Set.mem_singleton _)
    · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq e
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self l) :
        P.relation (i.succAbove l) ∈ ideal P i)]
      exact Ideal.zero_mem _
  · apply Ideal.span_le.mpr
    exact Set.singleton_subset_iff.mpr (Ideal.subset_span ⟨_,⟨i,rfl⟩,rfl⟩)

variable (a : Fin (n+1+1)) (j : Fin (n+1))

noncomputable def ambientPresentation : PreSubmersivePresentation A (Ambient P i) (Fin (n+1+1)) (Fin n) where
  __ := Presentation.naive (v := retained P i)
  map := a.succAbove ∘ j.succAbove
  map_inj := Fin.succAbove_right_injective.comp Fin.succAbove_right_injective

noncomputable abbrev minor := (ambientPresentation P i a j).jacobian
noncomputable abbrev LocalSurface := Localization.Away (minor P i a j)

theorem localSurface_dimension :
    IsStandardSmoothOfRelativeDimension 2 A (LocalSurface P i a j) := by
  classical
  let F := ambientPresentation P i a j
  let T := Localization.Away F.jacobian
  let Q := SubmersivePresentation.localizationAway T F.jacobian
  let W : SubmersivePresentation A T (Unit ⊕ Fin (n+1+1)) (Unit ⊕ Fin n) :=
    { Q.toPreSubmersivePresentation.comp F with
      jacobian_isUnit := by
        rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def]
        exact (IsLocalization.Away.algebraMap_isUnit _).mul Q.jacobian_isUnit }
  apply W.isStandardSmoothOfRelativeDimension
  simp [Presentation.dimension]
  omega

noncomputable abbrev LocalCurve := Localization.Away (toCurve P i (minor P i a j))

noncomputable def cut : LocalSurface P i a j →ₐ[A] LocalCurve P i a j :=
  IsLocalization.Away.mapₐ _ _ (toCurve P i) (minor P i a j)

theorem cut_surj : Function.Surjective (cut P i a j) :=
  IsLocalization.Away.mapₐ_surjective_of_surjective (minor P i a j) (toCurve_surj P i)

theorem cut_ker :
    RingHom.ker (cut P i a j).toRingHom =
      Ideal.span {algebraMap (Ambient P i) (LocalSurface P i a j) (equation P i)} := by
  have h := IsLocalization.ker_map (S := LocalSurface P i a j) (LocalCurve P i a j)
    (toCurve P i).toRingHom (Submonoid.map_powers (toCurve P i).toRingHom (minor P i a j))
  rw [toCurve_ker, Ideal.map_span, Set.image_singleton] at h
  exact h

noncomputable abbrev localEquation :=
  algebraMap (Ambient P i) (LocalSurface P i a j) (equation P i)

noncomputable def hypersurfaceEquiv :
    (LocalSurface P i a j ⧸ Ideal.span {localEquation P i a j}) ≃ₐ[A] LocalCurve P i a j :=
  (Ideal.quotientEquivAlgOfEq A (cut_ker P i a j).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (cut_surj P i a j))

end ParshinThickness.Surface
