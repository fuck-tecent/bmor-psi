import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Gate27PlaneHessian
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

open MvPolynomial

namespace ParshinThickness.Plane

variable {R : Type*} [CommRing R]

noncomputable abbrev SystemRing {n : ℕ} (f : Fin n → MvPolynomial (Fin n) R) :=
  MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range f)

noncomputable def systemPresentation {n : ℕ} (f : Fin n → MvPolynomial (Fin n) R) :
    Algebra.PreSubmersivePresentation R (SystemRing f) (Fin n) (Fin n) where
  toPresentation := Algebra.Presentation.naive (v := f)
  map := id
  map_inj := Function.injective_id

noncomputable abbrev SystemEtaleRing {n : ℕ} (f : Fin n → MvPolynomial (Fin n) R) :=
  Localization.Away (systemPresentation f).jacobian

instance systemEtale {n : ℕ} (f : Fin n → MvPolynomial (Fin n) R) :
    Algebra.Etale R (SystemEtaleRing f) := by
  let P := systemPresentation f
  let T := SystemEtaleRing f
  have hΔ : IsUnit (algebraMap (SystemRing f) T P.jacobian) :=
    IsLocalization.Away.algebraMap_isUnit _
  let Q : Algebra.SubmersivePresentation R T _ _ :=
    { toPreSubmersivePresentation := .comp (.localizationAway T P.jacobian) P
      jacobian_isUnit := by simp [Algebra.smul_def, -isUnit_map_iff, hΔ] }
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 R T :=
    Q.isStandardSmoothOfRelativeDimension (by
      simp only [Algebra.PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension, Q]
      simp [Algebra.Presentation.dimension])
  infer_instance

noncomputable def systemPoint {n : ℕ} (f : Fin n → MvPolynomial (Fin n) R)
    {k : Type*} [Field k] [Algebra R k] (s : Fin n → k) (h : ∀ i, aeval s (f i) = 0) :
    SystemRing f →ₐ[R] k :=
  Ideal.Quotient.liftₐ _ (aeval s) (by
    change Ideal.span (Set.range f) ≤ RingHom.ker (aeval s).toRingHom
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i)

theorem systemPoint_jacobian {n : ℕ} (f : Fin n → MvPolynomial (Fin n) R)
    {k : Type*} [Field k] [Algebra R k] (s : Fin n → k) (h : ∀ i, aeval s (f i) = 0) :
    systemPoint f s h (systemPresentation f).jacobian =
      (Matrix.of fun i j => aeval s (pderiv i (f j))).det := by
  let P := systemPresentation f
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  change (aeval s) P.jacobiMatrix.det = _
  rw [AlgHom.map_det]
  congr 1
  ext i j
  exact congrArg (aeval s) (P.jacobiMatrix_apply i j)

noncomputable abbrev criticalFunctions (F : Poly R) : Fin 2 → Poly R := fun i => pderiv i F
noncomputable abbrev CriticalSectionRing (F : Poly R) := SystemEtaleRing (criticalFunctions F)
noncomputable def criticalSection (F : Poly R) (i : Fin 2) : CriticalSectionRing F :=
  algebraMap (SystemRing (criticalFunctions F)) _ (Ideal.Quotient.mk _ (X i))

theorem criticalSection_vanishes (F : Poly R) (i : Fin 2) :
    aeval (criticalSection F) (pderiv i F) = 0 := by
  let f := criticalFunctions F
  let π := Ideal.Quotient.mkₐ R (Ideal.span (Set.range f))
  let j := IsScalarTower.toAlgHom R (SystemRing f) (SystemEtaleRing f)
  have eq : aeval (criticalSection F) = j.comp π := by ext t; simp [j,π,criticalSection,f]
  rw [eq]
  change j (Ideal.Quotient.mk _ (f i)) = _
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i)), map_zero]

/-- A geometric singular point lifts to the étale critical-section algebra with the
prescribed two coordinates, including in residue characteristic two. -/
theorem exists_critical_lift (F : Poly R) [Algebra.FormallyUnramified R (Poly R ⧸ crit F)]
    {k : Type*} [Field k] [Algebra R k] (s : Fin 2 → k) (hF : aeval s F = 0)
    (hD : ∀ i, aeval s (pderiv i F) = 0) :
    ∃ e : CriticalSectionRing F →ₐ[R] k, ∀ i, e (criticalSection F i) = s i := by
  let f := criticalFunctions F
  let g := systemPoint f s hD
  have hu : IsUnit (g (systemPresentation f).jacobian) := by
    dsimp only [g]
    rw [systemPoint_jacobian, Matrix.det_fin_two]
    apply isUnit_iff_ne_zero.mpr
    simpa only [f,criticalFunctions, Matrix.of_apply,mul_comm] using hessian_det_ne_zero F s hF hD
  refine ⟨IsLocalization.Away.liftAlgHom (systemPresentation f).jacobian hu, fun i => ?_⟩
  change IsLocalization.Away.lift _ hu (algebraMap _ _ _) = _
  rw [IsLocalization.Away.lift_eq]
  change aeval s (X i) = _
  simp

end ParshinThickness.Plane
