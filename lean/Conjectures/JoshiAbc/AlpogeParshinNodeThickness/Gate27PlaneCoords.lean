import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Determinant

open KaehlerDifferential Module MvPolynomial
open scoped TensorProduct

namespace ParshinThickness.Plane

/-- In a smooth ambient space an invertible relative differential gives an
étale coordinate map. This is the converse needed in the Jacobi–Zariski sequence. -/
theorem formallyEtale_of_bijective_differential (R P T : Type*) [CommRing R] [CommRing P]
    [CommRing T] [Algebra R P] [Algebra R T] [Algebra P T] [IsScalarTower R P T]
    [Algebra.FormallySmooth R T] (h : Function.Bijective (mapBaseChange R P T)) :
    Algebra.FormallyEtale P T := by
  constructor
  · apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y,rfl⟩ := map_surjective R P T x
    exact (exact_mapBaseChange_map R P T y).mpr (h.2 y)
  · apply subsingleton_of_forall_eq 0
    intro x
    have hx : Algebra.H1Cotangent.δ R P T x = 0 := h.1 (by
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange R P T).apply_apply_eq_zero x)
    obtain ⟨y,rfl⟩ := (Algebra.H1Cotangent.exact_map_δ R P T x).mp hx
    rw [Subsingleton.elim y 0, map_zero]

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def etaleCoordinateBasis (T : Type*) [CommRing T] [Algebra R T]
    [Algebra (MvPolynomial ι R) T] [IsScalarTower R (MvPolynomial ι R) T]
    [Algebra.FormallyEtale (MvPolynomial ι R) T] : Basis ι T Ω[T⁄R] :=
  ((mvPolynomialBasis R ι).baseChange T).map
    (tensorKaehlerEquivOfFormallyEtale R (MvPolynomial ι R) T)

omit [Fintype ι] [DecidableEq ι] in
theorem etaleCoordinateBasis_apply (T : Type*) [CommRing T] [Algebra R T]
    [Algebra (MvPolynomial ι R) T] [IsScalarTower R (MvPolynomial ι R) T]
    [Algebra.FormallyEtale (MvPolynomial ι R) T] (i : ι) :
    etaleCoordinateBasis T i = D R T (algebraMap (MvPolynomial ι R) T (X i)) := by
  simp [etaleCoordinateBasis,mvPolynomialBasis_apply]

noncomputable def differentialMatrix {T : Type*} [CommRing T] [Algebra R T]
    (e : Basis ι T Ω[T⁄R]) (u : ι → T) : Matrix ι ι T :=
  Matrix.of fun i j => e.repr (D R T (u j)) i

private theorem formallyEtale_of_differential_matrix {T : Type*} [CommRing T] [Algebra R T]
    [Algebra (MvPolynomial ι R) T] [IsScalarTower R (MvPolynomial ι R) T]
    [Algebra.FormallySmooth R T] (e : Basis ι T Ω[T⁄R])
    (h : IsUnit (differentialMatrix e (fun i => algebraMap (MvPolynomial ι R) T (X i))).det) :
    Algebra.FormallyEtale (MvPolynomial ι R) T := by
  let p := (mvPolynomialBasis R ι).baseChange T
  let f := mapBaseChange R (MvPolynomial ι R) T
  have hm : LinearMap.toMatrix p e f =
      differentialMatrix e (fun i => algebraMap (MvPolynomial ι R) T (X i)) := by
    ext i j
    simp [LinearMap.toMatrix_apply,p,f,differentialMatrix,mvPolynomialBasis_apply]
  have hdet : IsUnit (LinearMap.toMatrix p e f).det := hm ▸ h
  apply formallyEtale_of_bijective_differential R (MvPolynomial ι R) T
  change Function.Bijective f
  rw [← LinearEquiv.coe_ofIsUnitDet hdet]
  exact (LinearEquiv.ofIsUnitDet hdet).bijective

/-- Explicit principal open for the change to the new coordinates. Its equation
is the determinant in any differential basis, e.g. from the old étale chart. -/
theorem etale_away_coordinate_determinant {T : Type*} [CommRing T] [Algebra R T]
    [Algebra (MvPolynomial ι R) T] [IsScalarTower R (MvPolynomial ι R) T]
    [Algebra.Smooth R T] (e : Basis ι T Ω[T⁄R]) :
    let u := fun i : ι => algebraMap (MvPolynomial ι R) T (X i)
    Algebra.Etale (MvPolynomial ι R) (Localization.Away (differentialMatrix e u).det) := by
  let P := MvPolynomial ι R
  let u (i : ι) := algebraMap P T (X i)
  let M := differentialMatrix e u
  let L := Localization.Away M.det
  let E := (e.baseChange L).map (tensorKaehlerEquivOfFormallyEtale R T L)
  have hm : differentialMatrix E (fun i => algebraMap P L (X i)) = (algebraMap T L).mapMatrix M := by
    ext i j
    change E.repr (D R L (algebraMap P L (X j))) i = algebraMap T L (e.repr (D R T (u j)) i)
    rw [IsScalarTower.algebraMap_apply P T L]
    change (e.baseChange L).repr ((tensorKaehlerEquivOfFormallyEtale R T L).symm
      (D R L (algebraMap T L (u j)))) i = _
    rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,Basis.baseChange_repr_tmul,
      Algebra.smul_def,mul_one]
  have hu : IsUnit (differentialMatrix E (fun i => algebraMap P L (X i))).det := by
    rw [hm,← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit _
  have : Algebra.FormallySmooth R L := Algebra.FormallySmooth.comp R T L
  have : Algebra.FormallyEtale P L := formallyEtale_of_differential_matrix E hu
  have : Algebra.FinitePresentation P T := Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R P T
  have : Algebra.FinitePresentation P L := Algebra.FinitePresentation.trans P T L
  exact ⟨inferInstance,inferInstance⟩

/-- The residue of the new coordinate determinant at a crossing. The
coefficients and the chosen branch root may all vary on the smooth surface. -/
theorem split_coordinate_determinant {T k : Type*} [CommRing T] [Field k] [Algebra R T]
    (z : T →+* k) (e : Basis (Fin 2) T Ω[T⁄R]) (x y a b t : T)
    (he₀ : D R T x = e 0) (he₁ : D R T y = e 1) (hx : z x = 0) (hy : z y = 0) :
    z (differentialMatrix e ![x+t*y, a*x+(b-a*t)*y]).det = z b-2*z a*z t := by
  rw [Matrix.det_fin_two]
  simp [differentialMatrix, Derivation.leibniz, he₀, he₁, hx, hy]
  ring

/-- The explicit Jacobian open contains the chosen geometric point, admits its
lift with the same residue-field values, and is étale in the branch coordinates. -/
theorem etale_branch_coordinates {T k : Type*} [CommRing T] [Field k] [Algebra R T]
    [Algebra.Smooth R T] (z : T →+* k) (e : Basis (Fin 2) T Ω[T⁄R]) (x y a b t : T)
    (he₀ : D R T x = e 0) (he₁ : D R T y = e 1) (hx : z x = 0) (hy : z y = 0)
    (hroot : z b-2*z a*z t ≠ 0) :
    let uv : Fin 2 → T := ![x+t*y,a*x+(b-a*t)*y]
    let Δ := (differentialMatrix e uv).det
    letI := (MvPolynomial.aeval (R := R) uv).toAlgebra
    Algebra.Etale (MvPolynomial (Fin 2) R) (Localization.Away Δ) ∧
      ∃ w : Localization.Away Δ →+* k, w.comp (algebraMap T _) = z := by
  let uv : Fin 2 → T := ![x+t*y,a*x+(b-a*t)*y]
  let Δ := (differentialMatrix e uv).det
  let P := MvPolynomial (Fin 2) R
  let φ : P →ₐ[R] T := MvPolynomial.aeval uv
  letI := φ.toAlgebra
  have : IsScalarTower R P T := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  have hu : IsUnit (z Δ) :=
    isUnit_iff_ne_zero.mpr ((split_coordinate_determinant z e x y a b t he₀ he₁ hx hy) ▸ hroot)
  refine ⟨?_,IsLocalization.Away.lift Δ hu,IsLocalization.Away.lift_comp Δ hu⟩
  have eq : (fun i : Fin 2 => algebraMap P T (X i)) = uv := by
    funext i
    change MvPolynomial.aeval uv (X i) = _
    simp
  have H := etale_away_coordinate_determinant e (ι := Fin 2)
  dsimp only at H
  rw [eq] at H
  exact H

end ParshinThickness.Plane
