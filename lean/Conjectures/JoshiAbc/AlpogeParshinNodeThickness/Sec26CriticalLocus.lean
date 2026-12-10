import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.ParshinJacobian
import Mathlib.RingTheory.Smooth.Locus

open Algebra MvPolynomial

namespace ParshinThickness

local instance {R S k : Type} [CommRing R] [CommRing S] [Field k] [Algebra R S] [Algebra R k]
    (g : S →ₐ[R] k) : (RingHom.ker g.toRingHom).IsPrime := RingHom.ker_isPrime _

theorem smooth_away_from_jacobian {R S ι σ : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Finite ι] [Finite σ] (P : PreSubmersivePresentation R S ι σ) :
    Algebra.Smooth R (Localization.Away P.jacobian) := by
  classical
  let T := Localization.Away P.jacobian
  let Q := SubmersivePresentation.localizationAway T P.jacobian
  let hP : IsUnit (algebraMap S T P.jacobian) := IsLocalization.Away.algebraMap_isUnit _
  let W : SubmersivePresentation R T (Unit ⊕ ι) (Unit ⊕ σ) :=
    { Q.toPreSubmersivePresentation.comp P with
      jacobian_isUnit := by
        rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def]
        exact hP.mul Q.jacobian_isUnit }
  letI := W.isStandardSmooth
  infer_instance

theorem jacobian_mem_of_nonsmooth {R S ι σ : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Finite ι] [Finite σ] (P : PreSubmersivePresentation R S ι σ) (q : PrimeSpectrum S)
    (hq : ¬ Algebra.IsSmoothAt R q.asIdeal) : P.jacobian ∈ q.asIdeal := by
  letI := P.toPresentation.finitePresentation_of_isFinite
  by_contra h
  exact hq ((Algebra.basicOpen_subset_smoothLocus_iff_smooth.mpr
    (smooth_away_from_jacobian P)) h)

theorem derivation_vanishes_at_critical_point {R S k : Type}
    [CommRing R] [CommRing S] [Field k] [Algebra R S] [Algebra R k] {n : ℕ}
    (P : Presentation R S (Fin (n+1)) (Fin n)) (g : S →ₐ[R] k)
    (hq : ¬ Algebra.IsSmoothAt R (RingHom.ker g.toRingHom)) :
    ∀ x, g (ParshinJacobian.descended P x) = 0 := by
  classical
  let q : PrimeSpectrum S := ⟨RingHom.ker g.toRingHom, inferInstance⟩
  have hv (j : Fin (n+1)) :
      g (aeval P.val (Matrix.of fun (i l : Fin n) => pderiv (j.succAbove l) (P.relation i)).det) = 0 := by
    let W : PreSubmersivePresentation R S (Fin (n+1)) (Fin n) :=
      { P with map := j.succAbove, map_inj := Fin.succAbove_right_injective }
    have hh := jacobian_mem_of_nonsmooth W q hq
    have he : W.jacobian =
        aeval P.val (Matrix.of fun (i l : Fin n) => pderiv (j.succAbove l) (P.relation i)).det := by
      rw [W.jacobian_eq_jacobiMatrix_det, W.algebraMap_apply, ← Matrix.det_transpose]
      apply congrArg (aeval (R := R) P.val)
      apply congrArg Matrix.det
      ext l i
      simp [PreSubmersivePresentation.jacobiMatrix_apply, W]
    rw [he] at hh
    exact hh
  intro x
  obtain ⟨p, rfl⟩ := P.aeval_val_surjective x
  rw [ParshinJacobian.descended_aeval, ← ParshinJacobian.polynomialDerivation_apply]
  simp [ParshinJacobian.polynomialDerivation, sum_apply, smul_apply,
    smul_eq_mul, map_sum, map_mul, hv]

end ParshinThickness
