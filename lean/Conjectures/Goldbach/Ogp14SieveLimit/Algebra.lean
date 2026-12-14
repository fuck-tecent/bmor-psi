import Mathlib

open Filter WeierstrassCurve Affine
open scoped Classical
noncomputable section

namespace FiniteLevel

namespace Generic
open Polynomial

abbrev RingW (W : WeierstrassCurve ℤ) := W.toAffine.CoordinateRing
variable {W : WeierstrassCurve ℤ}

def Xw (W : WeierstrassCurve ℤ) : RingW W := AdjoinRoot.of W.toAffine.polynomial X
def Yw (W : WeierstrassCurve ℤ) : RingW W := AdjoinRoot.root W.toAffine.polynomial

lemma evalRelation (W : WeierstrassCurve ℤ) {A : Type} [CommRing A] (i : ℤ[X] →+* A) (y : A) :
    eval₂ i y W.toAffine.polynomial =
      y^2 + (W.a₁ : A) * i X * y + (W.a₃ : A) * y -
        ((i X)^3 + (W.a₂ : A) * (i X)^2 + (W.a₄ : A) * i X + (W.a₆ : A)) := by
  have hc (a : ℤ) : i (C a) = (a : A) := by
    simpa only [Int.cast_id, RingHom.comp_apply] using map_intCast (i.comp C) a
  simp only [Affine.polynomial, WeierstrassCurve.toAffine, eval₂_sub, eval₂_add, eval₂_pow,
    eval₂_mul, eval₂_C, eval₂_X, map_add, map_mul, map_pow, hc, add_mul, ← add_assoc]

abbrev model (W : WeierstrassCurve ℤ) (K : Type) [Field K] :=
  (W.map (Int.castRingHom K)).toAffine

section
variable {K : Type} [Field K] {x y : K}

def evalAt (h : (model W K).Nonsingular x y) : RingW W →+* K :=
  AdjoinRoot.lift (aeval (R := ℤ) x).toRingHom y (by
    rw [evalRelation]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X]
    exact (equation_iff' ..).mp h.1)

lemma evalX (h : (model W K).Nonsingular x y) : evalAt h (Xw W) = x := by
  unfold evalAt Xw
  rw [AdjoinRoot.lift_of]
  exact aeval_X _

lemma evalY (h : (model W K).Nonsingular x y) : evalAt h (Yw W) = y :=
  AdjoinRoot.lift_root _

lemma evalDvd (h : (model W K).Nonsingular x y) {z u : RingW W}
    (hz : evalAt h z = 0) {f : Polynomial ℤ} (hd : z ∣ aeval u f) :
    aeval (evalAt h u) f = 0 := by
  change aeval ((evalAt h).toIntAlgHom u) f = 0
  rw [aeval_algHom_apply]
  obtain ⟨b,hb⟩ := hd
  rw [hb, map_mul]
  change evalAt h z * _ = 0
  rw [hz,zero_mul]

end

lemma integralGen {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (i : ℤ[X] →+* B) (hi : IsIntegral A (i X)) (p : ℤ[X]) :
    IsIntegral A (i p) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hc : i (C a) = (a : B) := by
      simpa only [Int.cast_id, RingHom.comp_apply] using map_intCast (i.comp C) a
    rw [hc]
    exact (isIntegral_intCast _).mul (hi.pow n)

lemma bound (z : RingW W) (hz : z ≠ 0) (u : RingW W)
    (h : letI := (aeval (R := ℤ) u).toRingHom.toAlgebra
         IsIntegral ℤ[X] (Xw W) ∧ IsIntegral ℤ[X] (Yw W)) :
    ∃ f : ℤ[X], f ≠ 0 ∧ z ∣ aeval u f := by
  let := (aeval (R := ℤ) u).toRingHom.toAlgebra
  have iz : IsIntegral ℤ[X] z := by
    obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq z
    rw [CoordinateRing.smul, CoordinateRing.smul, mul_one]
    have hi := integralGen (AdjoinRoot.of W.toAffine.polynomial) h.1
    exact (hi p).add ((hi q).mul h.2)
  exact iz.isAlgebraic.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hz)

lemma boundX (z : RingW W) (hz : z ≠ 0) :
    ∃ f : ℤ[X], f ≠ 0 ∧ z ∣ aeval (Xw W) f := by
  apply bound z hz
  let := (aeval (R := ℤ) (Xw W)).toRingHom.toAlgebra
  have eq : algebraMap ℤ[X] (RingW W) = AdjoinRoot.of W.toAffine.polynomial := by
    apply Polynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · exact aeval_X (R := ℤ) (Xw W)
  constructor
  · have e : algebraMap ℤ[X] (RingW W) X = Xw W := aeval_X _
    have h : IsIntegral ℤ[X] (algebraMap ℤ[X] (RingW W) X) := isIntegral_algebraMap
    rwa [e] at h
  · refine ⟨W.toAffine.polynomial, monic_polynomial, ?_⟩
    rw [eq]
    exact AdjoinRoot.eval₂_root _

lemma boundY (z : RingW W) (hz : z ≠ 0) :
    ∃ g : ℤ[X], g ≠ 0 ∧ z ∣ aeval (Yw W) g := by
  apply bound z hz
  let := (aeval (R := ℤ) (Yw W)).toRingHom.toAlgebra
  have e : algebraMap ℤ[X] (RingW W) X = Yw W := aeval_X _
  constructor
  · refine ⟨_, Cubic.monic_of_a_eq_one' (b := (W.a₂ : ℤ[X]))
        (c := (W.a₄ : ℤ[X]) - (W.a₁ : ℤ[X]) * X)
        (d := (W.a₆ : ℤ[X]) - X^2 - (W.a₃ : ℤ[X]) * X), ?_⟩
    simp only [Cubic.toPoly, eval₂_add, eval₂_pow, eval₂_mul, eval₂_C, eval₂_X]
    simp only [map_sub, map_mul, map_pow, map_intCast, map_one, e]
    have h := AdjoinRoot.eval₂_root W.toAffine.polynomial
    rw [evalRelation] at h
    unfold Xw Yw
    linear_combination -h
  · have h : IsIntegral ℤ[X] (algebraMap ℤ[X] (RingW W) X) := isIntegral_algebraMap
    rwa [e] at h

theorem eliminate (z : RingW W) (hz : z ≠ 0) :
    ∃ f g : Polynomial ℤ, f ≠ 0 ∧ g ≠ 0 ∧
    ∀ {K : Type} [Field K] {x y : K} (h : (model W K).Nonsingular x y),
      evalAt h z = 0 → aeval x f = 0 ∧ aeval y g = 0 := by
  obtain ⟨f,hf,df⟩ := boundX z hz
  obtain ⟨g,hg,dg⟩ := boundY z hz
  refine ⟨f,g,hf,hg,fun h he => ?_⟩
  exact ⟨by simpa only [evalX] using evalDvd h he df,
         by simpa only [evalY] using evalDvd h he dg⟩

end Generic
end FiniteLevel
end
