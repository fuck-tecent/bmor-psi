import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Gate27MissingRow
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Gate27PlaneCritical

open MvPolynomial Matrix
namespace ParshinThickness

noncomputable def tangentEvaluation27 {A k σ : Type*} [CommRing A] [CommRing k]
    [Algebra A k] [Fintype σ] (g : MvPolynomial σ A →ₐ[A] k) (v : σ → k) :
    MvPolynomial σ A →ₐ[A] TrivSqZeroExt k k where
  toFun p := ⟨g p, direction g v p⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [direction_apply]
  map_add' p q := by
    apply TrivSqZeroExt.ext
    · exact map_add g p q
    · exact map_add (direction g v) p q
  map_mul' p q := by
    apply TrivSqZeroExt.ext
    · exact map_mul g p q
    change direction g v (p*q) = g p * direction g v q + direction g v p * g q
    rw [direction_mul, mul_comm (g q)]
  commutes' r := by
    apply TrivSqZeroExt.ext
    · exact g.commutes r
    change direction g v (C r) = 0
    simp [direction_apply]

variable {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B] [Algebra A k] {n : ℕ}

noncomputable def criticalSystem27 (P : Algebra.Presentation A B (Fin (n+1+1)) (Fin (n+1)))
    (i : Fin (n+1)) (a : Fin (n+1+1)) (j : Fin (n+1)) :
    Fin (n+1+1) → MvPolynomial (Fin (n+1+1)) A :=
  Fin.cons (minorPolynomial27 P a) (Fin.cons (minorPolynomial27 P (a.succAbove j)) (P.relation ∘ i.succAbove))

theorem critical_system_tangent_injective (P : Algebra.Presentation A B (Fin (n+1+1)) (Fin (n+1)))
    (i : Fin (n+1)) (a : Fin (n+1+1)) (j : Fin (n+1)) (q : B →ₐ[A] k)
    (hm : ∀ l, q (maximalMinor P l) = 0)
    (hu : IsUnit ((curveJacobian27 P q).submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det)
    (hun : Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range (maximalMinor P))))
    (v : Fin (n+1+1) → k) (h : ∀ l, direction (q.comp (aeval P.val)) v
      (criticalSystem27 P i a j l) = 0) : v = 0 := by
  let g := q.comp (aeval P.val)
  let f := tangentEvaluation27 g v
  let J := Matrix.of fun l u => pderiv u (P.relation l)
  let K := J.map f
  have hd (l) : f (minorPolynomial27 P l) = deletingMinor K l :=
    RingHom.map_det_submatrix f.toRingHom J id l.succAbove
  have hq (l) : q (maximalMinor P l) = deletingMinor (curveJacobian27 P q) l :=
    RingHom.map_det_submatrix g.toRingHom J id l.succAbove
  have hunit : IsUnit (K.submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det := by
    change IsUnit (((J.map f.toRingHom).submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det)
    rw [← RingHom.map_det_submatrix f.toRingHom J]
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    change IsUnit (g.toRingHom (J.submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det)
    rw [RingHom.map_det_submatrix]
    exact hu
  have hdel (l) (hdir : direction g v (minorPolynomial27 P l) = 0) : deletingMinor K l = 0 := by
    rw [← hd]
    exact TrivSqZeroExt.ext (hm l) hdir
  have ha := hdel a (h 0)
  have hc := hdel (a.succAbove j) (h (Fin.succ 0))
  have hz (l) : deletingMinor K l = 0 := by
    have he := Ideal.subset_span (Set.mem_range_self (f := deletingMinor K) l)
    rw [two_deletions_generate K i a j hunit, ha, hc] at he
    simpa using he
  have hrow (l) : ((curveJacobian27 P q) *ᵥ v) l = direction g v (P.relation l) := by
    simp only [direction_apply, Matrix.mulVec, dotProduct, curveJacobian27, Matrix.of_apply,
      mul_comm, g, AlgHom.comp_apply]
  have hkeep (l) : ((curveJacobian27 P q) *ᵥ v) (i.succAbove l) = 0 := by
    rw [hrow]
    exact h l.succ.succ
  apply tangent_zero_of_chart_minor_derivatives P q hm hun v
  · intro l
    change direction g v (P.relation l) = 0
    rw [← hrow]
    exact Fin.succAboveCases i (missing_row_kills_vector _ i a j hu
      ((hq a).symm.trans (hm a)) ((hq _).symm.trans (hm _)) v hkeep) hkeep l
  · intro l
    exact congrArg TrivSqZeroExt.snd ((hd l).trans (hz l))

noncomputable def criticalSystemCoord27 (P : Algebra.Presentation A B (Fin (n+1+1)) (Fin (n+1)))
    (i : Fin (n+1)) (a : Fin (n+1+1)) (j : Fin (n+1)) (l : Fin (n+1+1)) :
    Plane.SystemEtaleRing (criticalSystem27 P i a j) :=
  algebraMap (Plane.SystemRing (criticalSystem27 P i a j)) _ (Ideal.Quotient.mk _ (X l))

theorem criticalSystemCoord27_vanish (P : Algebra.Presentation A B (Fin (n+1+1)) (Fin (n+1)))
    (i : Fin (n+1)) (a : Fin (n+1+1)) (j : Fin (n+1)) (l : Fin (n+1+1)) :
    aeval (criticalSystemCoord27 P i a j) (criticalSystem27 P i a j l) = 0 := by
  let f := criticalSystem27 P i a j
  let π := Ideal.Quotient.mkₐ A (Ideal.span (Set.range f))
  let t := IsScalarTower.toAlgHom A (Plane.SystemRing f) (Plane.SystemEtaleRing f)
  have he : aeval (criticalSystemCoord27 P i a j) = t.comp π := by
    ext l
    simp [criticalSystemCoord27, f, t, π]
  rw [he]
  change t (Ideal.Quotient.mk _ (f l)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self l)), map_zero]

theorem critical_system_etale_lift (P : Algebra.Presentation A B (Fin (n+1+1)) (Fin (n+1)))
    (i : Fin (n+1)) (a : Fin (n+1+1)) (j : Fin (n+1)) (q : B →ₐ[A] k)
    (hm : ∀ l, q (maximalMinor P l) = 0)
    (hu : IsUnit ((curveJacobian27 P q).submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det)
    (hun : Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range (maximalMinor P)))) :
    ∃ e : Plane.SystemEtaleRing (criticalSystem27 P i a j) →ₐ[A] k,
      ∀ l, e (criticalSystemCoord27 P i a j l) = q (P.val l) := by
  let f := criticalSystem27 P i a j
  let g := q.comp (aeval P.val)
  let s := fun l => q (P.val l)
  have he : aeval s = g := by ext l; simp [s, g]
  have hs : ∀ l, (aeval s) (f l) = 0 := by
    intro l
    rw [he]
    refine Fin.cases (hm a) (fun m => ?_) l
    refine Fin.cases (hm (a.succAbove j)) (fun r => ?_) m
    change q ((aeval P.val) (P.relation (i.succAbove r))) = 0
    rw [P.aeval_val_relation, map_zero]
  let H := Matrix.of fun l u => g (pderiv u (f l))
  have hH : Function.Injective H.mulVec := by
    intro v w eq
    apply sub_eq_zero.mp
    apply critical_system_tangent_injective P i a j q hm hu hun
    have hvw : H *ᵥ (v-w) = 0 := by rw [mulVec_sub, sub_eq_zero]; exact eq
    intro l
    change direction g (v-w) (f l) = 0
    simpa only [direction_apply, mulVec, dotProduct, H, Matrix.of_apply, Pi.zero_apply, mul_comm]
      using congrFun hvw l
  let t := Plane.systemPoint f s hs
  have hunit : IsUnit (t (Plane.systemPresentation f).jacobian) := by
    rw [show t = Plane.systemPoint f s hs from rfl, Plane.systemPoint_jacobian, he]
    change IsUnit H.transpose.det
    rw [Matrix.det_transpose]
    exact H.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hH)
  refine ⟨IsLocalization.Away.liftAlgHom (Plane.systemPresentation f).jacobian hunit, fun l => ?_⟩
  change IsLocalization.Away.lift _ hunit (algebraMap _ _ _) = _
  rw [IsLocalization.Away.lift_eq]
  change aeval s (X l) = s l
  simp

end ParshinThickness
