import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Conjectures.Goldbach.FqMonicThreeIrreducibles.PlaneBranchResultant

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

variable {k : Type*} [Field k]

theorem constantTranslateHom (a : k) :
    (PowerSeries.constantCoeff : PowerSeries k →+* k).comp (branchTranslate a) =
      evalRingHom a := by
  apply RingHom.ext
  intro r
  change PowerSeries.constantCoeff ((taylor a r : Polynomial k) : PowerSeries k) = r.eval a
  rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, taylor_eval, zero_add]

theorem translateModuloParameter (F : Polynomial (Polynomial k)) (a b : k) :
    PowerSeries.constantCoeff ((F.map (branchTranslate a)).eval (PowerSeries.C b)) =
      (F.map (evalRingHom a)).eval b := by
  have h := Polynomial.eval_map_apply (p := F.map (branchTranslate a))
    (f := (PowerSeries.constantCoeff : PowerSeries k →+* k)) (PowerSeries.C b)
  rw [PowerSeries.constantCoeff_C, map_map, constantTranslateHom] at h
  exact h.symm

theorem simpleFormalBranch (F : Polynomial (Polynomial k)) (hm : F.Monic) (a b : k)
    (hzero : (F.map (evalRingHom a)).eval b = 0)
    (hsimple : (F.derivative.map (evalRingHom a)).eval b ≠ 0) :
    ∃ y : PowerSeries k, PowerSeries.constantCoeff y = b ∧
      (F.map (branchTranslate a)).eval y = 0 := by
  let I : Ideal (PowerSeries k) := Ideal.span {PowerSeries.X}
  let f := F.map (branchTranslate a)
  have hin (z : PowerSeries k) : z ∈ I ↔ PowerSeries.constantCoeff z = 0 :=
    Ideal.mem_span_singleton.trans PowerSeries.X_dvd_iff
  have hv : f.eval (PowerSeries.C b) ∈ I :=
    (hin _).mpr ((translateModuloParameter F a b).trans hzero)
  have hd : IsUnit (f.derivative.eval (PowerSeries.C b)) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply (isUnit_iff_ne_zero).mpr
    dsimp [f]
    rw [derivative_map, translateModuloParameter]
    exact hsimple
  obtain ⟨u, hr, hcon⟩ := HenselianRing.is_henselian (R := PowerSeries k) (I := I)
    f (hm.map _) (PowerSeries.C b) hv (hd.map (Ideal.Quotient.mk I))
  refine ⟨u, ?_, hr⟩
  have hu := (hin _).mp hcon
  rw [map_sub, PowerSeries.constantCoeff_C] at hu
  exact sub_eq_zero.mp hu

end GoldbachDesk.Hayes
