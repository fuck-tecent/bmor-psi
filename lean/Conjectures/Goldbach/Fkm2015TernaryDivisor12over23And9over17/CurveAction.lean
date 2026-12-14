import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.SectionAction
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.QuotientODE

/-!
## Evaluating the connection along each curve

The evaluated coefficient of the third relation is constant on
the first curve and linear on the second one.
-/

noncomputable section
namespace Dwork.FKM.Curve
open Birch TateDisk
variable {p : ℕ} [Fact p.Prime]

private lemma eval_ring (z : ℂ_[p]) (hz : ‖z‖ ≤ (rb p).1) (x : TateDisk p (rb p)) :
    (eval z hz).toRingHom x = eval z hz x := rfl

lemma eval_G8 (a b l z : ℂ_[p]) (hz : ‖z‖ ≤ (rb p).1) :
    (G8 ((dworkGamma p ^ 2 * a) • (T (p:=p) (r:=rb p)) ^ 5)
        ((dworkGamma p ^ 2 * b) • T ^ 3) (algebraMap ℂ_[p] _ l)).map (eval z hz) =
      G8 (dworkGamma p ^ 2 * (a*z^5)) (dworkGamma p ^ 2 * (b*z^3)) l := by
  refine (map_G8 (eval z hz).toRingHom _ _ _).trans ?_
  simp only [eval_ring, map_smul, map_pow, eval_T, smul_eq_mul, mul_assoc, AlgHom.commutes]
  rfl

lemma eval_G6 (a l z : ℂ_[p]) (hz : ‖z‖ ≤ (rb p).1) :
    (G6 (xVar (rb p) a) (yVar (rb p) l)).map (eval z hz) =
      G6 (dworkGamma p ^ 2 * (a*z^3)) (dworkGamma p ^ 2 * (l*z)) := by
  refine (map_G6 (eval z hz).toRingHom _ _).trans ?_
  simp only [eval_ring, xVar, yVar, map_smul, map_pow, eval_T, smul_eq_mul, mul_assoc]

theorem action8 (A : Curve p true) (Q : Tower A.par) :
    Action Q (basis8 p A.l) (G8 ((dworkGamma p ^ 2 * A.a) • T ^ 5)
      ((dworkGamma p ^ 2 * A.b) • T ^ 3) (algebraMap ℂ_[p] _ A.l)) := by
  intro t j
  have h := FKM.action8 (Q.kill_dx t) (Q.kill_dy t) (Q.kill_dz t) (Q.kill_R1 t)
    (Q.kill_R2 t) (Q.kill_R3 t) j
  have hl : A.par.l t = A.l := by simp [par]
  rw [hl] at h
  refine h.trans ?_
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun u : ℂ_[p] => u • basis8 p A.l i)
    (congrFun (congrFun (eval_G8 A.a A.b A.l t.val t.property).symm i) j)

theorem action6 (A : Curve p false) (Q : Tower A.par) :
    Action Q (basis6 p) (G6 (xVar (rb p) A.a) (yVar (rb p) A.l)) := by
  intro t j
  rw [FKM.action6 (Q.kill_dx t) (Q.kill_dy t) (Q.kill_dz t) (Q.kill_R1 t) (Q.kill_R3 t)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hl : A.par.l t = A.l*t.val := by simp [par,s]
  rw [hl]
  exact congrArg (fun u : ℂ_[p] => u • basis6 p i)
    (congrFun (congrFun (eval_G6 A.a A.l t.val t.property).symm i) j)

end Dwork.FKM.Curve
