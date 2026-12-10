import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveConductorCriticalThreshold.Conditional
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveConductorCriticalThreshold.ResidualBridge
import Mathlib.NumberTheory.LSeries.Nonvanishing

namespace RatiosThreshold.Analytic
open MeasureTheory
open scoped Classical
noncomputable section

def g : ℂ → ℂ := fun z => if z=1 then 1 else (z-1)*riemannZeta z

def Zreg := fun (q : ℕ) (z : ℂ) =>
      g z * ∏ p ∈ q.primeFactors, (1-(p : ℂ)^(-z))

def U := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ)*Zreg q (a+b)*Bq q a b s t -
        Hq q a b*Zreg q (2-a-b)*Bq q (1-b) (1-a) s t

def model := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      let v := a+b-1
      if v=0 then deriv (fun z : ℂ => U q (a+z/2) (b+z/2) s t) 0 else U q a b s t/v

def modelConstant (η : ℝ) := 1152*(1+2*72^2)*(120 : ℝ)^28*Real.exp 50*(1+1/(2*η))
def ModelEstimate : Prop :=
    RiemannHypothesis → ∀ (η T : ℝ), 0 < η → η ≤ 1/16 → 0 ≤ T →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ a b s t : ℂ,
      3/8 ≤ a.re → a.re ≤ 5/8 → 3/8 ≤ b.re → b.re ≤ 5/8 →
      s.re = 1/2+η → t.re = 1/2+η →
      |a.im| ≤ T → |b.im| ≤ T → |s.im| ≤ T → |t.im| ≤ T →
      ‖model q a b s t‖ ≤ modelConstant η*(q : ℝ)^6*(4+4*T)^32
def TrueAverage : Prop :=
by
  classical
  exact
    ∀ (η r T : ℝ), 0 < η → η ≤ 1/16 → 1/2 < r → r ≤ 3/2 → 0 ≤ T →
    let j := (3/2 : ℝ)*Real.log (r/η)-(r-η)
    let h := 2*(r-η)+5*((3/2)*(r-η)-(r^2-η^2)/2)
    let D := (1+1/(r-1/2))*Real.exp (h+4*j)
    ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ a b s t : ℂ,
      3/8 ≤ a.re → a.re ≤ 5/8 → 3/8 ≤ b.re → b.re ≤ 5/8 →
      s.re = 1/2+η → t.re = 1/2+η →
      |a.im| ≤ T → |b.im| ≤ T → |s.im| ≤ T → |t.im| ≤ T →
      ‖∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ.LFunction a*(star χ).LFunction b/(χ.LFunction s*(star χ).LFunction t)‖ ≤
        36*D^2*(q : ℝ)^(3-a.re-b.re+j)*(2+T)^j*(1+T)^2

/- The conductor-one argument also appears in GouRatiosPointwiseContinuation/MainAnalytic.lean, grh_implies_rh, upstream revision 973bfd11. -/
theorem zeta_RH (rh : GRH) : RiemannHypothesis := by
  intro z hz hnontrivial _
  have hp : 0<z.re := by
    by_contra! h
    exact hnontrivial ((riemannZeta_eq_zero_iff_of_re_nonpos h).mp hz)
  have hl : z.re < 1 := by
    by_contra! h
    exact riemannZeta_ne_zero_of_one_le_re h hz
  exact rh 1 (1 : DirichletCharacter ℂ 1) z hp hl (by simpa using hz)

theorem model_eq (q : ℕ) [NeZero q] {a b : ℂ} (s t : ℂ) (ha : a+b≠1) :
    model q a b s t = regularMain q a b s t := by
  have h := RatiosThreshold.off_diagonal_model ha riemannZeta
    (fun z : ℂ => ∏ p ∈ q.primeFactors, (1-(p:ℂ)^(-z)))
    ((prim q).card:ℂ) (Hq q a b) (Bq q a b s t) (Bq q (1-b) (1-a) s t)
  unfold model
  rw [ite_eq_right (sub_ne_zero.mpr ha)]
  exact h

theorem strip_from_model (av : TrueAverage) (me : ModelEstimate) : StripEstimate := by
  intro rh η r hη hη' hr hr' j h D C₁ p k q inst hq
  intro z w hz hw hzi hwi a b ha hb hai hbi hne
  change |a.re-1/2|≤1/8 at ha
  change |b.re-1/2|≤1/8 at hb
  have al := abs_le.mp ha
  have bl := abs_le.mp hb
  let L := Real.log (2*(q:ℝ))
  let T := 100*L
  have qpos : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0<q)
  have Lge : Real.log 26 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast (show 26≤2*q by omega))
  have Ltwo := log26_ge_two.trans Lge
  have ht : 0 ≤ T := by dsimp [T]; linarith
  have hh : height q ≤ T := by change 30*L+60 ≤ 100*L; linarith
  have hz' := hzi.trans hh
  have hw' := hwi.trans hh
  have hq' : 3≤q := by omega
  have left : 3/8≤a.re := by linarith
  have right : a.re≤5/8 := by linarith
  have left' : 3/8≤b.re := by linarith
  have right' : b.re≤5/8 := by linarith
  have av' := av η r T hη hη' hr hr' ht q hq' a b z w left right left' right' hz hw hai hbi hz' hw'
  have me' := me (zeta_RH rh) η T hη hη' ht q hq' a b z w left right left' right' hz hw hai hbi hz' hw'
  have hj : 0≤j := by
    have hrdiv : 3 ≤ r/η := (le_div_iff₀ hη).mpr (by linarith)
    have hlog : 1 ≤ Real.log (r/η) := (Real.le_log_iff_exp_le (by positivity)).mpr
      (Real.exp_one_lt_three.le.trans hrdiv)
    dsimp [j]; linarith
  have bound := residual_coarse_of_model (q := (q:ℝ)) (by exact_mod_cast (show 1≤q by omega)) ht hj
    (show 0≤modelConstant η by dsimp [modelConstant]; positivity) a.re b.re left left'
    (R q a b z w) (model q a b z w) av' me'
  rw [model_eq q z w hne] at bound
  change ‖R q a b z w-regularMain q a b z w‖ ≤ (4:ℝ)^k*C₁*(q:ℝ)^p*(1+100*L)^k
  apply bound.trans
  change C₁*(q:ℝ)^p*(4+4*T)^k ≤ _
  have fact : 4+4*T = 4*(1+100*L) := by dsimp [T]; ring
  rw [fact,Real.mul_rpow (by norm_num : (0:ℝ)≤4) (by linarith)]
  apply le_of_eq
  ring
end
end RatiosThreshold.Analytic
