import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.BetaIoi

open Set Complex MeasureTheory
namespace SqrtBarnes
noncomputable section

def base (x : ℝ) := (1+(x:ℂ))^(-(3/2:ℂ))
def twist (z : ℂ) (x : ℝ) := (x:ℂ)^(z+1)*base x
def pair (a : ℂ) := Gamma a*Gamma (3/2-a)/Gamma (3/2)

theorem transformed {a : ℂ} (ha : 0 < a.re) (ha' : a.re < 3/2) :
    HasMellin base a (pair a) := by
  have h : a.re < (3/2:ℂ).re := by simpa using ha'
  exact ⟨GouBetaIoi.beta_integrable ha h,GouBetaIoi.beta_eq_gamma ha h⟩

theorem transformed_twist {z a : ℂ} (ha : 0 < (a+(z+1)).re) (ha' : (a+(z+1)).re < 3/2) :
    HasMellin (twist z) a (pair (a+(z+1))) := by
  have hm := transformed ha ha'
  constructor
  · exact MellinConvergent.cpow_smul.mpr hm.1
  · change mellin (fun x : ℝ => (x:ℂ)^(z+1) • base x) a = _
    rw [mellin_cpow_smul,hm.2]

theorem twist_cont (z : ℂ) {x : ℝ} (hx : 0 < x) : ContinuousAt (twist z) x := by
  have h1 : ContinuousAt (fun y : ℝ => (y:ℂ)^(z+1)) x :=
    (continuousAt_cpow_const (a:=(x:ℂ)) (b:=z+1) (Or.inl hx)).comp Complex.continuous_ofReal.continuousAt
  have hb : ContinuousAt base x := by
    apply (continuousAt_cpow_const (a:=1+(x:ℂ)) (b:= -(3/2:ℂ)) (Or.inl (by simp; linarith))).comp
      (f:=fun y : ℝ => 1+(y:ℂ))
    fun_prop
  exact h1.mul hb

theorem beta_product (z : ℂ) (hz : 0 < z.re) (hz' : z.re ≤ 1/8) :
    (∫ x : ℝ in Ioi 0, base x*twist z x) = Gamma (z+2)*Gamma (1-z)/2 := by
  have hprod : (∫ x : ℝ in Ioi 0, base x*twist z x) =
      ∫ x : ℝ in Ioi 0, GouBetaIoi.integrand (z+2) 3 x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' : 0 < x := hx
    have h : 1+(x:ℂ) ≠ 0 := by
      intro he
      have hh := congrArg Complex.re he
      simp at hh
      linarith
    dsimp only [base,twist,GouBetaIoi.integrand]
    rw [show z+2-1=z+1 by ring,
      show (-(3:ℂ))= -(3/2) + -(3/2) by ring,Complex.cpow_add _ _ h]
    ring
  have ht : Gamma (3:ℂ) = 2 := by simpa using Complex.Gamma_nat_eq_factorial 2
  rw [hprod,GouBetaIoi.beta_eq_gamma (by simp; linarith) (by simp; linarith),
    show (3:ℂ)-(z+2)=1-z by ring,ht]

theorem gamma_factor : Gamma (3/2:ℂ)^2 = (Real.pi:ℂ)/4 := by
  have hr : Real.Gamma (3/2:ℝ)^2 = Real.pi/4 := by
    rw [show (3/2:ℝ)=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
    nlinarith only [Real.sq_sqrt Real.pi_pos.le]
  calc
    _ = ((Real.Gamma (3/2:ℝ)^2:ℝ):ℂ) := by rw [Complex.ofReal_pow,←Complex.Gamma_ofReal]; norm_num
    _ = _ := by rw [hr]; push_cast; ring
end
end SqrtBarnes

