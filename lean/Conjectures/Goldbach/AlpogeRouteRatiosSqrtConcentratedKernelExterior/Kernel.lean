import Mathlib

open Set MeasureTheory
namespace ConcentratedExterior
noncomputable section

def sinc (u : ℝ) : ℝ := if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1))
def weight (u : ℝ) := u^64*Real.exp (84*(1-u))*(sinc u)^2
def point (η y : ℝ) : ℂ := ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
def W (s t : ℂ) := Complex.Gamma (s+1/2)*Complex.Gamma (t+1/2)/Complex.Gamma (s+t+1) *
  mellin (fun x => (weight x : ℂ)) (s+t+1)
@[simp] theorem point_re (η y : ℝ) : (point η y).re = 1/2+η := by simp [point,Complex.mul_re]
@[simp] theorem point_im (η y : ℝ) : (point η y).im = y := by simp [point,Complex.mul_im]
theorem line_cont (η : ℝ) : Continuous (point η) := by unfold point;fun_prop

theorem measurable_W (η : ℝ) (he : 0 < η) :
    Measurable (fun p : ℝ × ℝ => W (point η p.1) (point η p.2)) := by
  let z := fun p : ℝ × ℝ => point η p.1 + point η p.2 + 1
  have hz : Continuous z := ((line_cont η |>.comp continuous_fst).add
    (line_cont η |>.comp continuous_snd)).add continuous_const
  have hw : Measurable weight := by
    have hs : Measurable sinc := by
      unfold sinc
      exact Measurable.ite (measurableSet_singleton (1:ℝ)) measurable_const (by fun_prop)
    unfold weight;fun_prop
  let F := fun v : (ℝ × ℝ) × ℝ =>
    Complex.exp ((Real.log v.2 : ℂ)*(z v.1-1)) * (weight v.2 : ℂ)
  have hf : Measurable F := by dsimp only [F];fun_prop
  have hm : Measurable (fun p : ℝ × ℝ => mellin (fun x => (weight x : ℂ)) (z p)) := by
    have h := hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))
    convert h.measurable using 1
    funext p
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' : 0<x := hx
    have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx'.ne'
    simp only [F,smul_eq_mul,Complex.cpow_def_of_ne_zero hn,Complex.ofReal_log hx'.le]
  have gamma {g : ℝ × ℝ → ℂ} (hg : Continuous g) (hpos : ∀ p, 0<(g p).re) :
      Continuous (fun p => Complex.Gamma (g p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply (Complex.differentiableAt_Gamma _ (fun n hn => ?_)).continuousAt.comp hg.continuousAt
    have hn' := congrArg Complex.re hn
    simp at hn'
    linarith [hpos p, Nat.cast_nonneg (α:=ℝ) n]
  have hs : Continuous (fun p : ℝ × ℝ => point η p.1 + (1/2:ℂ)) :=
    ((line_cont η).comp continuous_fst).add continuous_const
  have ht : Continuous (fun p : ℝ × ℝ => point η p.2 + (1/2:ℂ)) :=
    ((line_cont η).comp continuous_snd).add continuous_const
  exact (((gamma hs (by intro p;simp;linarith)).measurable.mul
    (gamma ht (by intro p;simp;linarith)).measurable).div
    (gamma hz (by intro p;dsimp [z];simp;linarith)).measurable).mul hm
end
end ConcentratedExterior
