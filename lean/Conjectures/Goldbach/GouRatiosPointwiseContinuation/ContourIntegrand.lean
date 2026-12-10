import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.EulerGlobalBound
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.SelectorTransform
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.PolynomialDecay
open scoped Topology
open Complex Set MeasureTheory Filter
open GouEulerKernel GouEulerContinuation GouReciprocalKernel GouSelectorTransform
namespace GouContourIntegrand
noncomputable section

def integrand (x:ℝ) (q:ℕ) (z:ℂ) : ℂ := (x:ℂ)^z*D q z*M z
def regular (x:ℝ) (q:ℕ) (z:ℂ) : ℂ := (x:ℂ)^z*Dregular q z*M z
def numerator (x:ℝ) (z:ℂ) : ℂ := (x:ℂ)^z*M z*principalRegular z

theorem power_analytic {x:ℝ} (hx:0<x) (z:ℂ) : AnalyticAt ℂ (fun z:ℂ=>(x:ℂ)^z) z :=
  (differentiable_id.const_cpow (Or.inl (by exact_mod_cast hx.ne'))).analyticAt z

theorem regular_analytic {x:ℝ} (hx:0<x) (q:ℕ) {z:ℂ} (hz:0<z.re) : AnalyticAt ℂ (regular x q) z :=
  ((power_analytic hx z).mul (Dregular_analytic q hz)).mul (M_analytic (by linarith))

theorem numerator_analytic {x:ℝ} (hx:0<x) {z:ℂ} (hz:0<z.re) : AnalyticAt ℂ (numerator x) z :=
  ((power_analytic hx z).mul (M_analytic (by linarith))).mul (principalRegular_analytic hz)

theorem numerator_one (x:ℝ) : numerator x 1=(x:ℂ)*M 1 := by
  simp [numerator,principalRegular_one]

theorem regular_eq (x:ℝ) {q:ℕ} (hq:1<q) {z:ℂ} (hz:0<z.re) (hz1:z≠1) : regular x q z=integrand x q z := by
  rw [regular,integrand,Dregular_eq q hq (by intro h; rw [h,Complex.zero_re] at hz; linarith) hz1]

theorem numerator_eq (x:ℝ) {z:ℂ} (hz:0<z.re) (hz1:z≠1) : numerator x z=(z-1)*integrand x 1 z := by
  rw [numerator,principalRegular_eq (by intro h; rw [h,Complex.zero_re] at hz; linarith) hz1,integrand]
  ring

theorem D_diff (q:ℕ) {z:ℂ} (hz:0<z.re) (hz1:z≠1) : DifferentiableAt ℂ (D q) z := by
  have he:DifferentiableAt ℂ (fun z:ℂ=>finiteEuler q (1-z)) z:=
    (finiteEuler_diff q).differentiableAt.comp z ((differentiableAt_const (1:ℂ)).sub differentiableAt_id)
  exact (((differentiableAt_riemannZeta hz1).mul he).mul (FP_analytic q hz).differentiableAt).div_const _

theorem integrand_diff {x:ℝ} (hx:0<x) (q:ℕ) {z:ℂ} (hz:0<z.re) (hz1:z≠1) :
    DifferentiableAt ℂ (integrand x q) z :=
  (((power_analytic hx z).differentiableAt).mul (D_diff q hz hz1)).mul (M_analytic (by linarith)).differentiableAt

theorem integrand_decay {δ x:ℝ} (hδ:0<δ) (hx:1 ≤ x) (q:ℕ) : ∃ C:ℝ,0<C ∧ ∀ u y:ℝ,
    u∈Icc δ (3/2) → 2 ≤ |y| → ‖integrand x q ((u:ℂ)+(y:ℂ)*I)‖ ≤ C/(1+y^2) := by
  obtain ⟨A,hA,hD⟩:=GouEulerGlobalBound.D_large_bound hδ q
  obtain ⟨B,hB,hM⟩:=M_decay δ (3/2) (by linarith)
  obtain ⟨K,hK,hKbd⟩:=GouPolynomialDecay.fourth_exp_decay (show 0<Real.pi/3 by positivity)
  refine ⟨x^(3/2:ℝ)*A*B*K,by positivity,?_⟩
  intro u y hu hy
  have hp:‖(x:ℂ)^((u:ℂ)+(y:ℂ)*I)‖ ≤ x^(3/2:ℝ):=by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0<x)]
    apply Real.rpow_le_rpow_of_exponent_le hx
    simpa using hu.2
  have hd:=hD ((u:ℂ)+(y:ℂ)*I) (by simpa using hu.1) (by simpa using hu.2) (by simpa using hy)
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add] at hd
  have hm:=hM u y hu (by linarith)
  have hpow:|y|^(u+1/2) ≤ (1+|y|)^2:=by
    calc
      _ ≤ |y|^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hu.2])
      _ = |y|^2 := Real.rpow_two _
      _ ≤ _ := by gcongr; linarith [abs_nonneg y]
  have hm':‖M ((u:ℂ)+(y:ℂ)*I)‖ ≤ B*(1+|y|)^2*Real.exp (-(Real.pi/3)*|y|):=by
    apply hm.trans
    gcongr
  rw [integrand,norm_mul,norm_mul]
  calc
    _ ≤ (x^(3/2:ℝ)*(A*(1+|y|)^2))*(B*(1+|y|)^2*Real.exp (-(Real.pi/3)*|y|)) := by gcongr
    _ = (x^(3/2:ℝ)*A*B)*((1+|y|)^4*Real.exp (-(Real.pi/3)*|y|)) := by ring
    _ ≤ (x^(3/2:ℝ)*A*B)*(K/(1+y^2)) := mul_le_mul_of_nonneg_left (hKbd y (by linarith)) (by positivity)
    _ = _ := by ring

theorem integrand_vertical {a x:ℝ} (ha:0<a) (ha1:a≠1) (ha2:a ≤ 3/2) (hx:1 ≤ x) (q:ℕ) :
    VerticalIntegrable (integrand x q) a := by
  obtain ⟨C,hC,hbd⟩:=integrand_decay ha hx q
  apply GouPolynomialDecay.integrable_of_decay ?_ (fun y hy=>hbd a y ⟨le_rfl,ha2⟩ hy)
  apply continuous_iff_continuousAt.mpr
  intro y
  apply (integrand_diff (by linarith : 0<x) q (by simpa using ha) ?_).continuousAt.comp (by fun_prop)
  intro he
  have hh:=congrArg Complex.re he
  exact ha1 (by simpa using hh)

end
end GouContourIntegrand
