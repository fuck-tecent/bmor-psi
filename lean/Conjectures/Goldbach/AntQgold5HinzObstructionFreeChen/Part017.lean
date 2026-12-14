import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part016
import Mathlib.NumberTheory.LSeries.Dirichlet
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part015
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part008
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

section
namespace GoldbachDot.HinzMitsuiZeroAngleLine
open HinzGoldenEulerBoundary HinzGoldenPrincipalGrowth HinzMitsuiUnweightedSector
open HinzVaughan HinzMitsuiShifted HinzAbelContinuation HinzMitsuiFiniteContinuation
open HinzMitsuiSquaredExtension HinzMitsuiFiniteBoundary
open Filter Asymptotics Set Complex
open scoped Topology

 

theorem finite_mode_ne_zero_of_square_local {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (hQ : Q≠⊥) (ψ : MulChar (GI ⧸ Q) ℂ) (hψ : ψ≠1)
    (hcompat : ψ (Ideal.Quotient.mk Q (HinzMitsuiAngle.periodUnit : GI))*wave t 1=1)
    (y : ℝ) (H : ℂ→ℂ)
    (hHhol : DifferentiableAt ℂ H (1+2*I*(y:ℂ)))
    (hHagree : ∀ z : ℂ, 1<z.re → H z=LSeries (twistedCoeff ht hn hr (ψ^2) (2*t)) z) :
    continued (twistedCoeff ht hn hr ψ t) (1+I*(y:ℂ)) ≠ 0 := by
  let F := continued (twistedCoeff ht hn hr ψ t)
  let z (x : ℝ) : ℂ := (x:ℂ)+I*(y:ℂ)
  let w (x : ℝ) : ℂ := (x:ℂ)+2*I*(y:ℂ)
  let L := 𝓝[>] (1:ℝ)
  have hzre (x) : (z x).re = x := by simp [z,Complex.mul_re]
  have hwre (x) : (w x).re = x := by simp [w,Complex.mul_re]
  have hpos : ∀ᶠ x in L, 1 < x := eventually_mem_nhdsWithin
  have hz : Tendsto z L (𝓝 (z 1)) := by
    have hc : Continuous z := by unfold z; fun_prop
    exact hc.continuousAt.continuousWithinAt
  have hw : Tendsto w L (𝓝 (w 1)) := by
    have hc : Continuous w := by unfold w; fun_prop
    exact hc.continuousAt.continuousWithinAt
  have hopen : IsOpen {a : ℂ | (1:ℝ)/2 < a.re} := isOpen_lt continuous_const Complex.continuous_re
  have hFd : DifferentiableAt ℂ F (z 1) :=
    (finite_angular_holomorphic ht hn hr Q ψ hψ t).differentiableAt
      (hopen.mem_nhds (by norm_num [hzre]))
  have hHd : DifferentiableAt ℂ H (w 1) :=
    by simpa [w] using hHhol
  intro hzero
  have hF0 : F (z 1) = 0 := by simpa [F,z] using hzero
  have hF' := hFd.isBigO_sub.comp_tendsto hz
  have hF : (fun x => F (z x)) =O[L] (fun x => x-1) := by
    have hnorm : (fun x => ‖z x-z 1‖) = (fun x => ‖x-1‖) := by
      funext x
      have he : z x-z 1 = ((x-1:ℝ):ℂ) := by unfold z; push_cast; ring
      rw [he,Complex.norm_real,Real.norm_eq_abs]
    rw [← isBigO_norm_right, ← hnorm]
    simpa [Function.comp_def,hF0] using hF'.norm_right
  have hH : (fun x => H (w x)) =O[L] (fun _ => (1:ℝ)) :=
    (hHd.continuousAt.tendsto.comp hw).isBigO_one ℝ
  have hP : (fun x : ℝ => angularL ht hn hr 0 (x:ℂ)) =O[L] (fun x => (x-1)⁻¹) := by
    apply IsBigO.of_bound (2*(17+|idealDensity r s|))
    filter_upwards [hpos,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (1:ℝ)<2))] with x hx hx2
    have hxp : 0 < x-1 := by linarith
    have hpos' : 0 ≤ (17+|idealDensity r s|)/(x-1) := by positivity
    have hxle : x ≤ (2:ℝ) := le_of_lt (mem_Iio.mp hx2)
    have h := (principal_bound ht hn hr hx).trans (mul_le_mul_of_nonneg_right hxle hpos')
    simp only [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hxp.le)]
    convert h using 1 <;> ring
  have hprod := ((hP.pow 3).mul (hF.pow 4)).mul hH
  have hsimple : (fun x : ℝ => ((x-1)⁻¹)^3 * (x-1)^4 * 1) =ᶠ[L] (fun x => x-1) := by
    filter_upwards [hpos] with x hx
    have h : x-1≠0 := sub_ne_zero.mpr hx.ne'
    field_simp
  have hsmall := hprod.congr' (EventuallyEq.rfl) hsimple
  have hlimit : Tendsto (fun x : ℝ => angularL ht hn hr 0 (x:ℂ)^3 * F (z x)^4 * H (w x)) L (𝓝 0) := by
    apply hsmall.trans_tendsto
    have hc : Continuous (fun x : ℝ => x-1) := by fun_prop
    have hh : Tendsto (fun x : ℝ => x-1) L (𝓝 ((1:ℝ)-1)) := hc.continuousAt.continuousWithinAt
    simpa only [sub_self] using hh
  have hnlim := hlimit.norm
  have hlt : ∀ᶠ x : ℝ in L, ‖angularL ht hn hr 0 (x:ℂ)^3 * F (z x)^4 * H (w x)‖ < 1 :=
    hnlim.eventually (Iio_mem_nhds (by norm_num : ‖(0:ℂ)‖ < (1:ℝ)))
  obtain ⟨x,hx,hxs⟩ := (hpos.and hlt).exists
  have h1 : F (z x)=LSeries (twistedCoeff ht hn hr ψ t) (z x) :=
    finite_angular_agrees ht hn hr Q ψ hψ t (by simpa [hzre] using hx)
  have h2 : H (w x)=LSeries (twistedCoeff ht hn hr (ψ^2) (2*t)) (w x) :=
    hHagree (w x) (by simpa [hwre] using hx)
  rw [h1,h2] at hxs
  exact (not_lt_of_ge (finite_boundary_three_four_one ht hn hr Q ψ hcompat hx y)) hxs

 

theorem finite_mode_ne_zero_of_square_nonprincipal {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (hQ : Q≠⊥) (ψ : MulChar (GI ⧸ Q) ℂ) (hψ : ψ≠1)
    (hcompat : ψ (Ideal.Quotient.mk Q (HinzMitsuiAngle.periodUnit : GI))*wave t 1=1)
    (hψ₂ : ψ^2≠1) (y : ℝ) :
    continued (twistedCoeff ht hn hr ψ t) (1+I*(y:ℂ)) ≠ 0 := by
  let H := continued (twistedCoeff ht hn hr (ψ^2) (2*t))
  have hhol : DifferentiableOn ℂ H {z : ℂ | (1:ℝ)/2<z.re} :=
    finite_angular_holomorphic ht hn hr Q _ hψ₂ _
  have hopen : IsOpen {z : ℂ | (1:ℝ)/2<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hpoint : (1+2*I*(y:ℂ)) ∈ {z : ℂ | (1:ℝ)/2<z.re} := by
    norm_num [Complex.mul_re]
  exact finite_mode_ne_zero_of_square_local ht hn hr Q hQ ψ hψ hcompat y H
    (hhol.differentiableAt (hopen.mem_nhds hpoint))
    (fun z hz=>finite_angular_agrees ht hn hr Q _ hψ₂ _ hz)

 

theorem zero_angular_ne_zero_on_one_of_square_nonprincipal {r s : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (hQ : Q≠⊥) (ψ : MulChar (GI ⧸ Q) ℂ)
    (hcompat : ψ (Ideal.Quotient.mk Q (HinzMitsuiAngle.periodUnit : GI))=1)
    (hψ₂ : ψ^2≠1) (y : ℝ) :
    continued (twistedCoeff ht hn hr ψ 0) (1+I*(y:ℂ)) ≠ 0 := by
  have hψ : ψ≠1 := fun h=>hψ₂ (by simp [h])
  exact finite_mode_ne_zero_of_square_nonprincipal ht hn hr Q hQ ψ hψ
    (by simp [hcompat,wave]) hψ₂ y

end GoldbachDot.HinzMitsuiZeroAngleLine

end

section
namespace GoldbachDot.HinzMitsuiZeroAnglePrincipal
open HinzVaughan HinzMitsuiAngle HinzAbelContinuation HinzMitsuiNormGrouping HinzMitsuiAngularSeries
open HinzMitsuiAngularContinuation HinzGoldenEuler HinzGoldenEulerBoundary
open HinzMitsuiPrincipalDeletion HinzMitsuiFiniteEuler HinzMitsuiFiniteContinuation
open HinzMitsuiFiniteRemoval HinzMitsuiModes HinzMitsuiShifted HinzMitsuiZeroAngleLine
open HinzMitsuiUnweightedSector
open scoped Classical NumberField BigOperators
open Complex Set

local instance : Fact (¬IsSquare (QuadraticAlgebra.discr (1:ℚ) 1)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

 

noncomputable def principalUnit {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (z : ℂ) : ℂ :=
    continued (centeredCoeff ht hn hr 0) z + (idealDensity r s:ℂ)*riemannZeta z

theorem principalUnit_agrees {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (z : ℂ) (hz : 1<z.re) :
    principalUnit ht hn hr z = LSeries (angularCoeff ht hn hr 0) z := by
  rw [principalUnit,centered_agrees ht hn hr 0 hz,←LSeries_one_eq_riemannZeta hz]
  let ρ : ℂ := idealDensity r s
  have h₀ := (centered_summable ht hn hr 0 hz).hasSum
  have h₁ := (LSeriesSummable_one_iff.mpr hz).hasSum.mul_left ρ
  have h := (h₀.add h₁)
  have he (n : ℕ) : LSeries.term (angularCoeff ht hn hr 0) z n =
      LSeries.term (centeredCoeff ht hn hr 0) z n + ρ*LSeries.term 1 z n := by
    by_cases hn₀ : n=0
    · subst n; simp only [LSeries.term_zero,mul_zero,add_zero]
    · rw [LSeries.term_of_ne_zero hn₀,LSeries.term_of_ne_zero hn₀,LSeries.term_of_ne_zero hn₀]
      simp [centeredCoeff,modeDensity,ρ]
      ring
  have hh : HasSum (LSeries.term (angularCoeff ht hn hr 0) z)
      (LSeries (centeredCoeff ht hn hr 0) z + ρ * LSeries 1 z) := by
    rw [show LSeries.term (angularCoeff ht hn hr 0) z = _ from funext he]
    exact h
  exact hh.tsum_eq.symm

noncomputable def principalRemoved {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) (z : ℂ) : ℂ :=
  principalUnit ht hn hr z * ∏ p∈badHeight Q,localFactor ht hn hr 0 p z

theorem principalRemoved_differentiableAt {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) {z : ℂ} (hz : (1:ℝ)/2<z.re) (hz' : z≠1) :
    DifferentiableAt ℂ (principalRemoved ht hn hr Q) z := by
  have hopen : IsOpen {z : ℂ | (1:ℝ)/2<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have he := (angular_centered_holomorphic ht hn hr 0).differentiableAt (hopen.mem_nhds hz)
  unfold principalRemoved principalUnit
  refine (he.add ((differentiableAt_const _).mul (differentiableAt_riemannZeta hz'))).mul ?_
  apply DifferentiableAt.fun_finsetProd
  intro p _
  have hn0 : (Ideal.absNorm p.asIdeal:ℂ)≠0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr p.ne_bot)
  have hh : DifferentiableAt ℂ (fun y : ℂ=>(Ideal.absNorm p.asIdeal:ℂ)^(-y)) z :=
    (differentiableAt_id (x:=z)).neg.const_cpow (Or.inl hn0)
  have hc₁ : DifferentiableAt ℂ (fun _ : ℂ=>(1:ℂ)) z := differentiableAt_const _
  have hc₂ : DifferentiableAt ℂ (fun _ : ℂ=>idealMode ht hn hr 0 (fromHeight p)) z :=
    differentiableAt_const _
  exact hc₁.sub (hc₂.mul hh)
theorem principalRemoved_agrees {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (hQ : Q≠⊥)
    (z : ℂ) (hz : 1<z.re) :
    principalRemoved ht hn hr Q z=LSeries (twistedCoeff ht hn hr (1 : MulChar (GI ⧸ Q) ℂ) 0) z := by
  have hperiod : (1 : MulChar (GI ⧸ Q) ℂ) (Ideal.Quotient.mk Q (periodUnit : GI))*wave 0 1=1 := by
    rw [MulChar.one_apply (periodUnit.isUnit.map (Ideal.Quotient.mk Q))]
    simp [wave]
  let w := twistedIdeal ht hn hr (1 : MulChar (GI ⧸ Q) ℂ) 0
  let l (p : PS) := localFactor ht hn hr 0 p z
  let c (p : PS) := if p∈badHeight Q then l p else 1
  have h0 : w ⊥=0 := by simp [w,twistedIdeal]
  obtain ⟨hP,hS⟩ := weightedTransport w (twistedIdeal_mul ht hn hr _ hperiod)
    (twistedIdeal_one ht hn hr _ hperiod) h0 (twistedIdeal_norm_le ht hn hr _) z hz
  have h1 : HasProd (fun p=>c p) (∏ p∈badHeight Q,l p) := by
    have hh : HasProd c (∏ p∈badHeight Q,c p) :=
      hasProd_prod_of_ne_finset_one (fun p hp=>ite_eq_right hp)
    have he : (∏ p∈badHeight Q,c p)=∏ p∈badHeight Q,l p :=
      Finset.prod_congr rfl fun p hp=>ite_eq_left hp
    exact he ▸ hh
  have hu := goldenAngularEuler_hasProd ht hn hr 0 z hz
  rw [angularCoeff_tsum_eq ht hn hr 0 z hz,←principalUnit_agrees ht hn hr z hz] at hu
  have h2 := hu.mul h1
  have hl (p : PS) :
      (1-idealMode ht hn hr 0 (toGoldenIdeals p.asIdeal)*(Ideal.absNorm p.asIdeal:ℂ)^(-z))⁻¹*c p =
      (1-w (toGoldenIdeals p.asIdeal)*(Ideal.absNorm p.asIdeal:ℂ)^(-z))⁻¹ := by
    change (l p)⁻¹*c p = (1-w (fromHeight p)*(Ideal.absNorm p.asIdeal:ℂ)^(-z))⁻¹
    rw [show w (fromHeight p) = if fromHeight p ∣ Q then 0 else idealMode ht hn hr 0 (fromHeight p)
      from principal_local_twist ht hn hr hQ (fromHeight_prime p) (k:=0) (by simp)]
    by_cases hp : p∈badHeight Q
    · unfold c
      rw [ite_eq_left hp,ite_eq_left ((mem_badHeight hQ).mp hp),zero_mul,sub_zero,inv_one]
      exact inv_mul_cancel₀ (localFactor_ne_zero ht hn hr 0 p (zero_lt_one.trans hz))
    · unfold c
      rw [ite_eq_right hp,ite_eq_right (fun h=>hp ((mem_badHeight hQ).mpr h)),mul_one]
      rfl
  have h3 := h2.congr_fun (fun p=>(hl p).symm)
  have h4 := h3.unique hP
  rw [weightedCoeff_tsum w h0 z hS] at h4
  exact h4


 

theorem zero_angular_quadratic_ne_zero_off_real {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (hQ : Q≠⊥) (ψ : MulChar (GI ⧸ Q) ℂ)
    (hψ : ψ≠1) (hψ₂ : ψ^2=1)
    (hcompat : ψ (Ideal.Quotient.mk Q (periodUnit : GI))=1) {y : ℝ} (hy : y≠0) :
    continued (twistedCoeff ht hn hr ψ 0) (1+I*(y:ℂ)) ≠ 0 := by
  have hy₁ : (1+2*I*(y:ℂ))≠1 := by
    intro h; have hh := congrArg Complex.im h
    simp [Complex.mul_im] at hh
    exact hy (by linarith)
  refine finite_mode_ne_zero_of_square_local ht hn hr Q hQ ψ hψ ?_ y (principalRemoved ht hn hr Q) ?_ ?_
  · simp [hcompat,wave]
  · exact principalRemoved_differentiableAt ht hn hr Q (by norm_num [Complex.mul_re]) hy₁
  · intro z hz
    simpa [hψ₂] using principalRemoved_agrees ht hn hr Q hQ z hz

end GoldbachDot.HinzMitsuiZeroAnglePrincipal

end

section
namespace GoldbachDot.HinzPrincipalPole
open Complex HinzMitsuiUnweightedSector HinzMitsuiNormGrouping
open HinzAbelContinuation HinzMitsuiAngularContinuation HinzMitsuiZeroAnglePrincipal
open HinzGoldenEulerBoundary HinzGoldenEuler Filter Asymptotics
open scoped Topology

noncomputable def regularZeta (z : ℂ) : ℂ :=
  ((z-1)*(completedRiemannZeta₀ z - 1/z)+1)*(Gammaℝ z)⁻¹

theorem regularZeta_one : regularZeta 1=1 := by simp [regularZeta,Gammaℝ_one]

theorem regularZeta_deriv {z : ℂ} (hz : z≠0) : DifferentiableAt ℂ regularZeta z := by
  unfold regularZeta
  have hc : DifferentiableAt ℂ completedRiemannZeta₀ z := differentiable_completedZeta₀ z
  have hquot : DifferentiableAt ℂ (fun w : ℂ => 1/w) z :=
    (differentiableAt_const (c:=(1:ℂ))).div differentiableAt_id hz
  exact (((differentiableAt_id.sub_const 1).mul (hc.sub hquot)).add_const 1).mul
    (differentiable_Gammaℝ_inv z)

theorem regularZeta_eq {z : ℂ} (h0 : z≠0) (h1 : z≠1) :
    regularZeta z = (z-1)*riemannZeta z := by
  rw [regularZeta,riemannZeta_def_of_ne_zero h0,completedRiemannZeta_eq]
  have hz' : 1-z ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp [hz']
  ring

noncomputable def regularPrincipal {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (z : ℂ) : ℂ :=
  (z-1)*continued (centeredCoeff ht hn hr 0) z+(idealDensity r s:ℂ)*regularZeta z

theorem regularPrincipal_holomorphic {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    DifferentiableOn ℂ (regularPrincipal ht hn hr) {z : ℂ | 1/2<z.re} := by
  intro z hz
  have hz' : (1:ℝ)/2<z.re := hz
  have z0 : z≠0 := fun h => by subst z; norm_num at hz'
  have H := (angular_centered_holomorphic ht hn hr 0 z hz)
  unfold regularPrincipal
  exact (((differentiableWithinAt_id.sub_const 1).mul H).add
    ((regularZeta_deriv z0).differentiableWithinAt.const_mul (idealDensity r s:ℂ)))

theorem regularPrincipal_one {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    regularPrincipal ht hn hr 1≠0 := by
  have hρ : 0 < idealDensity r s := by
    unfold idealDensity
    exact div_pos (Real.log_pos (by nlinarith)) (by linarith)
  simpa [regularPrincipal, regularZeta_one] using hρ.ne'

theorem regularPrincipal_agrees {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {z : ℂ} (hz : 1<z.re) :
    regularPrincipal ht hn hr z = (z-1)*angularL ht hn hr 0 z := by
  have h0 : z≠0 := fun h => by subst z; norm_num at hz
  have h1 : z≠1 := fun h => by subst z; norm_num at hz
  rw [regularPrincipal,regularZeta_eq h0 h1, angularL, angularCoeff_tsum_eq ht hn hr 0 z hz,
    ← principalUnit_agrees ht hn hr z hz, principalUnit]
  ring


theorem principal_logDeriv_remainder {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℝ in 𝓝[>] (1:ℝ),
      |(logDeriv (angularL ht hn hr 0) (x:ℂ)).re + (x-1)⁻¹| ≤ C := by
  let F := regularPrincipal ht hn hr
  let L := 𝓝[>] (1:ℝ)
  have hopen : IsOpen {z : ℂ | (1:ℝ)/2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have ha : AnalyticAt ℂ F 1 :=
    (regularPrincipal_holomorphic ht hn hr).analyticOnNhd hopen 1 (by norm_num)
  have hn1 : F 1≠0 := regularPrincipal_one ht hn hr
  have hcont : ContinuousAt (logDeriv F) 1 := by
    rw [show logDeriv F = fun z => deriv F z / F z from rfl]
    exact ha.deriv.continuousAt.div ha.continuousAt hn1
  have hline : Tendsto (fun x : ℝ => (x:ℂ)) L (𝓝 (1:ℂ)) := by
    have hc : Continuous (fun x : ℝ => (x:ℂ)) := by fun_prop
    exact hc.continuousAt.continuousWithinAt
  let C := ‖logDeriv F 1‖+1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  have hder : ∀ᶠ x : ℝ in L, ‖logDeriv F (x:ℂ)‖ ≤ C := by
    have htend := (hcont.tendsto.comp hline).norm
    exact (htend.eventually (Iio_mem_nhds (show ‖logDeriv F 1‖ < C by dsimp [C]; linarith))).mono
      fun x hx => le_of_lt hx
  have hnz : ∀ᶠ x : ℝ in L, F (x:ℂ) ≠ 0 :=
    (ha.continuousAt.tendsto.comp hline).eventually
      (isOpen_compl_singleton.mem_nhds (by simpa using hn1))
  have hxpos : ∀ᶠ x : ℝ in L, 1 < x := eventually_mem_nhdsWithin
  filter_upwards [hder,hnz,hxpos] with x hxder hxne hx
  have hxC : 1<(x:ℂ).re := by simpa using hx
  have hx' : (x:ℂ)-1 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hx.ne'
  have hopen' : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have he : angularL ht hn hr 0 =ᶠ[𝓝 (x:ℂ)] fun w => F w/(w-1) := by
    filter_upwards [hopen'.mem_nhds hxC] with w hw
    have hw1 : w-1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hw)
    simp only [F,regularPrincipal_agrees ht hn hr hw]
    field_simp
  have hdF : DifferentiableAt ℂ F (x:ℂ) :=
     (regularPrincipal_holomorphic ht hn hr).differentiableAt (hopen.mem_nhds (by
       change (1:ℝ)/2 < (x:ℂ).re
       simp only [Complex.ofReal_re]
       linarith))
  have hdX : DifferentiableAt ℂ (fun w : ℂ => w-1) (x:ℂ) := differentiableAt_id.sub_const _
  have heq : logDeriv (angularL ht hn hr 0) (x:ℂ) = logDeriv F (x:ℂ) - ((x:ℂ)-1)⁻¹ := by
    rw [(logDeriv_congr_nhds he).eq_of_nhds]
    change logDeriv (F / fun w : ℂ => w-1) (x:ℂ) = _
    rw [logDeriv_div (x:ℂ) hxne hx' hdF hdX]
    have hdx : HasDerivAt (fun w : ℂ => w-1) 1 (x:ℂ) := (hasDerivAt_id _).sub_const _
    have hdl : logDeriv (fun w : ℂ => w-1) (x:ℂ) = ((x:ℂ)-1)⁻¹ := by
      rw [logDeriv_apply, hdx.deriv,one_div]
    rw [hdl]
  rw [heq,Complex.sub_re,← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
    Complex.ofReal_re,sub_add_cancel]
  exact (abs_re_le_norm _).trans hxder

end GoldbachDot.HinzPrincipalPole

end

section
namespace GoldbachDot.HinzPrincipalLine
open HinzGoldenEulerBoundary HinzGoldenPrincipalGrowth HinzGoldenEuler HinzPrincipalPole HinzMitsuiZeroAnglePrincipal
open HinzMitsuiNormGrouping HinzMitsuiAngularContinuation HinzMitsuiAngularSeries
open HinzMitsuiUnweightedSector HinzAbelContinuation
open Filter Asymptotics Set Complex
open scoped Topology

theorem principal_ne_zero_off_pole {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {y : ℝ} (hy : y≠0) :
    principalUnit ht hn hr (1+I*(y:ℂ)) ≠ 0 := by
  let F := principalUnit ht hn hr
  let H := F
  let z (x : ℝ) : ℂ := (x:ℂ)+I*(y:ℂ)
  let w (x : ℝ) : ℂ := (x:ℂ)+2*I*(y:ℂ)
  let L := 𝓝[>] (1:ℝ)
  have hzre (x) : (z x).re = x := by simp [z,Complex.mul_re]
  have hwre (x) : (w x).re = x := by simp [w,Complex.mul_re]
  have hpos : ∀ᶠ x in L, 1 < x := eventually_mem_nhdsWithin
  have hz : Tendsto z L (𝓝 (z 1)) := by
    have hc : Continuous z := by unfold z; fun_prop
    exact hc.continuousAt.continuousWithinAt
  have hw : Tendsto w L (𝓝 (w 1)) := by
    have hc : Continuous w := by unfold w; fun_prop
    exact hc.continuousAt.continuousWithinAt
  have hopen : IsOpen {a : ℂ | (1:ℝ)/2 < a.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd (u : ℂ) (hu : (1:ℝ)/2<u.re) (hub : u≠1) : DifferentiableAt ℂ F u := by
    have hloc : u ∈ {z : ℂ | (1:ℝ)/2<z.re} := hu
    have hlocal := (angular_centered_holomorphic ht hn hr 0).differentiableAt (hopen.mem_nhds hloc)
    exact hlocal.add ((differentiableAt_riemannZeta hub).const_mul ((idealDensity r s):ℂ))
  have hz1 : z 1≠1 := by
    intro he
    have hi := congrArg Complex.im he
    simp [z,Complex.mul_im] at hi
    exact hy hi
  have hw1 : w 1≠1 := by
    intro he
    have hi := congrArg Complex.im he
    simp [w,Complex.mul_im] at hi
    exact hy hi
  have hFd : DifferentiableAt ℂ F (z 1) := hd _ (by norm_num [hzre]) hz1
  have hHd : DifferentiableAt ℂ H (w 1) := hd _ (by norm_num [hwre]) hw1
  intro hzero
  have hF0 : F (z 1) = 0 := by simpa [F,z] using hzero
  have hF' := hFd.isBigO_sub.comp_tendsto hz
  have hF : (fun x => F (z x)) =O[L] (fun x => x-1) := by
    have hnorm : (fun x => ‖z x-z 1‖) = (fun x => ‖x-1‖) := by
      funext x
      have he : z x-z 1 = ((x-1:ℝ):ℂ) := by unfold z; push_cast; ring
      rw [he,Complex.norm_real,Real.norm_eq_abs]
    rw [← isBigO_norm_right, ← hnorm]
    simpa [Function.comp_def,hF0] using hF'.norm_right
  have hH : (fun x => H (w x)) =O[L] (fun _ => (1:ℝ)) :=
    (hHd.continuousAt.tendsto.comp hw).isBigO_one ℝ
  have hP : (fun x : ℝ => angularL ht hn hr 0 (x:ℂ)) =O[L] (fun x => (x-1)⁻¹) := by
    apply IsBigO.of_bound (2*(17+|idealDensity r s|))
    filter_upwards [hpos,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (1:ℝ)<2))] with x hx hx2
    have hxp : 0 < x-1 := by linarith
    have hpos' : 0 ≤ (17+|idealDensity r s|)/(x-1) := by positivity
    have hxle : x ≤ (2:ℝ) := le_of_lt (mem_Iio.mp hx2)
    have h := (principal_bound ht hn hr hx).trans (mul_le_mul_of_nonneg_right hxle hpos')
    simp only [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hxp.le)]
    convert h using 1 <;> ring
  have hprod := ((hP.pow 3).mul (hF.pow 4)).mul hH
  have hsimple : (fun x : ℝ => ((x-1)⁻¹)^3 * (x-1)^4 * 1) =ᶠ[L] (fun x => x-1) := by
    filter_upwards [hpos] with x hx
    have h : x-1≠0 := sub_ne_zero.mpr hx.ne'
    field_simp
  have hsmall := hprod.congr' (EventuallyEq.rfl) hsimple
  have hlimit : Tendsto (fun x : ℝ => angularL ht hn hr 0 (x:ℂ)^3 * F (z x)^4 * H (w x)) L (𝓝 0) := by
    apply hsmall.trans_tendsto
    have hc : Continuous (fun x : ℝ => x-1) := by fun_prop
    have hh : Tendsto (fun x : ℝ => x-1) L (𝓝 ((1:ℝ)-1)) := hc.continuousAt.continuousWithinAt
    simpa only [sub_self] using hh
  have hnlim := hlimit.norm
  have hlt : ∀ᶠ x : ℝ in L, ‖angularL ht hn hr 0 (x:ℂ)^3 * F (z x)^4 * H (w x)‖ < 1 :=
    hnlim.eventually (Iio_mem_nhds (by norm_num : ‖(0:ℂ)‖ < (1:ℝ)))
  obtain ⟨x,hx,hxs⟩ := (hpos.and hlt).exists
  have h1 : F (z x)=angularL ht hn hr 0 (z x) := by
    dsimp only [F]
    rw [principalUnit_agrees ht hn hr (z x) (by simpa [hzre] using hx),angularL,
      HinzGoldenEuler.angularCoeff_tsum_eq ht hn hr 0 (z x) (by simpa [hzre] using hx)]
  have h2 : H (w x)=angularL ht hn hr 0 (w x) := by
    dsimp only [H,F]
    rw [principalUnit_agrees ht hn hr (w x) (by simpa [hwre] using hx),angularL,
      HinzGoldenEuler.angularCoeff_tsum_eq ht hn hr 0 (w x) (by simpa [hwre] using hx)]
  rw [h1,h2] at hxs
  exact (not_lt_of_ge (by simpa using boundary_euler_three_four_one ht hn hr 0 hx y)) hxs

end GoldbachDot.HinzPrincipalLine

end

section
namespace GoldbachDot.HinzEulerDerivative
open Complex Set Filter

noncomputable def localPower (n : ℝ) (w z : ℂ) : ℂ :=
  w * exp (-z*(Real.log n:ℂ))

theorem norm_localPower {n : ℝ} (hn : 0<n) (w z : ℂ) :
    ‖localPower n w z‖ = ‖w‖*n^(-z.re) := by
  rw [localPower,norm_mul,norm_exp,Real.rpow_def_of_pos hn]
  simp only [neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  rw [show -z.re * Real.log n = Real.log n * -z.re by ring]

theorem localPower_small {n : ℝ} (hn : 2≤n) {w z : ℂ} (hw : ‖w‖≤1) (hz : 1≤z.re) :
    ‖localPower n w z‖ ≤ 1/2 := by
  have hn0 : 0<n := by linarith
  rw [norm_localPower hn0]
  calc
    _ ≤ n^(-z.re) := mul_le_of_le_one_left (by positivity) hw
    _ ≤ n^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ 1/2 := by rw [Real.rpow_neg_one]; exact (inv_le_inv₀ hn0 (by norm_num)).mpr hn |>.trans_eq (by norm_num)

noncomputable def localLog (n : ℝ) (w z : ℂ) : ℂ := -log (1-localPower n w z)

noncomputable def localSlope (n : ℝ) (w z : ℂ) : ℂ :=
  -(Real.log n:ℂ)*localPower n w z/(1-localPower n w z)

theorem localLog_hasDerivAt {n : ℝ} (hn : 2≤n) {w z : ℂ} (hw : ‖w‖≤1) (hz : 1≤z.re) :
    HasDerivAt (localLog n w) (localSlope n w z) z := by
  have hU := localPower_small hn hw hz
  have hslit : 1-localPower n w z ∈ slitPlane := by
    rw [sub_eq_add_neg]
    apply mem_slitPlane_of_norm_lt_one
    simpa using lt_of_le_of_lt hU (by norm_num : (1/2:ℝ)<1)
  have he : HasDerivAt (fun x : ℂ => -x*(Real.log n:ℂ)) (-(Real.log n:ℂ)) z := by
    simpa using (hasDerivAt_id z).neg.mul_const (Real.log n:ℂ)
  have hp : HasDerivAt (localPower n w) (-(Real.log n:ℂ)*localPower n w z) z := by
    convert he.cexp.const_mul w using 1
    · rfl
    · simp only [localPower]; ring
  have h := (Complex.hasDerivAt_log hslit).comp z (hasDerivAt_const z (1:ℂ) |>.sub hp)
  convert h.neg using 1
  · rfl
  · simp only [localSlope,zero_sub,neg_mul,neg_neg,div_eq_mul_inv]
    ring

theorem localSlope_bound {n : ℝ} (hn : 2≤n) {w z : ℂ} (hw : ‖w‖≤1) (hz : 1≤z.re) :
    ‖localSlope n w z‖ ≤ 2*Real.log n*n^(-z.re) := by
  have hu := localPower_small hn hw hz
  have hden : (1:ℝ)/2 ≤ ‖1-localPower n w z‖ := by
    have hh := norm_sub_norm_le (1:ℂ) (localPower n w z)
    rw [norm_one] at hh
    linarith
  have hn0 : 0<n := by linarith
  have hlog : 0≤Real.log n := Real.log_nonneg (by linarith)
  unfold localSlope
  rw [norm_div,norm_mul,norm_neg,Complex.norm_of_nonneg hlog,norm_localPower hn0]
  have hnum : Real.log n * (‖w‖ * n ^ (-z.re)) ≤ Real.log n * n^(-z.re) :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hw) hlog
  calc
    _ ≤ (Real.log n*n^(-z.re))/(1/2) :=
      (div_le_div_of_nonneg_right hnum (by linarith)).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden)
    _ = _ := by ring


open scoped Topology

theorem euler_log_hasDerivAt {ι : Type*} (N : ι → ℝ) (W : ι → ℂ)
    (hN : ∀ j, 2≤N j) (hW : ∀ j, ‖W j‖≤1)
    (hsum : ∀ σ : ℝ, 1<σ → Summable fun j => (N j)^(-σ))
    {z : ℂ} (hz : 1<z.re) :
    HasDerivAt (fun s => ∑' j, localLog (N j) (W j) s)
      (∑' j, localSlope (N j) (W j) z) z := by
  let β := (1+z.re)/2
  let ε := (β-1)/2
  have hβ : 1<β := by dsimp [β]; linarith
  have hε : 0<ε := by dsimp [ε]; linarith
  have hσ : 1<β-ε := by dsimp [ε]; linarith
  let T := {s : ℂ | β < s.re}
  have hT : IsOpen T := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ T := convex_halfSpace_re_gt β
  have hzT : z∈T := by change β<z.re; dsimp [β]; linarith
  have hu : Summable fun j => ‖localPower (N j) (W j) z‖ := by
    refine (hsum z.re hz).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    rw [norm_localPower (show 0<N j by linarith [hN j])]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith [hN j]) _) (hW j)
  have hu' : Summable fun j => localLog (N j) (W j) z := hu.of_norm.clog_one_sub.neg
  have hb (j) (s : ℂ) (hs : s∈T) :
      ‖localSlope (N j) (W j) s‖ ≤ (2/ε)*(N j)^(-(β-ε)) := by
    have hs' : β<s.re := hs
    have hNs : 0<N j := by linarith [hN j]
    have hNL : 1≤N j := by linarith [hN j]
    have hl := Real.log_le_rpow_div hNs.le hε
    have hM : (N j)^(-s.re) ≤ (N j)^(-β) :=
      Real.rpow_le_rpow_of_exponent_le hNL (neg_le_neg hs'.le)
    calc
      _ ≤ 2*Real.log (N j)*(N j)^(-s.re) :=
         localSlope_bound (hN j) (hW j) (hβ.le.trans hs'.le)
      _ ≤ 2*Real.log (N j)*(N j)^(-β) :=
         mul_le_mul_of_nonneg_left hM (mul_nonneg (by norm_num) (Real.log_nonneg hNL))
      _ ≤ 2*((N j)^ε/ε)*(N j)^(-β) :=
         mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num)) (by positivity)
      _ = (2/ε)*((N j)^ε*(N j)^(-β)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hNs,show ε + -β = -(β-ε) by ring]
  exact hasDerivAt_tsum_of_isPreconnected ((hsum _ hσ).mul_left (2/ε)) hT
    hconv.isPreconnected (fun j s hs => localLog_hasDerivAt (hN j) (hW j)
      (hβ.le.trans (show β<s.re from hs).le)) hb hzT hu' hzT

theorem logDeriv_euler {ι : Type*} (N : ι → ℝ) (W : ι → ℂ)
    (hN : ∀ j, 2≤N j) (hW : ∀ j, ‖W j‖≤1)
    (hsum : ∀ σ : ℝ, 1<σ → Summable fun j => (N j)^(-σ))
    {z : ℂ} (hz : 1<z.re) :
    logDeriv (fun s => exp (∑' j, localLog (N j) (W j) s)) z =
      ∑' j, localSlope (N j) (W j) z := by
  rw [logDeriv_apply,(euler_log_hasDerivAt N W hN hW hsum hz).cexp.deriv]
  field_simp [Complex.exp_ne_zero]


theorem summable_localSlope_norm {ι : Type*} (N : ι → ℝ) (W : ι → ℂ)
    (hN : ∀ j, 2≤N j) (hW : ∀ j, ‖W j‖≤1)
    (hsum : ∀ σ : ℝ, 1<σ → Summable fun j => (N j)^(-σ))
    {z : ℂ} (hz : 1<z.re) :
    Summable fun j => ‖localSlope (N j) (W j) z‖ := by
  let ε := (z.re-1)/2
  have hε : 0<ε := by dsimp [ε]; linarith
  have hσ : 1<z.re-ε := by dsimp [ε]; linarith
  refine ((hsum _ hσ).mul_left (2/ε)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro j
  have hNj : 0<N j := by linarith [hN j]
  calc
    _ ≤ 2*Real.log (N j)*(N j)^(-z.re) := localSlope_bound (hN j) (hW j) hz.le
    _ ≤ 2*((N j)^ε / ε)*(N j)^(-z.re) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hNj.le hε) (by norm_num))
        (Real.rpow_nonneg hNj.le _)
    _ = (2/ε)*((N j)^ε*(N j)^(-z.re)) := by ring
    _ = _ := by rw [← Real.rpow_add hNj,show ε + -z.re = -(z.re-ε) by ring]

end GoldbachDot.HinzEulerDerivative

end
