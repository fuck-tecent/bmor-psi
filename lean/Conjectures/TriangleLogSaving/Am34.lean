import Conjectures.TriangleLogSaving.Am34.Core
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith

namespace AM34Proof
open AM34Seed
open Filter MeasureTheory Set
open scoped Interval Topology
noncomputable section

def tent (u : ℝ) : ℝ := max 0 (1-|u|)

def tentScaled (T u : ℝ) : ℝ := T*tent (T*u)

def tentWindow (T L u : ℝ) : ℝ := (tentScaled T (u-L)+tentScaled T (u+L))/2

def tentAmp (T : ℝ) (z : ℂ) : ℂ :=
  ((Complex.exp (z/(2*(T:ℂ)))-Complex.exp (-z/(2*(T:ℂ))))/(z/(T:ℂ)))^2

theorem tent_even (u : ℝ) : tent (-u) = tent u := by simp [tent]

theorem tent_cont : Continuous tent := by unfold tent; fun_prop

theorem tent_nonneg (u : ℝ) : 0 ≤ tent u := le_max_left _ _

theorem tent_le_one (u : ℝ) : tent u ≤ 1 :=
  max_le (by norm_num) (sub_le_self _ (abs_nonneg _))

theorem tent_zero {u : ℝ} (hu : 1 ≤ |u|) : tent u = 0 :=
  max_eq_left (sub_nonpos.mpr hu)

theorem tentScaled_cont (T : ℝ) : Continuous (tentScaled T) :=
  continuous_const.mul (tent_cont.comp (continuous_const.mul continuous_id))

theorem tentWindow_cont (T L : ℝ) : Continuous (tentWindow T L) :=
  (((tentScaled_cont T).comp (continuous_id.sub continuous_const)).add
    ((tentScaled_cont T).comp (continuous_id.add continuous_const))).div_const _

theorem tentScaled_zero {T u : ℝ} (hT : 0 < T) (hu : 1/T ≤ |u|) : tentScaled T u = 0 := by
  unfold tentScaled
  rw [tent_zero,mul_zero]
  rw [abs_mul,abs_of_pos hT]
  exact ((div_le_iff₀ hT).mp hu).trans_eq (by ring)

theorem tentWindow_nonneg {T : ℝ} (hT : 0 ≤ T) (L u : ℝ) :
    0 ≤ tentWindow T L u := by
  unfold tentWindow tentScaled
  exact div_nonneg (add_nonneg (mul_nonneg hT (tent_nonneg _))
    (mul_nonneg hT (tent_nonneg _))) (by norm_num)

theorem tentWindow_even (T L u : ℝ) : tentWindow T L (-u) = tentWindow T L u := by
  have hS (x : ℝ) : tentScaled T (-x) = tentScaled T x := by
    unfold tentScaled
    rw [mul_neg,tent_even]
  unfold tentWindow
  rw [show -u-L = -(u+L) by ring,show -u+L = -(u-L) by ring,hS,hS,add_comm]

theorem tentWindow_zero {T L u : ℝ} (hT : 0 < T) (hu : |L|+1/T ≤ |u|) :
    tentWindow T L u = 0 := by
  have hl := abs_sub_abs_le_abs_sub u L
  have hr := abs_sub_abs_le_abs_sub u (-L)
  rw [abs_neg,sub_neg_eq_add] at hr
  unfold tentWindow
  rw [tentScaled_zero hT (by linarith : 1/T ≤ |u-L|),
    tentScaled_zero hT (by linarith : 1/T ≤ |u+L|),zero_add,zero_div]

theorem tentWindow_pos {T L u : ℝ} (hT : 0 < T) (hL : 1/T ≤ L) (hu : 0 ≤ u) :
    tentWindow T L u = (T/2)*tent (T*(u-L)) := by
  unfold tentWindow
  rw [tentScaled_zero hT ((show 1/T ≤ u+L by linarith).trans (le_abs_self _)),add_zero]
  unfold tentScaled
  ring

theorem tentWindow_0 {T L : ℝ} (hT : 0 < T) (hL : 1/T ≤ L) :
    tentWindow T L 0 = 0 := by
  have hL0 : 0 ≤ L := (div_nonneg (by norm_num) hT.le).trans hL
  unfold tentWindow
  rw [zero_sub,zero_add,tentScaled_zero hT (by rwa [abs_neg,abs_of_nonneg hL0]),
    tentScaled_zero hT (by rwa [abs_of_nonneg hL0]),zero_add,zero_div]

theorem tentWindow_pos_band {T L u : ℝ} (hT : 0 < T) (hL : 1/T ≤ L)
    (hu : 0 ≤ u) (hf : tentWindow T L u ≠ 0) :
    u ∈ Icc (L-1/T) (L+1/T) := by
  have hd : |u-L| < 1/T := by
    apply lt_of_not_ge
    intro hh
    apply hf
    unfold tentWindow
    rw [tentScaled_zero hT hh,
      tentScaled_zero hT ((show 1/T ≤ u+L by linarith).trans (le_abs_self _)),zero_add,zero_div]
  exact ⟨by linarith [(abs_lt.mp hd).1],by linarith [(abs_lt.mp hd).2]⟩

theorem integrable_compact_lap {f : ℝ → ℝ} (hC : Continuous f) {r : ℝ}
    (hzero : ∀ u : ℝ, r ≤ |u| → f u = 0) (z : ℂ) :
    Integrable (fun u : ℝ => (f u:ℂ)*Complex.exp (z*(u:ℂ))) := by
  have hc : Continuous (fun u : ℝ => (f u:ℂ)*Complex.exp (z*(u:ℂ))) :=
    (Complex.continuous_ofReal.comp hC).mul (by fun_prop)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-r) r) isCompact_Icc
  intro u hu
  by_contra h
  have hr : r ≤ |u| := by
    rw [mem_Icc,not_and_or] at h
    rcases h with h|h
    · exact (show r ≤ -u by linarith).trans (neg_le_abs _)
    · exact (le_of_lt (lt_of_not_ge h)).trans (le_abs_self _)
  exact hu (by
    change (f u:ℂ)*Complex.exp (z*(u:ℂ)) = 0
    rw [hzero u hr,Complex.ofReal_zero,zero_mul])

theorem tentWindow_integrable {T : ℝ} (hT : 0 < T) (L : ℝ) (z : ℂ) :
    Integrable (fun u : ℝ => (tentWindow T L u:ℂ)*Complex.exp (z*(u:ℂ))) :=
  integrable_compact_lap (tentWindow_cont T L) (fun _ => tentWindow_zero hT) z

theorem translateTent_integrable {T : ℝ} (hT : 0 < T) (d : ℝ) (z : ℂ) :
    Integrable (fun u : ℝ => (tentScaled T (u-d):ℂ)*Complex.exp (z*(u:ℂ))) := by
  apply integrable_compact_lap ((tentScaled_cont T).comp (continuous_id.sub continuous_const))
    (r:=|d|+1/T)
  intro u hu
  exact tentScaled_zero hT (by change 1/T ≤ |u-d|; linarith [abs_sub_abs_le_abs_sub u d])

def linPrim (z A B : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (z*(u:ℂ))*((A+B*(u:ℂ))/z-B/z^2)

theorem linPrim_deriv {z : ℂ} (hz : z ≠ 0) (A B : ℂ) (u : ℝ) :
    HasDerivAt (linPrim z A B) (Complex.exp (z*(u:ℂ))*(A+B*(u:ℂ))) u := by
  have hX : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 u := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hC : HasDerivAt (fun t : ℝ => A+B*(t:ℂ)) B u := by
    simpa only [mul_one] using (hX.const_mul B).const_add A
  have hD : HasDerivAt (fun t : ℝ => Complex.exp (z*(t:ℂ)))
      (Complex.exp (z*(u:ℂ))*z) u := by
    simpa only [mul_one] using (hX.const_mul z).cexp
  have hh := hD.mul ((hC.div_const z).sub_const (B/z^2))
  unfold linPrim
  convert hh using 1
  field_simp
  ring

theorem tent_lap {z : ℂ} (hz : z ≠ 0) :
    lap tent z = ((Complex.exp (z/2)-Complex.exp (-z/2))/z)^2 := by
  let F : ℝ → ℂ := fun x => (tent x:ℂ)*Complex.exp (z*(x:ℂ))
  have hF : Continuous F := (Complex.continuous_ofReal.comp tent_cont).mul (by fun_prop)
  have hS : Function.support F ⊆ Ioc (-1:ℝ) 1 := by
    intro x hx
    by_contra h
    have h' : 1 ≤ |x| := by
      rw [mem_Ioc,not_and_or] at h
      rcases h with h|h
      · exact (show 1 ≤ -x by linarith).trans (neg_le_abs _)
      · exact (show 1 ≤ x by linarith).trans (le_abs_self _)
    exact hx (by unfold F; rw [tent_zero h',Complex.ofReal_zero,zero_mul])
  have hA : (∫ x in (-1:ℝ)..0, F x) = linPrim z 1 1 0 - linPrim z 1 1 (-1) := by
    have he : (∫ x in (-1:ℝ)..0, F x) =
        ∫ x in (-1:ℝ)..0, Complex.exp (z*(x:ℂ))*(1+1*(x:ℂ)) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at hx
      dsimp only [F]
      rw [tent,abs_of_nonpos hx.2,max_eq_right (by linarith [hx.1] : 0 ≤ 1-(-x))]
      push_cast
      ring
    rw [he]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => linPrim_deriv hz 1 1 x)
      ((show Continuous (fun x : ℝ => Complex.exp (z*(x:ℂ))*(1+1*(x:ℂ))) by fun_prop).intervalIntegrable _ _)
  have hB : (∫ x in (0:ℝ)..1, F x) = linPrim z 1 (-1) 1 - linPrim z 1 (-1) 0 := by
    have he : (∫ x in (0:ℝ)..1, F x) =
        ∫ x in (0:ℝ)..1, Complex.exp (z*(x:ℂ))*(1+(-1)*(x:ℂ)) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
      dsimp only [F]
      rw [tent,abs_of_nonneg hx.1,max_eq_right (sub_nonneg.mpr hx.2)]
      push_cast
      ring
    rw [he]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => linPrim_deriv hz 1 (-1) x)
      ((show Continuous (fun x : ℝ => Complex.exp (z*(x:ℂ))*(1+(-1)*(x:ℂ))) by fun_prop).intervalIntegrable _ _)
  change (∫ x : ℝ, F x) = _
  rw [←intervalIntegral.integral_eq_integral_of_support_subset hS,
    ←intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable (-1) 0)
      (hF.intervalIntegrable 0 1),hA,hB]
  let U := Complex.exp (z/2)
  let V := Complex.exp (-(z/2))
  have hU : Complex.exp z = U^2 := by unfold U; rw [←Complex.exp_nat_mul]; congr 1; ring
  have hV : Complex.exp (-z) = V^2 := by unfold V; rw [←Complex.exp_nat_mul]; congr 1; ring
  have hUV : U*V=1 := by unfold U V; rw [←Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  unfold linPrim
  change _ = ((U-Complex.exp (-z/2))/z)^2
  simp only [Complex.ofReal_zero,Complex.ofReal_neg,Complex.ofReal_one,mul_zero,mul_one,
    mul_neg,Complex.exp_zero,one_mul,hU,hV,neg_div,show Complex.exp (-(z/2)) = V by rfl]
  field_simp
  linear_combination 2*hUV

theorem tentScaled_lap {T : ℝ} (hT : 0 < T) {z : ℂ} (hz : z ≠ 0) :
    lap (tentScaled T) z = tentAmp T z := by
  let F := fun x : ℝ => (tent x:ℂ)*Complex.exp ((z/(T:ℂ))*(x:ℂ))
  have hT' : (T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have he (u : ℝ) : (tentScaled T u:ℂ)*Complex.exp (z*(u:ℂ)) = (T:ℂ)*F (T*u) := by
    unfold F tentScaled
    push_cast
    rw [mul_assoc]
    congr 2
    field_simp
  unfold lap
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_mul_left,
      abs_of_nonneg (inv_nonneg.mpr hT.le),Complex.real_smul,←mul_assoc,←Complex.ofReal_mul,
      mul_inv_cancel₀ hT.ne',Complex.ofReal_one,one_mul]
  change lap tent (z/(T:ℂ)) = _
  rw [tent_lap (div_ne_zero hz hT')]
  unfold tentAmp
  rw [show z/(T:ℂ)/2 = z/(2*(T:ℂ)) by ring,
    show -(z/(T:ℂ))/2 = -z/(2*(T:ℂ)) by ring]

theorem tentWindow_lap {T L : ℝ} (hT : 0 < T) {z : ℂ} (hz : z ≠ 0) :
    lap (tentWindow T L) z = Complex.cosh (z*(L:ℂ))*tentAmp T z := by
  have hF (u : ℝ) : (tentWindow T L u:ℂ)*Complex.exp (z*(u:ℂ)) =
      (1/2:ℂ)*((tentScaled T (u-L):ℂ)*Complex.exp (z*(u:ℂ))+
        (tentScaled T (u-(-L)):ℂ)*Complex.exp (z*(u:ℂ))) := by
    unfold tentWindow
    push_cast
    rw [sub_neg_eq_add]
    ring
  unfold lap
  simp_rw [hF]
  rw [integral_const_mul,integral_add (translateTent_integrable hT L z) (translateTent_integrable hT (-L) z)]
  change (1/2:ℂ)*(lap (fun u => tentScaled T (u-L)) z+
    lap (fun u => tentScaled T (u-(-L))) z) = _
  rw [lap_translate,lap_translate,tentScaled_lap hT hz,Complex.cosh,
    Complex.ofReal_neg,mul_neg]
  ring

end
end AM34Proof

namespace AM34Proof
open AM34Seed
open AnalyticNumberTheory.AnalyticTools.EntireFunctions AnalyticNumberTheory.RiemannZeta
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

def shape (t : ℝ) : ℝ := (1+|t|)^(-(4/3:ℝ))

theorem shape_cont : Continuous shape := by
  have h : Continuous (fun t : ℝ => 1+|t|) := continuous_const.add continuous_abs
  exact h.rpow_const (fun t => Or.inl (by positivity))

theorem shape_nonneg (t : ℝ) : 0 ≤ shape t := by unfold shape; positivity

theorem shape_le_one (t : ℝ) : shape t ≤ 1 := by
  unfold shape
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) (by norm_num)

set_option maxHeartbeats 800000 in
theorem shape_integrable : Integrable shape := by
  let f := fun x : ℝ => x^(-(4/3:ℝ))
  have hI : IntegrableOn f (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hi : Integrable ((Ioi (1:ℝ)).indicator f) := hI.integrable_indicator measurableSet_Ioi
  have ht := hi.comp_add_right (1:ℝ)
  have hPos : IntegrableOn shape (Ioi 0) := by
    apply (integrable_indicator_iff measurableSet_Ioi).mp
    convert ht using 1
    funext x
    by_cases hx : 0 < x
    · rw [indicator_of_mem hx,indicator_of_mem (show x+1 ∈ Ioi (1:ℝ) from by change 1 < x+1; linarith)]
      unfold shape f
      rw [abs_of_pos hx,add_comm]
    · rw [indicator_of_notMem hx,indicator_of_notMem (show x+1 ∉ Ioi (1:ℝ) from fun h => hx (by change 1 < x+1 at h; linarith))]
  have hNeg : IntegrableOn shape (Iio 0) := by
    have H : IntegrableOn (fun t => shape (-t)) (Iio (-(0:ℝ))) := hPos.comp_neg_Iio
    have he : (fun t => shape (-t)) = shape := funext (fun t => by unfold shape; rw [abs_neg])
    simpa only [he,neg_zero] using H
  have hc : IntegrableOn shape (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hPos
  have hh := hNeg.union hc
  rwa [Iio_union_Ici,integrableOn_univ] at hh

theorem shape_shift_integrable (a : ℝ) : Integrable (fun t => shape (t-a)) :=
  shape_integrable.comp_sub_right a

theorem shape_shift_integral (a : ℝ) :
    (∫ t : ℝ, shape (t-a)) = ∫ t : ℝ, shape t := by
  simpa only [sub_eq_add_neg] using integral_add_right_eq_self shape (-a)

theorem sLine_im (t : ℝ) : (sLine t).im = 2*Real.pi*t := by norm_num [sLine,line,Complex.mul_im]

theorem root_norm_four_thirds (Z : ZetaZeroEnumeration) :
    Summable fun n => ‖Z.zero n‖^(-(4/3:ℝ)) := by
  refine summable_norm_rpow_neg_of_enumeration differentiable_xi (by norm_num)
    entireOrderLe_xi_one (by rw [xi_zero]; norm_num) (by norm_num)
    Z.zero_ne_zero Z.finite_norm_le ?_
  intro ρ hρ
  by_cases h : ρ ∈ CriticalStripZeros
  · rw [←analyticOrderNatAt_riemannZeta_eq_xi h.2.1 h.2.2]
    exact Z.count_fiber ρ h
  have he : ({n : ℕ | Z.zero n = ρ}) = ∅ := by
    ext n
    constructor
    · intro hn
      change Z.zero n = ρ at hn
      exact False.elim (h (hn ▸ Z.mem_strip n))
    · simp
  have hn : xi ρ ≠ 0 := fun hh => h (by rw [criticalStripZeros_eq_xi_zeros]; exact hh)
  rw [he,Set.ncard_empty,analyticOrderNatAt,
    (analyticOnNhd_xi ρ trivial).analyticOrderAt_eq_zero.mpr hn]
  rfl

theorem triv_norm_four_thirds :
    Summable fun n => ‖trivialZetaZero n‖^(-(4/3:ℝ)) := by
  have h := (Real.summable_nat_rpow.mpr (by norm_num : (-(4/3:ℝ)) < -1))
  apply ((summable_nat_add_iff 1).mpr h |>.mul_left (2^(-(4/3:ℝ)))).congr
  intro n
  have he : ‖trivialZetaZero n‖ = 2*((n:ℝ)+1) := by
    unfold trivialZetaZero
    rw [norm_mul,show ‖(-2:ℂ)‖ = 2 by simp,←Nat.cast_add_one,Complex.norm_natCast,Nat.cast_add_one]
  rw [he,Real.mul_rpow (by norm_num) (by positivity),Nat.cast_add,Nat.cast_one]

theorem abs_prod_bound (t v : ℝ) :
    (1+|t|)^(-(2/3:ℝ))*(1+|t-v|)^(-(2/3:ℝ)) ≤ (shape t+shape (t-v))/2 := by
  let a := (1+|t|)^(-(2/3:ℝ))
  let b := (1+|t-v|)^(-(2/3:ℝ))
  have ha : a^2 = shape t := by
    unfold a shape
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
    congr 1
    norm_num
  have hb : b^2 = shape (t-v) := by
    unfold b shape
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
    congr 1
    norm_num
  change a*b ≤ _
  rw [←ha,←hb]
  nlinarith [sq_nonneg (a-b)]

theorem sLine_size (t : ℝ) :
    1 ≤ ‖sLine t‖ ∧ ‖sLine t‖ ≤ (2+2*Real.pi)*(1+|t|) := by
  have hr := Complex.abs_re_le_norm (sLine t)
  rw [sLine_re,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at hr
  refine ⟨(by norm_num : (1:ℝ)≤2).trans hr,?_⟩
  have h := Complex.norm_le_abs_re_add_abs_im (sLine t)
  rw [sLine_re,sLine_im,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)] at h
  exact h.trans (by nlinarith [abs_nonneg t,Real.pi_pos])

theorem sLine_dist_size (w : ℂ) (hw : w.re ≤ 1) (t : ℝ) :
    1 ≤ ‖sLine t-w‖ ∧ 1+|t-w.im/(2*Real.pi)| ≤ 2*‖sLine t-w‖ := by
  have hr := Complex.abs_re_le_norm (sLine t-w)
  rw [Complex.sub_re,sLine_re,abs_of_nonneg (by linarith : 0 ≤ 2-w.re)] at hr
  have hd : 1 ≤ ‖sLine t-w‖ := (by linarith : 1 ≤ 2-w.re).trans hr
  refine ⟨hd,?_⟩
  have hi := Complex.abs_im_le_norm (sLine t-w)
  have hp : 0 < 2*Real.pi := by positivity
  have hp1 : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  rw [Complex.sub_im,sLine_im,show 2*Real.pi*t-w.im =
    (2*Real.pi)*(t-w.im/(2*Real.pi)) by field_simp,abs_mul,abs_of_pos hp] at hi
  have hI := (le_mul_of_one_le_left (abs_nonneg (t-w.im/(2*Real.pi))) hp1).trans hi
  linarith

def poleConst (Q : ℝ) : ℝ := Q*2^((1/3:ℝ))*(2+2*Real.pi)^((4/3:ℝ))*2^((2/3:ℝ))

theorem weighted_centered_bound {f : ℝ → ℝ} (Q : ℝ) (hQ : 0 ≤ Q)
    (hq : ∀ t, ‖linefun f t‖ ≤ Q/(1+|t|)^2) {w : ℂ} (hw0 : w ≠ 0) (hw : w.re ≤ 1)
    (t : ℝ) :
    ‖centeredTerm f w t‖ ≤ (poleConst Q/2) * ‖w‖^(-(4/3:ℝ)) *
      (shape t+shape (t-w.im/(2*Real.pi))) := by
  let S := ‖sLine t‖
  let R := ‖w‖
  let D := ‖sLine t-w‖
  let a := 1+|t|
  let b := 1+|t-w.im/(2*Real.pi)|
  let C := 2+2*Real.pi
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hC : 0 < C := by unfold C; positivity
  have hS : 1 ≤ S := (sLine_size t).1
  have hD : 1 ≤ D := (sLine_dist_size w hw t).1
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hR : 0 < R := norm_pos_iff.mpr hw0
  have hRD : R ≤ 2*S*D := by
    have h1 : R ≤ S+D := by
      calc R = ‖sLine t-(sLine t-w)‖ := by rw [sub_sub_cancel]
        _ ≤ S+D := norm_sub_le _ _
    have h2 := mul_le_mul_of_nonneg_left hD hS0.le
    have h3 := mul_le_mul_of_nonneg_right hS hD0.le
    nlinarith only [h1,h2,h3]
  have hbD : b/2 ≤ D := by have h := (sLine_dist_size w hw t).2; change b ≤ 2*D at h; linarith
  have hα := Real.rpow_le_rpow hR.le hRD (by norm_num : 0 ≤ (1/3:ℝ))
  have hRpow : R^((4/3:ℝ)) = R*R^((1/3:ℝ)) := by
    rw [show (4/3:ℝ)=1+1/3 by norm_num,Real.rpow_add hR,Real.rpow_one]
  have hSpow : S^((4/3:ℝ)) = S*S^((1/3:ℝ)) := by
    rw [show (4/3:ℝ)=1+1/3 by norm_num,Real.rpow_add hS0,Real.rpow_one]
  have hDpow : D = D^((1/3:ℝ))*D^((2/3:ℝ)) := by
    rw [←Real.rpow_add hD0,show (1/3+2/3:ℝ)=1 by norm_num,Real.rpow_one]
  have hFrac : S/(R*D) ≤ (2^((1/3:ℝ))*S^((4/3:ℝ)))*(R^(-(4/3:ℝ))*D^(-(2/3:ℝ))) := by
    calc
      _ = S*R^((1/3:ℝ))/(R^((4/3:ℝ))*D) := by
        rw [hRpow]
        field_simp
      _ ≤ S*(2*S*D)^((1/3:ℝ))/(R^((4/3:ℝ))*D) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hα hS0.le) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (by positivity) hD0.le,Real.mul_rpow (by norm_num) hS0.le,
          hSpow,Real.rpow_neg hR.le,Real.rpow_neg hD0.le]
        conv_lhs => enter [2,2]; rw [hDpow]
        field_simp
  have hAS : S^((4/3:ℝ)) ≤ C^((4/3:ℝ))*a^((4/3:ℝ)) := by
    rw [←Real.mul_rpow hC.le ha.le]
    exact Real.rpow_le_rpow hS0.le (sLine_size t).2 (by norm_num)
  have hBD : D^(-(2/3:ℝ)) ≤ 2^((2/3:ℝ))*b^(-(2/3:ℝ)) := by
    rw [Real.rpow_neg hD0.le,Real.rpow_neg hb.le]
    calc
      _ ≤ ((b/2)^((2/3:ℝ)))⁻¹ := inv_anti₀ (by positivity)
        (Real.rpow_le_rpow (by positivity) hbD (by norm_num))
      _ = _ := by rw [Real.div_rpow hb.le (by norm_num),inv_div,div_eq_mul_inv]
  have hAeq : a^((4/3:ℝ))/a^2 = a^(-(2/3:ℝ)) := by
    rw [←(Real.rpow_natCast a 2),←Real.rpow_sub ha]
    norm_num
  unfold centeredTerm centeredPole
  rw [norm_mul,norm_div,norm_mul]
  change ‖linefun f t‖*(S/(R*D)) ≤ _
  calc
    _ ≤ (Q/a^2)*((2^((1/3:ℝ))*S^((4/3:ℝ)))*(R^(-(4/3:ℝ))*D^(-(2/3:ℝ)))) :=
      mul_le_mul (hq t) hFrac (by positivity) (by positivity)
    _ ≤ Q/a^2 * (2^(1/3:ℝ) * (C^(4/3:ℝ)*a^(4/3:ℝ)) *
          (R^(-(4/3:ℝ)) * (2^(2/3:ℝ)*b^(-(2/3:ℝ))))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        gcongr
    _ = (poleConst Q*R^(-(4/3:ℝ)))*(a^(-(2/3:ℝ))*b^(-(2/3:ℝ))) := by
      unfold poleConst
      rw [←hAeq]
      ring
    _ ≤ (poleConst Q/2)*R^(-(4/3:ℝ))*(shape t+shape (t-w.im/(2*Real.pi))) := by
      have hh := mul_le_mul_of_nonneg_left (abs_prod_bound t (w.im/(2*Real.pi)))
        (show 0 ≤ poleConst Q*R^(-(4/3:ℝ)) by unfold poleConst; positivity)
      exact hh.trans_eq (by ring)

end
end AM34Proof

namespace AM34Proof
open AM34Seed
open MeasureTheory Set
noncomputable section

def lineQ (T L : ℝ) : ℝ :=
  2*Real.exp ((3/2:ℝ)*|L|)*(2*T*Real.exp (3/(4*T)))^2

theorem lineQ_nonneg (T L : ℝ) : 0 ≤ lineQ T L := by unfold lineQ; positivity

theorem tentAmp_line_bound {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ‖tentAmp T (line t)‖ ≤ (2*T*Real.exp (3/(4*T)))^2/(1+t^2) := by
  have he : (line t/(2*(T:ℂ))).re = 3/(4*T) := by
    rw [←Complex.ofReal_ofNat,←Complex.ofReal_mul,Complex.div_ofReal_re,line_re]
    ring
  have he' : (-line t/(2*(T:ℂ))).re = -(3/(4*T)) := by rw [neg_div,Complex.neg_re,he]
  have ha : ‖Complex.exp (line t/(2*(T:ℂ)))-Complex.exp (-line t/(2*(T:ℂ)))‖ ≤
      2*Real.exp (3/(4*T)) := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp,Complex.norm_exp,he,he']
    have h := Real.exp_le_exp.mpr (show -(3/(4*T)) ≤ 3/(4*T) from
      neg_le_self (by positivity))
    linarith
  unfold tentAmp
  rw [norm_pow,norm_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT]
  have hz : 0 < ‖line t‖ := norm_pos_iff.mpr (line_ne t)
  calc
    _ ≤ (2*Real.exp (3/(4*T))/(‖line t‖/T))^2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ha (by positivity)) 2
    _ = (2*T*Real.exp (3/(4*T)))^2/‖line t‖^2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (line_norm_lower t)

theorem abs_square_add_le (t : ℝ) : (1+|t|)^2 ≤ 2*(1+t^2) := by
  nlinarith [sq_nonneg (|t|-1),sq_abs t]

theorem tentLine_bound {T : ℝ} (hT : 0 < T) (L t : ℝ) :
    ‖linefun (tentWindow T L) t‖ ≤ lineQ T L/(1+|t|)^2 := by
  rw [linefun,tentWindow_lap hT (line_ne t),norm_mul]
  refine (mul_le_mul (cosh_line_bound L t) (tentAmp_line_bound hT t)
    (norm_nonneg _) (by positivity)).trans ?_
  let A := Real.exp ((3/2:ℝ)*|L|)*(2*T*Real.exp (3/(4*T)))^2
  have ha : 0 ≤ A := by unfold A; positivity
  calc
    _ = A/(1+t^2) := by unfold A; ring
    _ = (2*A)/(2*(1+t^2)) := by field_simp
    _ ≤ (2*A)/(1+|t|)^2 := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (abs_square_add_le t)
    _ = _ := by unfold lineQ A; ring

theorem tentLine_cont {T : ℝ} (hT : 0 < T) (L : ℝ) :
    Continuous (linefun (tentWindow T L)) := by
  have he : linefun (tentWindow T L) =
      fun t => Complex.cosh (line t*(L:ℂ))*tentAmp T (line t) :=
    funext fun t => tentWindow_lap hT (line_ne t)
  rw [he]
  have hline : Continuous line := by unfold line; fun_prop
  have hcosh : Continuous (fun t => Complex.cosh (line t*(L:ℂ))) := Complex.continuous_cosh.comp
    (hline.mul continuous_const)
  have hT' : (T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hnum : Continuous (fun t =>
      Complex.exp (line t/(2*(T:ℂ)))-Complex.exp (-line t/(2*(T:ℂ)))) :=
    (Complex.continuous_exp.comp (hline.div_const _)).sub
      (Complex.continuous_exp.comp (hline.neg.div_const _))
  have hden : Continuous (fun t => line t/(T:ℂ)) := hline.div_const _
  exact hcosh.mul ((hnum.div hden (fun t => div_ne_zero (line_ne t) hT')).pow 2)

theorem tentLine_integrable {T : ℝ} (hT : 0 < T) (L : ℝ) : Integrable (linefun (tentWindow T L)) := by
  apply (shape_integrable.const_mul (lineQ T L)).mono'
    (tentLine_cont hT L).measurable.aestronglyMeasurable
  filter_upwards [] with t
  refine (tentLine_bound hT L t).trans ?_
  unfold shape
  rw [div_eq_mul_inv,←Real.rpow_natCast,←Real.rpow_neg (by positivity : 0 ≤ 1+|t|)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by norm_num)) (lineQ_nonneg T L)

end
end AM34Proof

namespace AM34Proof
open AM34Seed
open AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools.EntireFunctions
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

theorem integrable_tsum_of_L1 {U : ℕ → ℝ → ℂ} (hU : ∀ n, Integrable (U n))
    (hS : Summable fun n => ∫ t : ℝ, ‖U n t‖)
    (hpoint : ∀ t, Summable fun n => ‖U n t‖) :
    Integrable (fun t : ℝ => ∑' n, U n t) := by
  constructor
  · refine aestronglyMeasurable_of_tendsto_ae atTop (f:=fun k t => ∑ n ∈ Finset.range k, U n t) ?_ ?_
    · intro k
      exact (integrable_finsetSum _ (fun n _ => hU n)).aestronglyMeasurable
    · filter_upwards [] with t
      exact (hpoint t).of_norm.hasSum.tendsto_sum_nat
  apply hasFiniteIntegral_iff_eNorm.mpr
  calc
    _ ≤ ∫⁻ t : ℝ, ∑' n, ‖U n t‖ₑ :=
      lintegral_mono fun t => eNorm_tsum_le_tsum_eNorm
    _ = ∑' n, ∫⁻ t : ℝ, ‖U n t‖ₑ :=
      lintegral_tsum (fun n => (hU n).aestronglyMeasurable.aemeasurable.eNorm)
    _ < ⊤ := by
      simp_rw [←eNorm_integral_norm_eq_lintegral_eNorm (hU _)]
      rw [lt_top_iff_ne_top]
      exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hS.abs)

theorem centered_L1_sums {f : ℝ → ℝ} (hC : Continuous (lineWeight f))
    (hi : Integrable (lineWeight f)) (hq : Integrable (linefun f)) (hf0 : f 0 = 0)
    (Q : ℝ) (hQ : 0 ≤ Q) (hLine : ∀ t, ‖linefun f t‖ ≤ Q/(1+|t|)^2)
    (w : ℕ → ℂ) (hw0 : ∀ n, w n ≠ 0) (hw : ∀ n, (w n).re ≤ 1)
    (hs : Summable fun n => ‖w n‖^(-(4/3:ℝ))) :
    HasSum (fun n => physicalPole f (w n))
      (∫ t : ℝ, linefun f t*(∑' n, centeredPole (w n) (sLine t))) ∧
    Integrable (fun t : ℝ => linefun f t*(∑' n, centeredPole (w n) (sLine t))) := by
  let U := fun n => centeredTerm f (w n)
  let b := fun n => ‖w n‖^(-(4/3:ℝ))
  let K := poleConst Q/2
  let v := fun n => (w n).im/(2*Real.pi)
  have hK : 0 ≤ K := by unfold K poleConst; positivity
  have hb (n : ℕ) : 0 ≤ b n := by unfold b; positivity
  have hbd (n : ℕ) (t : ℝ) : ‖U n t‖ ≤ (K*b n)*(shape t+shape (t-v n)) :=
    weighted_centered_bound Q hQ hLine (hw0 n) (hw n) t
  have hdom (n : ℕ) : Integrable (fun t : ℝ => (K*b n)*(shape t + shape (t-v n))) :=
    (shape_integrable.add (shape_shift_integrable (v n))).const_mul _
  have hU (n : ℕ) : Integrable (U n) :=
    (hdom n).mono' (centeredTerm_meas hq (hw0 n) (hw n))
      (Filter.Eventually.of_forall (hbd n))
  have hP (t : ℝ) : Summable fun n => ‖U n t‖ := by
    apply (hs.mul_left (2*K)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    exact (hbd n t).trans ((mul_le_mul_of_nonneg_left
      (add_le_add (shape_le_one t) (shape_le_one (t-v n))) (mul_nonneg hK (hb n))).trans_eq (by ring))
  have hS : Summable fun n => ∫ t : ℝ, ‖U n t‖ := by
    let J := ∫ t : ℝ, shape t
    apply (hs.mul_left (2*K*J)).of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
    intro n
    refine (integral_mono (hU n).norm (hdom n) (hbd n)).trans_eq ?_
    rw [integral_const_mul,integral_add shape_integrable (shape_shift_integrable (v n)),
      shape_shift_integral]
    change K*b n*(J+J) = _
    ring
  have hSumFn (t : ℝ) : (∑' n, U n t) = linefun f t*(∑' n, centeredPole (w n) (sLine t)) := by
    unfold U centeredTerm
    rw [tsum_mul_left]
  have h := hasSum_integral_of_summable_integral_norm hU hS
  have hInt := integrable_tsum_of_L1 hU hS hP
  refine ⟨?_,?_⟩
  · simp_rw [hSumFn,show (fun n => ∫ t : ℝ, U n t) = (fun n => physicalPole f (w n)) from
      funext (fun n => centeredTerm_integral hC hi hq hf0 (hw0 n) (hw n))] at h
    exact h
  · simpa only [hSumFn] using hInt

theorem compare_L1 (Z : ZetaZeroEnumeration) {f : ℝ → ℝ} (hC : Continuous (lineWeight f))
    (hi : Integrable (lineWeight f)) (hq : Integrable (linefun f)) (hf0 : f 0 = 0)
    (Q : ℝ) (hQ : 0 ≤ Q) (hLine : ∀ t, ‖linefun f t‖ ≤ Q/(1+|t|)^2) :
    Summable (fun n => physicalPole f (Z.zero n)) ∧
      Summable (fun n => physicalPole f (trivialZetaZero n)) ∧
      (∑' n, primeTerm f n) = physicalPole f 1 -
        (∑' n, physicalPole f (Z.zero n)) - ∑' n, physicalPole f (trivialZetaZero n) := by
  have h1 (n : ℕ) := (mem_criticalStripZeros.mp (Z.mem_strip n)).2.2
  have hZ1 : ∀ n, (Z.zero n).re ≤ 1 := fun n => (h1 n).le
  have hT1 : ∀ n, (trivialZetaZero n).re ≤ 1 := by
    intro n
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    simp [trivialZetaZero,Complex.mul_re]
    linarith
  obtain ⟨hS,hSi⟩ := centered_L1_sums hC hi hq hf0 Q hQ hLine Z.zero
    Z.zero_ne_zero hZ1 (root_norm_four_thirds Z)
  obtain ⟨hT,hTi⟩ := centered_L1_sums hC hi hq hf0 Q hQ hLine trivialZetaZero
    trivialZetaZero_ne_zero hT1 triv_norm_four_thirds
  have hP := (primeSide hC hi hq).tsum_eq
  refine ⟨hS.summable,hT.summable,hP.trans ?_⟩
  have hP1 := (integrable_resolvent (w:=1) hq (by norm_num)).add (hq.mul_const ((1:ℂ)⁻¹))
  have hP2 : Integrable (centeredTerm f 1) := by
    convert hP1 using 1
    funext t
    dsimp [centeredTerm]
    rw [centeredPole_eq one_ne_zero (sub_ne_zero.mp (sLine_sub_ne t (w:=1) (by norm_num)))]
    ring
  have hA (t : ℝ) :
      linefun f t*(-deriv riemannZeta (sLine t)/riemannZeta (sLine t)) =
        linefun f t*(-Complex.log (2*(Real.pi:ℂ))) + centeredTerm f 1 t -
        linefun f t*(∑' n, centeredPole (Z.zero n) (sLine t)) -
        linefun f t*(∑' n, centeredPole (trivialZetaZero n) (sLine t)) := by
    rw [Z.neg_logDeriv_eq_centered (sub_ne_zero.mp (sLine_sub_ne t (w:=1) (by norm_num)))
      (AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re
        (by rw [sLine_re]; norm_num)),centeredTerm]
    ring
  simp_rw [hA]
  let A : ℝ → ℂ := fun t => linefun f t*(-Complex.log (2*(Real.pi:ℂ)))
  let B : ℝ → ℂ := centeredTerm f 1
  let C : ℝ → ℂ := fun t => linefun f t*(∑' n, centeredPole (Z.zero n) (sLine t))
  let D : ℝ → ℂ := fun t => linefun f t*(∑' n, centeredPole (trivialZetaZero n) (sLine t))
  have hAi : Integrable A := hq.mul_const _
  have hBi : Integrable B := hP2
  have hCi : Integrable C := hSi
  have hDi : Integrable D := hTi
  change (∫ t : ℝ, (A+B-C-D) t) = _
  rw [integral_sub' ((hAi.add hBi).sub hCi) hDi,integral_sub' (hAi.add hBi) hCi,
      integral_add' hAi hBi]
  dsimp only [A,B,C,D]
  rw [integral_mul_const,constant_integral hC hi hq,hf0,Complex.ofReal_zero,zero_mul,zero_add,
      centeredTerm_integral hC hi hq hf0 one_ne_zero (by norm_num),←hS.tsum_eq,←hT.tsum_eq]

end
end AM34Proof

namespace AM34Proof
open AM34Seed
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

def oscWeight (T L y : ℝ) : ℝ := (Real.sin (y/(2*T))/(y/(2*T)))^2 * Real.cos (y*L)

theorem critPt_re (y : ℝ) : (critPt y).re = 1/2 := by norm_num [critPt,Complex.mul_re]
theorem critPt_im (y : ℝ) : (critPt y).im = y := by norm_num [critPt,Complex.mul_im]
theorem critPt_inj : Function.Injective critPt := fun _ _ h => by
  simpa only [critPt_im] using congrArg Complex.im h

theorem critPt_eta {w : ℂ} (hw : w.re = 1/2) : critPt w.im = w := by
  apply Complex.ext <;> simp [critPt_re,critPt_im,hw]

theorem oscWeight_even (T L y : ℝ) : oscWeight T L (-y) = oscWeight T L y := by
  unfold oscWeight
  rw [neg_div,Real.sin_neg,neg_div_neg_eq,neg_mul,Real.cos_neg]

theorem tent_lap_critical {T : ℝ} (hT : 0 < T) (L : ℝ) {y : ℝ} (hy : y ≠ 0) :
    lap (tentWindow T L) ((y:ℂ)*Complex.I) = (oscWeight T L y:ℂ) := by
  have hT' : (T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hy' : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  rw [tentWindow_lap hT (mul_ne_zero hy' Complex.I_ne_zero),show
    (y:ℂ)*Complex.I*(L:ℂ) = ((y*L:ℝ):ℂ)*Complex.I by push_cast; ring,
    Complex.cosh_mul_I,←Complex.ofReal_cos]
  unfold tentAmp oscWeight
  have hs : ((y:ℂ)*Complex.I/(2*(T:ℂ))) = ((y/(2*T):ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [neg_div,hs,show Complex.exp (((y/(2*T):ℝ):ℂ)*Complex.I) -
    Complex.exp (-(((y/(2*T):ℝ):ℂ)*Complex.I)) =
      2*Complex.sinh (((y/(2*T):ℝ):ℂ)*Complex.I) by unfold Complex.sinh; ring,
    Complex.sinh_mul_I,←Complex.ofReal_sin]
  push_cast
  field_simp [Complex.I_ne_zero]

theorem tent_physicalPole_re_half {T : ℝ} (hT : 0 < T) (L y : ℝ) :
    2*(physicalPole (tentWindow T L) (critPt y)).re =
      (lap (tentWindow T L) ((y:ℂ)*Complex.I)).re := by
  let F : ℝ → ℂ := fun x => (tentWindow T L x:ℂ)*Complex.exp (((y:ℂ)*Complex.I)*(x:ℂ))
  let V : ℝ → ℝ := Complex.re ∘ F
  have hi : Integrable F := tentWindow_integrable hT L _
  have hvi : Integrable V := hi.re
  have hv (x : ℝ) : V x = tentWindow T L x * Real.cos (y*x) := by
    unfold V F
    simp only [Function.comp_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [show ((y:ℂ)*Complex.I)*(x:ℂ) = ((y*x:ℝ):ℂ)*Complex.I by push_cast; ring,
        Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,zero_mul,sub_zero,mul_zero,add_zero]
  have hEven : ∀ x : ℝ, V (-x) = V x := fun x => by
    rw [hv,hv,tentWindow_even,mul_neg,Real.cos_neg]
  have h := integral_comp_neg_Ioi (0:ℝ) V
  simp_rw [hEven,neg_zero] at h
  have hs := intervalIntegral.integral_Iic_add_Ioi hvi.integrableOn hvi.integrableOn (b:=(0:ℝ))
  rw [←h] at hs
  have hR : physicalPole (tentWindow T L) (critPt y) = ∫ x in Ioi (0:ℝ), F x := by
    unfold physicalPole F critPt
    simp only [add_sub_cancel_left]
  have hF1 : (physicalPole (tentWindow T L) (critPt y)).re = ∫ x in Ioi (0:ℝ), V x := by
    rw [hR]
    exact (integral_re hi.integrableOn).symm
  have hF2 : (lap (tentWindow T L) ((y:ℂ)*Complex.I)).re = ∫ x : ℝ, V x := by
    change (∫ x : ℝ, F x).re = _
    exact (integral_re hi).symm
  rw [hF1,hF2,←hs]
  ring

theorem tent_physicalPole_osc {T y : ℝ} (hT : 0 < T) (L : ℝ) (hy : y ≠ 0) :
    2*(physicalPole (tentWindow T L) (critPt y)).re = oscWeight T L y := by
  rw [tent_physicalPole_re_half hT L,tent_lap_critical hT L hy,Complex.ofReal_re]

theorem tent_tail {T : ℝ} (hT : 1 ≤ T) (L y : ℝ) (hy : T^3 < |y|) :
    |oscWeight T L y| ≤ 16*‖critPt y‖^(-(4/3:ℝ)) := by
  have hT0 : 0 < T := by linarith
  have hY : 1 ≤ |y| := (one_le_pow₀ hT).trans hy.le
  have hy0 : 0 < |y| := by linarith
  have he : |Real.sin (y/(2*T))/(y/(2*T))| ≤ 2*T/|y| := by
    rw [abs_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ 2*T)]
    refine (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)).trans_eq ?_
    field_simp
  have hn := Complex.norm_le_abs_re_add_abs_im (critPt y)
  rw [critPt_re,critPt_im,abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))] at hn
  have hn' : ‖critPt y‖ ≤ 2*|y| := hn.trans (by linarith)
  have hz : 0 < ‖critPt y‖ := by
    have hh := Complex.abs_im_le_norm (critPt y)
    rw [critPt_im] at hh
    exact hy0.trans_le hh
  have hYY : T^2 ≤ |y|^((2/3:ℝ)) := by
    have h := Real.rpow_le_rpow (show 0 ≤ T^3 by positivity) hy.le (by norm_num : 0 ≤ (2/3:ℝ))
    rw [←Real.rpow_natCast,←Real.rpow_mul hT0.le,Nat.cast_ofNat,
      show (3:ℝ)*(2/3)=2 by norm_num] at h
    simpa only [Real.rpow_two] using h
  have hPow : |y|^((2/3:ℝ))/|y|^2 = |y|^(-(4/3:ℝ)) := by
    rw [←Real.rpow_natCast,←Real.rpow_sub hy0]
    norm_num
  have hLow : |y|^(-(4/3:ℝ)) ≤ 4*‖critPt y‖^(-(4/3:ℝ)) := by
    have h1 : ‖critPt y‖/2 ≤ |y| := by linarith
    have h2 := Real.rpow_le_rpow (by positivity : 0 ≤ ‖critPt y‖/2) h1 (by norm_num : 0 ≤ (4/3:ℝ))
    rw [Real.rpow_neg hy0.le,Real.rpow_neg hz.le]
    calc
      _ ≤ ((‖critPt y‖/2)^((4/3:ℝ)))⁻¹ := inv_anti₀ (by positivity) h2
      _ = 2^((4/3:ℝ))*(‖critPt y‖^((4/3:ℝ)))⁻¹ := by
        rw [Real.div_rpow hz.le (by norm_num),inv_div,div_eq_mul_inv]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
          (by norm_num : (4/3:ℝ)≤2)
        norm_num at hh ⊢
        exact hh
  unfold oscWeight
  rw [abs_mul,abs_pow]
  calc
    _ ≤ (2*T/|y|)^2 * 1 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) he 2)
      (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    _ = 4*(T^2/|y|^2) := by ring
    _ ≤ _ := by
      rw [show (16:ℝ)=4*4 by norm_num, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (div_le_div_of_nonneg_right hYY (by positivity)).trans (hPow.le.trans hLow)

end
end AM34Proof

namespace AM34Proof
open AM34Seed
open Filter MeasureTheory Set
noncomputable section

theorem tentWindow_pos_le {T L u : ℝ} (hT : 0 < T) (hL : 1/T ≤ L) (hu : 0 ≤ u) :
    tentWindow T L u ≤ T/2 := by
  rw [tentWindow_pos hT hL hu]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (tent_le_one _) (by positivity : 0 ≤ T/2)

theorem tent_physical_bound {T L : ℝ} (hT : 0 < T) (hL : 1/T ≤ L) (w : ℂ)
    (C : ℝ) (hC : 0 ≤ C)
    (hExp : ∀ u ∈ Icc (L-1/T) (L+1/T), Real.exp ((w.re-1/2)*u) ≤ C) :
    ‖physicalPole (tentWindow T L) w‖ ≤ C := by
  let I := Icc (L-1/T) (L+1/T)
  let W := fun u : ℝ => (tentWindow T L u:ℂ)*Complex.exp ((w-1/2)*(u:ℂ))
  have he : (Ioi (0:ℝ)).indicator W = I.indicator ((Ioi (0:ℝ)).indicator W) := by
    apply (indicator_eq_self.mpr ?_).symm
    intro u hu
    by_cases h : u ∈ Ioi (0:ℝ)
    · rw [Function.mem_support,indicator_of_mem h] at hu
      exact tentWindow_pos_band hT hL (le_of_lt h) (fun e => by
        apply hu
        unfold W
        rw [e,Complex.ofReal_zero,zero_mul])
    · exact False.elim (hu (indicator_of_notMem h _))
  have hvol : volume I = ENNReal.ofReal (2/T) := by
    dsimp [I]
    rw [Real.volume_Icc]
    congr 1
    ring
  unfold physicalPole
  change ‖∫ u in Ioi (0:ℝ), W u‖ ≤ _
  rw [←integral_indicator measurableSet_Ioi,he,integral_indicator measurableSet_Icc]
  calc
    _ ≤ (T/2*C)*(volume : Measure ℝ).real I := by
      refine norm_setIntegral_le_of_norm_le_const (by rw [hvol]; exact ENNReal.ofReal_lt_top) ?_
      intro u hu
      by_cases hh : u ∈ Ioi (0:ℝ)
      · rw [indicator_of_mem hh]
        unfold W
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (tentWindow_nonneg hT.le L u),
          Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
          Complex.sub_re,Complex.div_re]
        norm_num
        exact mul_le_mul (tentWindow_pos_le hT hL (le_of_lt hh)) (hExp u hu) (by positivity) (by positivity)
      · rw [indicator_of_notMem hh,norm_zero]
        positivity
    _ = _ := by
      rw [measureReal_def,hvol,ENNReal.toReal_ofReal (by positivity)]
      field_simp

theorem tent_physical_one_bound {T L : ℝ} (hT : 0 < T) (hL : 1/T ≤ L) :
    ‖physicalPole (tentWindow T L) 1‖ ≤ Real.exp ((L+1/T)/2) := by
  apply tent_physical_bound hT hL _ _ (by positivity)
  intro u hu
  norm_num
  have hh := hu.2
  rw [one_div] at hh
  linarith

theorem tent_physical_negative_bound {T L : ℝ} (hT : 0 < T) (hL : 1/T ≤ L) {w : ℂ}
    (hw : w.re ≤ 1/2) :
    ‖physicalPole (tentWindow T L) w‖ ≤ Real.exp ((w.re-1/2)*(L-1/T)) := by
  apply tent_physical_bound hT hL _ _ (by positivity)
  intro u hu
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu.1 (by linarith))

theorem tent_physical_half_bound {T L : ℝ} (hT : 0 < T) (hL : 1/T ≤ L) {w : ℂ}
    (hw : w.re = 1/2) :
    ‖physicalPole (tentWindow T L) w‖ ≤ 1 := by
  simpa [hw] using tent_physical_negative_bound hT hL hw.le

end
end AM34Proof

namespace AM34Proof
open AM34Seed
open Filter MeasureTheory Set
open AnalyticNumberTheory.RiemannZeta
noncomputable section

theorem tent_center_bound (hRH : RiemannHypothesis) {T : ℝ} (hT : 0 < T)
    {L : ℝ} (hL : 1/T ≤ L) (H : ℝ) :
    |∑ ρ ∈ centerPart H, (mult ρ:ℝ)*(physicalPole (tentWindow T L) ρ).re| ≤
      (ord 0:ℝ) := by
  have he : ∀ ρ ∈ centerPart H, (ρ:ℂ) = critPt 0 := by
    intro ρ hρ
    have hz := (Finset.mem_filter.mp hρ).2
    rw [←critPt_eta (root_re hRH ρ.property),hz]
  by_cases hc : critPt 0 ∈ CriticalStripZeros
  · let ρ0 : CriticalStripZeros := ⟨critPt 0,hc⟩
    have hsub : centerPart H ⊆ {ρ0} := by
      intro ρ hρ
      exact Finset.mem_singleton.mpr (Subtype.ext (he ρ hρ))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans ?_
    rw [Finset.sum_singleton,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    change (ord 0:ℝ)*|(physicalPole (tentWindow T L) (critPt 0)).re| ≤ _
    have hh := (Complex.abs_re_le_norm (physicalPole (tentWindow T L) (critPt 0))).trans
      (tent_physical_half_bound hT hL (critPt_re 0))
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq (by ring)
  · have he' : centerPart H = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun ρ hρ => hc (he ρ hρ ▸ ρ.property))
    rw [he',Finset.sum_empty,abs_zero]
    positivity

theorem tent_window_osc (hRH : RiemannHypothesis) {T : ℝ} (hT : 0 < T)
    (L H : ℝ) :
    ∑ ρ ∈ complexWindow H, (mult ρ:ℝ)*(physicalPole (tentWindow T L) ρ).re =
      (∑ y ∈ positiveOrdinates hRH H, (ord y:ℝ)*oscWeight T L y) +
        (∑ ρ ∈ centerPart H, (mult ρ:ℝ)*(physicalPole (tentWindow T L) ρ).re) := by
  let F := fun ρ : CriticalStripZeros => (mult ρ:ℝ)*(physicalPole (tentWindow T L) ρ).re
  have hf (ρ : CriticalStripZeros) (hρ : (ρ:ℂ).im ≠ 0) :
      2*F ρ = (ord (ρ:ℂ).im:ℝ)*oscWeight T L (ρ:ℂ).im := by
    have h := tent_physicalPole_osc hT L hρ
    dsimp [F]
    rw [critPt_eta (root_re hRH ρ.property)] at h
    have hm : (ord (ρ:ℂ).im:ℝ) = (mult ρ:ℝ) := by unfold ord mult; rw [critPt_eta (root_re hRH ρ.property)]
    rw [hm,←h]
    ring
  have hN : ∑ ρ ∈ negPart H, F ρ = ∑ ρ ∈ posPart H, F ρ := by
    symm
    refine Finset.sum_bij (fun ρ _ => conjugateRoot ρ)
      (fun ρ hρ => conjugateRoot_mem_neg.mpr hρ)
      (fun a _ b _ h => conjugateRoot_involutive.injective h) ?_ ?_
    · intro ρ hρ
      refine ⟨conjugateRoot ρ,conjugateRoot_mem_neg.mp ?_,conjugateRoot_involutive ρ⟩
      rwa [conjugateRoot_involutive]
    intro ρ hρ
    have hp : 0 < (ρ:ℂ).im := (Finset.mem_filter.mp hρ).2
    have hn : (conjugateRoot ρ:ℂ).im ≠ 0 := by rw [conjugateRoot_im]; exact neg_ne_zero.mpr hp.ne'
    have he (r : CriticalStripZeros) : (ord (r:ℂ).im:ℝ) = (mult r:ℝ) := by
      unfold ord mult; rw [critPt_eta (root_re hRH r.property)]
    have h1 := hf ρ hp.ne'
    have h2 := hf (conjugateRoot ρ) hn
    rw [he,conjugateRoot_mult,conjugateRoot_im,oscWeight_even] at h2
    rw [he] at h1
    linarith
  have hP : (∑ y ∈ positiveOrdinates hRH H, (ord y:ℝ)*oscWeight T L y) =
      2*(∑ ρ ∈ posPart H, F ρ) := by
    rw [positiveOrdinates,Finset.sum_map,Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ hρ => (hf ρ (Finset.mem_filter.mp hρ).2.ne').symm
  change (∑ ρ ∈ complexWindow H, F ρ) =
    (∑ y ∈ positiveOrdinates hRH H, (ord y:ℝ)*oscWeight T L y)+(∑ ρ ∈ centerPart H, F ρ)
  rw [complexWindow_split,hN,hP]
  ring

end
end AM34Proof

namespace AM34Proof
open AM34Seed
open Filter MeasureTheory Set
open AnalyticNumberTheory.RiemannZeta
noncomputable section

theorem tent_spectralError (hRH : RiemannHypothesis) (Z : ZetaZeroEnumeration)
    {T L : ℝ} (hT : 1 ≤ T) (hL : 1/T ≤ L)
    (hSummable : Summable fun n => physicalPole (tentWindow T L) (Z.zero n)) :
    |(∑ y ∈ positiveOrdinates hRH (T^3), (ord y:ℝ)*oscWeight T L y) -
      (∑' n, physicalPole (tentWindow T L) (Z.zero n)).re| ≤
      (ord 0:ℝ)+8*(∑' n, ‖Z.zero n‖^(-(4/3:ℝ))) := by
  classical
  let p := fun w : ℂ => physicalPole (tentWindow T L) w
  let g := fun w : ℂ => if |w.im| ≤ T^3 then p w else 0
  let K := (finite_num_window Z (T^3)).toFinset
  let B := complexWindow (T^3)
  let e := fun n : ℕ => if |(Z.zero n).im| ≤ T^3 then 0 else p (Z.zero n)
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hg : HasSum (fun n => g (Z.zero n)) (∑ n ∈ K, g (Z.zero n)) :=
    hasSum_sum_of_ne_finset_zero (s:=K) (fun n hn =>
      ite_eq_right (fun hm => hn ((finite_num_window Z (T^3)).mem_toFinset.mpr hm)))
  have hBg : (∑ ρ ∈ B, (mult ρ:ℂ)*p ρ) = ∑ n ∈ K, g (Z.zero n) := by
    have hs := (Z.hasSum_distinct hg).tsum_eq
    rw [tsum_eq_sum (s:=B) (fun ρ hρ => by
      have hc : ¬ |(ρ:ℂ).im| ≤ T^3 := fun ht => hρ ((finite_complex_window (T^3)).mem_toFinset.mpr ht)
      simp [g,hc])] at hs
    rw [←hs]
    apply Finset.sum_congr rfl
    intro ρ hρ
    have hc : |(ρ:ℂ).im| ≤ T^3 := (finite_complex_window (T^3)).mem_toFinset.mp hρ
    simp [g,hc,mult]
  have hge (n : ℕ) : g (Z.zero n)+e n = p (Z.zero n) := by
    unfold g e
    split_ifs <;> simp
  have heS : Summable e := by
    refine (hSummable.sub hg.summable).congr ?_
    intro n
    change p (Z.zero n)-g (Z.zero n)=e n
    rw [←hge n]
    ring
  have hS : (∑' n, p (Z.zero n)) = (∑ ρ ∈ B, (mult ρ:ℂ)*p ρ)+∑' n, e n := by
    rw [hBg,←hg.tsum_eq,←hg.summable.tsum_add heS]
    exact tsum_congr (fun n => (hge n).symm)
  have htail' : |(∑' n, e n).re| ≤ 8*(∑' n, ‖Z.zero n‖^(-(4/3:ℝ))) := by
    have hRe : (∑' n, e n).re = ∑' n, (e n).re := by
      exact Complex.reCLM.map_tsum heS
    have hB (n : ℕ) : |(e n).re| ≤ 8*‖Z.zero n‖^(-(4/3:ℝ)) := by
      by_cases h : |(Z.zero n).im| ≤ T^3
      · simp [e,h]; positivity
      · have hi' := lt_of_not_ge h
        have hy : (Z.zero n).im ≠ 0 := by
          intro he
          rw [he,abs_zero] at hi'
          exact (not_lt_of_ge (pow_nonneg hT0.le 3)) hi'
        have hr := root_re hRH (Z.mem_strip n)
        have hge' := critPt_eta hr
        have ho := tent_physicalPole_osc hT0 L hy
        have hb := tent_tail hT L (Z.zero n).im hi'
        rw [hge'] at ho hb
        dsimp only [e]
        rw [ite_eq_right h]
        change |(physicalPole (tentWindow T L) (Z.zero n)).re| ≤ _
        rw [←ho,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at hb
        linarith only [hb]
    have hmer := (root_norm_four_thirds Z).mul_left (8:ℝ)
    rw [hRe,←tsum_mul_left]
    have habs := hmer.of_nonneg_of_le (fun n => abs_nonneg (e n).re) hB
    have hh := norm_tsum_le_tsum_norm (f:=fun n => (e n).re)
      (by simpa only [Real.norm_eq_abs] using habs)
    rw [Real.norm_eq_abs] at hh
    simp only [Real.norm_eq_abs] at hh
    exact hh.trans (Summable.tsum_le_tsum hB habs hmer)
  let C := ∑ ρ ∈ centerPart (T^3), (mult ρ:ℝ)*(p ρ).re
  let A := ∑ y ∈ positiveOrdinates hRH (T^3), (ord y:ℝ)*oscWeight T L y
  have hB : (∑ ρ ∈ B, (mult ρ:ℂ)*p ρ).re = A+C := by
    simp only [Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    exact tent_window_osc hRH hT0 L (T^3)
  rw [hS,Complex.add_re,hB]
  change |A-(A+C+(∑' n, e n).re)| ≤ _
  rw [show A-(A+C+(∑' n, e n).re)=-(C+(∑' n, e n).re) by ring,abs_neg]
  exact (abs_add_le _ _).trans (add_le_add (tent_center_bound hRH hT0 hL (T^3)) htail')

end
end AM34Proof

namespace AM34Proof
open AM34Seed
open Filter MeasureTheory Set
open scoped Interval Topology
noncomputable section

def logSample (T L s : ℝ) : ℝ := T*Real.exp (-s/2)*tent (T*(s-L))

def sample (T L x : ℝ) : ℝ := logSample T L (Real.log (max 1 x))

theorem logSample_cont (T L : ℝ) : Continuous (logSample T L) := by
  unfold logSample
  exact (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.div_const _))).mul
    (tent_cont.comp (continuous_const.mul (continuous_id.sub continuous_const)))

theorem sample_cont (T L : ℝ) : Continuous (sample T L) :=
  (logSample_cont T L).comp ((continuous_const.max continuous_id).log
    (fun x => (zero_lt_one.trans_le (le_max_left 1 x)).ne'))

theorem logSample_nonneg {T : ℝ} (hT : 0 ≤ T) (L s : ℝ) : 0 ≤ logSample T L s :=
  mul_nonneg (mul_nonneg hT (Real.exp_pos _).le) (tent_nonneg _)

theorem sample_nonneg {T : ℝ} (hT : 0 ≤ T) (L x : ℝ) : 0 ≤ sample T L x :=
  logSample_nonneg hT L _

theorem logSample_zero_low {T L s : ℝ} (hT : 0 < T) (hs : s ≤ L-1/T) :
    logSample T L s = 0 := by
  have h := (div_le_iff₀ hT).mp (show 1/T ≤ L-s by linarith)
  unfold logSample
  rw [tent_zero,mul_zero]
  exact (show 1 ≤ -(T*(s-L)) by nlinarith).trans (neg_le_abs _)

theorem logSample_zero_high {T L s : ℝ} (hT : 0 < T) (hs : L+1/T ≤ s) :
    logSample T L s = 0 := by
  have h := (div_le_iff₀ hT).mp (show 1/T ≤ s-L by linarith)
  unfold logSample
  rw [tent_zero,mul_zero]
  exact (show 1 ≤ T*(s-L) by nlinarith).trans (le_abs_self _)

theorem sample_zero_one {T L x : ℝ} (hT : 0 < T) (hL : 1/T ≤ L) (hx : x ≤ 1) :
    sample T L x = 0 := by
  unfold sample
  rw [max_eq_left hx,Real.log_one]
  exact logSample_zero_low hT (by linarith)

theorem sample_zero_high {T L x : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (hx : Real.exp (L+1/T) ≤ x) :
    sample T L x = 0 := by
  unfold sample
  have hy : 1 ≤ Real.exp (L+1/T) := Real.one_le_exp (by positivity)
  rw [max_eq_right (hy.trans hx)]
  exact logSample_zero_high hT ((Real.le_log_iff_exp_le (by linarith [hy.trans hx])).mpr hx)

theorem logSample_left_eq {T L s : ℝ} (hT : 0 < T) (h : s ∈ Icc (L-1/T) L) :
    logSample T L s = T*Real.exp (-s/2)*(1+T*(s-L)) := by
  have hs : T*(s-L) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hT.le (sub_nonpos.mpr h.2)
  have hlow : 0 ≤ 1+T*(s-L) := by
    have hneg : -(1/T) ≤ s-L := by linarith [h.1]
    have h' := (div_le_iff₀ hT).mp (by simpa only [neg_div] using hneg : -1/T ≤ s-L)
    nlinarith
  unfold logSample tent
  rw [abs_of_nonpos hs,sub_neg_eq_add,max_eq_right hlow]

theorem logSample_left_mono {T : ℝ} (hT : 1 ≤ T) (L : ℝ) :
    MonotoneOn (logSample T L) (Iic L) := by
  let G := fun s : ℝ => T*Real.exp (-s/2)*(1+T*(s-L))
  have hT0 : 0 < T := by linarith
  have hG : MonotoneOn G (Icc (L-1/T) L) := by
    have hc : Continuous G := by unfold G; fun_prop
    have hd (s : ℝ) : HasDerivAt G
        (T*Real.exp (-s/2)*(T-(1+T*(s-L))/2)) s := by
      have hu : HasDerivAt (fun x : ℝ => -x/2) (-1/2) s := (hasDerivAt_id s).neg.div_const _
      have hv : HasDerivAt (fun x : ℝ => 1+T*(x-L)) T s := by
        simpa only [mul_one,id_eq] using (((hasDerivAt_id s).sub_const L).const_mul T).const_add 1
      have hd := (hu.exp.const_mul T).mul hv
      unfold G
      convert hd using 1
      ring
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
    intro s hs
    have hs' : s ≤ L := (interior_subset hs).2
    rw [(hd s).deriv]
    have h0 : 0 ≤ T-(1+T*(s-L))/2 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hT0.le (sub_nonpos.mpr hs')]
    exact mul_nonneg (mul_nonneg hT0.le (Real.exp_pos _).le) h0
  intro a ha b hb hab
  by_cases h1 : a ≤ L-1/T
  · rw [logSample_zero_low hT0 h1]
    exact logSample_nonneg hT0.le L b
  · have hA : a ∈ Icc (L-1/T) L := ⟨le_of_not_ge h1,ha⟩
    have hB : b ∈ Icc (L-1/T) L := ⟨hA.1.trans hab,hb⟩
    rw [logSample_left_eq hT0 hA,logSample_left_eq hT0 hB]
    exact hG hA hB hab

theorem logSample_right_anti {T : ℝ} (hT : 0 ≤ T) (L : ℝ) :
    AntitoneOn (logSample T L) (Ici L) := by
  intro a ha b hb hab
  unfold logSample
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hT
  · unfold tent
    rw [abs_of_nonneg (mul_nonneg hT (sub_nonneg.mpr ha)),
        abs_of_nonneg (mul_nonneg hT (sub_nonneg.mpr hb))]
    exact max_le_max (le_refl _) (by nlinarith [mul_le_mul_of_nonneg_left hab hT])
  · exact tent_nonneg _
  · positivity

theorem sample_mono {T L : ℝ} (hT : 1 ≤ T) (hL : 0 ≤ L) :
    MonotoneOn (sample T L) (Iic (Real.exp L)) := by
  intro a ha b hb hab
  have ha' : 0 < max 1 a := by positivity
  have hb' : 0 < max 1 b := by positivity
  have hM : max 1 b ≤ Real.exp L := max_le (Real.one_le_exp hL) hb
  have h0 := Real.log_le_log hb' hM
  rw [Real.log_exp] at h0
  have h1 := Real.log_le_log ha' (max_le_max (le_refl _) hab)
  exact logSample_left_mono hT L (show Real.log (max 1 a) ∈ Iic L from h1.trans h0)
    (show Real.log (max 1 b) ∈ Iic L from h0) h1

theorem sample_anti {T L : ℝ} (hT : 0 ≤ T) (_hL : 0 ≤ L) :
    AntitoneOn (sample T L) (Ici (Real.exp L)) := by
  intro a ha b hb hab
  have ha' : 0 < max 1 a := by positivity
  have hb' : 0 < max 1 b := by positivity
  have hM : Real.exp L ≤ max 1 a := ha.trans (le_max_right _ _)
  have h0 := Real.log_le_log (Real.exp_pos _) hM
  rw [Real.log_exp] at h0
  have h1 := Real.log_le_log ha' (max_le_max (le_refl _) hab)
  exact logSample_right_anti hT L (show Real.log (max 1 a) ∈ Ici L from h0)
    (show Real.log (max 1 b) ∈ Ici L from h0.trans h1) h1

theorem sample_eq_positive {T L x : ℝ} (hx : 1 ≤ x) :
    sample T L x = T*tent (T*(Real.log x-L))/Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have he : Real.exp (-Real.log x/2) = 1/Real.sqrt x := by
    rw [neg_div,←Real.log_sqrt hx0.le,Real.exp_neg,Real.exp_log (Real.sqrt_pos.mpr hx0),one_div]
  unfold sample logSample
  rw [max_eq_right hx,he,one_div]
  ring

theorem sample_bound {T L : ℝ} (hT : 1 ≤ T) (x : ℝ) :
    sample T L x ≤ 3*T*Real.exp (-L/2) := by
  have hT0 : 0 < T := by linarith
  let s := Real.log (max 1 x)
  by_cases h : s ≤ L-1/T
  · change logSample T L s ≤ _
    rw [logSample_zero_low hT0 h]
    positivity
  have h1 : 1/T ≤ 1 := (div_le_iff₀ hT0).mpr (by linarith)
  have he : Real.exp (-s/2) ≤ Real.exp (-L/2+1) := by
    apply Real.exp_le_exp.mpr
    linarith only [lt_of_not_ge h,h1]
  change T*Real.exp (-s/2)*tent (T*(s-L)) ≤ _
  refine (mul_le_mul_of_nonneg_left (tent_le_one _) (by positivity)).trans ?_
  rw [mul_one]
  refine (mul_le_mul_of_nonneg_left he hT0.le).trans ?_
  rw [Real.exp_add,←mul_assoc]
  exact (mul_le_mul_of_nonneg_left (Real.exp_one_lt_three).le
    (show 0 ≤ T*Real.exp (-L/2) by positivity)).trans_eq (by ring)

theorem sample_log_substitution {T L M : ℝ} (hT : 0 < T) (hL : 1/T ≤ L)
    (hM : Real.exp (L+1/T) ≤ M) :
    (∫ x in (0:ℝ)..M, sample T L x) =
      2*(physicalPole (tentWindow T L) 1).re := by
  have hM0 : 0 < M := (Real.exp_pos _).trans_le hM
  have h1 : 0 ≤ L := (div_nonneg (by norm_num) hT.le).trans hL
  have h0 (x : ℝ) (hx : x ∉ Ioc 0 M) : sample T L x = 0 := by
    rw [mem_Ioc,not_and_or] at hx
    rcases hx with h|h
    · exact sample_zero_one hT hL (by linarith)
    · exact sample_zero_high hT h1 (hM.trans (le_of_lt (lt_of_not_ge h)))
  have he : (∫ x in (0:ℝ)..M, sample T L x) = ∫ x in Ioi (1:ℝ), sample T L x := by
    rw [intervalIntegral.integral_of_le hM0.le,setIntegral_eq_integral_of_forall_compl_eq_zero h0,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => sample_zero_one hT hL (le_of_not_gt hx))]
  rw [he]
  let F := fun u : ℝ => T*tent (T*(u-L))*Real.exp (u/2)
  have hf (x : ℝ) (hx : x ∈ Ioi 1) : sample T L x = x⁻¹ • F (Real.log x) := by
    have hx' : 0 < x := by linarith [show 1 < x from hx]
    rw [sample_eq_positive (le_of_lt hx),smul_eq_mul]
    change T*tent (T*(Real.log x-L))/Real.sqrt x =
      x⁻¹*(T*tent (T*(Real.log x-L))*Real.exp (Real.log x/2))
    rw [←Real.log_sqrt hx'.le,Real.exp_log (Real.sqrt_pos.mpr hx')]
    have he : x⁻¹*Real.sqrt x = (Real.sqrt x)⁻¹ := by
      field_simp
      exact Real.sq_sqrt hx'.le
    rw [show x⁻¹*(T*tent (T*(Real.log x-L))*Real.sqrt x) =
      T*tent (T*(Real.log x-L))*(x⁻¹*Real.sqrt x) by ring,he,div_eq_mul_inv]
  rw [setIntegral_congr_fun measurableSet_Ioi hf,integral_comp_log_Ioi _ zero_lt_one,Real.log_one]
  have hP : (physicalPole (tentWindow T L) 1).re = ∫ u in Ioi (0:ℝ), F u/2 := by
    unfold physicalPole
    have hI := (tentWindow_integrable hT L (1-(1/2:ℂ))).integrableOn
      (s := Ioi (0:ℝ))
    have he' : (∫ u in Ioi (0:ℝ), ((tentWindow T L u:ℂ)*Complex.exp ((1-(1/2:ℂ))*(u:ℂ)))).re =
        ∫ u in Ioi (0:ℝ), ((tentWindow T L u:ℂ)*Complex.exp ((1-(1/2:ℂ))*(u:ℂ))).re :=
      (integral_re hI).symm
    rw [he']
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change ((tentWindow T L u:ℂ)*Complex.exp ((1-(1/2:ℂ))*(u:ℂ))).re = F u/2
    rw [tentWindow_pos hT hL (le_of_lt hu)]
    unfold F
    have he'' : (1-(1/2:ℂ))*(u:ℂ) = ((u/2:ℝ):ℂ) := by push_cast; ring
    rw [he'',←Complex.ofReal_exp,←Complex.ofReal_mul,Complex.ofReal_re]
    ring
  rw [hP]
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const]
  ring

end
end AM34Proof

namespace AM34Proof
open MeasureTheory Set
open scoped Interval
noncomputable section

theorem sum_shift_telescope (f : ℝ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ n ∈ Finset.Ico a b, f (n+1:ℕ)) - (∑ n ∈ Finset.Ico a b, f n) =
      f b-f a := by
  rw [←Finset.sum_sub_distrib,Finset.sum_Ico_eq_sub _ hab,
    Finset.sum_range_sub (fun n : ℕ => f n),Finset.sum_range_sub (fun n : ℕ => f n)]
  ring

theorem sum_Icc_shift (f : ℝ → ℝ) (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, f n) = ∑ n ∈ Finset.Ico 0 M, f (n+1:ℕ) := by
  symm
  refine Finset.sum_bij (fun n _ => n+1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    rw [Finset.mem_Ico] at hn
    rw [Finset.mem_Icc]
    omega
  · intro a _ b _ h
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    refine ⟨n-1,Finset.mem_Ico.mpr ⟨Nat.zero_le _,by omega⟩,by omega⟩

theorem quadrature_error {f : ℝ → ℝ} (hf : Continuous f) {C y : ℝ} {M : ℕ}
    (hy0 : 0 ≤ y) (hyM : y < M)
    (hpos : ∀ x : ℝ, 0 ≤ f x) (hbound : ∀ x : ℝ, f x ≤ C)
    (hmono : MonotoneOn f (Iic y)) (hanti : AntitoneOn f (Ici y)) :
    |(∑ n ∈ Finset.Icc 1 M, f n) - ∫ x in (0:ℝ)..M, f x| ≤ 3*C := by
  let k := ⌊y⌋₊
  have hk : (k:ℝ) ≤ y := Nat.floor_le hy0
  have hyk : y < (k:ℝ)+1 := Nat.lt_floor_add_one y
  have hkM : k+1 ≤ M := by
    have hklt : (k:ℝ) < M := hk.trans_lt hyM
    exact (by exact_mod_cast hklt : k < M)
  have h0k : MonotoneOn f (Icc (0:ℝ) k) :=
    hmono.mono (fun _ hh => hh.2.trans hk)
  have hkM' : AntitoneOn f (Icc ((k+1:ℕ):ℝ) M) :=
    hanti.mono (fun _ hh => (by push_cast; exact hyk.le : y ≤ ((k+1:ℕ):ℝ)).trans hh.1)
  have hL := MonotoneOn.sum_le_integral_Ico (Nat.zero_le k) h0k
  have hL' := MonotoneOn.integral_le_sum_Ico (Nat.zero_le k) h0k
  have hR := AntitoneOn.sum_le_integral_Ico hkM hkM'
  have hR' := AntitoneOn.integral_le_sum_Ico hkM hkM'
  have hΔL := sum_shift_telescope f (Nat.zero_le k)
  have hΔR := sum_shift_telescope f hkM
  let IL := ∫ x in (0:ℝ)..k, f x
  let IR := ∫ x in ((k+1:ℕ):ℝ)..M, f x
  let IC := ∫ x in (k:ℝ)..((k+1:ℕ):ℝ), f x
  have h0IC : 0 ≤ IC :=
    intervalIntegral.integral_nonneg (by push_cast; linarith) (fun x _ => hpos x)
  have hCIC : IC ≤ C := by
    calc
      _ ≤ ∫ _ in (k:ℝ)..((k+1:ℕ):ℝ), C :=
        intervalIntegral.integral_mono_on (by push_cast; linarith)
          (hf.intervalIntegrable _ _) intervalIntegrable_const (fun x _ => hbound x)
      _ = _ := by rw [intervalIntegral.integral_const]; push_cast; rw [add_sub_cancel_left,one_smul]
  have hI : (∫ x in (0:ℝ)..M, f x) = IL+IC+IR := by
    dsimp only [IL,IC,IR]
    rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (0:ℝ) k)
      (hf.intervalIntegrable k ((k+1:ℕ):ℝ)),
      intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (0:ℝ) ((k+1:ℕ):ℝ))
      (hf.intervalIntegrable ((k+1:ℕ):ℝ) M)]
  have hS : (∑ n ∈ Finset.Icc 1 M, f n) =
      (∑ n ∈ Finset.Ico 0 k, f (n+1:ℕ))+f (k+1:ℕ)+
        ∑ n ∈ Finset.Ico (k+1) M, f (n+1:ℕ) := by
    rw [sum_Icc_shift,←Finset.sum_Ico_consecutive _ (Nat.zero_le k) ((Nat.le_succ k).trans hkM),
      ←Finset.sum_Ico_consecutive _ (Nat.le_succ k) hkM,Nat.Ico_succ_singleton,Finset.sum_singleton]
    ring
  rw [hS,hI]
  change |(∑ n ∈ Finset.Ico 0 k, f (n+1:ℕ))+f (k+1:ℕ)+
    (∑ n ∈ Finset.Ico (k+1) M, f (n+1:ℕ))-(IL+IC+IR)| ≤ 3*C
  change (∑ n ∈ Finset.Ico 0 k, f n) ≤ IL at hL
  change IL ≤ ∑ n ∈ Finset.Ico 0 k, f (n+1:ℕ) at hL'
  change (∑ n ∈ Finset.Ico (k+1) M, f (n+1:ℕ)) ≤ IR at hR
  change IR ≤ ∑ n ∈ Finset.Ico (k+1) M, f n at hR'
  apply abs_le.mpr
  constructor
  · linarith only [hL',hR',hΔR,hpos (k+1:ℕ),hpos M,hbound (k+1:ℕ),hCIC,
      hpos (0:ℕ),hbound (0:ℕ)]
  · linarith only [hL,hR,hΔL,hpos (0:ℕ),hbound k,hbound (k+1:ℕ),h0IC,
      hpos M,hbound M]

end
end AM34Proof

namespace AM34Proof
open AM34Seed Filter MeasureTheory Set
open AnalyticNumberTheory.RiemannZeta
open scoped Interval Topology ArithmeticFunction.vonMangoldt
noncomputable section

theorem exp_quarter_le (r : ℝ) (hr : r ≤ 1/4) : Real.exp r ≤ 4/3 := by
  refine (Real.exp_le_exp.mpr hr).trans ?_
  have he := Real.add_one_le_exp (-(1/4:ℝ))
  rw [Real.exp_neg] at he
  have hp : 0 < Real.exp (1/4:ℝ) := Real.exp_pos _
  apply (le_div_iff₀ (by norm_num : 0 < (3:ℝ))).mpr
  have hh := mul_le_mul_of_nonneg_right he hp.le
  rw [inv_mul_cancel₀ hp.ne'] at hh
  linarith

theorem tent_trivial_small {T L : ℝ} (hT : 0 < T) (hL : 1/T ≤ L)
    (hd : 1/2 ≤ L-1/T) :
    ‖∑' n, physicalPole (tentWindow T L) (trivialZetaZero n)‖ ≤ 2 := by
  let r : ℝ := (1/2:ℝ)
  have h0 (n : ℕ) : (trivialZetaZero n).re = -2*((n:ℝ)+1) := by
    norm_num [trivialZetaZero,Complex.mul_re]
  have hB (n : ℕ) : ‖physicalPole (tentWindow T L) (trivialZetaZero n)‖ ≤ r^n := by
    have hn : (trivialZetaZero n).re ≤ 1/2 := by rw [h0]; linarith [Nat.cast_nonneg (α:=ℝ) n]
    refine (tent_physical_negative_bound hT hL hn).trans ?_
    have h1 : ((trivialZetaZero n).re-1/2)*(L-1/T) ≤ -(n:ℝ) := by
      rw [h0]
      have hh := mul_le_mul_of_nonpos_left hd (show -2*((n:ℝ)+1)-1/2 ≤ 0 by
        linarith [Nat.cast_nonneg (α:=ℝ) n])
      nlinarith only [hh]
    refine (Real.exp_le_exp.mpr h1).trans ?_
    rw [show -(n:ℝ)=(n:ℝ)*(-1) by ring,Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    change Real.exp (-1) ≤ (1/2:ℝ)
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) Real.exp_one_gt_two.le
  have hs : Summable (fun n => r^n) := summable_geometric_of_lt_one (by unfold r; norm_num) (by unfold r; norm_num)
  have hN := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hB
  refine ((norm_tsum_le_tsum_norm hN).trans (Summable.tsum_le_tsum hB hN hs)).trans_eq ?_
  rw [tsum_geometric_of_lt_one (by unfold r; norm_num) (by unfold r; norm_num)]
  norm_num [r]

def ψTent (T L : ℝ) (M : ℕ) : ℝ :=
  -T * ∑ n ∈ Finset.Icc 1 M, (Λ n-1)/Real.sqrt n * tent (T*(Real.log n-L))

def oscSum (T L : ℝ) (Γ : Finset ℝ) : ℝ :=
  ∑ y ∈ Γ, (ord y:ℝ)*oscWeight T L y

theorem tent_prime_finite {T L : ℝ} (hT : 0 < T) (hL : 1/T ≤ L) {M : ℕ}
    (hM : Real.exp (L+1/T) ≤ M) :
    (∑' n, primeTerm (tentWindow T L) n).re =
      (T/2) * ∑ n ∈ Finset.Icc 1 M, Λ n/Real.sqrt n * tent (T*(Real.log n-L)) := by
  have hz (n : ℕ) (hn : n ∉ Finset.Icc 1 M) : primeTerm (tentWindow T L) n = 0 := by
    by_cases h : n=0
    · simp [primeTerm,h]
    have hN : M < n := by
      by_contra! he
      exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h,he⟩)
    have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
    have hne : L+1/T ≤ Real.log (n:ℝ) := (Real.le_log_iff_exp_le hn').mpr
      (hM.trans (by exact_mod_cast hN.le))
    have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero h)
    rw [primeTerm,ite_eq_right h,tentWindow_pos hT hL hlog,tent_zero,mul_zero,mul_zero,
      zero_div,Complex.ofReal_zero]
    have hD := (div_le_iff₀ hT).mp (show 1/T ≤ Real.log (n:ℝ)-L by linarith)
    exact (show 1 ≤ T*(Real.log (n:ℝ)-L) by nlinarith).trans (le_abs_self _)
  classical
  rw [tsum_eq_sum (s:=Finset.Icc 1 M) hz,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hp := (Finset.mem_Icc.mp hn).1
  have hn0 : n ≠ 0 := by omega
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  rw [primeTerm,ite_eq_right hn0,tentWindow_pos hT hL hlog,Complex.ofReal_re]
  ring

theorem prime_sample_balance {T L : ℝ} (hT : 0 < T) (hL : 1/T ≤ L) {M : ℕ}
    (hM : Real.exp (L+1/T) ≤ M) :
    ψTent T L M + 2*(∑' n, primeTerm (tentWindow T L) n).re =
      ∑ n ∈ Finset.Icc 1 M, sample T L n := by
  rw [tent_prime_finite hT hL hM,ψTent]
  simp_rw [Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  rw [sample_eq_positive (by exact_mod_cast (Finset.mem_Icc.mp hn).1)]
  ring

theorem rootRemainder (hRH : RiemannHypothesis) (Z : ZetaZeroEnumeration)
    {T L : ℝ} (hT : 1 ≤ T) (hL : 1/T ≤ L) (hd : 1/2 ≤ L-1/T)
    {M : ℕ} (hM : Real.exp (L+1/T) ≤ M) :
    |ψTent T L M-2*oscSum T L (positiveOrdinates hRH (T^3))| ≤
      18*T*Real.exp (-L/2)+4+2*((ord 0:ℝ)+8*(∑' n, ‖Z.zero n‖^(-(4/3:ℝ)))) := by
  let f := tentWindow T L
  let K := 3*T*Real.exp (-L/2)
  let A := oscSum T L (positiveOrdinates hRH (T^3))
  let τ := ∑' n, physicalPole f (trivialZetaZero n)
  let b := ∑' n, physicalPole f (Z.zero n)
  let P := physicalPole f 1
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ L := (div_nonneg (by norm_num) hT0.le).trans hL
  have hCL : Continuous (lineWeight f) :=
    (Complex.continuous_ofReal.comp (tentWindow_cont T L)).mul (by fun_prop)
  have hi : Integrable (lineWeight f) := tentWindow_integrable hT0 L (3/2)
  have hq : Integrable (linefun f) := tentLine_integrable hT0 L
  obtain ⟨hb,_,he⟩ := compare_L1 Z hCL hi hq (tentWindow_0 hT0 hL)
    (lineQ T L) (lineQ_nonneg T L) (tentLine_bound hT0 L)
  have hS := tent_spectralError hRH Z hT hL hb
  have ht := (Complex.abs_re_le_norm τ).trans (tent_trivial_small hT0 hL hd)
  have hz := prime_sample_balance hT0 hL hM
  have hY0 : 0 ≤ Real.exp L := (Real.exp_pos _).le
  have hY : Real.exp L < M := (Real.exp_lt_exp.mpr (by linarith [div_pos (by norm_num : 0 < (1:ℝ)) hT0] : L < L+1/T)).trans_le hM
  have hQuadr := quadrature_error (sample_cont T L) hY0 hY (sample_nonneg hT0.le L)
    (fun x => sample_bound (L:=L) hT x) (sample_mono hT hL0) (sample_anti hT0.le hL0)
  have hInt := sample_log_substitution hT0 hL hM
  rw [hInt,←hz] at hQuadr
  have hQ := congrArg Complex.re he
  rw [Complex.sub_re,Complex.sub_re] at hQ
  change (∑' n, primeTerm f n).re = P.re-b.re-τ.re at hQ
  change |ψTent T L M+2*(∑' n, primeTerm f n).re-2*P.re| ≤ 3*K at hQuadr
  rw [hQ,show ψTent T L M+2*(P.re-b.re-τ.re)-2*P.re =
    ψTent T L M-2*b.re-2*τ.re by ring] at hQuadr
  change |A-b.re| ≤ _ at hS
  change |ψTent T L M-2*A| ≤ _
  rw [show ψTent T L M-2*A = (ψTent T L M-2*b.re-2*τ.re)+2*(b.re-A)+2*τ.re by ring]
  have hSb := hS
  rw [abs_sub_comm] at hSb
  calc
    _ ≤ |ψTent T L M-2*b.re-2*τ.re|+|2*(b.re-A)|+|2*τ.re| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 3*K+2*((ord 0:ℝ)+8*(∑' n, ‖Z.zero n‖^(-(4/3:ℝ))))+2*2 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      exact add_le_add (add_le_add hQuadr (mul_le_mul_of_nonneg_left hSb (by norm_num)))
        (mul_le_mul_of_nonneg_left ht (by norm_num))
    _ ≤ _ := by unfold K; nlinarith only [mul_nonneg hT0.le (Real.exp_pos (-L/2)).le]

end
end AM34Proof

namespace AM34Proof
open AM34Seed Filter MeasureTheory Set
open AnalyticNumberTheory.RiemannZeta
open scoped Interval Topology ArithmeticFunction.vonMangoldt
noncomputable section

def modelResidual (T X : ℝ) (Γ : Finset ℝ) (u : ℝ) : ℝ :=
  ψTent T (Real.log X+u) ⌈4*X⌉₊ - 2*oscSum T (Real.log X+u) Γ

def actualResidual (T X : ℝ) (Γ : Finset ℝ) (u : ℝ) : ℝ :=
  let y := X*Real.exp u
  let P := -T * ∑ n ∈ Finset.Icc 1 ⌈4*X⌉₊,
    (Λ n-1)/Real.sqrt n * max 0 (1-|T*Real.log ((n:ℝ)/y)|)
  let A := ∑ g ∈ Γ, (analyticOrderNatAt riemannZeta ((1/2:ℂ)+Complex.I*(g:ℂ)):ℂ) *
    ((Real.sin (g/(2*T))/(g/(2*T)):ℝ):ℂ)^2 * Complex.exp (Complex.I*(g*Real.log y:ℝ))
  P-2*A.re

theorem actualResidual_eq {X : ℝ} (hX : 0 < X) (T : ℝ) (Γ : Finset ℝ) (u : ℝ) :
    actualResidual T X Γ u = modelResidual T X Γ u := by
  let y := X*Real.exp u
  have hy : 0 < y := by unfold y; positivity
  have he : Real.log y = Real.log X+u := by unfold y; rw [Real.log_mul hX.ne' (Real.exp_pos _).ne',Real.log_exp]
  unfold actualResidual modelResidual ψTent oscSum
  change (-T*∑ n ∈ Finset.Icc 1 ⌈4*X⌉₊, (Λ n-1)/Real.sqrt n *
      max 0 (1-|T*Real.log ((n:ℝ)/y)|))-2* _ = _
  have hP : (∑ n ∈ Finset.Icc 1 ⌈4*X⌉₊, (Λ n-1)/Real.sqrt n *
      max 0 (1-|T*Real.log ((n:ℝ)/y)|)) =
      ∑ n ∈ Finset.Icc 1 ⌈4*X⌉₊, (Λ n-1)/Real.sqrt n * tent (T*(Real.log n-(Real.log X+u))) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hp := (Finset.mem_Icc.mp hn).1
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Real.log_div hn0 hy.ne',he,tent]
  have hA (g : ℝ) :
      ((analyticOrderNatAt riemannZeta ((1/2:ℂ)+Complex.I*(g:ℂ)):ℂ) *
        ((Real.sin (g/(2*T))/(g/(2*T)):ℝ):ℂ)^2 *
          Complex.exp (Complex.I*(g*Real.log y:ℝ))).re =
        (ord g:ℝ)*oscWeight T (Real.log X+u) g := by
    rw [mul_comm Complex.I (g:ℂ),show (1/2:ℂ)+(g:ℂ)*Complex.I = critPt g from rfl]
    change ((ord g:ℂ)*((Real.sin (g/(2*T))/(g/(2*T)):ℝ):ℂ)^2*
      Complex.exp (Complex.I*(g*Real.log y:ℝ))).re = _
    rw [mul_comm Complex.I ((g*Real.log y:ℝ):ℂ),Complex.exp_mul_I,
      ←Complex.ofReal_cos,←Complex.ofReal_sin,←Complex.ofReal_pow,
      ←Complex.ofReal_natCast,←Complex.ofReal_mul]
    simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]
    rw [he]
    unfold oscWeight
    ring
  rw [hP,Complex.re_sum]
  congr 2
  exact Finset.sum_congr rfl fun g _ => hA g

theorem modelResidual_cont (T X : ℝ) (Γ : Finset ℝ) :
    Continuous (modelResidual T X Γ) := by
  have hL : Continuous (fun u : ℝ => Real.log X+u) := continuous_const.add continuous_id
  have hA (g : ℝ) : Continuous (fun u : ℝ => (ord g:ℝ)*oscWeight T (Real.log X+u) g) := by
    unfold oscWeight
    exact continuous_const.mul (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul hL)))
  have hP (n : ℕ) : Continuous (fun u : ℝ =>
      (Λ n-1)/Real.sqrt n * tent (T*(Real.log n-(Real.log X+u)))) := by
    exact continuous_const.mul (tent_cont.comp (continuous_const.mul (continuous_const.sub hL)))
  unfold modelResidual ψTent oscSum
  exact (continuous_const.mul (continuous_finsetSum _ (fun n _ => hP n))).sub
    (continuous_const.mul (continuous_finsetSum _ (fun g _ => hA g)))

theorem scale_conditions {T X u : ℝ} (hT : 10 ≤ T) (hX : T^2 ≤ X)
    (hu : u ∈ Icc (-1:ℝ) 1) :
    let L := Real.log X+u
    1/2 ≤ L-1/T ∧ Real.exp (L+1/T) ≤ (⌈4*X⌉₊:ℝ) ∧
      T*Real.exp (-L/2) ≤ 2 := by
  let L := Real.log X+u
  let y := X*Real.exp u
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < X := (sq_pos_of_pos hT0).trans_le hX
  have hy0 : 0 < y := by unfold y; positivity
  have hlog : Real.log y = L := by unfold y L; rw [Real.log_mul hX0.ne' (Real.exp_pos _).ne',Real.log_exp]
  have he : Real.exp L = y := by rw [←hlog,Real.exp_log hy0]
  have hu' : (1/3:ℝ) ≤ Real.exp u := by
    rw [one_div]
    refine (inv_anti₀ (Real.exp_pos (1:ℝ)) Real.exp_one_lt_three.le).trans ?_
    rw [←Real.exp_neg]
    exact Real.exp_le_exp.mpr hu.1
  have hyLow : X/3 ≤ y := by
    unfold y
    calc
      X/3 = X*(1/3:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu' hX0.le
  have h3 : Real.exp 1 ≤ y := Real.exp_one_lt_three.le.trans (by nlinarith [sq_nonneg (T-10)])
  have hL : 1 ≤ L := by rw [←hlog]; exact (Real.le_log_iff_exp_le hy0).mpr h3
  have hr : 1/T ≤ 1/4 := by
    apply (div_le_iff₀ hT0).mpr
    linarith
  refine ⟨by linarith,?_,?_⟩
  · have hx : y ≤ 3*X := by
      unfold y
      exact (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hu.2).trans Real.exp_one_lt_three.le)
        hX0.le).trans_eq (by ring)
    rw [Real.exp_add,he]
    have hMk : 4*X ≤ (⌈4*X⌉₊:ℝ) := Nat.le_ceil _
    exact ((mul_le_mul hx (exp_quarter_le _ hr) (Real.exp_pos _).le (by positivity)).trans_eq (by ring)).trans hMk
  · have hE : Real.exp (-L/2) = (Real.sqrt y)⁻¹ := by
      rw [←hlog,neg_div,←Real.log_sqrt hy0.le,Real.exp_neg,Real.exp_log (Real.sqrt_pos.mpr hy0)]
    rw [hE,←div_eq_mul_inv]
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hy0)).mpr
    apply (sq_le_sq₀ hT0.le (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hy0.le]
    nlinarith only [hX,hyLow]

def residualC (Z : ZetaZeroEnumeration) : ℝ :=
  40 + 2*((ord 0:ℝ)+8*(∑' n, ‖Z.zero n‖^(-(4/3:ℝ))))

theorem residualC_pos (Z : ZetaZeroEnumeration) : 0 < residualC Z := by
  unfold residualC
  have h : 0 ≤ ∑' n, ‖Z.zero n‖^(-(4/3:ℝ)) := tsum_nonneg (fun n => by positivity)
  have ho : 0 ≤ (ord 0:ℝ) := Nat.cast_nonneg _
  linarith

theorem modelResidual_bound (hRH : RiemannHypothesis) (Z : ZetaZeroEnumeration)
    {T X u : ℝ} (hT : 10 ≤ T) (hX : T^2 ≤ X) (hu : u ∈ Icc (-1:ℝ) 1) :
    |modelResidual T X (positiveOrdinates hRH (T^3)) u| ≤ residualC Z := by
  let L := Real.log X+u
  obtain ⟨hd,hM,hB⟩ := scale_conditions hT hX hu
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hL : 1/T ≤ L := by linarith
  have hA := rootRemainder hRH Z hT1 hL hd hM
  change |modelResidual T X (positiveOrdinates hRH (T^3)) u| ≤ _
  apply hA.trans
  unfold residualC
  linarith only [hB]

theorem mean_square (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T X : ℝ, 10 ≤ T → T^2 ≤ X → X ≤ T^3 →
      ∃ Γ : Finset ℝ, (∀ y, y ∈ Γ ↔ y ∈ Ioc 0 (T^3) ∧ 0 < ord y) ∧
        IntegrableOn (fun u => (actualResidual T X Γ u)^2) (Icc (-1:ℝ) 1) ∧
        (∫ u in Icc (-1:ℝ) 1, (actualResidual T X Γ u)^2) ≤ C*(Real.log X)^2 := by
  obtain ⟨Z,_⟩ := exists_centered_logDeriv_riemannZeta
  let R := residualC Z
  have hR : 0 < R := residualC_pos Z
  refine ⟨2*R^2,by positivity,fun T X hT hX _ => ?_⟩
  let Γ := positiveOrdinates hRH (T^3)
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < X := (sq_pos_of_pos hT0).trans_le hX
  have hX1 : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).mpr
    (Real.exp_one_lt_three.le.trans (by nlinarith [sq_nonneg (T-10)]))
  refine ⟨Γ,positiveOrdinates_spec hRH (T^3),?_⟩
  simp_rw [actualResidual_eq hX0]
  have hI : IntegrableOn (fun u => (modelResidual T X Γ u)^2) (Icc (-1:ℝ) 1) :=
    ((modelResidual_cont T X Γ).pow 2).continuousOn.integrableOn_compact isCompact_Icc
  refine ⟨hI,?_⟩
  have hB : ∀ u ∈ Icc (-1:ℝ) 1, (modelResidual T X Γ u)^2 ≤ R^2 := by
    intro u hu
    have he := modelResidual_bound hRH Z hT hX hu
    rw [←sq_abs (modelResidual T X Γ u)]
    exact pow_le_pow_left₀ (abs_nonneg _) he _
  have hC : IntegrableOn (fun _ : ℝ => R^2) (Icc (-1:ℝ) 1) :=
    integrableOn_const isCompact_Icc.measure_ne_top (by finiteness)
  calc
    _ ≤ ∫ _ in Icc (-1:ℝ) 1, R^2 := setIntegral_mono_on hI hC measurableSet_Icc hB
    _ = 2*R^2 := by
      rw [setIntegral_const,measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num),
        smul_eq_mul]
      norm_num
    _ ≤ _ := by
      apply le_mul_of_one_le_right (by positivity)
      nlinarith

end
end AM34Proof
/-!
  AM34. The logarithmic tent and the finite zero sum, with the frozen RH hypothesis.
  Source: ShueiTsuki, centered.triangle.log.saving v1, AM34.
  https://github.com/ShueiTsuki/centered.triangle.log.saving/releases/tag/v1
  Uses the registered lixiang90 centered zeta pole comparison and xi order
  development (MertensGuinandWeilAndLittlewoodS). The tent's integrable
  weighted pole comparison and the uniform quadrature are separate estimates.
-/
theorem Conjectures.TriangleLogSaving.Am34 : (
open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y
let e := fun u : ℝ => Complex.exp (Complex.I*u)

∃ C : ℝ, 0 < C ∧ ∀ T X : ℝ, 10 ≤ T → T^2 ≤ X → X ≤ T^3 →
∃ Γ : Finset ℝ, full Γ (Set.Ioc 0 (T^3)) ∧
let P := fun y : ℝ => -T * ∑ n ∈ Finset.Icc 1 ⌈4*X⌉₊,
 (ArithmeticFunction.vonMangoldt n - 1)/Real.sqrt n *
 max 0 (1-|T*Real.log ((n:ℝ)/y)|)
let A := fun y : ℝ => ∑ g ∈ Γ, (m g:ℂ) *
  ((Real.sin (g/(2*T))/(g/(2*T)):ℝ):ℂ)^2 * e (g*Real.log y)
let R := fun u : ℝ => let y := X*Real.exp u
                      (P y-2*(A y).re)^2
IntegrableOn R (Set.Icc (-1) 1) ∧ (∫ u in Set.Icc (-1:ℝ) 1, R u) ≤ C*(Real.log X)^2
) := by
  intro hRH
  dsimp only
  obtain ⟨C,hC,h⟩ := AM34Proof.mean_square hRH
  refine ⟨C,hC,fun T X hT hX hX2 => ?_⟩
  obtain ⟨Γ,hΓ,hI,he⟩ := h T X hT hX hX2
  refine ⟨Γ,?_,hI,he⟩
  intro y
  simpa [AM34Seed.ord,AM34Seed.critPt,mul_comm (y:ℂ) Complex.I] using hΓ y
