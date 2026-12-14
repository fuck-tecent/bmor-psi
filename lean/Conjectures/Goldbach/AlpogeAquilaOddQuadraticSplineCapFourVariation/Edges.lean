import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.VetoData
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.DustIntegral

section

noncomputable section

open Polynomial MeasureTheory Set
open scoped Polynomial

namespace AquilaSpline
namespace HardFloor

def vetoUpper : ℝ := 50421/100000

def vetoLower : ℝ := 1-vetoUpper

def thresholdTop (r : ℝ) := vetoUpper/(r+1)-(vetoUpper-vetoLower)

def markArg (r z : ℝ) := (r+1)*(thresholdTop r-z)/(r*vetoUpper)

def logPoly (x : ℝ) := x-x^2/2+x^3/3-x^4/4

def negLogPoly (x : ℝ) := x+x^2/2+x^3/3+x^4/4

def thresholdLog (pair : Bool) (r z : ℝ) :=
  let x := markArg r z
  if pair then Real.log (1+x) else 2*Real.log (1+x)-Real.log (1-x/r)

def profilePolynomial (pair : Bool) (r T : ℝ) : ℝ[X] :=
  let t := C rootLo + C (T-rootLo)*X
  let z := t^3
  let x := (C (r+1)*(C (thresholdTop r)-z))*C ((r*vetoUpper)⁻¹)
  let w := x*C r⁻¹
  let P := x-x^2*C (2:ℝ)⁻¹+x^3*C (3:ℝ)⁻¹-x^4*C (4:ℝ)⁻¹
  let M := w+w^2*C (2:ℝ)⁻¹+w^3*C (3:ℝ)⁻¹+w^4*C (4:ℝ)⁻¹
  let D := C 3*z-C (4/998)-(C (rootLo+T)-t)*C (3739*rootLo*T)⁻¹
  let g := 1+z+z^2+z^3+z^4
  D*g*(if pair then P else C 2*P+M)

theorem profilePolynomial_degree (pair : Bool) (r T : ℝ) : (profilePolynomial pair r T).natDegree < 28 := by
  cases pair <;> unfold profilePolynomial <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> compute_degree <;> decide

theorem profilePolynomial_eval (pair : Bool) (r T x : ℝ) :
    (profilePolynomial pair r T).eval x = lowerPoly pair r T x := by
  have hv : thresholdTop r = (50421/100000)/(r+1)-842/100000 := by norm_num [thresholdTop,vetoUpper,vetoLower]
  cases pair <;> simp only [profilePolynomial,lowerPoly,eval_mul,eval_add,eval_sub,eval_pow,eval_C,eval_X,eval_one,
    Bool.false_eq_true,ite_false,ite_true,hv,rootLo,vetoUpper,div_eq_mul_inv]

theorem lowerPoly_quad (pair : Bool) (r T : ℝ) :
    (∫ x in (0:ℝ)..1, lowerPoly pair r T x) = quadEval (lowerPoly pair r T) := by
  have h := quad_polynomial _ (profilePolynomial_degree pair r T)
  simpa only [profilePolynomial_eval] using h

theorem lowerPoly_cast (pair : Bool) (r T x : ℚ) :
    ((lowerPoly pair r T x : ℚ) : ℝ) = lowerPoly pair (r:ℝ) (T:ℝ) (x:ℝ) := by
  cases pair <;> simp [lowerPoly]

theorem rationalValue_cast (pair : Bool) (ny nt : ℕ) :
    (rationalValue pair ny nt : ℝ) = (fixedScale : ℝ)*((nt:ℝ)/1000000-rootLo)*
      (∫ h in (0:ℝ)..1, lowerPoly pair ((ny:ℝ)/10000) ((nt:ℝ)/1000000) h) := by
  let rr : ℚ := (ny:ℚ)/10000
  let T : ℚ := (nt:ℚ)/1000000
  have hh (ls : List (ℕ × ℕ)) :
      (((ls.map fun z ↦ (z.2:ℚ)*lowerPoly pair rr T ((z.1:ℚ)/quadBase)).sum : ℚ) : ℝ) =
        quadLinear ls (lowerPoly pair (rr:ℝ) (T:ℝ)) := by
    induction ls with
    | nil => simp [quadLinear]
    | cons q qs h =>
      simp only [List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,lowerPoly_cast,
        Rat.cast_div,h]
      rfl
  rw [lowerPoly_quad]
  change ((fixedScale*(T-145/1000)*(quadNodes.map fun z ↦ (z.2:ℚ)*lowerPoly pair rr T ((z.1:ℚ)/quadBase)).sum/quadDen : ℚ) : ℝ) = _
  rw [Rat.cast_div,Rat.cast_mul,Rat.cast_mul,hh]
  dsimp [rr,T,quadEval,rootLo]
  push_cast
  ring

theorem markArg_mem {r z : ℝ} (hr : 1 ≤ r) (hz : 0 ≤ z) (ht : z ≤ thresholdTop r) :
    0 ≤ markArg r z ∧ markArg r z < 1 := by
  have hrp : 0 < r := by linarith
  have hu : 0 < vetoUpper := by norm_num [vetoUpper]
  have hden := mul_pos hrp hu
  have hr1 : 0 < r+1 := by linarith
  refine ⟨div_nonneg (mul_nonneg hr1.le (sub_nonneg.mpr ht)) hden.le, ?_⟩
  change (r+1)*(thresholdTop r-z)/(r*vetoUpper) < 1
  apply (div_lt_one hden).mpr
  dsimp only [thresholdTop,vetoUpper,vetoLower]
  field_simp
  nlinarith [mul_nonneg hr1.le hz, mul_nonneg (sub_nonneg.mpr hr) hr1.le, mul_nonneg hz (sq_nonneg r)]

theorem logPoly_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ logPoly x := by
  have hA : 0 ≤ 1-x/2 := by linarith
  have hB : 0 ≤ 1/3-x/4 := by linarith
  dsimp [logPoly]
  nlinarith [mul_nonneg h0 hA, mul_nonneg (pow_nonneg h0 3) hB]

theorem negLogPoly_nonneg {x : ℝ} (h0 : 0 ≤ x) : 0 ≤ negLogPoly x := by
  dsimp [negLogPoly]
  positivity

theorem logError_mono : MonotoneOn (fun t : ℝ ↦ Real.log (1+t)-logPoly t) (Ioi (-1)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · intro t ht
    have htt : -1 < t := ht
    dsimp [logPoly]
    fun_prop (disch := linarith)
  · intro t ht
    rw [interior_Ioi] at ht
    have htt : -1 < t := ht
    dsimp [logPoly]
    fun_prop (disch := linarith)
  · intro t ht
    rw [interior_Ioi] at ht
    have htt : -1 < t := ht
    have hpos : 0 < 1+t := by linarith
    dsimp only [logPoly]
    have hd : HasDerivAt (fun t : ℝ ↦ Real.log (1+t)-(t-t^2/2+t^3/3-t^4/4))
        (1/(1+t)-(1-t+t^2-t^3)) t := by
      convert (((hasDerivAt_id t).const_add 1).log hpos.ne').sub ((((hasDerivAt_id t).sub
        ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 3 t).div_const 3)).sub
        ((hasDerivAt_pow 4 t).div_const 4)) using 1 <;> first | rfl | (simp only [id_eq]; ring)
    rw [hd.deriv]
    field_simp
    nlinarith [sq_nonneg (t^2)]

theorem logPoly_le {x : ℝ} (hx : 0 ≤ x) : logPoly x ≤ Real.log (1+x) := by
  have h := logError_mono (show (0:ℝ) ∈ Set.Ioi (-1:ℝ) by norm_num)
    (show x ∈ Set.Ioi (-1:ℝ) by change (-1:ℝ) < x; linarith) hx
  simpa [logPoly] using h

theorem negLogPoly_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : negLogPoly x ≤ -Real.log (1-x) := by
  have h := logError_mono (show -x ∈ Set.Ioi (-1:ℝ) from neg_lt_neg h1)
    (show (0:ℝ) ∈ Set.Ioi (-1:ℝ) by norm_num) (neg_nonpos.mpr h0)
  have he : logPoly (-x) = -negLogPoly x := by simp only [logPoly,negLogPoly]; ring
  simp only [he,add_zero,Real.log_one,sub_neg_eq_add,← sub_eq_add_neg] at h
  norm_num [logPoly] at h
  linarith

def levelPoly (pair : Bool) (r z : ℝ) :=
  let x := markArg r z
  if pair then logPoly x else 2*logPoly x+negLogPoly (x/r)

theorem shape_cubic (T t : ℝ) :
    3*t^3-4/998-(rootLo+T-t)/(3739*rootLo*T) = dustCubic T t := by
  simp only [dustCubic,dustSlope,dustOffset,dustAlpha,dustBeta,div_eq_mul_inv,mul_inv_rev]
  ring

theorem lowerPoly_shape (pair : Bool) (r T h : ℝ) :
    let t := rootLo+(T-rootLo)*h
    lowerPoly pair r T h = dustCubic T t*geoPoly 5 (t^3)*levelPoly pair r (t^3) := by
  have he (z : ℝ) : geoPoly 5 z = 1+z+z^2+z^3+z^4 := by simp [geoPoly,Finset.sum_range_succ]
  have ha (z : ℝ) : markArg r z = (r+1)*((50421/100000)/(r+1)-842/100000-z)/(r*(50421/100000)) := by
    norm_num [markArg,thresholdTop,vetoUpper,vetoLower]
  dsimp only
  rw [← shape_cubic]
  simp only [lowerPoly,levelPoly,he,ha,rootLo,logPoly,negLogPoly]

theorem levelPoly_bounds (pair : Bool) {r z : ℝ} (hr : 1 ≤ r) (hz : 0 ≤ z) (hv : z ≤ thresholdTop r) :
    0 ≤ levelPoly pair r z ∧ levelPoly pair r z ≤ thresholdLog pair r z := by
  have hx := markArg_mem hr hz hv
  have hp : 0 < r := by linarith
  have hw : markArg r z / r < 1 := (div_lt_one hp).mpr (lt_of_lt_of_le hx.2 hr)
  have hw0 := div_nonneg hx.1 hp.le
  cases pair <;> simp only [levelPoly,thresholdLog,Bool.false_eq_true,ite_false,ite_true]
  · constructor
    · linarith [logPoly_nonneg hx.1 hx.2.le,negLogPoly_nonneg hw0]
    · linarith [logPoly_le hx.1,negLogPoly_le hw0 hw]
  · exact ⟨logPoly_nonneg hx.1 hx.2.le,logPoly_le hx.1⟩

theorem threshold_top_lt_one {r : ℝ} (hr : 1 ≤ r) : thresholdTop r < 1 := by
  have hp : 0 < r+1 := by linarith
  have h : vetoUpper/(r+1) ≤ vetoUpper := (div_le_iff₀ hp).mpr (by dsimp [vetoUpper]; nlinarith)
  dsimp only [thresholdTop,vetoLower,vetoUpper] at h ⊢
  linarith

theorem affine_node {h T : ℝ} (hT : rootLo ≤ T) (hh : h ∈ Set.Icc 0 1) :
    rootLo ≤ rootLo+(T-rootLo)*h ∧ rootLo+(T-rootLo)*h ≤ T := by
  have ht := sub_nonneg.mpr hT
  constructor <;> nlinarith [mul_nonneg ht hh.1,mul_nonneg ht (sub_nonneg.mpr hh.2)]

theorem levelPoly_majorized (pair : Bool) {r T h : ℝ} (hr : 1 ≤ r) (hT : rootLo ≤ T)
    (hv : T^3 ≤ thresholdTop r) (hh : h ∈ Set.Icc 0 1) :
    let t := rootLo+(T-rootLo)*h
    lowerPoly pair r T h ≤ dust (t^3)/(1-t^3)*thresholdLog pair r (t^3)*(3*t^2) := by
  let t := rootLo+(T-rootLo)*h
  have ht1 : rootLo ≤ t := (affine_node hT hh).1
  have ht2 : t ≤ T := (affine_node hT hh).2
  have ht0 : 0 < t := (show (0:ℝ) < rootLo by norm_num [rootLo]).trans_le ht1
  have htv := (pow_le_pow_left₀ ht0.le ht2 3).trans hv
  have hp := pow_pos ht0 3
  have hd0 := dustCubic_nonneg ht1 ht2
  have hd := dustCubic_le ht1 ht2
  have hg0 := geoPoly_nonneg 5 hp.le
  have hg := geoPoly_le 5 hp.le (htv.trans_lt (threshold_top_lt_one hr))
  have hl := levelPoly_bounds pair hr hp.le htv
  have hq := mul_le_mul hd hg hg0 (hd0.trans hd)
  have htt : 0 ≤ (dust (t^3)*(3*t^2))*(1/(1-t^3)) := (mul_nonneg hd0 hg0).trans hq
  have hh' := mul_le_mul hq hl.2 hl.1 htt
  calc
    _ = dustCubic T t * geoPoly 5 (t^3)*levelPoly pair r (t^3) := lowerPoly_shape pair r T h
    _ ≤ _ := hh'
    _ = _ := by ring

theorem thresholdLog_continuous (pair : Bool) {r z : ℝ} (hr : 1 ≤ r) (hz : 0 ≤ z) (hv : z ≤ thresholdTop r) :
    ContinuousAt (thresholdLog pair r) z := by
  have hx := markArg_mem hr hz hv
  have hp : 0 < r := by linarith
  have hw : markArg r z / r < 1 := (div_lt_one hp).mpr (lt_of_lt_of_le hx.2 hr)
  have hc : Continuous (markArg r) := by unfold markArg; fun_prop
  have h1 := (continuousAt_const.add hc.continuousAt).log (show 1+markArg r z ≠ 0 by linarith [hx.1])
  have h2 := (continuousAt_const.sub (hc.continuousAt.div_const r)).log (sub_pos.mpr hw).ne'
  cases pair
  · exact (continuousAt_const.mul h1).sub h2
  · exact h1

def affNode (T h : ℝ) := rootLo+(T-rootLo)*h

theorem affNode_continuous (T : ℝ) : Continuous (affNode T) :=
  continuous_const.add (continuous_const.mul continuous_id)

theorem affNode_deriv (T h : ℝ) : HasDerivAt (fun x ↦ (affNode T x)^3)
    (3*(affNode T h)^2*(T-rootLo)) h := by
  have hd := (((hasDerivAt_id h).const_mul (T-rootLo)).const_add rootLo).pow 3
  convert hd using 1 <;> first | rfl | simp [affNode]

theorem affine_cubic_substitution (T : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g ((fun h ↦ (affNode T h)^3) '' uIcc (0:ℝ) 1)) :
    (∫ h in (0:ℝ)..1, g ((affNode T h)^3)*(3*(affNode T h)^2*(T-rootLo))) =
      ∫ z in rootLo^3..T^3, g z := by
  have hc : Continuous (fun h ↦ 3*(affNode T h)^2*(T-rootLo)) :=
    (continuous_const.mul ((affNode_continuous T).pow 2)).mul continuous_const
  have hm := intervalIntegral.integral_comp_mul_deriv' (fun h _ ↦ affNode_deriv T h) hc.continuousOn hg
  simpa only [Function.comp_apply,affNode,mul_zero,add_zero,mul_one,add_sub_cancel] using hm

def thresholdIntegrand (pair : Bool) (r z : ℝ) := dust z/(1-z)*thresholdLog pair r z

theorem thresholdIntegrand_continuous (pair : Bool) {r z : ℝ} (hr : 1 ≤ r)
    (h0 : 0 < z) (h1 : z ≤ thresholdTop r) : ContinuousAt (thresholdIntegrand pair r) z :=
  ((dust_continuous h0.ne').div (continuousAt_const.sub continuousAt_id)
    (sub_pos.mpr (h1.trans_lt (threshold_top_lt_one hr))).ne').mul
    (thresholdLog_continuous pair hr h0.le h1)

theorem thresholdIntegrand_image (pair : Bool) {r T : ℝ} (hr : 1 ≤ r) (hT : rootLo ≤ T)
    (hv : T^3 ≤ thresholdTop r) :
    ContinuousOn (thresholdIntegrand pair r) ((fun h ↦ (affNode T h)^3) '' uIcc (0:ℝ) 1) := by
  rintro z ⟨h,hh,rfl⟩
  rw [uIcc_of_le zero_le_one] at hh
  have ht := affine_node hT hh
  have h0 : 0 < affNode T h := (show (0:ℝ) < rootLo by norm_num [rootLo]).trans_le ht.1
  exact (thresholdIntegrand_continuous pair hr (pow_pos h0 3)
    ((pow_le_pow_left₀ h0.le ht.2 3).trans hv)).continuousWithinAt

theorem lowerPoly_continuous (pair : Bool) (r T : ℝ) : Continuous (lowerPoly pair r T) := by
  have h : lowerPoly pair r T = fun x ↦ (profilePolynomial pair r T).eval x :=
    funext fun x ↦ (profilePolynomial_eval _ _ _ _).symm
  rw [h]
  exact Polynomial.continuous _

theorem affine_threshold_mono (pair : Bool) {r T : ℝ} (hr : 1 ≤ r) (hT : rootLo ≤ T)
    (hv : T^3 ≤ thresholdTop r) :
    (∫ h in (0:ℝ)..1, (T-rootLo)*lowerPoly pair r T h) ≤
      ∫ h in (0:ℝ)..1, thresholdIntegrand pair r ((affNode T h)^3)*(3*(affNode T h)^2*(T-rootLo)) := by
  have hA : ContinuousOn (fun h ↦ (affNode T h)^3) (uIcc (0:ℝ) 1) := ((affNode_continuous T).pow 3).continuousOn
  have hB := (thresholdIntegrand_image pair hr hT hv).comp hA (mapsTo_image _ _)
  have hC : Continuous (fun h ↦ 3*(affNode T h)^2*(T-rootLo)) :=
    (continuous_const.mul ((affNode_continuous T).pow 2)).mul continuous_const
  apply intervalIntegral.integral_mono_on zero_le_one
    ((continuous_const.mul (lowerPoly_continuous pair r T)).intervalIntegrable _ _)
    (hB.mul hC.continuousOn).intervalIntegrable
  intro h hh
  have H := mul_le_mul_of_nonneg_left (levelPoly_majorized pair hr hT hv hh) (sub_nonneg.mpr hT)
  change (T-rootLo)*lowerPoly pair r T h ≤ thresholdIntegrand pair r ((affNode T h)^3)*(3*(affNode T h)^2*(T-rootLo))
  rw [← mul_assoc, mul_comm _ (T-rootLo)]
  exact H

theorem threshold_integral_bound (pair : Bool) {r T : ℝ} (hr : 1 ≤ r) (hT : rootLo ≤ T)
    (hv : T^3 ≤ thresholdTop r) :
    (T-rootLo)*quadEval (lowerPoly pair r T) ≤ ∫ z in rootLo^3..T^3, thresholdIntegrand pair r z := by
  calc
    _ = ∫ h in (0:ℝ)..1, (T-rootLo)*lowerPoly pair r T h := by rw [intervalIntegral.integral_const_mul,lowerPoly_quad]
    _ ≤ _ := affine_threshold_mono pair hr hT hv
    _ = _ := affine_cubic_substitution T (thresholdIntegrand_image pair hr hT hv)

end HardFloor
end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace HardFloor

def thresholdMin (pair : Bool) : ℝ := if pair then 1 else 2

def lowerEdge (pair : Bool) (r z : ℝ) :=
  if pair then (1-z)*r/(2*r+1) else vetoUpper-(vetoLower-z)/r

theorem thresholdMin_one (pair : Bool) : 1 ≤ thresholdMin pair := by cases pair <;> norm_num [thresholdMin]

theorem thresholdTop_alt {r : ℝ} (hr : 0 ≤ r) :
    thresholdTop r = (vetoLower+(vetoLower-vetoUpper)*r)/(r+1) := by
  have hd : r+1 ≠ 0 := by linarith
  dsimp only [thresholdTop]
  field_simp
  ring

theorem thresholdTop_le_half {r : ℝ} (hr : 1 ≤ r) : thresholdTop r ≤ vetoLower-vetoUpper/2 := by
  rw [thresholdTop_alt (by linarith)]
  apply (div_le_iff₀ (by linarith : 0 < r+1)).mpr
  dsimp [vetoUpper,vetoLower]
  linarith

theorem edge_to_end (pair : Bool) {r : ℝ} (hr : 1 ≤ r) (z : ℝ) :
    lowerEdge pair r z ≤ vetoLower-z ↔ z ≤ thresholdTop r := by
  have hp : 0 < r := by linarith
  rw [thresholdTop_alt hp.le,le_div_iff₀ (by linarith : 0 < r+1)]
  cases pair
  · change vetoUpper-(vetoLower-z)/r ≤ vetoLower-z ↔ _
    rw [sub_le_comm,le_div_iff₀ hp]
    constructor <;> intro h <;> nlinarith
  · change (1-z)*r/(2*r+1) ≤ vetoLower-z ↔ _
    rw [div_le_iff₀ (by linarith : 0 < 2*r+1)]
    dsimp [vetoUpper,vetoLower]
    constructor <;> intro h <;> nlinarith

theorem edge_above_half (pair : Bool) {r z : ℝ} (hr : thresholdMin pair ≤ r)
    (hz : 0 ≤ z) (he : z ≤ vetoLower-vetoUpper/2) : vetoUpper/2 ≤ lowerEdge pair r z := by
  have h1 := (thresholdMin_one pair).trans hr
  have hp : 0 < r := by linarith
  cases pair
  · change 2 ≤ r at hr
    change vetoUpper/2 ≤ vetoUpper-(vetoLower-z)/r
    rw [le_sub_comm,div_le_iff₀ hp]
    dsimp [vetoUpper,vetoLower]
    linarith
  · change vetoUpper/2 ≤ (1-z)*r/(2*r+1)
    rw [le_div_iff₀ (by linarith : 0 < 2*r+1)]
    have hz' := mul_nonneg (sub_nonneg.mpr he) hp.le
    dsimp [vetoUpper,vetoLower] at he hz' ⊢
    nlinarith

theorem upper_mark_test (pair : Bool) {r a z : ℝ} (hr : 1 ≤ r) (ha : a < vetoLower)
    (hz : z ≤ vetoLower-a) :
    (if pair then r ≤ a/(1-2*a-z) else r ≤ (vetoLower-z)/(vetoUpper-a)) ↔ lowerEdge pair r z ≤ a := by
  have hp : 0 < r := by linarith
  have hu : vetoLower < vetoUpper := by norm_num [vetoLower,vetoUpper]
  have ht : 0 < 1-2*a-z := by dsimp [vetoLower,vetoUpper] at ha hz; linarith
  cases pair
  · simp only [Bool.false_eq_true,ite_false,lowerEdge]
    rw [le_div_iff₀ (sub_pos.mpr (ha.trans hu)), sub_le_comm,le_div_iff₀ hp]
    constructor <;> intro h <;> nlinarith
  · simp only [ite_true,lowerEdge]
    rw [le_div_iff₀ ht,div_le_iff₀ (by linarith : 0 < 2*r+1)]
    constructor <;> intro h <;> nlinarith

theorem inverse_pair_primitive {E B d : ℝ} (hE : 0 < E) (hB : E ≤ B) (hd : B < d) :
    (∫ a in E..B, 1/(a*(d-a))) = Real.log ((B*(d-E))/(E*(d-B)))/d := by
  have ed : 0 < d-E := sub_pos.mpr (lt_of_le_of_lt hB hd)
  have bd := sub_pos.mpr hd
  have bp := hE.trans_le hB
  have dp := bp.trans hd
  let f := fun a ↦ (Real.log a-Real.log (d-a))/d
  have ha {a : ℝ} (h : a ∈ uIcc E B) : 0 < a ∧ 0 < d-a := by
    rw [uIcc_of_le hB] at h
    exact ⟨hE.trans_le h.1,sub_pos.mpr (h.2.trans_lt hd)⟩
  have hD (a : ℝ) (h : a ∈ uIcc E B) : HasDerivAt f (1/(a*(d-a))) a := by
    have hp := ha h
    have hl := ((hasDerivAt_const a d).sub (hasDerivAt_id a)).log hp.2.ne'
    have hder := ((Real.hasDerivAt_log hp.1.ne').sub hl).div_const d
    change HasDerivAt f ((a⁻¹-(0-1)/(d-a))/d) a at hder
    convert hder using 1
    field_simp [hp.1.ne',hp.2.ne',dp.ne']
    ring
  have hCont : ContinuousOn (fun a ↦ 1/(a*(d-a))) (uIcc E B) := by
    apply continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
    intro t ht
    exact mul_ne_zero (ha ht).1.ne' (ha ht).2.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hCont.intervalIntegrable,
    Real.log_div (mul_pos bp ed).ne' (mul_pos hE bd).ne', Real.log_mul bp.ne' ed.ne',
    Real.log_mul hE.ne' bd.ne']
  dsimp only [f]
  ring

theorem markArg_affine {r : ℝ} (hr : 1 ≤ r) (z : ℝ) :
    1+markArg r z = (r+1)*(vetoLower-z)/(r*vetoUpper) := by
  have h1 : r+1 ≠ 0 := by linarith
  have h2 : r ≠ 0 := by linarith
  have hu : vetoUpper ≠ 0 := by norm_num [vetoUpper]
  dsimp only [markArg,thresholdTop]
  field_simp
  ring

theorem edge_integral (pair : Bool) {r z : ℝ} (hr : thresholdMin pair ≤ r) (hz : 0 ≤ z)
    (he : z ≤ thresholdTop r) :
    (∫ a in lowerEdge pair r z..vetoLower-z, 1/(a*(1-z-a))) = thresholdLog pair r z/(1-z) := by
  have hr1 := (thresholdMin_one pair).trans hr
  have hp : 0 < r := by linarith
  have hd : z < 1 := he.trans_lt (threshold_top_lt_one hr1)
  have hd' := sub_pos.mpr hd
  have hU : 0 < vetoUpper := by norm_num [vetoUpper]
  have hEz := edge_above_half pair hr hz (he.trans (thresholdTop_le_half hr1))
  have hE : 0 < lowerEdge pair r z := (by positivity : 0 < vetoUpper/2).trans_le hEz
  have hEB := (edge_to_end pair hr1 z).mpr he
  have hb : vetoLower-z < 1-z := by dsimp [vetoLower,vetoUpper]; linarith
  have hu1 : 1-z-(vetoLower-z) = vetoUpper := by dsimp [vetoLower]; ring
  rw [inverse_pair_primitive hE hEB hb,hu1]
  congr 1
  have H := markArg_mem hr1 hz he
  have hxpos : 0 < 1+markArg r z := by linarith [H.1]
  have hwd : 0 < 1-markArg r z/r := sub_pos.mpr ((div_lt_one hp).mpr (H.2.trans_le hr1))
  have hvsum : vetoLower+vetoUpper = 1 := by dsimp [vetoLower]; ring
  cases pair
  · change Real.log _ = 2*Real.log (1+markArg r z)-Real.log (1-markArg r z/r)
    have hpow : 2*Real.log (1+markArg r z) = Real.log ((1+markArg r z)^2) := by
      simp
    rw [hpow, ← Real.log_div (pow_pos hxpos 2).ne' hwd.ne']
    congr 1
    have hW : 1-markArg r z/r = (r+1)*(r*vetoUpper-(vetoLower-z))/(r^2*vetoUpper) := by
      have hA := markArg_affine hr1 z
      apply (eq_div_iff (mul_pos (pow_pos hp _) hU).ne').mpr
      have heq := (eq_div_iff (mul_pos hp hU).ne').mp hA
      field_simp [hp.ne']
      nlinarith [congrArg (fun t : ℝ ↦ t*r) heq]
    rw [markArg_affine hr1 z,hW]
    change 0 < vetoUpper-(vetoLower-z)/r at hE
    have hf : 0 < r*vetoUpper-(vetoLower-z) := by
      have hh := (div_lt_iff₀ hp).mp (sub_pos.mp hE)
      linarith
    change (vetoLower-z)*(1-z-(vetoUpper-(vetoLower-z)/r))/((vetoUpper-(vetoLower-z)/r)*vetoUpper) = _
    field_simp [hU.ne',hp.ne',hE.ne',hf.ne',(by linarith : r+1 ≠ 0)]
    dsimp [vetoLower]
    ring
  · change Real.log _ = Real.log (1+markArg r z)
    rw [markArg_affine hr1 z]
    congr 1
    change (vetoLower-z)*(1-z-(1-z)*r/(2*r+1))/(((1-z)*r/(2*r+1))*vetoUpper) = _
    have hh : 2*r+1 ≠ 0 := by linarith
    field_simp [hU.ne',hp.ne',hd'.ne',hh]
    ring

end HardFloor
end AquilaSpline

end
end
