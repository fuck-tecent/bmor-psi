import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.VetoData29
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.NormalEvent
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.StratumScale

section

noncomputable section

open Set MeasureTheory Polynomial
open Finset (range)
open AquilaSpline hiding gridPt
open AquilaSpline.HardFloor
open scoped ENNReal Polynomial

namespace WideSpline29

def vetoUpper29 : ℝ := 50371/100000

def vetoLower29 : ℝ := 49629/100000

def rootLo29 : ℝ := 129/1000

def rootHi29 : ℝ := 791732/1000000

def dustAlpha29 : ℝ := (4/3)/1426

def dustBeta29 : ℝ := 1/(3*6018)

def dust29 (z : ℝ) := z^(1/3 : ℝ)*(1-dustAlpha29/z)-dustBeta29/z

def dustSlope29 (T : ℝ) := 3*dustBeta29/(rootLo29*T)

def dustOffset29 (T : ℝ) := 3*dustAlpha29 + dustSlope29 T*(rootLo29+T)

def dustCubic29 (T t : ℝ) := 3*t^3+dustSlope29 T*t-dustOffset29 T

def powerInt29 (T : ℝ) (n : ℕ) := (T^(n+1)-rootLo29^(n+1))/(n+1)

def dustMoment29 (T : ℝ) (n : ℕ) :=
  3*powerInt29 T (3*n+3)+dustSlope29 T*powerInt29 T (3*n+1)-dustOffset29 T*powerInt29 T (3*n)

private theorem dust29_continuous {z : ℝ} (hz : z ≠ 0) : ContinuousAt dust29 z := by
  unfold dust29
  fun_prop (disch := aesop)

private theorem dustSubst29 {t : ℝ} (ht : 0 < t) :
    dust29 (t^3)*(3*t^2) = 3*t^3-3*dustAlpha29-3*dustBeta29/t := by
  have h : (t^3)^(1/3 : ℝ) = t := by
    simpa only [one_div, Nat.cast_ofNat] using Real.pow_rpow_inv_natCast ht.le (by decide : (3:ℕ) ≠ 0)
  rw [dust29,h]
  field_simp [ht.ne']

private theorem dustCubic29_nonneg {T t : ℝ} (ht : rootLo29 ≤ t) (hT : t ≤ T) : 0 ≤ dustCubic29 T t := by
  have hlo : (0:ℝ) < rootLo29 := by norm_num [rootLo29]
  have hsl : 0 < dustSlope29 T := div_pos (by norm_num [dustBeta29]) (mul_pos hlo (hlo.trans_le (ht.trans hT)))
  have he : dustCubic29 T rootLo29 = 3*rootLo29^3-3*dustAlpha29-3*dustBeta29/rootLo29 := by
    simp only [dustCubic29,dustSlope29,dustOffset29]
    field_simp [hlo.ne',(hlo.trans_le (ht.trans hT)).ne']
    ring
  have hn : 0 ≤ dustCubic29 T rootLo29 := by rw [he]; norm_num [rootLo29,dustAlpha29,dustBeta29]
  have hpow := pow_le_pow_left₀ hlo.le ht 3
  dsimp only [dustCubic29] at hn ⊢
  nlinarith [mul_nonneg hsl.le (sub_nonneg.mpr ht)]

private theorem dustCubic29_le {T t : ℝ} (ht : rootLo29 ≤ t) (hT : t ≤ T) :
    dustCubic29 T t ≤ dust29 (t^3)*(3*t^2) := by
  have hlo : (0:ℝ) < rootLo29 := by norm_num [rootLo29]
  have ht' := hlo.trans_le ht
  have hT' := ht'.trans_le hT
  rw [dustSubst29 ht']
  have hdiv : 1/t ≤ (rootLo29+T-t)/(rootLo29*T) := by
    apply (div_le_div_iff₀ ht' (mul_pos hlo hT')).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hT)]
  have hb : 0 ≤ 3*dustBeta29 := by norm_num [dustBeta29]
  have hh := mul_le_mul_of_nonneg_left hdiv hb
  dsimp only [dustCubic29,dustSlope29,dustOffset29]
  linear_combination hh

private theorem dustMoment29_eq (T : ℝ) (n : ℕ) :
    (∫ t in rootLo29..T, dustCubic29 T t*(t^3)^n) = dustMoment29 T n := by
  have hc (k : ℕ) (b : ℝ) : IntervalIntegrable (fun t : ℝ ↦ b*t^k) volume rootLo29 T :=
    (continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _
  have he (t : ℝ) : dustCubic29 T t*(t^3)^n =
      3*t^(3*n+3)+dustSlope29 T*t^(3*n+1)-dustOffset29 T*t^(3*n) := by
    simp only [dustCubic29, ← pow_mul, pow_add, pow_one]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub ((hc _ _).add (hc _ _)) (hc _ _),
    intervalIntegral.integral_add (hc _ _) (hc _ _)]
  simp only [intervalIntegral.integral_const_mul, integral_pow, dustMoment29, powerInt29]

private theorem geoPoly_integral29 (d : ℕ) (T : ℝ) :
    (∫ t in rootLo29..T, dustCubic29 T t*geoPoly d (t^3)) = ∑ n ∈ range d, dustMoment29 T n := by
  simp_rw [geoPoly, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [dustMoment29_eq]
  · intro i _
    apply Continuous.intervalIntegrable
    unfold dustCubic29
    fun_prop

private def powerInt29Q (T : ℚ) (n : ℕ) : ℚ := (T^(n+1)-(129/1000 : ℚ)^(n+1))/(n+1)

private def dustMoment29Q (T : ℚ) (n : ℕ) : ℚ :=
  let a : ℚ := (4/3)/1426
  let b : ℚ := 1/(3*6018)
  let sl : ℚ := 3*b/((129/1000)*T)
  let off : ℚ := 3*a + sl*(129/1000+T)
  3*powerInt29Q T (3*n+3)+sl*powerInt29Q T (3*n+1)-off*powerInt29Q T (3*n)

private theorem dustMoment29Q_cast (n : ℕ) :
    ((dustMoment29Q (791732/1000000) n : ℚ) : ℝ) = dustMoment29 rootHi29 n := by
  simp only [dustMoment29Q, powerInt29Q, dustMoment29, powerInt29, dustOffset29, dustSlope29,
    dustAlpha29, dustBeta29, rootLo29, rootHi29]
  push_cast
  rfl

private theorem first_numeric29_q :
    (56417943/100000000 : ℚ) ≤ (4/3)*((List.range 18).map (dustMoment29Q (791732/1000000))).sum := by
  decide +kernel

private theorem list_range_sum_eq (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

private theorem first_numeric29 :
    (56417943/100000000 : ℝ) ≤ (4/3)*∑ i ∈ range 18, dustMoment29 rootHi29 i := by
  have hq : ((56417943/100000000 : ℚ) : ℝ) ≤
      (((4/3)*((List.range 18).map (dustMoment29Q (791732/1000000))).sum : ℚ) : ℝ) := by
    exact_mod_cast first_numeric29_q
  rw [list_range_sum_eq] at hq
  push_cast [dustMoment29Q_cast] at hq
  exact hq

theorem first_exclusion_integral29 : (56417943/100000000 : ℝ) ≤
    (4/3)*∫ z in rootLo29^3..rootHi29^3, dust29 z/(1-z) := by
  have hab : rootLo29 ≤ rootHi29 := by norm_num [rootLo29,rootHi29]
  have hlo : (0:ℝ) < rootLo29 := by norm_num [rootLo29]
  have hhi : rootHi29^3 < 1 := by norm_num [rootHi29]
  have hr {t : ℝ} (ht : t ∈ uIcc rootLo29 rootHi29) : 0 < t ∧ t^3 < 1 := by
    rw [uIcc_of_le hab] at ht
    exact ⟨hlo.trans_le ht.1, (pow_le_pow_left₀ (hlo.trans_le ht.1).le ht.2 3).trans_lt hhi⟩
  have hd (t : ℝ) (_ : t ∈ uIcc rootLo29 rootHi29) : HasDerivAt (fun t : ℝ ↦ t^3) (3*t^2) t := by
    simpa using hasDerivAt_pow 3 t
  have hc : ContinuousOn (fun t : ℝ ↦ 3*t^2) (uIcc rootLo29 rootHi29) := by fun_prop
  have hg : ContinuousOn (fun z ↦ dust29 z/(1-z)) ((fun t : ℝ ↦ t^3) '' uIcc rootLo29 rootHi29) := by
    rintro z ⟨t,ht,rfl⟩
    have h := hr ht
    exact ((dust29_continuous (pow_pos h.1 3).ne').div
      (continuousAt_const.sub continuousAt_id) (sub_pos.mpr h.2).ne').continuousWithinAt
  have hm := intervalIntegral.integral_comp_mul_deriv' hd hc hg
  refine first_numeric29.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← geoPoly_integral29, ← hm]
  have hbase : Continuous (fun t ↦ dustCubic29 rootHi29 t*geoPoly 18 (t^3)) := by
    unfold dustCubic29 geoPoly
    fun_prop
  apply intervalIntegral.integral_mono_on hab (hbase.intervalIntegrable _ _)
    ((hg.comp (continuous_id.pow 3).continuousOn (mapsTo_image _ _)).mul hc).intervalIntegrable
  intro t ht
  have hu : t ∈ uIcc rootLo29 rootHi29 := Icc_subset_uIcc ht
  have h := hr hu
  calc
    _ ≤ dustCubic29 rootHi29 t*(1/(1-t^3)) := mul_le_mul_of_nonneg_left
      (geoPoly_le 18 (pow_pos h.1 3).le h.2) (dustCubic29_nonneg ht.1 ht.2)
    _ ≤ (dust29 (t^3)*(3*t^2))*(1/(1-t^3)) := mul_le_mul_of_nonneg_right
      (dustCubic29_le ht.1 ht.2) (div_nonneg zero_le_one (sub_pos.mpr h.2).le)
    _ = _ := by dsimp; ring

theorem normalScale_floor29 {c : ℝ} (hc : 0 < c) (he : c ≤ 1/1426) : 6018 ≤ normalScale c := by
  have hav : (16050:ℝ) ≤ (1426:ℝ)^(4/3:ℝ) := by
    by_contra! hh
    have he' : ((1426:ℝ)^(4/3:ℝ))^3 = 1426^4 := by rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num
    have hp := pow_lt_pow_left₀ hh (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 1426) _) (by decide : (3:ℕ) ≠ 0)
    linarith
  have hr := Real.rpow_le_rpow_of_nonpos hc he (by norm_num : -(4/3:ℝ) ≤ 0)
  rw [one_div,Real.inv_rpow (by norm_num),Real.rpow_neg (by norm_num),inv_inv] at hr
  have hv := mul_le_mul normalizer_four_thirds (hav.trans hr) (by norm_num) (normalizer_pos (by norm_num) : 0 < normalizer (4/3)).le
  dsimp only [normalScale]
  linarith

private theorem parity_dust_lower29 (m : ℕ) {c x : ℝ} (hc : 0 < c) (he : c ≤ 1/1426) (hx : 3/1426 ≤ x) :
    normalScale c*dust29 x ≤ 2*parityPoint m c (4/3) x := by
  have hx' : 0 < x := by linarith
  have hx3 : 3*c ≤ x := by linarith
  have hn := normalScale_floor29 hc he
  have hp := (hardDensity_local (a := (4/3:ℝ)) (by norm_num) hc hx3).1
  have hs := signed_hard_cap hc hx3
  have hw := (parity_bounds m hc (4/3) x).1
  have hg := one_add_mul_self_le_rpow_one_add (s := -c/x) (by
    apply (le_div_iff₀ hx').mpr
    linarith) (by norm_num : (1:ℝ) ≤ 4/3)
  have hl : 1-dustAlpha29/x ≤ (1-c/x)^(4/3:ℝ) := by
    rw [neg_div,←sub_eq_add_neg] at hg
    have h := div_le_div_of_nonneg_right he hx'.le
    have hq : 1-dustAlpha29/x = 1-(4/3)*((1/1426)/x) := by dsimp [dustAlpha29]; ring
    rw [hq]
    linarith
  have hxpow := Real.rpow_pos_of_pos hx' (1/3:ℝ)
  have Hp : normalScale c*x^(1/3:ℝ)*(1-dustAlpha29/x) ≤ hardDensity c (4/3) x := by
    refine (mul_le_mul_of_nonneg_left hl (mul_nonneg (by linarith) hxpow.le)).trans ?_
    simpa only [normalScale,principal,show (4/3:ℝ)-1=1/3 by norm_num,mul_assoc] using hp
  have hb : 1/(3*x) ≤ normalScale c*(dustBeta29/x) := by
    apply (le_of_mul_le_mul_right (a := x) (by
      field_simp [hx'.ne']
      dsimp only [dustBeta29]
      linarith) hx')
  dsimp only [dust29]
  linarith

private theorem rational_loss29 {c : ℝ} (hc : 0 ≤ c) (he : c ≤ 1/1426) :
    (1-c)/(1-((16/9)*c/(1-c))) ≤ (1-1/1426)/(1-(16/9)*(1/1426)/(1-1/1426)) := by
  have h1 : 0 < 1-c := by linarith
  have h2 : 0 < 9-25*c := by linarith
  have h3 : (16/9)*c/(1-c) < 1 := (div_lt_one h1).mpr (by linarith)
  have h (y : ℝ) (hy1 : 0 < 1-y) (hy2 : 0 < 9-25*y) (_hy3 : (16/9)*y/(1-y) < 1) :
      (1-y)/(1-(16/9)*y/(1-y)) = 1+(7*y+9*y^2)/(9-25*y) := by
    have h4 : 1-(16/9)*y/(1-y) = (9-25*y)/(9*(1-y)) := by field_simp [hy1.ne']; ring
    rw [h4,div_div_eq_mul_div]
    apply (div_eq_iff hy2.ne').2
    rw [add_mul,one_mul,div_mul_cancel₀ _ hy2.ne']
    ring
  rw [h c h1 h2 h3,h (1/1426) (by norm_num) (by norm_num) (by norm_num)]
  apply add_le_add_right
  apply div_le_div₀ (by norm_num) ?_ (by norm_num) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (add_nonneg hc (by norm_num : (0:ℝ) ≤ 1/1426))]

theorem parity_unit_upper29 (m : ℕ) {c : ℝ} (hc : 0 < c) (he : c ≤ 1/1426) :
    2*parityPoint m c (4/3) 1 ≤ normalScale c*(1000603/1000000) := by
  have h3 : 3*c ≤ 1 := by linarith
  have h1 : 0 < 1-c := by linarith
  have hs := (parity_bounds m hc (4/3) 1).2
  have H := (hardDensity_local (a := (4/3:ℝ)) (by norm_num) hc h3).2
  have hp : hardDensity c (4/3) 1 ≤ normalScale c*(1-c)^(4/3:ℝ)*Real.exp ((16/9)*c/(1-c)) := by
    norm_num [normalScale,principal,rate] at H ⊢
    exact H
  have he' : (16/9)*c/(1-c) < 1 := (div_lt_one h1).mpr (by linarith)
  have hscale := normalScale_floor29 hc he
  have hpr := Real.rpow_le_self_of_le_one h1.le (by linarith : 1-c ≤ 1) (by norm_num : (1:ℝ) ≤ 4/3)
  have H' : hardDensity c (4/3) 1 ≤ normalScale c*((1-1/1426)/(1-(16/9)*(1/1426)/(1-1/1426))) := by
    calc
      _ ≤ _ := hp
      _ = normalScale c*((1-c)^(4/3:ℝ)*Real.exp ((16/9)*c/(1-c))) := by ring
      _ ≤ normalScale c*((1-c)*(1/(1-(16/9)*c/(1-c)))) := mul_le_mul_of_nonneg_left
        (mul_le_mul hpr (exp_majorant he') (Real.exp_pos _).le h1.le) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [mul_one_div] using rational_loss29 hc.le he) (by linarith)
  have hsign := signed_hard_cap hc h3
  norm_num at hsign
  norm_num at H'
  linarith

private def thresholdTop29 (r : ℝ) := vetoUpper29/(r+1)-(vetoUpper29-vetoLower29)

private def markArg29 (r z : ℝ) := (r+1)*(thresholdTop29 r-z)/(r*vetoUpper29)

private def thresholdLog29 (pair : Bool) (r z : ℝ) :=
  let x := markArg29 r z
  if pair then Real.log (1+x) else 2*Real.log (1+x)-Real.log (1-x/r)

private def profilePolynomial29 (pair : Bool) (r T : ℝ) : ℝ[X] :=
  let t := C rootLo29 + C (T-rootLo29)*X
  let z := t^3
  let x := (C (r+1)*(C (thresholdTop29 r)-z))*C ((r*vetoUpper29)⁻¹)
  let w := x*C r⁻¹
  let P := x-x^2*C (2:ℝ)⁻¹+x^3*C (3:ℝ)⁻¹-x^4*C (4:ℝ)⁻¹
  let M := w+w^2*C (2:ℝ)⁻¹+w^3*C (3:ℝ)⁻¹+w^4*C (4:ℝ)⁻¹
  let D := C 3*z-C (4/1426)-(C (rootLo29+T)-t)*C (6018*rootLo29*T)⁻¹
  let g := 1+z+z^2+z^3+z^4
  D*g*(if pair then P else C 2*P+M)

private theorem profilePolynomial29_degree (pair : Bool) (r T : ℝ) :
    (profilePolynomial29 pair r T).natDegree < 28 := by
  cases pair <;> unfold profilePolynomial29 <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> compute_degree <;> decide

private theorem profilePolynomial29_eval (pair : Bool) (r T x : ℝ) :
    (profilePolynomial29 pair r T).eval x = Veto.lowerPoly29 pair r T x := by
  have hv : thresholdTop29 r = (50371/100000)/(r+1)-742/100000 := by norm_num [thresholdTop29,vetoUpper29,vetoLower29]
  cases pair <;> simp only [profilePolynomial29,Veto.lowerPoly29,eval_mul,eval_add,eval_sub,eval_pow,eval_C,eval_X,eval_one,
    Bool.false_eq_true,ite_false,ite_true,hv,rootLo29,vetoUpper29,div_eq_mul_inv]

private theorem lowerPoly29_quad (pair : Bool) (r T : ℝ) :
    (∫ x in (0:ℝ)..1, Veto.lowerPoly29 pair r T x) = quadEval (Veto.lowerPoly29 pair r T) := by
  have h := quad_polynomial _ (profilePolynomial29_degree pair r T)
  simpa only [profilePolynomial29_eval] using h

private theorem lowerPoly29_cast (pair : Bool) (r T x : ℚ) :
    ((Veto.lowerPoly29 pair r T x : ℚ) : ℝ) = Veto.lowerPoly29 pair (r:ℝ) (T:ℝ) (x:ℝ) := by
  cases pair <;> simp [Veto.lowerPoly29]

private theorem rationalValue29_cast (pair : Bool) (ny nt : ℕ) :
    (Veto.rationalValue29 pair ny nt : ℝ) = (fixedScale : ℝ)*((nt:ℝ)/1000000-rootLo29)*
      (∫ h in (0:ℝ)..1, Veto.lowerPoly29 pair ((ny:ℝ)/10000) ((nt:ℝ)/1000000) h) := by
  let rr : ℚ := (ny:ℚ)/10000
  let T : ℚ := (nt:ℚ)/1000000
  have hh (ls : List (ℕ × ℕ)) :
      (((ls.map fun z ↦ (z.2:ℚ)*Veto.lowerPoly29 pair rr T ((z.1:ℚ)/quadBase)).sum : ℚ) : ℝ) =
        quadLinear ls (Veto.lowerPoly29 pair (rr:ℝ) (T:ℝ)) := by
    induction ls with
    | nil => simp [quadLinear]
    | cons q qs h =>
      simp only [List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,lowerPoly29_cast,
        Rat.cast_div,h]
      rfl
  rw [lowerPoly29_quad]
  change ((fixedScale*(T-129/1000)*(quadNodes.map fun z ↦ (z.2:ℚ)*Veto.lowerPoly29 pair rr T ((z.1:ℚ)/quadBase)).sum/quadDen : ℚ) : ℝ) = _
  rw [Rat.cast_div,Rat.cast_mul,Rat.cast_mul,hh]
  dsimp [rr,T,quadEval,rootLo29]
  push_cast
  ring

private theorem markArg29_mem {r z : ℝ} (hr : 1 ≤ r) (hz : 0 ≤ z) (ht : z ≤ thresholdTop29 r) :
    0 ≤ markArg29 r z ∧ markArg29 r z < 1 := by
  have hrp : 0 < r := by linarith
  have hu : 0 < vetoUpper29 := by norm_num [vetoUpper29]
  have hden := mul_pos hrp hu
  have hr1 : 0 < r+1 := by linarith
  refine ⟨div_nonneg (mul_nonneg hr1.le (sub_nonneg.mpr ht)) hden.le, ?_⟩
  change (r+1)*(thresholdTop29 r-z)/(r*vetoUpper29) < 1
  apply (div_lt_one hden).mpr
  dsimp only [thresholdTop29,vetoUpper29,vetoLower29]
  field_simp
  nlinarith [mul_nonneg hr1.le hz, mul_nonneg (sub_nonneg.mpr hr) hr1.le, mul_nonneg hz (sq_nonneg r)]

private def levelPoly29 (pair : Bool) (r z : ℝ) :=
  let x := markArg29 r z
  if pair then logPoly x else 2*logPoly x+negLogPoly (x/r)

private theorem shape_cubic29 (T t : ℝ) :
    3*t^3-4/1426-(rootLo29+T-t)/(6018*rootLo29*T) = dustCubic29 T t := by
  simp only [dustCubic29,dustSlope29,dustOffset29,dustAlpha29,dustBeta29,div_eq_mul_inv,mul_inv_rev]
  ring

private theorem lowerPoly29_shape (pair : Bool) (r T h : ℝ) :
    let t := rootLo29+(T-rootLo29)*h
    Veto.lowerPoly29 pair r T h = dustCubic29 T t*geoPoly 5 (t^3)*levelPoly29 pair r (t^3) := by
  have he (z : ℝ) : geoPoly 5 z = 1+z+z^2+z^3+z^4 := by simp [geoPoly,Finset.sum_range_succ]
  have ha (z : ℝ) : markArg29 r z = (r+1)*((50371/100000)/(r+1)-742/100000-z)/(r*(50371/100000)) := by
    norm_num [markArg29,thresholdTop29,vetoUpper29,vetoLower29]
  dsimp only
  rw [← shape_cubic29]
  simp only [Veto.lowerPoly29,levelPoly29,he,ha,rootLo29,logPoly,negLogPoly]

private theorem levelPoly29_bounds (pair : Bool) {r z : ℝ} (hr : 1 ≤ r) (hz : 0 ≤ z) (hv : z ≤ thresholdTop29 r) :
    0 ≤ levelPoly29 pair r z ∧ levelPoly29 pair r z ≤ thresholdLog29 pair r z := by
  have hx := markArg29_mem hr hz hv
  have hp : 0 < r := by linarith
  have hw : markArg29 r z / r < 1 := (div_lt_one hp).mpr (lt_of_lt_of_le hx.2 hr)
  have hw0 := div_nonneg hx.1 hp.le
  cases pair <;> simp only [levelPoly29,thresholdLog29,Bool.false_eq_true,ite_false,ite_true]
  · constructor
    · linarith [logPoly_nonneg hx.1 hx.2.le,negLogPoly_nonneg hw0]
    · linarith [logPoly_le hx.1,negLogPoly_le hw0 hw]
  · exact ⟨logPoly_nonneg hx.1 hx.2.le,logPoly_le hx.1⟩

private theorem threshold_top29_lt_one {r : ℝ} (hr : 1 ≤ r) : thresholdTop29 r < 1 := by
  have hp : 0 < r+1 := by linarith
  have h : vetoUpper29/(r+1) ≤ vetoUpper29 := (div_le_iff₀ hp).mpr (by dsimp [vetoUpper29]; nlinarith)
  dsimp only [thresholdTop29,vetoLower29,vetoUpper29] at h ⊢
  linarith

private theorem affine_node29 {h T : ℝ} (hT : rootLo29 ≤ T) (hh : h ∈ Set.Icc 0 1) :
    rootLo29 ≤ rootLo29+(T-rootLo29)*h ∧ rootLo29+(T-rootLo29)*h ≤ T := by
  have ht := sub_nonneg.mpr hT
  constructor <;> nlinarith [mul_nonneg ht hh.1,mul_nonneg ht (sub_nonneg.mpr hh.2)]

private theorem levelPoly29_majorized (pair : Bool) {r T h : ℝ} (hr : 1 ≤ r) (hT : rootLo29 ≤ T)
    (hv : T^3 ≤ thresholdTop29 r) (hh : h ∈ Set.Icc 0 1) :
    let t := rootLo29+(T-rootLo29)*h
    Veto.lowerPoly29 pair r T h ≤ dust29 (t^3)/(1-t^3)*thresholdLog29 pair r (t^3)*(3*t^2) := by
  let t := rootLo29+(T-rootLo29)*h
  have ht1 : rootLo29 ≤ t := (affine_node29 hT hh).1
  have ht2 : t ≤ T := (affine_node29 hT hh).2
  have ht0 : 0 < t := (show (0:ℝ) < rootLo29 by norm_num [rootLo29]).trans_le ht1
  have htv := (pow_le_pow_left₀ ht0.le ht2 3).trans hv
  have hp := pow_pos ht0 3
  have hd0 := dustCubic29_nonneg ht1 ht2
  have hd := dustCubic29_le ht1 ht2
  have hg0 := geoPoly_nonneg 5 hp.le
  have hg := geoPoly_le 5 hp.le (htv.trans_lt (threshold_top29_lt_one hr))
  have hl := levelPoly29_bounds pair hr hp.le htv
  have hq := mul_le_mul hd hg hg0 (hd0.trans hd)
  have htt : 0 ≤ (dust29 (t^3)*(3*t^2))*(1/(1-t^3)) := (mul_nonneg hd0 hg0).trans hq
  have hh' := mul_le_mul hq hl.2 hl.1 htt
  calc
    _ = dustCubic29 T t * geoPoly 5 (t^3)*levelPoly29 pair r (t^3) := lowerPoly29_shape pair r T h
    _ ≤ _ := hh'
    _ = _ := by ring

private theorem thresholdLog29_continuous (pair : Bool) {r z : ℝ} (hr : 1 ≤ r) (hz : 0 ≤ z) (hv : z ≤ thresholdTop29 r) :
    ContinuousAt (thresholdLog29 pair r) z := by
  have hx := markArg29_mem hr hz hv
  have hp : 0 < r := by linarith
  have hw : markArg29 r z / r < 1 := (div_lt_one hp).mpr (lt_of_lt_of_le hx.2 hr)
  have hc : Continuous (markArg29 r) := by unfold markArg29; fun_prop
  have h1 := (continuousAt_const.add hc.continuousAt).log (show 1+markArg29 r z ≠ 0 by linarith [hx.1])
  have h2 := (continuousAt_const.sub (hc.continuousAt.div_const r)).log (sub_pos.mpr hw).ne'
  cases pair
  · exact (continuousAt_const.mul h1).sub h2
  · exact h1

private def affNode29 (T h : ℝ) := rootLo29+(T-rootLo29)*h

private theorem affNode29_continuous (T : ℝ) : Continuous (affNode29 T) :=
  continuous_const.add (continuous_const.mul continuous_id)

private theorem affNode29_deriv (T h : ℝ) : HasDerivAt (fun x ↦ (affNode29 T x)^3)
    (3*(affNode29 T h)^2*(T-rootLo29)) h := by
  have hd := (((hasDerivAt_id h).const_mul (T-rootLo29)).const_add rootLo29).pow 3
  convert hd using 1 <;> first | rfl | simp [affNode29]

private theorem affine_cubic_substitution29 (T : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g ((fun h ↦ (affNode29 T h)^3) '' uIcc (0:ℝ) 1)) :
    (∫ h in (0:ℝ)..1, g ((affNode29 T h)^3)*(3*(affNode29 T h)^2*(T-rootLo29))) =
      ∫ z in rootLo29^3..T^3, g z := by
  have hc : Continuous (fun h ↦ 3*(affNode29 T h)^2*(T-rootLo29)) :=
    (continuous_const.mul ((affNode29_continuous T).pow 2)).mul continuous_const
  have hm := intervalIntegral.integral_comp_mul_deriv' (fun h _ ↦ affNode29_deriv T h) hc.continuousOn hg
  simpa only [Function.comp_apply,affNode29,mul_zero,add_zero,mul_one,add_sub_cancel] using hm

private def thresholdIntegrand29 (pair : Bool) (r z : ℝ) := dust29 z/(1-z)*thresholdLog29 pair r z

private theorem thresholdIntegrand29_continuous (pair : Bool) {r z : ℝ} (hr : 1 ≤ r)
    (h0 : 0 < z) (h1 : z ≤ thresholdTop29 r) : ContinuousAt (thresholdIntegrand29 pair r) z :=
  ((dust29_continuous h0.ne').div (continuousAt_const.sub continuousAt_id)
    (sub_pos.mpr (h1.trans_lt (threshold_top29_lt_one hr))).ne').mul
    (thresholdLog29_continuous pair hr h0.le h1)

private theorem thresholdIntegrand29_image (pair : Bool) {r T : ℝ} (hr : 1 ≤ r) (hT : rootLo29 ≤ T)
    (hv : T^3 ≤ thresholdTop29 r) :
    ContinuousOn (thresholdIntegrand29 pair r) ((fun h ↦ (affNode29 T h)^3) '' uIcc (0:ℝ) 1) := by
  rintro z ⟨h,hh,rfl⟩
  rw [uIcc_of_le zero_le_one] at hh
  have ht := affine_node29 hT hh
  have h0 : 0 < affNode29 T h := (show (0:ℝ) < rootLo29 by norm_num [rootLo29]).trans_le ht.1
  exact (thresholdIntegrand29_continuous pair hr (pow_pos h0 3)
    ((pow_le_pow_left₀ h0.le ht.2 3).trans hv)).continuousWithinAt

private theorem lowerPoly29_continuous (pair : Bool) (r T : ℝ) : Continuous (Veto.lowerPoly29 pair r T) := by
  have h : Veto.lowerPoly29 pair r T = fun x ↦ (profilePolynomial29 pair r T).eval x :=
    funext fun x ↦ (profilePolynomial29_eval _ _ _ _).symm
  rw [h]
  exact Polynomial.continuous _

private theorem affine_threshold_mono29 (pair : Bool) {r T : ℝ} (hr : 1 ≤ r) (hT : rootLo29 ≤ T)
    (hv : T^3 ≤ thresholdTop29 r) :
    (∫ h in (0:ℝ)..1, (T-rootLo29)*Veto.lowerPoly29 pair r T h) ≤
      ∫ h in (0:ℝ)..1, thresholdIntegrand29 pair r ((affNode29 T h)^3)*(3*(affNode29 T h)^2*(T-rootLo29)) := by
  have hA : ContinuousOn (fun h ↦ (affNode29 T h)^3) (uIcc (0:ℝ) 1) := ((affNode29_continuous T).pow 3).continuousOn
  have hB := (thresholdIntegrand29_image pair hr hT hv).comp hA (mapsTo_image _ _)
  have hC : Continuous (fun h ↦ 3*(affNode29 T h)^2*(T-rootLo29)) :=
    (continuous_const.mul ((affNode29_continuous T).pow 2)).mul continuous_const
  apply intervalIntegral.integral_mono_on zero_le_one
    ((continuous_const.mul (lowerPoly29_continuous pair r T)).intervalIntegrable _ _)
    (hB.mul hC.continuousOn).intervalIntegrable
  intro h hh
  have H := mul_le_mul_of_nonneg_left (levelPoly29_majorized pair hr hT hv hh) (sub_nonneg.mpr hT)
  change (T-rootLo29)*Veto.lowerPoly29 pair r T h ≤ thresholdIntegrand29 pair r ((affNode29 T h)^3)*(3*(affNode29 T h)^2*(T-rootLo29))
  rw [← mul_assoc, mul_comm _ (T-rootLo29)]
  exact H

private theorem threshold_integral_bound29 (pair : Bool) {r T : ℝ} (hr : 1 ≤ r) (hT : rootLo29 ≤ T)
    (hv : T^3 ≤ thresholdTop29 r) :
    (T-rootLo29)*quadEval (Veto.lowerPoly29 pair r T) ≤ ∫ z in rootLo29^3..T^3, thresholdIntegrand29 pair r z := by
  calc
    _ = ∫ h in (0:ℝ)..1, (T-rootLo29)*Veto.lowerPoly29 pair r T h := by rw [intervalIntegral.integral_const_mul,lowerPoly29_quad]
    _ ≤ _ := affine_threshold_mono29 pair hr hT hv
    _ = _ := affine_cubic_substitution29 T (thresholdIntegrand29_image pair hr hT hv)

private def lowerEdge29 (pair : Bool) (r z : ℝ) :=
  if pair then (1-z)*r/(2*r+1) else vetoUpper29-(vetoLower29-z)/r

private theorem thresholdTop29_alt {r : ℝ} (hr : 0 ≤ r) :
    thresholdTop29 r = (vetoLower29+(vetoLower29-vetoUpper29)*r)/(r+1) := by
  have hd : r+1 ≠ 0 := by linarith
  dsimp only [thresholdTop29]
  field_simp
  ring

private theorem thresholdTop29_le_half {r : ℝ} (hr : 1 ≤ r) : thresholdTop29 r ≤ vetoLower29-vetoUpper29/2 := by
  rw [thresholdTop29_alt (by linarith)]
  apply (div_le_iff₀ (by linarith : 0 < r+1)).mpr
  dsimp [vetoUpper29,vetoLower29]
  linarith

private theorem edge_to_end29 (pair : Bool) {r : ℝ} (hr : 1 ≤ r) (z : ℝ) :
    lowerEdge29 pair r z ≤ vetoLower29-z ↔ z ≤ thresholdTop29 r := by
  have hp : 0 < r := by linarith
  rw [thresholdTop29_alt hp.le,le_div_iff₀ (by linarith : 0 < r+1)]
  cases pair
  · change vetoUpper29-(vetoLower29-z)/r ≤ vetoLower29-z ↔ _
    rw [sub_le_comm,le_div_iff₀ hp]
    constructor <;> intro h <;> nlinarith
  · change (1-z)*r/(2*r+1) ≤ vetoLower29-z ↔ _
    rw [div_le_iff₀ (by linarith : 0 < 2*r+1)]
    dsimp [vetoUpper29,vetoLower29]
    constructor <;> intro h <;> nlinarith

private theorem edge_above_half29 (pair : Bool) {r z : ℝ} (hr : thresholdMin pair ≤ r)
    (hz : 0 ≤ z) (he : z ≤ vetoLower29-vetoUpper29/2) : vetoUpper29/2 ≤ lowerEdge29 pair r z := by
  have h1 := (thresholdMin_one pair).trans hr
  have hp : 0 < r := by linarith
  cases pair
  · change 2 ≤ r at hr
    change vetoUpper29/2 ≤ vetoUpper29-(vetoLower29-z)/r
    rw [le_sub_comm,div_le_iff₀ hp]
    dsimp [vetoUpper29,vetoLower29]
    linarith
  · change vetoUpper29/2 ≤ (1-z)*r/(2*r+1)
    rw [le_div_iff₀ (by linarith : 0 < 2*r+1)]
    have hz' := mul_nonneg (sub_nonneg.mpr he) hp.le
    dsimp [vetoUpper29,vetoLower29] at he hz' ⊢
    nlinarith

private theorem upper_mark_test29 (pair : Bool) {r a z : ℝ} (hr : 1 ≤ r) (ha : a < vetoLower29)
    (hz : z ≤ vetoLower29-a) :
    (if pair then r ≤ a/(1-2*a-z) else r ≤ (vetoLower29-z)/(vetoUpper29-a)) ↔ lowerEdge29 pair r z ≤ a := by
  have hp : 0 < r := by linarith
  have hu : vetoLower29 < vetoUpper29 := by norm_num [vetoLower29,vetoUpper29]
  have ht : 0 < 1-2*a-z := by dsimp [vetoLower29,vetoUpper29] at ha hz; linarith
  cases pair
  · simp only [Bool.false_eq_true,ite_false,lowerEdge29]
    rw [le_div_iff₀ (sub_pos.mpr (ha.trans hu)), sub_le_comm,le_div_iff₀ hp]
    constructor <;> intro h <;> nlinarith
  · simp only [ite_true,lowerEdge29]
    rw [le_div_iff₀ ht,div_le_iff₀ (by linarith : 0 < 2*r+1)]
    constructor <;> intro h <;> nlinarith

private theorem markArg29_affine {r : ℝ} (hr : 1 ≤ r) (z : ℝ) :
    1+markArg29 r z = (r+1)*(vetoLower29-z)/(r*vetoUpper29) := by
  have h1 : r+1 ≠ 0 := by linarith
  have h2 : r ≠ 0 := by linarith
  have hu : vetoUpper29 ≠ 0 := by norm_num [vetoUpper29]
  dsimp only [markArg29,thresholdTop29]
  field_simp
  ring

private theorem edge_integral29 (pair : Bool) {r z : ℝ} (hr : thresholdMin pair ≤ r) (hz : 0 ≤ z)
    (he : z ≤ thresholdTop29 r) :
    (∫ a in lowerEdge29 pair r z..vetoLower29-z, 1/(a*(1-z-a))) = thresholdLog29 pair r z/(1-z) := by
  have hr1 := (thresholdMin_one pair).trans hr
  have hp : 0 < r := by linarith
  have hd : z < 1 := he.trans_lt (threshold_top29_lt_one hr1)
  have hd' := sub_pos.mpr hd
  have hU : 0 < vetoUpper29 := by norm_num [vetoUpper29]
  have hEz := edge_above_half29 pair hr hz (he.trans (thresholdTop29_le_half hr1))
  have hE : 0 < lowerEdge29 pair r z := (by positivity : 0 < vetoUpper29/2).trans_le hEz
  have hEB := (edge_to_end29 pair hr1 z).mpr he
  have hb : vetoLower29-z < 1-z := by dsimp [vetoLower29,vetoUpper29]; linarith
  have hu1 : 1-z-(vetoLower29-z) = vetoUpper29 := by norm_num [vetoLower29,vetoUpper29]
  rw [inverse_pair_primitive hE hEB hb,hu1]
  congr 1
  have H := markArg29_mem hr1 hz he
  have hxpos : 0 < 1+markArg29 r z := by linarith [H.1]
  have hwd : 0 < 1-markArg29 r z/r := sub_pos.mpr ((div_lt_one hp).mpr (H.2.trans_le hr1))
  cases pair
  · change Real.log _ = 2*Real.log (1+markArg29 r z)-Real.log (1-markArg29 r z/r)
    have hpow : 2*Real.log (1+markArg29 r z) = Real.log ((1+markArg29 r z)^2) := by
      simp
    rw [hpow, ← Real.log_div (pow_pos hxpos 2).ne' hwd.ne']
    congr 1
    have hW : 1-markArg29 r z/r = (r+1)*(r*vetoUpper29-(vetoLower29-z))/(r^2*vetoUpper29) := by
      have hA := markArg29_affine hr1 z
      apply (eq_div_iff (mul_pos (pow_pos hp _) hU).ne').mpr
      have heq := (eq_div_iff (mul_pos hp hU).ne').mp hA
      field_simp [hp.ne']
      nlinarith [congrArg (fun t : ℝ ↦ t*r) heq]
    rw [markArg29_affine hr1 z,hW]
    change 0 < vetoUpper29-(vetoLower29-z)/r at hE
    have hf : 0 < r*vetoUpper29-(vetoLower29-z) := by
      have hh := (div_lt_iff₀ hp).mp (sub_pos.mp hE)
      linarith
    change (vetoLower29-z)*(1-z-(vetoUpper29-(vetoLower29-z)/r))/((vetoUpper29-(vetoLower29-z)/r)*vetoUpper29) = _
    field_simp [hU.ne',hp.ne',hE.ne',hf.ne',(by linarith : r+1 ≠ 0)]
    norm_num [vetoLower29,vetoUpper29]
    ring
  · change Real.log _ = Real.log (1+markArg29 r z)
    rw [markArg29_affine hr1 z]
    congr 1
    change (vetoLower29-z)*(1-z-(1-z)*r/(2*r+1))/(((1-z)*r/(2*r+1))*vetoUpper29) = _
    have hh : 2*r+1 ≠ 0 := by linarith
    field_simp [hU.ne',hp.ne',hd'.ne',hh]
    ring

private theorem high_valid_at29 (i : ℕ) (hi : i < Veto.highTable29.length) :
    Veto.gridCheck29 false Veto.highTable29 i = true :=
  List.all_eq_true.mp Veto.high_grid_valid29 i (List.mem_range.mpr hi)

private theorem pair_valid_at29 (i : ℕ) (hi : i < Veto.pairTable29.length) :
    Veto.gridCheck29 true Veto.pairTable29 i = true :=
  List.all_eq_true.mp Veto.pair_grid_valid29 i (List.mem_range.mpr hi)

private theorem high_fields29 {i : ℕ} (hi : i < Veto.highTable29.length) :
    let q := Veto.highTable29[i]!
    let p := Veto.highTable29[q.previous]!
    let t := Veto.highTable29[i-1]!
    20000 ≤ q.x ∧ q.x < q.y ∧ q.x = (if i=0 then 20000 else t.y) ∧
    q.lower = (if i=0 then 0 else t.lower+t.gain) ∧
    (q.x < 30000 ∨ (q.previous < i ∧ p.x+10000 ≤ q.x)) ∧ q.gain ≤ delayedNat q p := by
  have h := high_valid_at29 i hi
  unfold Veto.gridCheck29 at h
  simp only [Bool.false_eq_true,ite_false,false_or,decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1.1,h.2.2.2.1.2,h.2.2.2.2.1⟩

private theorem pair_fields29 {i : ℕ} (hi : i < Veto.pairTable29.length) :
    let q := Veto.pairTable29[i]!
    let t := Veto.pairTable29[i-1]!
    10000 ≤ q.x ∧ q.x < q.y ∧ q.x = (if i=0 then 10000 else t.y) ∧ q.gain ≤ sparseLog q.y q.x := by
  have h := pair_valid_at29 i hi
  unfold Veto.gridCheck29 at h
  simp only [ite_true,true_or,true_and,decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

private theorem high_analytic29 (i : ℕ) (hi : i < Veto.highTable29.length) :
    let q := Veto.highTable29[i]!
    scaledInt q.lower ≤ mediumTail (4/3) (gridPt q.x) ∧
    scaledInt (q.lower+q.gain) ≤ mediumTail (4/3) (gridPt q.y) ∧
    scaledInt q.gain ≤ mediumTail (4/3) (gridPt q.y)-mediumTail (4/3) (gridPt q.x) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    let q := Veto.highTable29[i]!
    let p := Veto.highTable29[q.previous]!
    let last := Veto.highTable29[i-1]!
    obtain ⟨hx,hxy,hchain,hbase,hprevious,hgain⟩ := high_fields29 hi
    change 20000 ≤ q.x at hx
    change q.x < q.y at hxy
    change q.x = (if i=0 then 20000 else last.y) at hchain
    change q.lower = (if i=0 then 0 else last.lower+last.gain) at hbase
    change q.x < 30000 ∨ (q.previous < i ∧ p.x+10000 ≤ q.x) at hprevious
    change q.gain ≤ delayedNat q p at hgain
    have hs : 2 ≤ gridPt q.x := by dsimp [gridPt]; apply (le_div_iff₀ (by norm_num)).mpr; norm_num; exact_mod_cast hx
    have ht := gridPt_mono hxy.le
    have hb : scaledInt q.lower ≤ mediumTail (4/3) (gridPt q.x) := by
      by_cases hzero : i=0
      · rw [hbase,ite_eq_left hzero]
        exact (by simp [scaledInt] : scaledInt 0 = 0).le.trans (mediumTail_nonneg (by norm_num) (by linarith))
      · rw [hbase,hchain,ite_eq_right hzero,ite_eq_right hzero]
        exact (ih (i-1) (by omega) (by omega)).2.1
    have hprev : scaledInt (if q.x < 30000 then 0 else p.lower) ≤ mediumTail (4/3) (gridPt q.x-1) := by
      rcases hprevious with hprev | hprev
      · rw [ite_eq_left hprev]
        exact (by simp [scaledInt] : scaledInt 0 = 0).le.trans (mediumTail_nonneg (by norm_num) (by linarith))
      · by_cases hh : q.x < 30000
        · rw [ite_eq_left hh]
          exact (by simp [scaledInt] : scaledInt 0 = 0).le.trans (mediumTail_nonneg (by norm_num) (by linarith))
        rw [ite_eq_right hh]
        have hpl := (ih q.previous hprev.1 (hprev.1.trans hi)).1
        have hpx := (high_fields29 (hprev.1.trans hi)).1
        change 20000 ≤ p.x at hpx
        have hp1 : 1 ≤ gridPt p.x := by dsimp [gridPt]; apply (le_div_iff₀ (by norm_num)).mpr; norm_num; exact_mod_cast (by omega : 10000 ≤ p.x)
        have hple : gridPt p.x ≤ gridPt q.x-1 := by
          have hcast : (p.x:ℝ)+10000 ≤ q.x := by exact_mod_cast hprev.2
          dsimp [gridPt]
          linarith
        exact hpl.trans (mediumTail_mono hp1 hple)
    have h1 := grid_log_delay q.x hx
    have h0 := grid_log_at q.x q.y (by omega) hxy.le
    have hsum := add_le_add hprev (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 4/3))
    have hns : 0 ≤ scaledInt (if q.x < 30000 then 0 else p.lower)+(4/3)*scaledInt (sparseLog (q.x-10000) 10000) := by
      have hn := scaledInt_nonneg (if q.x < 30000 then 0 else p.lower)
      have hn' := scaledInt_nonneg (sparseLog (q.x-10000) 10000)
      linarith
    have hpos : 0 ≤ (4/3)*(mediumTail (4/3) (gridPt q.x-1)+(4/3)*Real.log (gridPt q.x-1)) :=
      mul_nonneg (by norm_num) (hns.trans hsum)
    have hfinal := ((scaledInt_mono hgain).trans (delayedNat_bound q p)).trans
       ((mul_le_mul (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 4/3)) h0 (scaledInt_nonneg _) hpos).trans
         (mediumTail_step_delayed (a := (4/3:ℝ)) (by norm_num) hs ht))
    exact ⟨hb, by rw [scaledInt_add]; linarith, hfinal⟩

private theorem pair_analytic29 (i : ℕ) (hi : i < Veto.pairTable29.length) :
    let q := Veto.pairTable29[i]!
    scaledInt q.gain ≤ Real.log (gridPt q.y) - Real.log (gridPt q.x) := by
  let q := Veto.pairTable29[i]!
  obtain ⟨hx,hxy,_,hg⟩ := pair_fields29 hi
  change 10000 ≤ q.x at hx
  change q.x < q.y at hxy
  have hp : 0 < gridPt q.x := by dsimp [gridPt]; exact div_pos (by exact_mod_cast (by omega : 0 < q.x)) (by norm_num)
  have he := (scaledInt_mono hg).trans (grid_log_at q.x q.y (by omega) hxy.le)
  rwa [Real.log_div (hp.trans_le (gridPt_mono hxy.le)).ne' hp.ne'] at he

private theorem high_envelope29 (t : ℝ) (ht : 1 ≤ t) :
    (∑ i ∈ Finset.range Veto.highTable29.length,
      if gridPt Veto.highTable29[i]!.y ≤ t then scaledInt Veto.highTable29[i]!.gain else 0) ≤ mediumTail (4/3) t := by
  let f := fun z ↦ mediumTail (4/3) (max 2 z)
  have hf : Monotone f := fun x y h ↦ mediumTail_mono (le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left _ _)) (max_le_max_left _ h)
  have hn (z : ℝ) : 0 ≤ f z := mediumTail_nonneg (by norm_num) (le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left _ _))
  have he := grid_gain_bound Veto.highTable29 20000 hf hn t (by
    intro i hi
    let q := Veto.highTable29[i]!
    obtain ⟨hx,hxy,hbase,_,_,_⟩ := high_fields29 hi
    change 20000 ≤ q.x at hx
    change q.x < q.y at hxy
    have hx' : 2 ≤ gridPt q.x := by dsimp [gridPt]; apply (le_div_iff₀ (by norm_num)).mpr; norm_num; exact_mod_cast hx
    have hg := (high_analytic29 i hi).2.2
    refine ⟨congrArg gridPt hbase,hxy.le,?_⟩
    change scaledInt q.gain ≤ f (gridPt q.y)-f (gridPt q.x)
    simpa only [f,max_eq_right hx',max_eq_right (hx'.trans (gridPt_mono hxy.le))] using hg)
  by_cases hh : 2 ≤ t
  · simpa only [f,max_eq_right hh] using he
  · change _ ≤ mediumTail (4/3) (max 2 t) at he
    rw [max_eq_left (le_of_not_ge hh), mediumTail_initial (4/3) (show (2:ℝ) ∈ Icc 1 2 by constructor <;> norm_num)] at he
    exact he.trans (mediumTail_nonneg (by norm_num) ht)

private theorem pair_envelope29 (t : ℝ) :
    (∑ i ∈ Finset.range Veto.pairTable29.length,
      if gridPt Veto.pairTable29[i]!.y ≤ t then scaledInt Veto.pairTable29[i]!.gain else 0) ≤ Real.log (max 1 t) := by
  let f := fun z ↦ Real.log (max 1 z)
  have hp (z : ℝ) : 0 < max 1 z := zero_lt_one.trans_le (le_max_left _ _)
  have hf : Monotone f := fun x y h ↦ Real.log_le_log (hp x) (max_le_max_left _ h)
  exact grid_gain_bound Veto.pairTable29 10000 hf (fun z ↦ Real.log_nonneg (le_max_left _ _)) t (by
    intro i hi
    let q := Veto.pairTable29[i]!
    obtain ⟨hx,hxy,hbase,_⟩ := pair_fields29 hi
    change 10000 ≤ q.x at hx
    change q.x < q.y at hxy
    have hx' : 1 ≤ gridPt q.x := by dsimp [gridPt]; apply (le_div_iff₀ (by norm_num)).mpr; norm_num; exact_mod_cast hx
    have hg := pair_analytic29 i hi
    refine ⟨congrArg gridPt hbase,hxy.le,?_⟩
    change scaledInt q.gain ≤ f (gridPt q.y)-f (gridPt q.x)
    simpa only [f,max_eq_right hx',max_eq_right (hx'.trans (gridPt_mono hxy.le))] using hg)

private def markPotential29 (pair : Bool) (a z : ℝ) :=
  if pair then a/(1-2*a-z) else (vetoLower29-z)/(vetoUpper29-a)

private def inWindow29 (a z : ℝ) : Prop := rootLo29^3 ≤ z ∧ vetoUpper29/2 < a ∧ a < vetoLower29-z

private def rowWeight29 (z a : ℝ) := ENNReal.ofReal (dust29 z)*ENNReal.ofReal (1/(a*(1-z-a)))

private def rowMask29 (pair : Bool) (r : ℝ) (z a : ℝ) := by
  classical
  exact if inWindow29 a z ∧ r ≤ markPotential29 pair a z then rowWeight29 z a else (0:ℝ≥0∞)

private def rowMass29 (pair : Bool) (r : ℝ) := ∫⁻ z, ∫⁻ a, rowMask29 pair r z a

private theorem rowWeight29_measurable : Measurable (fun p : ℝ × ℝ ↦ rowWeight29 p.1 p.2) := by
  unfold rowWeight29 dust29
  fun_prop

private theorem inWindow29_measurable : MeasurableSet {p : ℝ × ℝ | inWindow29 p.2 p.1} :=
  (measurableSet_le (measurable_const (a := rootLo29^3)) measurable_fst).inter
    ((measurableSet_lt (measurable_const (a := vetoUpper29/2)) measurable_snd).inter (measurableSet_lt measurable_snd
      ((measurable_const (a := vetoLower29)).sub measurable_fst)))

private theorem markPotential29_measurable (pair : Bool) : Measurable (fun p : ℝ × ℝ ↦ markPotential29 pair p.2 p.1) := by
  cases pair <;> unfold markPotential29 <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

private theorem rowMask29_measurable (pair : Bool) (r : ℝ) : Measurable (fun p : ℝ × ℝ ↦ rowMask29 pair r p.1 p.2) := by
  classical
  exact Measurable.ite (inWindow29_measurable.inter (measurableSet_le measurable_const (markPotential29_measurable pair)))
    rowWeight29_measurable measurable_const

private theorem dust29_nonnegative_above {z : ℝ} (hz : rootLo29^3 ≤ z) : 0 ≤ dust29 z := by
  have hroot : 0 < rootLo29 := by norm_num [rootLo29]
  have hpos := (pow_pos hroot 3).trans_le hz
  have hpow := Real.rpow_le_rpow (pow_nonneg hroot.le 3) hz (by norm_num : (0:ℝ) ≤ 1/3)
  have hr : (rootLo29^3)^(1/3:ℝ) = rootLo29 := by
    simpa only [one_div,Nat.cast_ofNat] using Real.pow_rpow_inv_natCast hroot.le (by decide : (3:ℕ) ≠ 0)
  rw [hr] at hpow
  have ha : 0 ≤ rootLo29^3-dustAlpha29 := by norm_num [rootLo29,dustAlpha29]
  have hb := mul_le_mul hpow (sub_le_sub_right hz dustAlpha29) ha (hroot.le.trans hpow)
  have hc : dustBeta29 ≤ rootLo29*(rootLo29^3-dustAlpha29) := by norm_num [rootLo29,dustAlpha29,dustBeta29]
  have H := hc.trans hb
  change 0 ≤ z^(1/3:ℝ)*(1-dustAlpha29/z)-dustBeta29/z
  apply (le_of_mul_le_mul_right (a := z) _ hpos)
  field_simp [hpos.ne']
  nlinarith

private theorem edge_lintegral29 (pair : Bool) {r z : ℝ} (hr : thresholdMin pair ≤ r)
    (hz : rootLo29^3 ≤ z) (he : z ≤ thresholdTop29 r) :
    ENNReal.ofReal (thresholdIntegrand29 pair r z) ≤ ∫⁻ a, rowMask29 pair r z a := by
  have hr1 := (thresholdMin_one pair).trans hr
  have hz0 := (by norm_num [rootLo29] : (0:ℝ) < rootLo29^3).trans_le hz
  have hd := dust29_nonnegative_above hz
  have hm := edge_above_half29 pair hr hz0.le (he.trans (thresholdTop29_le_half hr1))
  have hB := (edge_to_end29 pair hr1 z).mpr he
  have hp (a : ℝ) (ha : a ∈ Icc (lowerEdge29 pair r z) (vetoLower29-z)) : 0 < a ∧ 0 < 1-z-a := by
    constructor
    · exact (show (0:ℝ) < vetoUpper29/2 by norm_num [vetoUpper29]).trans_le (hm.trans ha.1)
    · have hU : vetoLower29 < 1 := by norm_num [vetoLower29]
      linarith [ha.2]
  have heq := ofReal_interval_positive hB (f := fun a : ℝ ↦ 1/(a*(1-z-a))) (by
    apply continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
    intro a ha
    exact mul_ne_zero (hp a ha).1.ne' (hp a ha).2.ne') (fun a ha ↦ by
      exact div_nonneg zero_le_one (mul_nonneg (hp a ha).1.le (hp a ha).2.le))
  rw [edge_integral29 pair hr hz0.le he] at heq
  have hre : thresholdIntegrand29 pair r z = dust29 z*(thresholdLog29 pair r z/(1-z)) := by dsimp [thresholdIntegrand29]; ring
  rw [hre,ENNReal.ofReal_mul hd,heq,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ = ∫⁻ a in Ioo (lowerEdge29 pair r z) (vetoLower29-z), rowMask29 pair r z a := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro a ha
      have hal : a < vetoLower29 := by linarith [ha.2]
      have haz : z ≤ vetoLower29-a := by linarith [ha.2]
      have hat : r ≤ markPotential29 pair a z := by
        have H := (upper_mark_test29 pair hr1 hal haz).mpr ha.1.le
        cases pair <;> simpa [markPotential29] using H
      have hi : inWindow29 a z := ⟨hz,hm.trans_lt ha.1,ha.2⟩
      simp [rowMask29,hi,hat,rowWeight29]
    _ ≤ _ := setLIntegral_le_lintegral _ _

private theorem threshold_row_mass29 (pair : Bool) {r T : ℝ} (hr : thresholdMin pair ≤ r)
    (hT : rootLo29 ≤ T) (hv : T^3 ≤ thresholdTop29 r) :
    ENNReal.ofReal ((T-rootLo29)*quadEval (Veto.lowerPoly29 pair r T)) ≤ rowMass29 pair r := by
  have hr1 := (thresholdMin_one pair).trans hr
  have hroot : 0 < rootLo29 := by norm_num [rootLo29]
  have hab := pow_le_pow_left₀ hroot.le hT 3
  have hpt (z : ℝ) (hz : z ∈ Icc (rootLo29^3) (T^3)) : 0 < z ∧ z ≤ thresholdTop29 r :=
    ⟨(pow_pos hroot 3).trans_le hz.1,hz.2.trans hv⟩
  have he := ofReal_interval_positive hab (f := thresholdIntegrand29 pair r)
    (fun z hz ↦ (thresholdIntegrand29_continuous pair hr1 (hpt z hz).1 (hpt z hz).2).continuousWithinAt)
    (fun z hz ↦ by
      have hl := levelPoly29_bounds pair hr1 (hpt z hz).1.le (hpt z hz).2
      exact mul_nonneg (div_nonneg (dust29_nonnegative_above hz.1)
        (sub_nonneg.mpr ((hpt z hz).2.trans_lt (threshold_top29_lt_one hr1)).le)) (hl.1.trans hl.2))
  apply (ENNReal.ofReal_le_ofReal (threshold_integral_bound29 pair hr1 hT hv)).trans
  rw [he]
  exact (setLIntegral_mono' measurableSet_Ioo (fun z hz ↦ edge_lintegral29 pair hr hz.1.le (hz.2.le.trans hv))).trans
    (setLIntegral_le_lintegral _ _)

private def vetoTable29 (pair : Bool) := if pair then Veto.pairTable29 else Veto.highTable29

private theorem vetoTable29_checks (pair : Bool) {i : ℕ} (hi : i < (vetoTable29 pair).length) :
    Veto.gridCheck29 pair (vetoTable29 pair) i = true := by
  cases pair
  · exact high_valid_at29 i hi
  · exact pair_valid_at29 i hi

private theorem veto_fields29 (pair : Bool) {i : ℕ} (hi : i < (vetoTable29 pair).length) :
    let q := (vetoTable29 pair)[i]!
    (if pair then 10000 else 20000) ≤ q.x ∧ q.x < q.y ∧
    q.share ≤ (if pair then 64*q.gain*q.value/(27*fixedScale) else 16*q.gain*q.value/(9*fixedScale)) ∧
    (q.value = 0 ∨ (129000 < q.t ∧ q.t^3*(100000*(q.y+10000)) ≤
      (50371*10000-742*(q.y+10000))*1000000^3)) ∧
    (q.value = 0 ∨ (q.value:ℚ) ≤ Veto.rationalValue29 pair q.y q.t) := by
  have h := vetoTable29_checks pair hi
  unfold Veto.gridCheck29 at h
  simp only [decide_eq_true_eq] at h
  refine ⟨h.1,h.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,?_⟩
  simpa only [Veto.evalCheck29,decide_eq_true_eq] using h.2.2.2.2.2.2.2

private theorem vetoRoot_bound29 (n y : ℕ) (ht : 129000 < n)
    (hv : n^3*(100000*(y+10000)) ≤ (50371*10000-742*(y+10000))*1000000^3) :
    rootLo29 ≤ microRoot n ∧ (microRoot n)^3 ≤ thresholdTop29 (gridPt y) := by
  have hp : 742*(y+10000) ≤ 50371*10000 := by
    by_contra h
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),zero_mul] at hv
    have hk : 0 < n^3*(100000*(y+10000)) := Nat.mul_pos (Nat.pow_pos (by omega)) (by positivity)
    omega
  have hc := (Nat.cast_le (α := ℝ)).mpr hv
  push_cast [Nat.cast_sub hp] at hc
  have hn : (129000:ℝ) < n := by exact_mod_cast ht
  refine ⟨by dsimp [rootLo29,microRoot]; linarith,?_⟩
  have hden : 0 < gridPt y+1 := by dsimp [gridPt]; positivity
  change (microRoot n)^3 ≤ vetoUpper29/(gridPt y+1)-(vetoUpper29-vetoLower29)
  rw [le_sub_iff_add_le,le_div_iff₀ hden]
  dsimp [vetoLower29,vetoUpper29,gridPt,microRoot]
  nlinarith only [hc]

private theorem veto_value29 (pair : Bool) {i : ℕ} (hi : i < (vetoTable29 pair).length) :
    let q := (vetoTable29 pair)[i]!
    ENNReal.ofReal (scaledInt q.value) ≤ rowMass29 pair (gridPt q.y) := by
  dsimp only
  let q := (vetoTable29 pair)[i]!
  obtain ⟨hx,hy,_,hP,hR⟩ := veto_fields29 pair hi
  change q.value = 0 ∨ _ at hP hR
  by_cases h : q.value = 0
  · change ENNReal.ofReal (scaledInt q.value) ≤ _
    simp [h,scaledInt]
  obtain ⟨ht,hv⟩ := hP.resolve_left h
  obtain ⟨hT,hZ⟩ := vetoRoot_bound29 q.t q.y ht hv
  have H := threshold_row_mass29 pair (vetoGrid_threshold pair hx hy) hT hZ
  have he : (q.value : ℝ) ≤ (Veto.rationalValue29 pair q.y q.t : ℝ) := by exact_mod_cast hR.resolve_left h
  rw [rationalValue29_cast,lowerPoly29_quad] at he
  apply (ENNReal.ofReal_le_ofReal ?_).trans H
  apply (div_le_iff₀ (by norm_num [fixedScale] : (0:ℝ)<fixedScale)).mpr
  change _ ≤ (microRoot q.t-rootLo29)*quadEval (Veto.lowerPoly29 pair (gridPt q.y) (microRoot q.t))*(fixedScale:ℝ)
  simpa only [microRoot,gridPt,mul_assoc,mul_comm,mul_left_comm] using he

private theorem veto_share_real29 (pair : Bool) {i : ℕ} (hi : i < (vetoTable29 pair).length) :
    let q := (vetoTable29 pair)[i]!
    scaledInt q.share ≤ vetoAmp pair*scaledInt q.gain*scaledInt q.value := by
  let q := (vetoTable29 pair)[i]!
  have h := (veto_fields29 pair hi).2.2.1
  change q.share ≤ (if pair then _ else _) at h
  cases pair
  · have H := (scaledInt_mono h)
    change scaledInt q.share ≤ scaledInt (16*q.gain*q.value/(9*fixedScale)) at H
    apply H.trans
    have hr := realNatDiv (16*q.gain*q.value) (d := 9*fixedScale) (by decide)
    change ((16*q.gain*q.value/(9*fixedScale) : ℕ):ℝ)/(fixedScale:ℝ) ≤ _
    calc
      _ ≤ ((16*q.gain*q.value:ℕ):ℝ)/(9*fixedScale:ℕ)/(fixedScale:ℝ) := div_le_div_of_nonneg_right hr (Nat.cast_nonneg _)
      _ = _ := by simp only [vetoAmp,scaledInt,fixedScale,Bool.false_eq_true,ite_false]; push_cast; ring
  · have H := (scaledInt_mono h)
    change scaledInt q.share ≤ scaledInt (64*q.gain*q.value/(27*fixedScale)) at H
    apply H.trans
    have hr := realNatDiv (64*q.gain*q.value) (d := 27*fixedScale) (by decide)
    change ((64*q.gain*q.value/(27*fixedScale) : ℕ):ℝ)/(fixedScale:ℝ) ≤ _
    calc
      _ ≤ ((64*q.gain*q.value:ℕ):ℝ)/(27*fixedScale:ℕ)/(fixedScale:ℝ) := div_le_div_of_nonneg_right hr (Nat.cast_nonneg _)
      _ = _ := by simp only [vetoAmp,scaledInt,fixedScale,ite_true]; push_cast; ring

private theorem veto_share29 (pair : Bool) {i : ℕ} (hi : i < (vetoTable29 pair).length) :
    let q := (vetoTable29 pair)[i]!
    ENNReal.ofReal (scaledInt q.share) ≤
      ENNReal.ofReal (vetoAmp pair*scaledInt q.gain)*rowMass29 pair (gridPt q.y) := by
  have h := ENNReal.ofReal_le_ofReal (veto_share_real29 pair hi)
  rw [ENNReal.ofReal_mul (mul_nonneg (vetoAmp_nonnegative _) (scaledInt_nonneg _))] at h
  exact h.trans (mul_le_mul_right (veto_value29 pair hi) _)

private def lineField29 (pair : Bool) (a z : ℝ) := by
  classical
  exact if inWindow29 a z then ENNReal.ofReal (vetoAmp pair*markTail pair (markPotential29 pair a z))*rowWeight29 z a else 0

private def lineMass29 (pair : Bool) := ∫⁻ a, ∫⁻ z, lineField29 pair a z

private theorem lineField29_measurable (pair : Bool) : Measurable (fun p : ℝ × ℝ ↦ lineField29 pair p.2 p.1) := by
  classical
  have ht : Measurable (markTail pair) := by
    cases pair
    · change Measurable (fun x ↦ cumulative (4/3) x-1-(4/3)*Real.log x)
      exact ((cumulative_continuous _).measurable.sub measurable_const).sub (measurable_const.mul Real.measurable_log)
    · change Measurable (fun x : ℝ ↦ Real.log (max 1 x))
      fun_prop
  exact Measurable.ite inWindow29_measurable
    ((measurable_const.mul (ht.comp (markPotential29_measurable pair))).ennreal_ofReal.mul rowWeight29_measurable) measurable_const

private theorem mark_high_one29 {a z : ℝ} (h : inWindow29 a z) : 1 ≤ markPotential29 false a z := by
  have hz := (by norm_num [rootLo29] : (0:ℝ) < rootLo29^3).trans_le h.1
  have hhalf := h.2.1
  have hal := h.2.2
  change 1 ≤ (vetoLower29-z)/(vetoUpper29-a)
  have hL : vetoLower29 < vetoUpper29 := by norm_num [vetoLower29,vetoUpper29]
  apply (one_le_div (by linarith : 0 < vetoUpper29-a)).mpr
  linarith

private theorem veto_envelope29 (pair : Bool) {a z : ℝ} (h : inWindow29 a z) :
    (∑ i ∈ range (vetoTable29 pair).length, if gridPt (vetoTable29 pair)[i]!.y ≤ markPotential29 pair a z
      then scaledInt (vetoTable29 pair)[i]!.gain else 0) ≤ markTail pair (markPotential29 pair a z) := by
  cases pair
  · exact high_envelope29 _ (mark_high_one29 h)
  · exact pair_envelope29 _

private def shareField29 (pair : Bool) (i : ℕ) (p : ℝ × ℝ) :=
  let q := (vetoTable29 pair)[i]!
  ENNReal.ofReal (vetoAmp pair*scaledInt q.gain)*rowMask29 pair (gridPt q.y) p.1 p.2

private theorem shareField29_measurable (pair : Bool) (i : ℕ) : Measurable (shareField29 pair i) :=
  measurable_const.mul (rowMask29_measurable _ _)

private theorem rowMask29_step (pair : Bool) (q : DustLine) {a z : ℝ} (h : inWindow29 a z) :
    ENNReal.ofReal (vetoAmp pair*scaledInt q.gain)*rowMask29 pair (gridPt q.y) z a =
      ENNReal.ofReal (vetoAmp pair*stepGain q (markPotential29 pair a z))*rowWeight29 z a := by
  by_cases hh : gridPt q.y ≤ markPotential29 pair a z
  · simp only [rowMask29,ite_eq_left (And.intro h hh),stepGain,ite_eq_left hh]
  · simp only [rowMask29,ite_eq_right (not_and_of_not_right _ hh),stepGain,ite_eq_right hh,mul_zero,zero_mul,ENNReal.ofReal_zero]

private theorem fields_below29 (pair : Bool) (a z : ℝ) :
    (∑ i ∈ range (vetoTable29 pair).length, shareField29 pair i (z,a)) ≤ lineField29 pair a z := by
  classical
  by_cases h : inWindow29 a z
  · let ls := vetoTable29 pair
    let t := markPotential29 pair a z
    have he (i : ℕ) : shareField29 pair i (z,a) = ENNReal.ofReal (vetoAmp pair*stepGain ls[i]! t)*rowWeight29 z a :=
      rowMask29_step pair ls[i]! h
    have hn (i : ℕ) (_ : i ∈ range ls.length) : 0 ≤ vetoAmp pair*stepGain ls[i]! t :=
      mul_nonneg (vetoAmp_nonnegative pair) (stepGain_nonnegative _ _)
    change (∑ i ∈ range ls.length, shareField29 pair i (z,a)) ≤ _
    rw [Finset.sum_congr rfl (fun i _ ↦ he i),← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg hn,← Finset.mul_sum]
    change _ ≤ (if inWindow29 a z then _ else 0)
    rw [ite_eq_left h]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (veto_envelope29 pair h) (vetoAmp_nonnegative pair))) _
  · have hz (i : ℕ) : shareField29 pair i (z,a) = 0 := by
      simp only [shareField29,rowMask29,ite_eq_right (not_and_of_not_left _ h),mul_zero]
    simp only [hz,Finset.sum_const_zero,lineField29,ite_eq_right h,le_refl]

private theorem veto_rows_integral29 (pair : Bool) :
    ENNReal.ofReal (scaledInt (gridShare (vetoTable29 pair))) ≤ lineMass29 pair := by
  classical
  let ν := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let s := range (vetoTable29 pair).length
  have hr (i : ℕ) (hi : i ∈ s) : ENNReal.ofReal (scaledInt (vetoTable29 pair)[i]!.share) ≤
      ∫⁻ p, shareField29 pair i p ∂ν := by
    let q := (vetoTable29 pair)[i]!
    have hv := veto_share29 pair (Finset.mem_range.mp hi)
    have hm := lintegral_prod (fun p : ℝ × ℝ ↦ rowMask29 pair (gridPt q.y) p.1 p.2)
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (rowMask29_measurable _ _).aemeasurable
    change ENNReal.ofReal (scaledInt q.share) ≤ ∫⁻ p, ENNReal.ofReal (vetoAmp pair*scaledInt q.gain)*rowMask29 pair (gridPt q.y) p.1 p.2 ∂ν
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hm]
    exact hv
  rw [gridShare_ofReal]
  calc
    _ ≤ ∑ i ∈ s, ∫⁻ p, shareField29 pair i p ∂ν := Finset.sum_le_sum hr
    _ = ∫⁻ p, ∑ i ∈ s, shareField29 pair i p ∂ν := (lintegral_finsetSum s (fun i _ ↦ shareField29_measurable pair i)).symm
    _ ≤ ∫⁻ p, lineField29 pair p.2 p.1 ∂ν := lintegral_mono (fun p ↦ fields_below29 pair p.2 p.1)
    _ = _ := lintegral_prod_symm _ (lineField29_measurable pair).aemeasurable

private theorem total_grid_integral29 :
    ENNReal.ofReal (scaledInt (gridShare Veto.highTable29+gridShare Veto.pairTable29)) ≤ lineMass29 false+lineMass29 true := by
  rw [scaledInt_add,ENNReal.ofReal_add (scaledInt_nonneg _) (scaledInt_nonneg _)]
  exact add_le_add (veto_rows_integral29 false) (veto_rows_integral29 true)

private def combinedTail29 (a z : ℝ) :=
  mediumTail (4/3) ((vetoLower29-z)/(vetoUpper29-a))+(4/3)*Real.log (max 1 (a/(1-2*a-z)))

private def combinedField29 (a z : ℝ) := by
  classical
  exact if inWindow29 a z then ENNReal.ofReal ((4/3)^2*combinedTail29 a z)*rowWeight29 z a else 0

private theorem lineField29_add (a z : ℝ) : lineField29 false a z+lineField29 true a z = combinedField29 a z := by
  by_cases h : inWindow29 a z
  · have hh := mediumTail_nonneg (by norm_num : (0:ℝ) ≤ 4/3) (mark_high_one29 h)
    have hp := Real.log_nonneg (le_max_left (1:ℝ) (a/(1-2*a-z)))
    change 0 ≤ mediumTail (4/3) ((vetoLower29-z)/(vetoUpper29-a)) at hh
    simp only [lineField29,combinedField29,ite_eq_left h,vetoAmp,markTail,markPotential29,Bool.false_eq_true,ite_false,ite_true,
      ← add_mul,← ENNReal.ofReal_add (mul_nonneg (by norm_num : (0:ℝ) ≤ 16/9) hh)
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 64/27) hp)]
    congr 2
    dsimp [combinedTail29]
    ring
  · simp only [lineField29,combinedField29,ite_eq_right h,add_zero]

private theorem combined_numeric29 :
    ENNReal.ofReal (8973690/100000000) ≤ ∫⁻ a, ∫⁻ z, combinedField29 a z := by
  have hh := total_grid_integral29
  have hnum : gridShare Veto.highTable29+gridShare Veto.pairTable29 = 8973690 := by
    have h := Veto.total_grid_share29
    omega
  rw [hnum] at hh
  have hc : scaledInt 8973690 = 8973690/100000000 := by norm_num [scaledInt,fixedScale]
  rw [hc] at hh
  apply hh.trans_eq
  dsimp only [lineMass29]
  have hm (pair : Bool) : Measurable (fun p : ℝ × ℝ ↦ lineField29 pair p.1 p.2) :=
    (lineField29_measurable pair).comp measurable_swap
  rw [← lintegral_add_left (hm false).lintegral_prod_right']
  apply lintegral_congr
  intro a
  rw [← lintegral_add_left ((hm false).of_uncurry_left)]
  exact lintegral_congr (fun z ↦ lineField29_add a z)

private theorem mixture_kernel_lower29 (s : ℕ) {c a z : ℝ} (hc : 0 < c) (he : c ≤ 1/1426) (h : inWindow29 a z) :
    ENNReal.ofReal (normalScale c/2*dust29 z) *
      (∑' j, listTerm j (mediumJump (vetoUpper29-a) a (ENNReal.ofReal (4/3))) (1-a-z)) ≤
      rawMixture s c vetoLower29 vetoUpper29 a z (ENNReal.ofReal (4/3)) := by
  have hz := (by norm_num [rootLo29] : (0:ℝ) < rootLo29^3).trans_le h.1
  have hL : z < vetoLower29-a := by linarith [h.2.2]
  have hd : z ≤ vetoUpper29-a := by dsimp [vetoLower29,vetoUpper29] at hL ⊢; linarith
  have he' : 3/1426 ≤ z := (by norm_num [rootLo29] : (3/1426:ℝ) ≤ rootLo29^3).trans h.1
  have hp (j : ℕ) : ENNReal.ofReal (normalScale c/2*dust29 z) ≤
      ∑' i, if Odd (i+1+(j+1+s)) then listTerm i (smallJump c (vetoUpper29-a) (ENNReal.ofReal (4/3))) z else 0 := by
    simp_rw [smallJump_at _ hd,parity_list _ hc (by norm_num : (0:ℝ) ≤ 4/3) hz]
    apply ENNReal.ofReal_le_ofReal
    linarith [parity_dust_lower29 (j+1+s) hc he he']
  rw [rawMixture,rearranged_gate s hz hL,← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro j
  dsimp only
  rw [mul_comm (ENNReal.ofReal _)]
  exact mul_le_mul_right (hp j) _

private theorem inWindow29_geometry {a z : ℝ} (h : inWindow29 a z) :
    0 < a ∧ 0 < vetoUpper29-a ∧ vetoUpper29-a ≤ a ∧ a+(vetoUpper29-a) ≤ 1-a-z ∧
      1-a-z < a+2*(vetoUpper29-a) ∧ 0 < 1-a-z := by
  have hz := (by norm_num [rootLo29] : (0:ℝ) < rootLo29^3).trans_le h.1
  have hl := h.2.2
  have hh := h.2.1
  dsimp [vetoLower29,vetoUpper29] at hl hh ⊢
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

private theorem marked_pointwise29 (s : ℕ) {c a z : ℝ} (hc : 0 < c) (he : c ≤ 1/1426) :
    ENNReal.ofReal (normalScale c/2)*combinedField29 a z ≤
      ENNReal.ofReal a⁻¹*(ENNReal.ofReal (4/3)*rawMixture s c vetoLower29 vetoUpper29 a z (ENNReal.ofReal (4/3))) := by
  by_cases h : inWindow29 a z
  · obtain ⟨ha,hd,hda,hy,hcap,hy'⟩ := inWindow29_geometry h
    have H := all_medium_lower hd hda (by norm_num : (0:ℝ) ≤ 4/3) hy hcap
    have h1 : (1-a-z)/(vetoUpper29-a)-1 = (vetoLower29-z)/(vetoUpper29-a) := by
      field_simp [hd.ne']
      norm_num [vetoLower29,vetoUpper29]
      ring
    have h2 : 1-a-z-a = 1-2*a-z := by ring
    rw [h1,h2] at H
    change ENNReal.ofReal ((4/3)/(1-a-z)*combinedTail29 a z) ≤ _ at H
    have hp := (mul_le_mul_right H (ENNReal.ofReal (normalScale c/2*dust29 z))).trans (mixture_kernel_lower29 s hc he h)
    apply le_trans _ (mul_le_mul_right (mul_le_mul_right hp (ENNReal.ofReal (4/3))) (ENNReal.ofReal a⁻¹))
    have hscale := normalScale_floor29 hc he
    have hH := mediumTail_nonneg (by norm_num : (0:ℝ) ≤ 4/3) (mark_high_one29 h)
    have hlog := Real.log_nonneg (le_max_left (1:ℝ) (a/(1-2*a-z)))
    have htail : 0 ≤ combinedTail29 a z := by
      change 0 ≤ mediumTail (4/3) ((vetoLower29-z)/(vetoUpper29-a)) at hH
      dsimp [combinedTail29]
      linarith
    have hz := dust29_nonnegative_above h.1
    have hf : 0 ≤ normalScale c/2 := by linarith
    have hden : 1-z-a = 1-a-z := by ring
    simp only [combinedField29,ite_eq_left h,rowWeight29,hden,← ENNReal.ofReal_mul hz,
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num : 0 ≤ (4/3:ℝ)^2) htail),← ENNReal.ofReal_mul hf,
      ← ENNReal.ofReal_mul (mul_nonneg hf hz),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4/3),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · simp only [combinedField29,ite_eq_right h,mul_zero,zero_le]

private theorem combined_support_outer29 :
    Function.support (fun a ↦ ∫⁻ z, combinedField29 a z) ⊆ Ioo (vetoUpper29/2) vetoLower29 := by
  intro a ha
  by_contra hn
  have hzero (z : ℝ) : combinedField29 a z = 0 := by
    have hh : ¬ inWindow29 a z := by
      intro h
      have hz := (by norm_num [rootLo29] : (0:ℝ) < rootLo29^3).trans_le h.1
      exact hn ⟨h.2.1,by linarith [h.2.2]⟩
    simp only [combinedField29,ite_eq_right hh]
  exact ha (by simp only [hzero,lintegral_zero])

private theorem marked_rejection29 (s : ℕ) {c : ℝ} (hc : 0 < c) (he : c ≤ 1/1426) :
    ENNReal.ofReal (normalScale c/2*(8973690/100000000)) ≤
      ∫⁻ a in Ioo (vetoUpper29/2) vetoLower29, ENNReal.ofReal a⁻¹*
        (ENNReal.ofReal (4/3)*shortResidual s c 1 vetoLower29 vetoUpper29 (ENNReal.ofReal (4/3)) a) := by
  have hscale := normalScale_floor29 hc he
  have hs : 0 ≤ normalScale c/2 := by linarith
  rw [ENNReal.ofReal_mul hs]
  apply (mul_le_mul_right combined_numeric29 (ENNReal.ofReal (normalScale c/2))).trans
  rw [← setLIntegral_eq_of_support_subset combined_support_outer29,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro a ha
  have hca : c ≤ vetoUpper29-a := by
    have hv := ha.2
    dsimp [vetoLower29,vetoUpper29] at hv ⊢
    linarith
  have hda : vetoUpper29-a < a := by linarith [ha.1]
  have hh := lintegral_mono (μ := (volume : Measure ℝ)) (fun z ↦ marked_pointwise29 s (a := a) (z := z) hc he)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hh
  exact hh.trans (mul_le_mul_right (mul_le_mul_right (rawMixture_mass s _ hca hda) _) _)

private theorem first_reflected29 :
    (∫ a in (1-rootHi29^3)..(1-rootLo29^3), dust29 (1-a)/a) = ∫ z in rootLo29^3..rootHi29^3, dust29 z/(1-z) := by
  have h := intervalIntegral.integral_comp_sub_left (a := 1-rootHi29^3) (b := 1-rootLo29^3) (fun z : ℝ ↦ dust29 z/(1-z)) 1
  simpa only [sub_sub_cancel] using h

private theorem first_rejection29 (m : ℕ) {c : ℝ} (hc : 0 < c) (he : c ≤ 1/1426) :
    ENNReal.ofReal ((normalScale c/2)*(56417943/100000000)) ≤
      ∫⁻ a in Ioo vetoUpper29 1, ENNReal.ofReal a⁻¹ * (ENNReal.ofReal (4/3)*ENNReal.ofReal (parityPoint m c (4/3) (1-a))) := by
  let B := 1-rootHi29^3
  let T := 1-rootLo29^3
  let S := normalScale c/2
  have hscale := normalScale_floor29 hc he
  have hs : 0 ≤ S := by dsimp [S]; linarith
  have hu : vetoUpper29 ≤ B := by norm_num [B,rootHi29,vetoUpper29]
  have hBT : B ≤ T := by norm_num [B,T,rootHi29,rootLo29]
  have hT : T < 1 := by norm_num [T,rootLo29]
  have hb : 0 < B := by norm_num [B,rootHi29]
  have hap {a : ℝ} (ha : a ∈ Icc B T) : 0 < a ∧ rootLo29^3 ≤ 1-a := ⟨hb.trans_le ha.1,by have h := ha.2; change a ≤ 1-rootLo29^3 at h; linarith⟩
  let f := fun a ↦ S*(4/3)*(dust29 (1-a)/a)
  have hcont : ContinuousOn f (Icc B T) := by
    intro a ha
    have hp := hap ha
    have hz := (by norm_num [rootLo29] : (0:ℝ) < rootLo29^3).trans_le hp.2
    exact (continuousAt_const.mul (((dust29_continuous hz.ne').comp (continuousAt_const.sub continuousAt_id)).div continuousAt_id hp.1.ne')).continuousWithinAt
  have hnn (a : ℝ) (ha : a ∈ Icc B T) : 0 ≤ f a :=
    mul_nonneg (mul_nonneg hs (by norm_num)) (div_nonneg (dust29_nonnegative_above (hap ha).2) (hap ha).1.le)
  have hlow : S*(56417943/100000000) ≤ ∫ a in B..T, f a := by
    dsimp only [f,B,T]
    rw [intervalIntegral.integral_const_mul,first_reflected29,mul_assoc]
    exact mul_le_mul_of_nonneg_left first_exclusion_integral29 hs
  apply (ENNReal.ofReal_le_ofReal hlow).trans
  rw [ofReal_interval_positive hBT hcont hnn]
  have hsub : Ioo B T ⊆ Ioo vetoUpper29 1 := fun _ ha ↦ ⟨hu.trans_lt ha.1,ha.2.trans hT⟩
  apply (setLIntegral_mono' measurableSet_Ioo (g := fun a : ℝ ↦ ENNReal.ofReal a⁻¹ *
    (ENNReal.ofReal (4/3)*ENNReal.ofReal (parityPoint m c (4/3) (1-a)))) (fun a ha ↦ ?_)).trans
    (lintegral_mono_set hsub)
  have hh := hap (Ioo_subset_Icc_self ha)
  have hp := parity_dust_lower29 m hc he ((by norm_num [rootLo29] : (3/1426:ℝ) ≤ rootLo29^3).trans hh.2)
  have hk : S*dust29 (1-a) ≤ parityPoint m c (4/3) (1-a) := by dsimp [S]; linarith
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4/3),← ENNReal.ofReal_mul (inv_nonneg.mpr hh.1.le)]
  apply ENNReal.ofReal_le_ofReal
  calc
    f a = (a⁻¹*(4/3))*(S*dust29 (1-a)) := by dsimp [f]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (mul_nonneg (inv_nonneg.mpr hh.1.le) (by norm_num))
    _ = _ := by ring

theorem eventUnit29 (m : ℕ) {c : ℝ} (hc : 0 < c) (he : c ≤ 1/1426) :
    eventSum m c 1 vetoLower29 vetoUpper29 (4/3) ≤
      ENNReal.ofReal ((HardFloor.normalScale c/2)*(3468/10000)) := by
  let S := normalScale c/2
  let E := eventSum m c 1 vetoLower29 vetoUpper29 (4/3)
  have hscale := normalScale_floor29 hc he
  have hs : 0 ≤ S := by dsimp [S]; linarith
  have hb := marked_budget m (c := c) (R := 1) (b := (4/3:ℝ)) (L := vetoLower29) (U := vetoUpper29)
    hc (by norm_num) (by norm_num) (by norm_num [vetoLower29,vetoUpper29]) (by norm_num [vetoLower29,vetoUpper29])
  rw [high_budget_integral m hc (by norm_num [vetoUpper29]) (he.trans (by norm_num [vetoUpper29])) (by norm_num),
    short_budget_integral m (by norm_num [vetoUpper29]) (by norm_num [vetoLower29,vetoUpper29]) (he.trans (by norm_num [vetoUpper29]))] at hb
  have hbelow := (add_le_add_right (add_le_add (first_rejection29 (m+1) hc he) (marked_rejection29 (m+1) hc he)) E).trans hb
  have hup := parity_unit_upper29 m hc he
  have hrat : (1000603/1000000:ℝ) ≤ 3468/10000+56417943/100000000+8973690/100000000 := by norm_num
  have hcap := mul_le_mul_of_nonneg_left hrat hs
  have hsum : parityPoint m c (4/3) 1 ≤ S*(3468/10000)+(S*(56417943/100000000)+S*(8973690/100000000)) := by
    dsimp [S] at hcap ⊢
    linarith
  have hfin := hbelow.trans (ENNReal.ofReal_le_ofReal hsum)
  rw [ENNReal.ofReal_add (mul_nonneg hs (by norm_num)) (add_nonneg (mul_nonneg hs (by norm_num)) (mul_nonneg hs (by norm_num))),
    ← ENNReal.ofReal_add (mul_nonneg hs (by norm_num)) (mul_nonneg hs (by norm_num))] at hfin
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hfin

def width29 (R : ℝ) := 15*Fit.eps+(1-R)/2

def eventBound29 (c R : ℝ) := (normalizer (4/3)*(3468/10000)/2)*principal (4/3) c R

def spectrumConstant29 : ℝ :=
  Fit.eps^(1/12:ℝ)*normalizer (3/4)*
    Real.sqrt (normalizer (4/3)*(3468/10000)/2)*(2/(4993/5000:ℝ))^(1/4:ℝ)

def weightBound29 (s : ℝ) (F : ℝ → ℝ) : ℝ :=
  spectrumConstant29*s^(-(17/12):ℝ)*Fit.spectralSize s F

theorem spectrumConstant29_pos : 0 < spectrumConstant29 := by
  unfold spectrumConstant29 Fit.eps
  exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (normalizer_pos (by norm_num))) (Real.sqrt_pos.mpr
      (div_pos (mul_pos (normalizer_pos (by norm_num)) (by norm_num)) (by norm_num))))
    (Real.rpow_pos_of_pos (by norm_num) _)

theorem eventBound29_nonneg {c R : ℝ} (hc : 0 < c) (hR : 0 < R) : 0 ≤ eventBound29 c R := by
  have h := (normalizer_pos (by norm_num : (0:ℝ) < 4/3)).le
  have h' := (principal_pos (a := 4/3) hc hR).le
  unfold eventBound29
  positivity

theorem weightBound29_nonneg {s : ℝ} (hs : 0 < s) (F : ℝ → ℝ) : 0 ≤ weightBound29 s F :=
  mul_nonneg (mul_nonneg spectrumConstant29_pos.le (Real.rpow_nonneg hs.le _)) (Fit.spectralSize_nonneg _ _)

private theorem normalScale_dilate29 {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    R⁻¹*((normalScale (c/R)/2)*(3468/10000)) = eventBound29 c R := by
  have hp : (c/R)^(-(4/3):ℝ) = c^(-(4/3):ℝ)*R^(4/3:ℝ) := by
    rw [Real.div_rpow hc.le hR.le,Real.rpow_neg hR.le,div_inv_eq_mul]
  rw [eventBound29,normalScale,hp,principal,Real.rpow_sub_one hR.ne']
  ring

theorem fit_event_estimate29 (m : ℕ) {c R : ℝ} (hc : 0 < c) (hcut : c ≤ 7/10000)
    (hR0 : 4993/5000 ≤ R) (_hR1 : R ≤ 1) :
    eventSum m c R (R/2-width29 R) (R/2+width29 R) (4/3) ≤ ENNReal.ofReal (eventBound29 c R) := by
  have hr : 0 < R := by linarith
  have hc' := div_pos hc hr
  have he : c/R ≤ 1/1426 := (div_le_iff₀ hr).mpr (by linarith)
  have hw : width29 R ≤ 37/10000 := by unfold width29 Fit.eps; linarith
  have hw' : width29 R ≤ (371/100000)*R := by linarith
  have hl : vetoLower29 ≤ (R/2-width29 R)/R := by apply (le_div_iff₀ hr).mpr; dsimp [vetoLower29]; linarith
  have hu : (R/2+width29 R)/R ≤ vetoUpper29 := by apply (div_le_iff₀ hr).mpr; dsimp [vetoUpper29]; linarith
  have H := (eventWindow_mono m (c/R) 1 (4/3) hl hu).trans (eventUnit29 m hc' he)
  have dh := eventSum_dilate m hr 1 c (R/2-width29 R) (R/2+width29 R) (4/3)
  rw [mul_one] at dh
  rw [dh,← normalScale_dilate29 hc hr,ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
  exact mul_le_mul_right H _

private theorem sqrt_eventBound29 {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    Real.sqrt (eventBound29 c R) =
      Real.sqrt (normalizer (4/3)*(3468/10000)/2)*c^(-(2/3):ℝ)*R^(1/6:ℝ) := by
  unfold eventBound29 principal
  have hn := (normalizer_pos (by norm_num : (0:ℝ) < 4/3)).le
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity)]
  have h (x : ℝ) (hx : 0 ≤ x) (p : ℝ) : Real.sqrt (x^p) = x^(p*(1/2:ℝ)) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hx]
  rw [h c hc.le,h R hR.le]
  norm_num
  ring

private theorem scale_constants29 {R s X : ℝ} (hr : 4993/5000 ≤ R) (hR : R ≤ 1) (hs : 0 < s) (hX : 0 ≤ X) :
    Real.sqrt (eventBound29 (Fit.eps*s) R)*Real.sqrt (coreConstant (3/4) (Fit.eps*s) (R/2)*(Fit.eps^3*X^2)) ≤
      spectrumConstant29*s^(-(17/12):ℝ)*X := by
  have pr : 0 < R := by linarith
  have pc := mul_pos Fit.eps_pos hs
  have he := Real.rpow_le_one pr.le hR (by norm_num : (0:ℝ) ≤ 1/6)
  have hg : (R/2)^(-(1/4):ℝ) ≤ (2/(4993/5000:ℝ))^(1/4:ℝ) := by
    rw [Real.rpow_neg (half_pos pr).le,← Real.inv_rpow (half_pos pr).le,show (R/2)⁻¹ = 2/R by field_simp]
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr) (by norm_num)
  rw [sqrt_eventBound29 pc pr,Fit.sqrt_energy pc pr hX]
  let D := Real.sqrt (normalizer (4/3)*(3468/10000)/2)*normalizer (3/4)
  let Y := (Fit.eps*s)^(-(2/3):ℝ)*(Fit.eps*s)^(-(3/4):ℝ)*Fit.eps^(3/2:ℝ)
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (normalizer_pos (by norm_num)).le
  have hY : 0 ≤ Y := by rw [show Y = _ from Fit.scale_collapse hs]; exact mul_nonneg (Real.rpow_nonneg Fit.eps_pos.le _) (Real.rpow_nonneg hs.le _)
  calc
    _ = D*Y*(R^(1/6:ℝ)*(R/2)^(-(1/4):ℝ))*X := by dsimp only [D,Y]; ring
    _ ≤ D*Y*(1*(2/(4993/5000:ℝ))^(1/4:ℝ))*X := by
      apply mul_le_mul_of_nonneg_right _ hX
      exact mul_le_mul_of_nonneg_left (mul_le_mul he hg (Real.rpow_nonneg (half_pos pr).le _) zero_le_one) (mul_nonneg hD hY)
    _ = _ := by dsimp only [D,Y,spectrumConstant29]; rw [Fit.scale_collapse hs]; ring

theorem floor_from_event29 :
    ∀ (m : ℕ) (R s : ℝ) (F : ℝ → ℝ),
      4993/5000 ≤ R → R ≤ 1 → 0 < s → s ≤ 7/2 →
      intervalTest (Fit.physical F) (R/2-width29 R) (R/2+width29 R) →
      reflects m R (Fit.physical F) →
      floorTotal (Fit.eps*s) R (Fit.physical F) ≤ ENNReal.ofReal (weightBound29 s F) := by
  intro m R s F hr hR hs hs' hf href
  have hc := mul_pos Fit.eps_pos hs
  have hc7 : Fit.eps*s ≤ 7/10000 := by
    have he := mul_le_mul_of_nonneg_left hs' Fit.eps_pos.le
    norm_num [Fit.eps] at he ⊢
    linarith
  have hc1 : Fit.eps*s ≤ 1/1000 := by linarith
  have hr499 : 499/500 ≤ R := by linarith
  have hw : width29 R ≤ Fit.width R := by unfold width29 Fit.width Fit.eps; linarith
  have hf_wide : intervalTest (Fit.physical F) (R/2-Fit.width R) (R/2+Fit.width R) :=
    ⟨hf.field, hf.support.trans (Icc_subset_Icc (by linarith) (by linarith))⟩
  have hgeo := fit_event_estimate29 m hc hc7 hr hR
  have henergy := Fit.squareMass_budget hc hc1 hr499 hR hf_wide
  have h := floorTotal_cauchy m (c := Fit.eps*s) (s := 4/3) (a := 3/4) (by norm_num) (by norm_num)
    (by norm_num) hf.field.1 href hf.support
  apply h.trans
  have leRoot {x y : ℝ≥0∞} (hxy : x ≤ y) : root x ≤ root y :=
    ENNReal.rpow_le_rpow hxy (by norm_num)
  apply (mul_le_mul' (leRoot hgeo) (leRoot henergy)).trans
  rw [Fit.spectrum_physical hs]
  have pr : 0 < R := by linarith
  rw [Fit.root_ofReal (eventBound29_nonneg hc pr),
    Fit.root_ofReal (mul_nonneg (coreConstant_pos (by norm_num) hc (half_pos pr)).le (mul_nonneg
      (pow_nonneg Fit.eps_pos.le _) (sq_nonneg _))),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (scale_constants29 hr hR hs (Fit.spectralSize_nonneg _ _))

end WideSpline29

end
end
