import Conjectures.TriangleLogSaving.Am38.Kernel
import Conjectures.TriangleLogSaving.Am38.MainTerm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Goldbach.GmSmoothedExplicitFormula

noncomputable section
namespace GramSum
open Complex Filter MeasureTheory
open scoped Topology

variable {y T t x : ℝ}

def integrand (y T : ℝ) (z : ℂ) := (-logDeriv riemannZeta z)*CW y T z

def verticalInt (y T x l r : ℝ) := ∫ t in l..r, integrand y T (pt x t)

def horizontalInt (y T t : ℝ) := ∫ x in (-(3/2):ℝ)..(5/4), integrand y T (pt x t)

def dY (y : ℝ) := 2*Real.pi*y
def rightC (y : ℝ) := (3/dY y)^(3/4:ℝ)
def leftC (y : ℝ) := (2*dY y)^2
def wC := (5*Real.pi)^4
def htBig (y T : ℝ) := 200 ≤ T ∧ 2*dY y ≤ T
def htime (T t : ℝ) := t ∈ Set.Icc (T-1) (2*T+1)
def hsig (x : ℝ) := x ∈ Set.Icc (-(3/2):ℝ) (5/4)

lemma dYp (hy : 0 < y) : 0 < dY y := by unfold dY; positivity
lemma rc_nn (hy : 0 < y) : 0 ≤ rightC y := Real.rpow_nonneg (by positivity [dYp hy]) _
lemma lc_nn (y : ℝ) : 0 ≤ leftC y := sq_nonneg _
lemma ht_pos (hb : htBig y T) : 0 < T := by linarith [hb.1]
lemma htime_low (hb : htBig y T) (ht : htime T t) : T/2 ≤ t := by linarith [hb.1,ht.1]
lemma htime_high (hb : htBig y T) (ht : htime T t) : t ≤ 3*T := by linarith [hb.1,ht.2]
lemma htime_96 (hb : htBig y T) (ht : htime T t) : 96 ≤ t := by linarith [hb.1,ht.1]
lemma htime_pos (hb : htBig y T) (ht : htime T t) : 0 < t := by linarith [htime_96 hb ht]
lemma gr (hb : htBig y T) (ht : htime T t) : 192/t ≤ 2 :=
  (div_le_iff₀ (htime_pos hb ht)).mpr (by linarith [htime_96 hb ht])

lemma amp_gen (hy : 0 < y) (hb : htBig y T) (ht : htime T t) (hx : hsig x) :
    modelAmp x y t ≤ rightC y * T^(3/4:ℝ) := by
  have hd := dYp hy
  have hbase : 1 ≤ t/dY y := (le_div_iff₀ hd).mpr (by linarith [hb.2,htime_low hb ht])
  change (t/dY y)^(x-1/2) ≤ _
  calc
    _ ≤ (t/dY y)^(3/4:ℝ) := Real.rpow_le_rpow_of_exponent_le hbase (by linarith [hx.2])
    _ ≤ ((3/dY y)*T)^(3/4:ℝ) := by
      apply Real.rpow_le_rpow (by positivity [htime_pos hb ht,hd]) _ (by norm_num)
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by simpa only [mul_comm T] using htime_high hb ht) hd.le
    _ = _ := Real.mul_rpow (by positivity [hd]) (ht_pos hb).le

lemma amp_left (hy : 0 < y) (hb : htBig y T) (ht : htime T t) :
    modelAmp (-(3/2)) y t ≤ leftC y/T^2 := by
  have hd := dYp hy
  have hT := ht_pos hb
  have hp := htime_pos hb ht
  change (t/dY y)^(-(3/2:ℝ)-1/2) ≤ _
  rw [show -(3/2:ℝ)-1/2= -((2:ℕ):ℝ) by norm_num,Real.rpow_neg (by positivity),
    Real.rpow_natCast,div_pow,inv_div]
  have hl : dY y/t ≤ (2*dY y)/T := by
    apply (div_le_div_iff₀ hp hT).mpr
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr (htime_low hb ht))]
  rw [← div_pow]
  simpa only [leftC,div_pow] using pow_le_pow_left₀ (show 0 ≤ dY y/t by positivity) hl 2

lemma multiplier_bd (hy : 0 < y) (hb : htBig y T) (ht : htime T t) (hx : hsig x) :
    ‖multiplier y (pt x t)‖ ≤ 3*modelAmp x y t := by
  have ha : 0 ≤ modelAmp x y t := Real.rpow_nonneg (by positivity [htime_pos hb ht]) _
  have he := norm_le_norm_sub_add (multiplier y (pt x t)) (model x y t)
  rw [model_norm hy (htime_pos hb ht)] at he
  have hh := model_err (htime_96 hb ht) hy hx
  linarith [mul_le_mul_of_nonneg_left (gr hb ht) ha]

lemma near_sin (hb : htBig y T) (hx : hsig x)
    (ht : |t-T| ≤ 1 ∨ |t-2*T| ≤ 1) :
    ‖sinWin T (pt x t)‖ ≤ wC/T^4 := by
  have hT := ht_pos hb
  let u := Real.pi*(t/T-1)
  let d : ℂ := I*(Real.pi*(1/2-x)/T:ℝ)
  have hd : ‖d‖ ≤ 2*Real.pi/T := by
    unfold d
    rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_div,abs_mul,
      abs_of_pos hT,abs_of_pos Real.pi_pos]
    apply div_le_div_of_nonneg_right _ hT.le
    have hh : |1/2-x| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1,hx.2],by linarith [hx.1,hx.2]⟩
    linarith [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
  have hd1 : ‖d‖ ≤ 1 := hd.trans ((div_le_one hT).mpr (by linarith [hb.1,Real.pi_le_four]))
  have hu : ‖sin (u:ℂ)‖ ≤ Real.pi/T := by
    rw [← ofReal_sin,Complex.norm_real,Real.norm_eq_abs]
    rcases ht with ht|ht
    · refine Real.abs_sin_le_abs.trans ?_
      rw [show u=Real.pi*(t-T)/T by unfold u; field_simp,abs_div,abs_mul,
        abs_of_pos hT,abs_of_pos Real.pi_pos]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right Real.pi_pos.le ht) hT.le
    · have he : u = Real.pi*(t-2*T)/T + Real.pi := by unfold u; field_simp; ring
      rw [he,Real.sin_add_pi,abs_neg]
      refine Real.abs_sin_le_abs.trans ?_
      rw [abs_div,abs_mul,abs_of_pos hT,abs_of_pos Real.pi_pos]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right Real.pi_pos.le ht) hT.le
  have hnorm := norm_le_norm_sub_add (sin ((u:ℂ)+d)) (sin (u:ℂ))
  have h1 := waveL u hd1
  have hr : 2*Real.pi/T = 2*(Real.pi/T) := by ring
  rw [hr] at hd
  have h : ‖sin ((u:ℂ)+d)‖ ≤ 5*Real.pi/T := by
    rw [show 5*Real.pi/T=5*(Real.pi/T) by ring]
    linarith only [hnorm,h1,hd,hu]
  rw [sinWin,swArg_eq hT,norm_pow,wC,← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 4

end GramSum
end

noncomputable section
namespace GramSum
open Complex MeasureTheory Filter
open scoped Topology

variable {y T t l r x C : ℝ}

def rcPow (y T : ℝ) := rightC y * T^(3/4:ℝ)

lemma rcPow_nn (hy : 0 < y) (hb : htBig y T) : 0 ≤ rcPow y T :=
  mul_nonneg (rc_nn hy) (Real.rpow_nonneg (ht_pos hb).le _)

lemma rcPow_le (hy : 0 < y) (hb : htBig y T) : rcPow y T ≤ rightC y*T := by
  unfold rcPow
  apply mul_le_mul_of_nonneg_left _ (rc_nn hy)
  have hh : (1:ℝ) ≤ T := by linarith [hb.1]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hh (by norm_num : (3/4:ℝ)≤1)

lemma right_point_bd (hy : 0 < y) (hb : htBig y T) (ht : htime T t) :
    ‖integrand y T (pt sig t)‖ ≤ 24*Ccoeff*rcPow y T := by
  have hx : hsig sig := by constructor <;> norm_num [sig]
  have hwin := win_bd (T:=T) (t:=t) (by linarith [hb.1]) hx
  have hmul := (multiplier_bd hy hb ht hx).trans
    (mul_le_mul_of_nonneg_left (amp_gen hy hb ht hx) (by norm_num))
  rw [integrand,CW,norm_mul,norm_neg,norm_mul]
  exact ((mul_le_mul (rightLog_bound _) (mul_le_mul hmul hwin (norm_nonneg _)
      (mul_nonneg (by norm_num : (0:ℝ)≤3) (rcPow_nn hy hb))) (by positivity) Ccoeff_nn)).trans (le_of_eq (by unfold rcPow; ring))

def rightErr (y T t : ℝ) := integrand y T (pt sig t)-rightTerm y T t
def reC := 3072+160*Real.pi

lemma recip_time (hb : htBig y T) (ht : htime T t) : 192/t ≤ 384/T :=
  (div_le_div_iff₀ (htime_pos hb ht) (ht_pos hb)).mpr
    (by linarith [htime_low hb ht])

lemma right_err_pt (hy : 0 < y) (hb : htBig y T) (ht : htime T t) :
    ‖rightErr y T t‖ ≤ Ccoeff*reC*rcPow y T/T := by
  have hx : hsig sig := by constructor <;> norm_num [sig]
  have h := model_err (htime_96 hb ht) hy hx
  have ha := amp_gen hy hb ht hx
  have hw := win_bd (T:=T) (t:=t) (by linarith [hb.1]) hx
  have hn := win_err (T:=T) (t:=t) (by linarith [hb.1]) hx
  let z := pt sig t
  have he : rightErr y T t = (-logDeriv riemannZeta z)*(
        (multiplier y z-model sig y t)*sinWin T z +
        model sig y t*(sinWin T z-(w (t/T):ℂ))) := by
    unfold rightErr integrand CW rightTerm z; ring
  have hbase := rcPow_nn hy hb
  have hmp : ‖multiplier y z-model sig y t‖ ≤ rcPow y T*(384/T) :=
    h.trans (mul_le_mul ha (recip_time hb ht) (by positivity [htime_pos hb ht]) hbase)
  have hadd : ‖(multiplier y z-model sig y t)*sinWin T z +
        model sig y t*(sinWin T z-(w (t/T):ℂ))‖ ≤
        (rcPow y T*(384/T))*8+rcPow y T*(160*Real.pi/T) := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,model_norm hy (htime_pos hb ht)]
    exact add_le_add
      (mul_le_mul hmp hw (norm_nonneg _) (by positivity [ht_pos hb]))
      (mul_le_mul ha hn (norm_nonneg _) hbase)
  rw [he,norm_mul,norm_neg]
  refine (mul_le_mul (rightLog_bound _) hadd (norm_nonneg _) Ccoeff_nn).trans (le_of_eq ?_)
  unfold reC
  ring

lemma pt_left_norm (ht : 0 ≤ t) : ‖pt (-(3/2)) t‖ ≤ 3/2+t := by
  unfold pt
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_I,mul_one,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ht]
  norm_num

lemma left_pt (hy : 0 < y) (hb : htBig y T) (ht : htime T t) (hC : 0 ≤ C)
    (hh : ‖logDeriv riemannZeta (pt (-(3/2)) t)‖ ≤ C*(1+‖pt (-(3/2)) t‖)) :
    ‖integrand y T (pt (-(3/2)) t)‖ ≤ 96*C*leftC y/T := by
  have hx : hsig (-(3/2)) := by constructor <;> norm_num
  have hlog := hh.trans (mul_le_mul_of_nonneg_left (show 1+‖pt (-(3/2)) t‖ ≤ 4*T by
    linarith [pt_left_norm (htime_pos hb ht).le,htime_high hb ht,hb.1]) hC)
  have hm := (multiplier_bd hy hb ht hx).trans
    (mul_le_mul_of_nonneg_left (amp_left hy hb ht) (by norm_num))
  have hw := win_bd (T:=T) (t:=t) (by linarith [hb.1]) hx
  rw [integrand,CW,norm_mul,norm_neg,norm_mul]
  exact (mul_le_mul hlog (mul_le_mul hm hw (norm_nonneg _)
      (by positivity [lc_nn y])) (by positivity) (by positivity [ht_pos hb])).trans
    (le_of_eq (by field_simp [(ht_pos hb).ne']; ring))

lemma horizontal_pt (hy : 0 < y) (hb : htBig y T) (ht : htime T t) (hx : hsig x) (hC : 0 ≤ C)
    (hn : |t-T| ≤ 1 ∨ |t-2*T| ≤ 1)
    (hh : ‖logDeriv riemannZeta (pt x t)‖ ≤ C*(2+|t|)^2) :
    ‖integrand y T (pt x t)‖ ≤ 48*C*rightC y*wC := by
  have hT := ht_pos hb
  have hlog : ‖logDeriv riemannZeta (pt x t)‖ ≤ C*(4*T)^2 := by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hC
    rw [abs_of_pos (htime_pos hb ht)]
    exact pow_le_pow_left₀ (by positivity [htime_pos hb ht]) (by linarith [htime_high hb ht,hb.1]) 2
  have hmul := (multiplier_bd hy hb ht hx).trans
    (mul_le_mul_of_nonneg_left ((amp_gen hy hb ht hx).trans (rcPow_le hy hb)) (by norm_num))
  have hw := near_sin hb hx hn
  rw [integrand,CW,norm_mul,norm_neg,norm_mul]
  apply (mul_le_mul hlog (mul_le_mul hmul hw (norm_nonneg _)
      (by positivity [rc_nn hy])) (by positivity) (by positivity)).trans
  rw [show C*(4*T)^2*(3*(rightC y*T)*(wC/T^4))=48*C*rightC y*wC/T by
    field_simp [hT.ne']; ring]
  exact div_le_self (by unfold wC; positivity [rc_nn hy]) (by linarith [hb.1])

end GramSum
end

noncomputable section
namespace GramSum
open Complex MeasureTheory Filter
open scoped Topology

variable {y T l r t C : ℝ}

lemma right_Zeta_an (t : ℝ) :
    AnalyticAt ℂ riemannZeta (pt sig t) ∧ riemannZeta (pt sig t) ≠ 0 := by
  have hr : 1 < (pt sig t).re := by rw [pt_re,sig]; norm_num
  have hne : pt sig t ≠ 1 := by
    intro h
    rw [h,Complex.one_re] at hr
    exact (lt_irrefl _ hr)
  exact ⟨analyticOn_riemannZeta (pt sig t) hne,riemannZeta_ne_zero_of_one_le_re hr.le⟩

lemma right_cont (y T : ℝ) : ContinuousOn (fun t => integrand y T (pt sig t)) (Set.Ioi 0) := by
  intro t ht
  have hz : 0 < (pt sig t).im := by
    rw [pt_im]
    exact Set.mem_Ioi.mp ht
  obtain ⟨ha,hn⟩ := right_Zeta_an t
  have hA : AnalyticAt ℂ (integrand y T) (pt sig t) := (((ha.deriv.div ha hn).neg).mul (CW_an y T hz))
  have hpt : ContinuousAt (pt sig) t := by unfold pt; fun_prop
  exact ((hA.continuousAt.comp hpt)).continuousWithinAt

lemma right_model_cont {y : ℝ} (hy : 0 < y) (T : ℝ) :
    ContinuousOn (rightTerm y T) (Set.Ioi 0) := by
  intro t ht
  have ht0 : 0 < t := ht
  obtain ⟨ha,hn⟩ := right_Zeta_an t
  have hpt : ContinuousAt (pt sig) t := by unfold pt; fun_prop
  have hl : ContinuousAt (fun t => -logDeriv riemannZeta (pt sig t)) t :=
    (AnalyticAt.continuousAt ((ha.deriv.div ha hn).neg)).comp hpt
  have hd : (t/(2*Real.pi*y)) ≠ 0 := by positivity
  have hfrac : ContinuousAt (fun t : ℝ => t/(2*Real.pi*y)) t := by fun_prop
  have hlog : ContinuousAt (fun t : ℝ => Real.log (t/(2*Real.pi*y))) t :=
    (Real.continuousAt_log hd).comp (f:=fun v : ℝ => v/(2*Real.pi*y)) (x:=t) hfrac
  have hamp : ContinuousAt (modelAmp sig y) t := by
    unfold modelAmp
    exact (continuousAt_id.div_const _).rpow_const (Or.inl hd)
  have harg : ContinuousAt (modelArg y) t := by
    unfold modelArg
    exact ((continuousAt_id.mul hlog).sub continuousAt_id).sub continuousAt_const
  have ho' : ContinuousAt osc (modelArg y t) := by unfold osc; fun_prop
  have hm : ContinuousAt (model sig y) t :=
    ((Complex.continuous_ofReal.continuousAt.comp hamp)).mul (ho'.comp harg)
  have hw : ContinuousAt (fun t : ℝ => (w (t/T):ℂ)) t := by unfold w; fun_prop
  exact ((hl.mul hm).mul hw).continuousWithinAt

lemma integrable_of_cts_pos {f : ℝ → ℂ} (h : ContinuousOn f (Set.Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact h.mono fun _ ht => ha.trans_le ht.1

lemma right_int_err (hy : 0 < y) (hb : htBig y T)
    (hl : l ∈ Set.Icc (T-1) T) (hr : r ∈ Set.Icc (2*T) (2*T+1)) :
    ‖verticalInt y T sig l r - ∫ t in T..2*T, rightTerm y T t‖ ≤ Ccoeff*(48+reC)*rcPow y T := by
  have hT := ht_pos hb
  have hTl : T ≤ 2*T := by linarith
  have hlp : 0 < l := by linarith [hb.1,hl.1]
  have hs₁ := integrable_of_cts_pos (right_cont y T) hlp hl.2
  have hs₂ := integrable_of_cts_pos (right_cont y T) hT hTl
  have hs₃ := integrable_of_cts_pos (right_cont y T) (by linarith) hr.1
  have hs₄ := integrable_of_cts_pos (right_model_cont hy T) hT hTl
  have he : verticalInt y T sig l r - (∫ t in T..2*T, rightTerm y T t) =
       verticalInt y T sig l T + (∫ t in T..2*T, rightErr y T t) + verticalInt y T sig (2*T) r := by
    have h₁ := intervalIntegral.integral_add_adjacent_intervals hs₁ hs₂
    have h₂ := intervalIntegral.integral_add_adjacent_intervals (hs₁.trans hs₂) hs₃
    simp only [verticalInt,rightErr,intervalIntegral.integral_sub hs₂ hs₄]
    linear_combination -h₁-h₂
  have hb₁ : ‖verticalInt y T sig l T‖ ≤ 24*Ccoeff*rcPow y T := by
    unfold verticalInt
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht => by
        rw [Set.uIoc_of_le hl.2] at ht
        exact right_point_bd hy hb ⟨hl.1.trans ht.1.le,by linarith [ht.2]⟩)).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hl.2)]
    exact mul_le_of_le_one_right (by positivity [Ccoeff_nn,rcPow_nn hy hb]) (by linarith [hl.1])
  have hb₂ : ‖verticalInt y T sig (2*T) r‖ ≤ 24*Ccoeff*rcPow y T := by
    unfold verticalInt
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht => by
        rw [Set.uIoc_of_le hr.1] at ht
        exact right_point_bd hy hb ⟨by linarith [ht.1],ht.2.trans hr.2⟩)).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
    exact mul_le_of_le_one_right (by positivity [Ccoeff_nn,rcPow_nn hy hb]) (by linarith [hr.2])
  have hb₃ : ‖∫ t in T..2*T, rightErr y T t‖ ≤ Ccoeff*reC*rcPow y T := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht => by
        rw [Set.uIoc_of_le hTl] at ht
        exact right_err_pt hy hb ⟨by linarith [ht.1],by linarith [ht.2]⟩)).trans ?_
    rw [show 2*T-T=T by ring,abs_of_pos hT,div_mul_cancel₀ _ hT.ne']
  rw [he]
  linarith [norm_add_le (verticalInt y T sig l T+(∫ t in T..2*T, rightErr y T t)) (verticalInt y T sig (2*T) r),
    norm_add_le (verticalInt y T sig l T) (∫ t in T..2*T, rightErr y T t)]

lemma left_int_bd (hy : 0 < y) (hb : htBig y T)
    (hl : l ∈ Set.Icc (T-1) T) (hr : r ∈ Set.Icc (2*T) (2*T+1))
    (hC : 0 ≤ C) (hh : ∀ t : ℝ, ‖logDeriv riemannZeta (pt (-(3/2)) t)‖ ≤ C*(1+‖pt (-(3/2)) t‖)) :
    ‖verticalInt y T (-(3/2)) l r‖ ≤ 192*C*leftC y := by
  have hT := ht_pos hb
  unfold verticalInt
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t ht => by
      rw [Set.uIoc_of_le (show l ≤ r by linarith [hl.2,hr.1])] at ht
      exact left_pt hy hb ⟨hl.1.trans ht.1.le,ht.2.trans hr.2⟩ hC (hh t))).trans ?_
  rw [abs_of_nonneg (by linarith [hl.2,hr.1])]
  exact (mul_le_mul_of_nonneg_left (show r-l ≤ 2*T by linarith [hl.1,hr.2,hb.1])
    (by positivity [lc_nn y])).trans (le_of_eq (by field_simp [hT.ne']; ring))

lemma H_int_bd (hy : 0 < y) (hb : htBig y T) (ht : htime T t) (hC : 0 ≤ C)
    (hn : |t-T| ≤ 1 ∨ |t-2*T| ≤ 1)
    (hg : ∀ x, hsig x → ‖logDeriv riemannZeta (pt x t)‖ ≤ C*(2+|t|)^2) :
    ‖horizontalInt y T t‖ ≤ 144*C*rightC y*wC := by
  unfold horizontalInt
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun x hx => by
      rw [Set.uIoc_of_le (by norm_num : (-(3/2):ℝ)≤5/4)] at hx
      exact horizontal_pt hy hb ht ⟨hx.1.le,hx.2⟩ hC hn (hg x ⟨hx.1.le,hx.2⟩))).trans ?_
  rw [show |(5/4:ℝ)-(-(3/2))| = 11/4 by norm_num]
  nlinarith [show 0 ≤ C*rightC y*wC by unfold wC; positivity [rc_nn hy]]

end GramSum
end

noncomputable section
namespace GramSum
open Complex Set Finset MeasureTheory
open GoldbachR581
open scoped Topology Classical

def chi : DirichletCharacter ℂ 1 := 1

lemma chi_prim : chi.IsPrimitive := DirichletCharacter.isPrimitive_one_level_one

lemma chi_zeta : chi.LFunction = riemannZeta := DirichletCharacter.LFunction_modOne_eq

lemma pt_ver (x t : ℝ) : verticalPoint x t = pt x t := rfl

def zeroMass (s : ℝ) := analyticOrderNatAt riemannZeta (pt (1/2) s)

def Full (Γ : Finset ℝ) (a b : ℝ) := ∀ t, t ∈ Γ ↔ t ∈ Set.Ioo a b ∧ 0 < zeroMass t

def good (C t : ℝ) :=
  ∀ x ∈ Set.Icc (-(3/2):ℝ) (2:ℝ),
    dirichletOrder chi (pt x t) = 0 ∧ ‖logDeriv riemannZeta (pt x t)‖ ≤ C*(2+|t|)^2

lemma good_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 4 ≤ |k| →
      ∃ t ∈ Set.Icc k (k+1), good C t := by
  simpa only [good,pt_ver,chi_zeta] using exists_good_horizontal_edges chi_prim (-(3/2))

lemma positive_no_pole {z : ℂ} (hz : 0 < z.im) : z ≠ 1 := by
  rintro rfl
  norm_num at hz

lemma zeta_regular {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ riemannZeta z := by
  simpa only [chi_zeta] using
    (analyticAt_dirichletL_of_regular_parameter (χ:=chi) (.inl (positive_no_pole hz)))

lemma zeta_ord_finite {z : ℂ} (hz : 0 < z.im) : analyticOrderAt riemannZeta z ≠ ⊤ := by
  have hm : meromorphicOrderAt riemannZeta z ≠ ⊤ := by
    simpa only [chi_zeta] using meromorphicOrderAt_dirichletL_ne_top chi z
  rw [(zeta_regular hz).meromorphicOrderAt_eq] at hm
  intro ht
  rw [ht,ENat.map_top] at hm
  exact hm rfl

lemma moNat {z : ℂ} (hz : 0 < z.im) :
    dirichletOrder chi z = (analyticOrderNatAt riemannZeta z:ℤ) := by
  have hf := zeta_ord_finite hz
  apply WithTop.coe_injective
  calc
    (dirichletOrder chi z : WithTop ℤ) = meromorphicOrderAt riemannZeta z := by
      simpa only [chi_zeta] using dirichletOrder_spec chi z
    _ = (analyticOrderAt riemannZeta z).map ((↑) : ℕ → ℤ) := (zeta_regular hz).meromorphicOrderAt_eq
    _ = ((analyticOrderNatAt riemannZeta z:ℤ):WithTop ℤ) := by
      rw [← Nat.cast_analyticOrderNatAt hf,ENat.map_natCast]

lemma zero_iff_order {z : ℂ} (hz : 0 < z.im) :
    0 < analyticOrderNatAt riemannZeta z ↔ riemannZeta z = 0 := by
  exact ⟨fun ht => apply_eq_zero_of_analyticOrderNatAt_ne_zero ht.ne',fun ht =>
      ENat.toNat_pos ((zeta_regular hz).analyticOrderAt_ne_zero.mpr ht) (zeta_ord_finite hz)⟩

lemma zero_on_line (rh : RiemannHypothesis) {z : ℂ} (hz : 0 < z.im)
    (hzero : riemannZeta z = 0) : z.re = 1/2 := by
  apply rh z hzero _ (positive_no_pole hz)
  rintro ⟨n,hn⟩
  rw [hn] at hz
  simp at hz

def rectZeros (l r : ℝ) := dirichletRectangleSingularities chi (-(3/2)) (5/4) l r

lemma mem_rectZeros (rh : RiemannHypothesis) {l r : ℝ} (hl : 0 < l) {z : ℂ} :
    z ∈ rectZeros l r ↔ z.re=1/2 ∧ z.im ∈ Set.Icc l r ∧ 0 < zeroMass z.im := by
  have hh := mem_dirichletRectangleSingularities chi (a:=-(3/2)) (b:=5/4) (c:=l) (d:=r) (z:=z)
  change z ∈ rectZeros l r ↔ _ at hh
  rw [hh,mem_reProdIm]
  constructor
  · rintro ⟨⟨hr,hi⟩,hn⟩
    have hp := hl.trans_le hi.1
    rw [moNat hp] at hn
    have hno : analyticOrderNatAt riemannZeta z ≠ 0 := by
      intro he
      simp [he] at hn
    have ho := Nat.pos_of_ne_zero hno
    have h := zero_on_line rh hp ((zero_iff_order hp).mp ho)
    have e : pt (1/2) z.im = z := by rw [← h]; exact Complex.re_add_im z
    exact ⟨h,hi,by simpa only [zeroMass,e] using ho⟩
  · rintro ⟨hr,hi,ho⟩
    have h : pt (1/2) z.im = z := by rw [← hr]; exact Complex.re_add_im z
    have hp := hl.trans_le hi.1
    refine ⟨⟨by rw [hr]; constructor <;> norm_num,hi⟩,?_⟩
    rw [moNat hp]
    have hne : analyticOrderNatAt riemannZeta z ≠ 0 := by simpa only [zeroMass,h] using ho.ne'
    exact Int.ofNat_ne_zero.mpr hne

lemma bin_full (rh : RiemannHypothesis) {l r : ℝ} (hl : 0 < l)
    {C : ℝ} (hlG : good C l) (hrG : good C r) :
    Full ((rectZeros l r).image Complex.im) l r := by
  intro s
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hre,hi,hh⟩ := (mem_rectZeros rh hl).mp hz
    have hhi : z.im ≠ l ∧ z.im ≠ r := by
      have hzero := ((mem_dirichletRectangleSingularities chi (a:=-(3/2)) (b:=5/4) (c:=l) (d:=r)).mp hz).2
      have he : z = pt (1/2) z.im := by rw [← hre]; exact (Complex.re_add_im z).symm
      exact ⟨fun h => hzero (by rw [he,h]; exact (hlG (1/2) (by constructor <;> norm_num)).1),
        fun h => hzero (by rw [he,h]; exact (hrG (1/2) (by constructor <;> norm_num)).1)⟩
    exact ⟨⟨lt_of_le_of_ne hi.1 hhi.1.symm,lt_of_le_of_ne hi.2 hhi.2⟩,hh⟩
  · rintro ⟨hs,hpos⟩
    refine ⟨pt (1/2) s, ?_,pt_im _ _⟩
    apply (mem_rectZeros rh hl).mpr
    refine ⟨pt_re _ _,?_,?_⟩
    · rw [pt_im]
      exact ⟨hs.1.le,hs.2.le⟩
    · simpa only [pt_im] using hpos

end GramSum
end

noncomputable section
namespace GramSum
open Complex Finset MeasureTheory
open GoldbachR581
open scoped Topology Classical

variable {y T l r C : ℝ}

def Szero (y T : ℝ) (Γ : Finset ℝ) :=
  ∑ t ∈ Γ, (zeroMass t:ℂ)*CW y T (pt (1/2) t)

def Sfull (y T l r : ℝ) := Szero y T ((rectZeros l r).image Complex.im)

lemma contour_int (rh : RiemannHypothesis) (hl : 0 < l) (hlr : l < r)
    (hlG : good C l) (hrG : good C r) :
    rectangleIntegral (integrand y T) (-(3/2)) (5/4) l r =
      -(2*(Real.pi:ℂ)*I)*Sfull y T l r := by
  have hmem {z : ℂ} (hz : z ∈ rectZeros l r) := (mem_rectZeros rh hl).mp hz
  have ho {z : ℂ} (hz : 0 < z.im) :
      MeromorphicAt riemannZeta z ∧
        meromorphicOrderAt riemannZeta z = (dirichletOrder chi z : WithTop ℤ) := by
    rw [dirichletOrder_spec,chi_zeta]
    exact ⟨by rw [← chi_zeta]; exact meromorphic_dirichletL chi z,rfl⟩
  have he := rectangleIntegral_neg_logDeriv_mul
    (f:=riemannZeta) (H:=CW y T) (by norm_num : (-(3/2):ℝ) < 5/4) hlr
    (rectZeros l r) (dirichletOrder chi)
    (fun z hz => by
      rw [mem_reProdIm]
      have hf := (bin_full rh hl hlG hrG z.im).mp (mem_image_of_mem _ hz)
      exact ⟨by rw [(hmem hz).1]; constructor <;> norm_num,hf.1⟩)
    (fun z hz => CW_an y T (hl.trans_le (mem_reProdIm.mp hz).2.1))
    (fun z hz hne => by
      obtain ⟨hr',hi⟩ := mem_reProdIm.mp hz
      have hp := hl.trans_le hi.1
      have h0 : dirichletOrder chi z = 0 := by
        by_contra! hh
        exact hne ((mem_dirichletRectangleSingularities chi (a:=-(3/2)) (b:=5/4) (c:=l) (d:=r)).mpr ⟨hz,hh⟩)
      have e := (ho hp).2
      rw [h0,WithTop.coe_zero] at e
      simpa only [chi_zeta] using analytic_ne_zero_of_dirichlet_order_zero (χ:=chi) (by rw [chi_zeta,e]))
    (fun z hz => ho (hl.trans_le (hmem hz).2.1.1))
  change rectangleIntegral (fun z => (-logDeriv riemannZeta z)*CW y T z)
    (-(3/2)) (5/4) l r = _
  rw [he]
  have hinj : Set.InjOn Complex.im (↑(rectZeros l r) : Set ℂ) := by
    intro z hz w hw h
    apply Complex.ext
    · exact (hmem hz).1.trans (hmem hw).1.symm
    · exact h
  have hsum : (∑ z ∈ rectZeros l r, -(dirichletOrder chi z:ℂ)*CW y T z) =
      -Sfull y T l r := by
    rw [Sfull,Szero,sum_image hinj,← sum_neg_distrib]
    apply sum_congr rfl
    intro z hz
    obtain ⟨hre,hi,_⟩ := hmem hz
    have hpt : pt (1/2) z.im = z := by rw [← hre]; exact Complex.re_add_im z
    rw [moNat (hl.trans_le hi.1),Int.cast_natCast,zeroMass,hpt,neg_mul]
  rw [hsum,ofReal_mul,ofReal_ofNat]
  ring

lemma contour_assembly (rh : RiemannHypothesis) (hl : 0 < l) (hlr : l < r)
    (hlG : good C l) (hrG : good C r) :
    (2*(Real.pi:ℂ))*Sfull y T l r =
      -(verticalInt y T (5/4) l r)+verticalInt y T (-(3/2)) l r+I*(horizontalInt y T l-horizontalInt y T r) := by
  have he := contour_int (y:=y) (T:=T) rh hl hlr hlG hrG
  rw [rectangleIntegral] at he
  simp_rw [pt_ver] at he
  change horizontalInt y T l-horizontalInt y T r+I*verticalInt y T (5/4) l r-
    I*verticalInt y T (-(3/2)) l r = _ at he
  linear_combination -I*he + (2*(Real.pi:ℂ)*Sfull y T l r+verticalInt y T (5/4) l r-verticalInt y T (-(3/2)) l r)*I_sq

lemma left_log :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖logDeriv riemannZeta (pt (-(3/2)) t)‖ ≤ C*(1+‖pt (-(3/2)) t‖) := by
  obtain ⟨C,hC,h⟩ := norm_logDeriv_dirichletL_le_linear_on_left_lines chi_prim
  exact ⟨C,hC,fun t => by simpa only [chi_zeta] using h 1 (pt (-(3/2)) t) (by rw [pt_re]; norm_num)⟩


end GramSum
end

noncomputable section
namespace GramSum
open Complex Finset
open scoped Classical
open GoldbachR581

def trim (l r T : ℝ) := ((rectZeros l r).image Complex.im).filter (· ∈ Set.Ioo T (2*T))

lemma trim_full (rh : RiemannHypothesis) {l r C T : ℝ} (hl : 0 < l)
    (hlG : good C l) (hrG : good C r) (hlT : l ≤ T) (hrT : 2*T ≤ r) :
    Full (trim l r T) T (2*T) := by
  intro t
  rw [trim,mem_filter,bin_full rh hl hlG hrG t]
  constructor
  · exact fun h => ⟨h.2,h.1.2⟩
  · exact fun h => ⟨⟨⟨hlT.trans_lt h.1.1,h.1.2.trans_le hrT⟩,h.2⟩,h.1⟩

lemma pt_inj (σ : ℝ) : Function.Injective (pt σ) := by
  intro a b h
  have he := congrArg Complex.im h
  simpa only [pt_im] using he

lemma mass_unit {Γ : Finset ℝ} {x C : ℝ} (hx : 1 < x)
    (hΓ : ∀ t ∈ Γ, |t-x| ≤ 1 ∧ 0 < zeroMass t)
    (hC : ((∑ z ∈ dirichletUnitZeros chi x, dirichletOrder chi z : ℤ):ℝ) ≤ C*Real.log (2+|x|)) :
    ∑ t ∈ Γ, (zeroMass t:ℝ) ≤ C*Real.log (2+|x|) := by
  let Z := Γ.image (pt (1/2))
  have hs : Z ⊆ dirichletUnitZeros chi x := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨hd,hm⟩ := hΓ t ht
    have hp : 0 < t := by linarith [(abs_le.mp hd).1]
    rw [mem_dirichletUnitZeros,pt_re,pt_im,moNat (by simpa only [pt_im] using hp)]
    exact ⟨by constructor <;> norm_num,hd,Int.ofNat_ne_zero.mpr hm.ne'⟩
  have he : ∑ z ∈ Z, ((dirichletOrder chi z:ℤ):ℝ) =
      ∑ t ∈ Γ, (zeroMass t:ℝ) := by
    unfold Z
    rw [sum_image (pt_inj _).injOn]
    apply sum_congr rfl
    intro t ht
    have hp : 0 < t := by linarith [(abs_le.mp (hΓ t ht).1).1]
    rw [moNat (by simpa only [pt_im] using hp),Int.cast_natCast,zeroMass]
  rw [← he]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun z hz _ => ?_)).trans ?_
  · have h := (mem_dirichletUnitZeros chi).mp hz
    have hp : 0 < z.im := by linarith [(abs_le.mp h.2.1).1]
    rw [moNat hp,Int.cast_natCast]
    positivity
  · rw [← Int.cast_sum]
    exact hC

lemma CW_near_critical {y T t : ℝ} (hy : 0 < y) (hb : htBig y T) (ht : htime T t)
    (hn : |t-T| ≤ 1 ∨ |t-2*T| ≤ 1) :
    ‖CW y T (pt (1/2) t)‖ ≤ 3*wC/T^4 := by
  have hx : hsig (1/2) := by constructor <;> norm_num
  have hm := multiplier_bd hy hb ht hx
  rw [modelAmp,sub_self,Real.rpow_zero,mul_one] at hm
  rw [CW,norm_mul]
  exact (mul_le_mul hm (near_sin hb hx hn) (norm_nonneg _) (by norm_num)).trans
    (le_of_eq (by ring))

lemma zerr {y T l r C D : ℝ} (rh : RiemannHypothesis) (hy : 0 < y) (hb : htBig y T)
    (hl : l ∈ Set.Icc (T-1) T) (hr : r ∈ Set.Icc (2*T) (2*T+1))
    (hlG : good C l) (hrG : good C r) (hD : 0 ≤ D)
    (hcount : ∀ x : ℝ, ((∑ z ∈ dirichletUnitZeros chi x, dirichletOrder chi z : ℤ):ℝ) ≤
      D*Real.log (2+|x|)) :
    ‖Sfull y T l r - Szero y T (trim l r T)‖ ≤ 15*D*wC := by
  have hT := ht_pos hb
  have hlp : 0 < l := by linarith [hl.1,hb.1]
  let Γ := (rectZeros l r).image Complex.im
  let lowSet := Γ.filter (· ≤ T)
  let highSet := Γ.filter (2*T ≤ ·)
  have hfull := bin_full rh hlp hlG hrG
  have hG {s : ℝ} (hs : s ∈ Γ) := (hfull s).mp hs
  have hL {s : ℝ} (hs : s ∈ lowSet) : |s-T| ≤ 1 ∧ 0 < zeroMass s := by
    obtain ⟨hs,hsT⟩ := mem_filter.mp hs
    obtain ⟨h,hm⟩ := hG hs
    exact ⟨abs_le.mpr ⟨by linarith [h.1,hl.1],by linarith⟩,hm⟩
  have hR {s : ℝ} (hs : s ∈ highSet) : |s-2*T| ≤ 1 ∧ 0 < zeroMass s := by
    obtain ⟨hs,hsT⟩ := mem_filter.mp hs
    obtain ⟨h,hm⟩ := hG hs
    exact ⟨abs_le.mpr ⟨by linarith,by linarith [h.2,hr.2]⟩,hm⟩
  have ht {s : ℝ} (hs : s ∈ Γ) : htime T s := by
    obtain ⟨h,_⟩ := hG hs
    exact ⟨hl.1.trans h.1.le,h.2.le.trans hr.2⟩
  have cL := mass_unit (Γ:=lowSet) (by linarith [hb.1] : 1 < T) (fun _ => hL) (hcount T)
  have cR := mass_unit (Γ:=highSet) (by linarith [hb.1] : 1 < 2*T) (fun _ => hR) (hcount (2*T))
  have hcL : ∑ s ∈ lowSet, (zeroMass s:ℝ) ≤ 2*D*T := by
    rw [abs_of_pos hT] at cL
    have hh := (Real.log_le_self (show 0 ≤ 2+T by positivity)).trans (show 2+T ≤ 2*T by linarith [hb.1])
    exact (cL.trans (mul_le_mul_of_nonneg_left hh hD)).trans (le_of_eq (by ring))
  have hcR : ∑ s ∈ highSet, (zeroMass s:ℝ) ≤ 3*D*T := by
    rw [abs_of_pos (show 0<2*T by positivity)] at cR
    have hh := (Real.log_le_self (show 0 ≤ 2+2*T by positivity)).trans (show 2+2*T ≤ 3*T by linarith [hb.1])
    exact (cR.trans (mul_le_mul_of_nonneg_left hh hD)).trans (le_of_eq (by ring))
  let f (s : ℝ) := (zeroMass s:ℂ)*CW y T (pt (1/2) s)
  have hdecomp : Sfull y T l r - Szero y T (trim l r T) =
      (∑ s ∈ lowSet, f s)+(∑ s ∈ highSet, f s) := by
    unfold Sfull Szero trim
    change (∑ s ∈ Γ, f s)-(∑ s ∈ Γ.filter (· ∈ Set.Ioo T (2*T)), f s) = _
    unfold lowSet highSet
    rw [sum_filter,sum_filter,sum_filter,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    by_cases h₁ : t ≤ T
    · have h₂ : ¬ 2*T ≤ t := by linarith
      have h₃ : t ∉ Set.Ioo T (2*T) := fun h => h₁.not_gt h.1
      simp [h₁,h₂,h₃]
    · by_cases h₂ : 2*T ≤ t
      · have h₃ : t ∉ Set.Ioo T (2*T) := fun h => h₂.not_gt h.2
        simp [h₁,h₂,h₃]
      · have h₃ : t ∈ Set.Ioo T (2*T) := ⟨lt_of_not_ge h₁,lt_of_not_ge h₂⟩
        simp [h₁,h₂,h₃]
  have hW : 0 ≤ 3*wC/T^4 := by unfold wC; positivity
  have hsmall {s : ℝ} (hs : s ∈ Γ) (hbnd : |s-T| ≤ 1 ∨ |s-2*T| ≤ 1) :
      ‖f s‖ ≤ (zeroMass s:ℝ)*(3*wC/T^4) := by
    unfold f
    rw [norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (CW_near_critical hy hb (ht hs) hbnd) (by positivity)
  have hnL := norm_sum_le_of_le (f:=f) (n:=fun s => (zeroMass s:ℝ)*(3*wC/T^4)) lowSet
    (fun s hs => hsmall (mem_filter.mp hs).1 (.inl (hL hs).1))
  have hnR := norm_sum_le_of_le (f:=f) (n:=fun s => (zeroMass s:ℝ)*(3*wC/T^4)) highSet
    (fun s hs => hsmall (mem_filter.mp hs).1 (.inr (hR hs).1))
  rw [← sum_mul] at hnL hnR
  rw [hdecomp]
  have he := add_le_add (hnL.trans (mul_le_mul_of_nonneg_right hcL hW))
    (hnR.trans (mul_le_mul_of_nonneg_right hcR hW))
  apply (norm_add_le _ _).trans (he.trans ?_)
  rw [show 2*D*T*(3*wC/T^4)+3*D*T*(3*wC/T^4)=15*D*wC/T^3 by
    field_simp [hT.ne']; ring]
  exact div_le_self (by unfold wC; positivity) (one_le_pow₀ (by linarith [hb.1]))

end GramSum
end

noncomputable section
namespace GramSum
open Complex MeasureTheory Filter
open scoped Topology Classical
open GoldbachR581

variable {y T l r C D L : ℝ}

def errK₀ (y C D L : ℝ) := (192*L*leftC y+288*C*rightC y*wC+2*Real.pi*(15*D*wC))/(2*Real.pi)
def errK₁ (y : ℝ) := Ccoeff*(48+reC)*rightC y/(2*Real.pi)

lemma Ftop (y C D L : ℝ) :
    Tendsto (fun T : ℝ => errK₀ y C D L/T+errK₁ y*T^(-(1/4):ℝ)) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun T : ℝ => errK₀ y C D L*T⁻¹) atTop (𝓝 (errK₀ y C D L*0)) :=
    tendsto_const_nhds.mul tendsto_inv_atTop_zero
  have h₁ := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).const_mul (errK₁ y)
  rw [mul_zero] at h₀ h₁
  simpa only [div_eq_mul_inv,zero_add] using h₀.add h₁

lemma norm_den (hT : 0 < T) : ‖2*(Real.pi:ℂ)*T‖ = 2*Real.pi*T := by
  rw [norm_mul,norm_mul,norm_ofNat,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,abs_of_pos hT]

lemma rp_div (hT : 0 < T) : T^(3/4:ℝ)/T = T^(-(1/4):ℝ) := by
  conv_lhs => rhs; rw [← Real.rpow_one T]
  rw [← Real.rpow_sub hT]
  norm_num

lemma total_err (rh : RiemannHypothesis) (hy : 0 < y) (hb : htBig y T)
    (hl : l ∈ Set.Icc (T-1) T) (hr : r ∈ Set.Icc (2*T) (2*T+1))
    (hlG : good C l) (hrG : good C r) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hcount : ∀ x : ℝ,
      ((∑ z ∈ dirichletUnitZeros chi x, dirichletOrder chi z : ℤ):ℝ) ≤ D*Real.log (2+|x|))
    (hL : 0 ≤ L) (hleft : ∀ t : ℝ, ‖logDeriv riemannZeta (pt (-(3/2)) t)‖ ≤ L*(1+‖pt (-(3/2)) t‖)) :
    ‖Szero y T (trim l r T)/(T:ℂ)+modelSum y T‖ ≤
      errK₀ y C D L/T+errK₁ y*T^(-(1/4):ℝ) := by
  have hT := ht_pos hb
  have hlp : 0 < l := by linarith [hl.1,hb.1]
  have hlr : l < r := by linarith [hl.2,hr.1]
  let J := ∫ t in T..2*T, rightTerm y T t
  let u := verticalInt y T (-(3/2)) l r
  let v := I*(horizontalInt y T l-horizontalInt y T r)
  let d := verticalInt y T sig l r-J
  let z := (2*(Real.pi:ℂ))*(Sfull y T l r-Szero y T (trim l r T))
  have ha := contour_assembly (y:=y) (T:=T) rh hlp hlr hlG hrG
  change 2*(Real.pi:ℂ)*Sfull y T l r =
    -verticalInt y T sig l r+verticalInt y T (-(3/2)) l r+I*(horizontalInt y T l-horizontalInt y T r) at ha
  have he : Szero y T (trim l r T)/(T:ℂ)+modelSum y T =
      (u+v-d-z)/(2*(Real.pi:ℂ)*T) := by
    rw [← right_int hy hT]
    have hTc : (T:ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
    have hπc : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    unfold u v d z J
    field_simp [hTc,hπc]
    linear_combination ha
  have hu := left_int_bd hy hb hl hr hL hleft
  have hv₁ := H_int_bd hy hb (t:=l) ⟨hl.1,by linarith [hl.2]⟩ hC
    (.inl (abs_le.mpr ⟨by linarith [hl.1],by linarith [hl.2]⟩)) (fun x hx => (hlG x ⟨hx.1,by linarith [hx.2]⟩).2)
  have hv₂ := H_int_bd hy hb (t:=r) ⟨by linarith [hr.1],hr.2⟩ hC
    (.inr (abs_le.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩)) (fun x hx => (hrG x ⟨hx.1,by linarith [hx.2]⟩).2)
  have hv : ‖v‖ ≤ 288*C*rightC y*wC := by
    unfold v
    rw [norm_mul,norm_I,one_mul]
    linarith [norm_sub_le (horizontalInt y T l) (horizontalInt y T r)]
  have hd := right_int_err hy hb hl hr
  have hz : ‖z‖ ≤ 2*Real.pi*(15*D*wC) := by
    unfold z
    simp only [norm_mul,norm_ofNat,norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    apply mul_le_mul_of_nonneg_left (zerr rh hy hb hl hr hlG hrG hD hcount) (by positivity)
  rw [he,norm_div,norm_den hT]
  apply (div_le_div_of_nonneg_right (show ‖u+v-d-z‖ ≤
    (192*L*leftC y+288*C*rightC y*wC+2*Real.pi*(15*D*wC))+Ccoeff*(48+reC)*rcPow y T by
      linarith [norm_sub_le (u+v-d) z,norm_sub_le (u+v) d,norm_add_le u v,
        show ‖u‖ ≤ _ from hu,show ‖d‖ ≤ _ from hd]) (by positivity)).trans
  rw [add_div,errK₀,errK₁,rcPow]
  calc
    _ = (192*L*leftC y+288*C*rightC y*wC+2*Real.pi*(15*D*wC))/(2*Real.pi)/T +
      (Ccoeff*(48+reC)*rightC y/(2*Real.pi))*(T^(3/4:ℝ)/T) := by ring
    _ ≤ _ := by rw [rp_div hT]

lemma limit_zero (rh : RiemannHypothesis) {a q : ℕ} (ha : 0 < a) (hq : 0 < q) (hc : a.Coprime q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 10 ≤ B ∧ ∀ T ≥ B, ∃ Γ : Finset ℝ, Full Γ T (2*T) ∧
      ‖Szero ((a:ℝ)/q) T Γ/(T:ℂ) + mainLimit a q‖ ≤ ε := by
  let y := (a:ℝ)/q
  have hy : 0 < y := by unfold y; positivity
  obtain ⟨C,hC,hgood⟩ := good_bounds
  obtain ⟨D,hD,hcount⟩ := dirichletUnitZero_count_log chi
  obtain ⟨L,hL,hleft⟩ := left_log
  have hm := model_lim hy hc
  rw [Metric.tendsto_nhds] at hm
  have he := Ftop y C D L
  rw [Metric.tendsto_nhds] at he
  have hf : ∀ᶠ T : ℝ in atTop, htBig y T ∧
      ‖modelSum y T-mainLimit a q‖ < ε/2 ∧
      errK₀ y C D L/T+errK₁ y*T^(-(1/4):ℝ) < ε/2 := by
    filter_upwards [eventually_ge_atTop (max 200 (2*dY y)),hm _ (half_pos hε),he _ (half_pos hε)] with
      T hT h₁ h₂
    exact ⟨⟨(le_max_left _ _).trans hT,(le_max_right _ _).trans hT⟩,
      by simpa only [dist_eq_norm] using h₁,by
        rw [Real.dist_eq,sub_zero] at h₂
        linarith [le_abs_self (errK₀ y C D L/T+errK₁ y*T^(-(1/4):ℝ))]⟩
  obtain ⟨B,hB⟩ := eventually_atTop.mp hf
  refine ⟨max 10 B,le_max_left _ _,fun T hT => ?_⟩
  obtain ⟨hb,hmε,heε⟩ := hB T ((le_max_right _ _).trans hT)
  obtain ⟨l,hl,hlG⟩ := hgood (T-1) (by linarith [le_abs_self (T-1),hb.1])
  obtain ⟨r,hr,hrG⟩ := hgood (2*T) (by linarith [le_abs_self (2*T),hb.1])
  have hl' : l ∈ Set.Icc (T-1) T := ⟨hl.1,by linarith [hl.2]⟩
  refine ⟨trim l r T,trim_full rh (by linarith [hl.1,hb.1]) hlG hrG hl'.2 hr.1,?_⟩
  have hg := (total_err rh hy hb hl' hr hlG hrG hC hD hcount hL hleft).trans heε.le
  rw [show Szero y T (trim l r T)/(T:ℂ)+mainLimit a q =
    (Szero y T (trim l r T)/(T:ℂ)+modelSum y T)-(modelSum y T-mainLimit a q) by ring]
  exact (norm_sub_le _ _).trans (by linarith only [hg,hmε])

end GramSum
end
