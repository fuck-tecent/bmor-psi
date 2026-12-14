import Mathlib

open MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace MovingEnergy

def h (B t : ℝ) := Real.exp (-Real.exp (-B) * Real.cosh (2*t))
def g (B y : ℝ) := (∫ t : ℝ, h B t * Real.cos (t*y)) / (2*Real.pi)
def M (B : ℝ) := ∫ y : ℝ, Real.exp (y/2) * (g B y)^2
def W (B v : ℝ) := if 0 < v then
  Real.rpow (2*v) (-1/2) * (g B (Real.log (2*v)))^2 / ((1/2)*M B) else 0
def F (B v : ℝ) := ∫ x : ℝ, W B x * W B (v-x)
def P (B s : ℝ) := W B ((1+s/B)/2)/(2*B)
def Q (B z : ℝ) := ∫ s : ℝ, P B s * P B (z-s)
def p (s : ℝ) := (Real.sinc (s/2))^2/(2*Real.pi)
def q (z : ℝ) := ∫ s : ℝ, p s * p (z-s)

def χ (B : ℝ) := (Set.Icc (-(B/2)) (B/2)).indicator (fun _ => (1:ℝ))
def bump (t : ℝ) := exp (-|t|)

theorem bump_it : Integrable bump := by
  have h1 : IntegrableOn bump (Set.Iic 0) := (integrableOn_exp_Iic 0).congr_fun
    (fun x hx => by unfold bump; rw [abs_of_nonpos (Set.mem_Iic.mp hx),neg_neg]) measurableSet_Iic
  have h2 : IntegrableOn bump (Set.Ioi 0) := (integrableOn_exp_neg_Ioi 0).congr_fun
    (fun x hx => by unfold bump; rw [abs_of_pos (Set.mem_Ioi.mp hx)]) measurableSet_Ioi
  simpa using h1.union h2

theorem bump_int : (∫ t, bump t) = 2 := by
  unfold bump
  rw [integral_comp_abs (f := fun t => exp (-t)), integral_exp_neg_Ioi_zero, mul_one]

theorem cmp (B t : ℝ) : |h B t - χ B t| ≤ exp (-abs (|t|-B/2)) := by
  have h0 : 0 < h B t := exp_pos _
  have h1 : h B t ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_pos _).le) (cosh_pos _).le)
  have hc : cosh (2*t) = (exp (2*|t|)+exp (-(2*|t|)))/2 := by
    rw [← cosh_abs, abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),cosh_eq]
  by_cases ht : |t| ≤ B/2
  · rw [χ, Set.indicator_of_mem (Set.mem_Icc.mpr (abs_le.mp ht)),abs_of_nonpos (by linarith : h B t - 1 ≤ 0),
      abs_of_nonpos (sub_nonpos.mpr ht)]
    have hc' : cosh (2*t) ≤ exp (2*|t|) := by
      rw [hc]
      linarith [exp_le_exp.mpr (show -(2*|t|) ≤ 2*|t| by linarith [abs_nonneg t])]
    have hh := add_one_le_exp (-exp (-B)*cosh (2*t))
    have e : exp (-B)*exp (2*|t|) ≤ exp (- -(|t|-B/2)) := by
      rw [← exp_add,exp_le_exp]
      linarith
    unfold h
    linarith [mul_le_mul_of_nonneg_left hc' (exp_pos (-B)).le]
  · rw [χ, Set.indicator_of_notMem (fun hx => ht (abs_le.mpr (Set.mem_Icc.mp hx))),
      sub_zero,abs_of_pos h0,abs_of_pos (sub_pos.mpr (not_le.mp ht))]
    have hh := add_one_le_exp (-B+2*|t|)
    rw [exp_add] at hh
    have hh' := mul_pos (exp_pos (-B)) (exp_pos (-(2*|t|)))
    unfold h
    rw [exp_le_exp,hc]
    linarith

theorem cmp2 (B t : ℝ) : |h B t - χ B t| ≤ bump (t + -(B/2))+bump (t+B/2) := by
  refine (cmp B t).trans ?_
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    exact le_add_of_le_of_nonneg (by unfold bump; rw [sub_eq_add_neg]) (exp_pos _).le
  · rw [abs_of_neg (not_le.mp ht),show -t-B/2 = -(t+B/2) by ring,abs_neg]
    exact le_add_of_nonneg_left (exp_pos _).le

theorem icc_cos {B : ℝ} (hB : 0 ≤ B) (y : ℝ) :
    (∫ t, χ B t * cos (t*y)) = B*sinc (B*y/2) := by
  have h1 : (fun t => χ B t*cos (t*y)) =
      (Set.Icc (-(B/2)) (B/2)).indicator (fun t => cos (t*y)) := by
    funext t
    simp [χ,Set.indicator]
  rw [h1,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -(B/2) ≤ B/2)]
  by_cases hy : y=0
  · rw [hy]
    simp
  by_cases hb : B=0
  · simp [hb]
  rw [intervalIntegral.integral_comp_mul_right cos hy,integral_cos,smul_eq_mul,
    neg_mul,sin_neg,sinc_of_ne_zero (by positivity : B*y/2 ≠ 0),
    show B/2*y = B*y/2 by ring]
  field_simp
  ring

theorem approx_g {B : ℝ} (hB : 0 ≤ B) (y : ℝ) :
    |2*π*g B y-B*sinc (B*y/2)| ≤ 4 := by
  let r := fun t => h B t*cos (t*y)
  let s := fun t => χ B t*cos (t*y)
  let e := fun t => bump (t + -(B/2))+bump (t+B/2)
  have he : Integrable e := (bump_it.comp_add_right _).add (bump_it.comp_add_right _)
  have hs : Integrable s := by
    have hi : Integrable (χ B) := (integrable_indicator_iff measurableSet_Icc).mpr
      (continuous_const.integrableOn_Icc)
    exact hi.norm.mono' (hi.aestronglyMeasurable.mul
      (show Continuous (fun t => cos (t*y)) by fun_prop).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => by
        unfold s
        rw [norm_mul,Real.norm_eq_abs (cos _)]
        exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _))
  have hb (t : ℝ) : ‖r t - s t‖ ≤ e t := by
    unfold r s
    rw [← sub_mul,Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (cmp2 B t)
  have hr : Integrable r := (he.mono'
    ((show Continuous r by unfold r h; fun_prop).aestronglyMeasurable.sub hs.aestronglyMeasurable)
    (Filter.Eventually.of_forall hb)).add hs |>.congr (Filter.Eventually.of_forall fun t => sub_add_cancel _ _)
  unfold g
  rw [mul_div_cancel₀ _ (by positivity : 2*π ≠ 0), ← icc_cos hB y,
    ← integral_sub hr hs,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hr.sub hs).norm he hb).trans_eq ?_)
  unfold e
  rw [integral_add (bump_it.comp_add_right _) (bump_it.comp_add_right _),
    integral_add_right_eq_self,integral_add_right_eq_self,bump_int]
  norm_num

theorem near_g {u : ℝ → ℝ} {s : ℝ} (hu : Tendsto (fun B => B*u B) atTop (𝓝 s)) :
    Tendsto (fun B => g B (u B)/B) atTop (𝓝 (sinc (s/2)/(2*π))) := by
  let r := fun B => (2*π*g B (u B)-B*sinc (B*u B/2))/B
  have hr : Tendsto r atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ)) (a := (4:ℝ)))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
    unfold r
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hB]
    exact div_le_div_of_nonneg_right (approx_g hB.le _) hB.le
  have hs := (hr.add (continuous_sinc.continuousAt.tendsto.comp (hu.div_const 2))).div_const (2*π)
  rw [zero_add] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
  simp only [r,Function.comp_apply]
  field_simp
  ring

end MovingEnergy
end

open MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace MovingEnergy

def Hyp (C : ℝ) : Prop := ∀ B : ℝ, 1 ≤ B → |2*π*M B - B| ≤ C ∧
      (∫ t : ℝ, |deriv (h B) t|) ≤ 2 ∧
      (∀ y : ℝ, 1/2 ≤ |y| → |g B y| ≤ C * exp (-0.77*|y|) / |y|)

theorem near_M {C : ℝ} (hc : Hyp C) :
    Tendsto (fun B => M B/B) atTop (𝓝 (1/(2*π))) := by
  have h0 : Tendsto (fun B => (2*π*M B-B)/B) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ)) (a := C))
    filter_upwards [eventually_ge_atTop (1:ℝ)] with B hB
    have h' : 0 < B := by linarith
    rw [Real.norm_eq_abs,abs_div,abs_of_pos h']
    exact div_le_div_of_nonneg_right (hc B hB).1 h'.le
  have h1 := (h0.add_const 1).div_const (2*π)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
  field_simp
  ring

theorem near_deriv {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f 1 a)
    {v : ℝ → ℝ} {z : ℝ} (hv : Tendsto v atTop (𝓝 z)) :
    Tendsto (fun B => B*(f (a+v B/B)-f a)) atTop (𝓝 z) := by
  have harg := (hv.div_atTop (tendsto_id (α := ℝ))).const_add a
  rw [add_zero] at harg
  have h1 := hv.mul ((continuousAt_dslope_same.mpr hf.differentiableAt).tendsto.comp harg)
  rw [dslope_same, hf.deriv, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
  have h2 := sub_smul_dslope f a (a+v B/B)
  rw [smul_eq_mul,add_sub_cancel_left] at h2
  simp only [Function.comp_apply,id_eq,← h2]
  field_simp

theorem near_log {v : ℝ → ℝ} {s : ℝ} (hv : Tendsto v atTop (𝓝 s)) :
    Tendsto (fun B => B*log (1+v B/B)) atTop (𝓝 s) := by
  simpa only [log_one,sub_zero] using
    near_deriv (f := log) (a := 1) (by simpa using hasDerivAt_log one_ne_zero) hv

theorem near_exp (t : ℝ) :
    Tendsto (fun B => 2*B*(exp (t/B)-1)) atTop (𝓝 (2*t)) := by
  simpa only [zero_add,exp_zero,mul_assoc] using
    (near_deriv (f := exp) (a := 0) (by simpa using hasDerivAt_exp 0)
      (tendsto_const_nhds (x := t))).const_mul 2

theorem expand_P {B s : ℝ} (hs : 0 < 1+s/B) :
    P B s = Real.rpow (1+s/B) (-1/2) * (g B (log (1+s/B))/B)^2 / (M B/B) := by
  unfold P W
  rw [ite_eq_left (half_pos hs),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  by_cases hB : B=0
  · simp [hB]
  field_simp

theorem near_P {C : ℝ} (hc : Hyp C) {v : ℝ → ℝ} {s : ℝ}
    (hv : Tendsto v atTop (𝓝 s)) :
    Tendsto (fun B => P B (v B)) atTop (𝓝 (p s)) := by
  have h1 : Tendsto (fun B => 1+v B/B) atTop (𝓝 1) := by
    simpa using (hv.div_atTop (tendsto_id (α := ℝ))).const_add 1
  have h2 := h1.rpow_const (p := (-1/2:ℝ)) (Or.inl one_ne_zero)
  rw [one_rpow] at h2
  have h3 := near_g (u := fun B => log (1+v B/B)) (near_log hv)
  have h4 := (h2.mul (h3.pow 2)).div (near_M hc) (by positivity)
  rw [show 1*(sinc (s/2)/(2*π))^2/(1/(2*π)) = p s by unfold p; field_simp] at h4
  refine h4.congr' ?_
  filter_upwards [h1.eventually (lt_mem_nhds zero_lt_one)] with B hB
  exact (expand_P hB).symm

theorem meas_g (B : ℝ) : Measurable (g B) := by
  have hm : Continuous (Function.uncurry (fun y t => h B t*cos (t*y))) := by
    unfold h Function.uncurry
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right.measurable.div_const _

theorem meas_P (B : ℝ) : Measurable (P B) := by
  have hm := meas_g B
  have hw : Measurable (W B) := by
    unfold W
    refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
    change Measurable (fun v => (2*v:ℝ) ^ (-(1:ℝ)/2) * (g B (log (2*v)))^2 / ((1/2)*M B))
    fun_prop
  exact (hw.comp (by fun_prop : Measurable (fun s => (1+s/B)/2))).div_const _

theorem meas_Q (B : ℝ) : Measurable (Q B) := by
  have hm := meas_P B
  have h1 : Measurable (Function.uncurry (fun z s => P B s * P B (z-s))) := by
    unfold Function.uncurry
    fun_prop
  exact h1.stronglyMeasurable.integral_prod_right.measurable

end MovingEnergy
end

open MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace MovingEnergy

theorem g_abs {B : ℝ} (hb : 1 ≤ B) (y : ℝ) :
    |g B y/B| ≤ 5 ∧ |y*g B y| ≤ 4*|y|+2 := by
  have hB : 0 < B := by linarith
  have h := approx_g hB.le y
  have hπ : 1 ≤ 2*π := by linarith [Real.pi_gt_three]
  have H := abs_sub_abs_le_abs_sub (2*π*g B y) (B*sinc (B*y/2))
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π),abs_mul,abs_of_pos hB] at H
  have h' : |g B y| ≤ 4+B*|sinc (B*y/2)| := by
    linarith [le_mul_of_one_le_left (abs_nonneg (g B y)) hπ]
  constructor
  · rw [abs_div,abs_of_pos hB,div_le_iff₀ hB]
    linarith [mul_le_of_le_one_right hB.le (abs_sinc_le_one (B*y/2))]
  · by_cases hy : y = 0
    · simp [hy]
    have h2 : |y| *(B*|sinc (B*y/2)|) ≤ 2 := by
      rw [sinc_of_ne_zero (by positivity : B*y/2 ≠ 0),abs_div,abs_div,abs_mul,abs_of_pos hB,
        abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have hh := abs_sin_le_one (B*y/2)
      have hyy : 0 < |y| := abs_pos.mpr hy
      field_simp
      linarith
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_left h' (abs_nonneg y)]

theorem bound_near {B y : ℝ} (hb : 1 ≤ B) (hy : |y| ≤ 1/2) :
    exp (y*(-1/2)) * ((g B y/B)^2+((exp y-1)*g B y)^2) ≤ 300 := by
  obtain ⟨h1,h2⟩ := g_abs hb y
  have h3 : |(exp y-1)*g B y| ≤ 8 := by
    rw [abs_mul] at h2 ⊢
    linarith [mul_le_mul_of_nonneg_right (abs_exp_sub_one_le (show |y| ≤ 1 by linarith))
      (abs_nonneg (g B y))]
  have h4 : exp (y*(-1/2)) ≤ 3 := by
    refine (exp_le_exp.mpr (show y*(-1/2) ≤ 1 by linarith [(abs_le.mp hy).1])).trans ?_
    linarith [exp_one_lt_d9]
  have hh := mul_le_mul_of_nonneg_right h4
    (show 0 ≤ (g B y/B)^2+((exp y-1)*g B y)^2 by positivity)
  linarith [(sq_le_sq.mpr (h1.trans (le_abs_self _))),
    (sq_le_sq.mpr (h3.trans (le_abs_self _)))]

theorem decay_exp (y : ℝ) :
    exp (y*(-1/2))*(1+(exp y-1)^2)*(exp (-0.77*|y|))^2 ≤ 3 := by
  have h1 : exp (y*(-1/2))*(exp (-0.77*|y|))^2 ≤ 1 := by
    rw [sq, ← exp_add, ← exp_add,exp_le_one_iff]
    linarith [neg_le_abs y,abs_nonneg y]
  have h2 : exp (y*(-1/2))*(exp y)^2*(exp (-0.77*|y|))^2 ≤ 1 := by
    rw [sq,sq, ← exp_add, ← exp_add, ← exp_add, ← exp_add,exp_le_one_iff]
    linarith [le_abs_self y, abs_nonneg y]
  linarith [mul_nonneg (mul_nonneg (exp_pos (y*(-1/2))).le (exp_pos y).le)
    (sq_nonneg (exp (-0.77*|y|)))]

theorem bound_far {B C y : ℝ} (hC : 0 < C) (hc : Hyp C)
    (hb : 1 ≤ B) (hy : 1/2 ≤ |y|) :
    exp (y*(-1/2)) * ((g B y/B)^2+((exp y-1)*g B y)^2) ≤ 12*C^2 := by
  have hy' : 0 < |y| := by linarith
  have hB : 0 < B := by linarith
  have h1 : |g B y| ≤ 2*C*exp (-0.77*|y|) := by
    refine ((hc B hb).2.2 y hy).trans ?_
    rw [div_le_iff₀ hy']
    linarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ C*exp (-0.77*|y|) by positivity)]
  have h2 : |g B y/B| ≤ |g B y| := by
    rw [abs_div,abs_of_pos hB]
    exact div_le_self (abs_nonneg _) hb
  calc
    _ ≤ exp (y*(-1/2))*(1+(exp y-1)^2)*(g B y)^2 := by
      rw [mul_assoc,add_mul,one_mul,mul_pow]
      exact mul_le_mul_of_nonneg_left (add_le_add_left (sq_le_sq.mpr h2) _) (exp_pos _).le
    _ ≤ exp (y*(-1/2))*(1+(exp y-1)^2)*(2*C*exp (-0.77*|y|))^2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq.mpr (h1.trans (le_abs_self _))) (by positivity)
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_right (decay_exp y) (sq_nonneg C)]

def K (C : ℝ) := (300+12*C^2)*(4*π)
theorem K_pos (C : ℝ) : 0 < K C := by unfold K; positivity

theorem dom {C : ℝ} (hC : 0 < C) (hc : Hyp C) :
    ∀ᶠ B in atTop, ∀ s : ℝ, 0 ≤ P B s ∧ P B s*(1+s^2) ≤ K C := by
  have h0 : 1/(4*π) < 1/(2*π) := one_div_lt_one_div_of_lt (by positivity)
    (by linarith [Real.pi_pos])
  filter_upwards [eventually_ge_atTop (1:ℝ), (near_M hc).eventually (lt_mem_nhds h0)] with B hB hm
  have hb : 0 < B := by linarith
  have hm' : 0 < M B/B := lt_trans (by positivity : 0 < 1/(4*π)) hm
  intro s
  by_cases hs : 0 < 1+s/B
  · let y := log (1+s/B)
    have hy : exp y = 1+s/B := exp_log hs
    have he : Real.rpow (1+s/B) (-1/2) = exp (y*(-1/2)) := by
      exact rpow_def_of_pos hs _
    have he' : (exp y-1)*g B y = g B y/B*s := by
      rw [hy]
      ring
    rw [expand_P hs, he]
    constructor
    · positivity
    · have h1 : exp (y*(-1/2))*((g B y/B)^2+((exp y-1)*g B y)^2) ≤ 300+12*C^2 := by
        rcases le_total |y| (1/2) with h|h
        · exact (bound_near hB h).trans (le_add_of_nonneg_right (by positivity))
        · exact (bound_far hC hc hB h).trans (le_add_of_nonneg_left (by norm_num))
      rw [he'] at h1
      rw [div_mul_eq_mul_div, div_le_iff₀ hm']
      unfold K
      have h2 : 1 ≤ 4*π*(M B/B) := by
        rw [mul_comm]
        exact (div_le_iff₀ (by positivity : 0 < 4*π)).mp (le_of_lt hm)
      change exp (y*(-1/2))*(g B y/B)^2*(1+s^2) ≤ _
      linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 300+12*C^2 by positivity)]
  · have hx : ¬ 0 < (1+s/B)/2 := by linarith
    unfold P W
    rw [ite_eq_right hx,zero_div,zero_mul]
    exact ⟨le_rfl,(K_pos _).le⟩

end MovingEnergy
end

open MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace MovingEnergy

theorem near_Q {C : ℝ} (hC : 0 < C) (hc : Hyp C) {v : ℝ → ℝ} {z : ℝ}
    (hv : Tendsto v atTop (𝓝 z)) :
    Tendsto (fun B => Q B (v B)) atTop (𝓝 (q z)) := by
  have hi := integrable_inv_one_add_sq.const_mul (K C^2)
  unfold Q q
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · exact Eventually.of_forall fun B =>
      ((meas_P B).mul ((meas_P B).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · filter_upwards [dom hC hc] with B hB
    filter_upwards with s
    obtain ⟨h1,h2⟩ := hB s
    obtain ⟨h3,h4⟩ := hB (v B-s)
    have h5 : P B (v B-s) ≤ K C := (le_mul_of_one_le_right h3
      (le_add_of_nonneg_right (sq_nonneg _))).trans h4
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h1 h3),← div_eq_mul_inv,
      le_div_iff₀ (by positivity : 0 < 1+s^2)]
    rw [mul_right_comm, sq (K C)]
    exact mul_le_mul h2 h5 h3 (K_pos C).le
  · filter_upwards with s
    exact (near_P hc (tendsto_const_nhds (x := s))).mul (near_P hc (hv.sub_const s))

def D (C : ℝ) := 2*(K C)^2*(π+π)
theorem D_pos (C : ℝ) : 0 < D C := by
  have h := K_pos C
  unfold D
  positivity

theorem dom_Q {C : ℝ} (hC : 0 < C) (hc : Hyp C) :
    ∀ᶠ B in atTop, ∀ z : ℝ, |Q B z| *(1+z^2) ≤ D C := by
  filter_upwards [dom hC hc] with B hB
  intro z
  let a := fun s : ℝ => (1+s^2)⁻¹
  have hi : Integrable a := integrable_inv_one_add_sq
  have hj : Integrable (fun s => a (z-s)) := hi.comp_sub_left z
  have ht := (hi.add hj).const_mul (2*(K C)^2)
  have hdom (s : ℝ) : ‖P B s*P B (z-s)*(1+z^2)‖ ≤ 2*(K C)^2*(a s+a (z-s)) := by
    obtain ⟨hs,hs'⟩ := hB s
    obtain ⟨hz,hz'⟩ := hB (z-s)
    have ha (x : ℝ) : P B x ≤ K C*a x := by
      unfold a
      rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < 1+x^2)]
      exact (hB x).2
    have h1 := mul_le_mul_of_nonneg_right hs' hz
    have h2 := mul_le_mul_of_nonneg_right hz' hs
    have h3 := mul_le_mul_of_nonneg_left (ha s) (K_pos C).le
    have h4 := mul_le_mul_of_nonneg_left (ha (z-s)) (K_pos C).le
    have h5 : 1+z^2 ≤ 2*((1+s^2)+(1+(z-s)^2)) := by nlinarith [sq_nonneg (2*s-z)]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ P B s*P B (z-s)*(1+z^2))]
    linarith [mul_le_mul_of_nonneg_left h5 (mul_nonneg hs hz)]
  unfold Q
  rw [← abs_of_nonneg (show 0 ≤ 1+z^2 by positivity), ← abs_mul,
    ← Real.norm_eq_abs, ← integral_mul_const]
  refine (norm_integral_le_of_norm_le ht (Eventually.of_forall hdom)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hi hj,integral_sub_left_eq_self]
  unfold a D
  rw [integral_univ_inv_one_add_sq]

theorem scale_F {B : ℝ} (hB : 0 < B) (v : ℝ) :
    F B v/B = 2*Q B (2*B*(v-1)) := by
  let j := fun x => W B x * W B (v-x)
  have hx (s : ℝ) :
      P B s * P B (2*B*(v-1)-s) =
      j ((2*B)⁻¹*s+1/2)/(2*B)^2 := by
    unfold P j
    rw [show (1+s/B)/2 = (2*B)⁻¹*s+1/2 by field_simp; ring,
      show (1+(2*B*(v-1)-s)/B)/2 = v-((2*B)⁻¹*s+1/2) by field_simp; ring]
    rw [div_mul_div_comm,sq]
  change (∫ x, j x)/B = 2*_
  unfold Q
  simp_rw [hx]
  rw [integral_div, Measure.integral_comp_inv_mul_left (fun x => j (x+1/2)),
    integral_add_right_eq_self,smul_eq_mul,abs_of_pos (by positivity : 0 < 2*B)]
  field_simp

theorem center {C : ℝ} (hC : 0 < C) (hc : Hyp C) :
    Tendsto (fun B : ℝ => F B 1 / B) atTop (𝓝 (2*q 0)) := by
  refine ((near_Q hC hc (tendsto_const_nhds (x := 0))).const_mul 2).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
  rw [scale_F hB, sub_self,mul_zero]

end MovingEnergy
end

open MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace MovingEnergy

def τ (B t : ℝ) := |t|/2/B
def Z (B t : ℝ) := 2*B*(exp (τ B t)-1)
def I (B t : ℝ) := exp (4*exp (-B)*τ B t)*(Q B (Z B t))^2

theorem q_even (x : ℝ) : q (-x) = q x := by
  have hp (s : ℝ) : p (-s) = p s := by
    unfold p
    rw [neg_div,sinc_neg]
  unfold q
  rw [← integral_neg_eq_self (fun s => p s * p (-x-s))]
  apply integral_congr_ae
  filter_upwards with s
  rw [hp,show -x - -s = -(x-s) by ring,hp]

theorem scale_energy {B : ℝ} (hB : 0 < B) :
    (∫ u in Set.Ici (0:ℝ), exp (4*exp (-B)*u) * (F B (exp u))^2) / B =
    ∫ t, I B t := by
  let f := fun u => exp (4*exp (-B)*u) * (F B (exp u))^2
  have hx (t : ℝ) : I B t = f |(2*B)⁻¹*t|/(2*B)^2 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < (2*B)⁻¹),
      show (2*B)⁻¹*|t| = τ B t by unfold τ; field_simp]
    have he : F B (exp (τ B t)) = 2*Q B (Z B t)*B := (div_eq_iff hB.ne').mp
      (scale_F hB (exp (τ B t)))
    unfold I f
    rw [he]
    field_simp
  simp_rw [hx]
  rw [integral_div, Measure.integral_comp_inv_mul_left (fun t => f |t|) (2*B),
    smul_eq_mul,abs_of_pos (by positivity : 0 < 2*B), integral_comp_abs,
    integral_Ici_eq_integral_Ioi]
  unfold f
  field_simp

theorem meas_I (B : ℝ) : Measurable (I B) := by
  have hm := meas_Q B
  unfold I Z τ
  fun_prop

theorem near_I {C : ℝ} (hC : 0 < C) (hc : Hyp C) (t : ℝ) :
    Tendsto (fun B => I B t) atTop (𝓝 (q t ^ 2)) := by
  have hz : Tendsto (fun B => Z B t) atTop (𝓝 |t|) := by
    simpa only [Z,τ,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using near_exp (|t|/2)
  have he : Tendsto (fun B => exp (4*exp (-B)*τ B t)) atTop (𝓝 1) := by
    have h1 := tendsto_exp_neg_atTop_nhds_zero.const_mul 4
    have h2 : Tendsto (fun B => τ B t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ))
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp (h1.mul h2)
  have h3 := he.mul ((near_Q hC hc hz).pow 2)
  have h4 : q |t| = q t := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,q_even]
  rw [one_mul,h4] at h3
  exact h3

theorem scale_growth {B : ℝ} (hB : 4 ≤ B) (t : ℝ) :
    |t| ≤ Z B t ∧ exp (4*exp (-B)*τ B t) ≤ 2*(1+Z B t^2) := by
  have hb : 0 < B := by linarith
  have ht : 0 ≤ τ B t := by unfold τ; positivity
  have hh := add_one_le_exp (τ B t)
  have h1 : |t| ≤ Z B t := by
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*B by positivity)
    have hj : 2*B*τ B t = |t| := by unfold τ; field_simp
    unfold Z
    linarith
  refine ⟨h1,?_⟩
  have h2 : 4*exp (-B) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp B]
  refine (exp_le_exp.mpr (mul_le_of_le_one_left ht h2)).trans ?_
  have h3 : exp (τ B t)-1 ≤ Z B t :=
    le_mul_of_one_le_left (by linarith) (by linarith)
  nlinarith [sq_nonneg (Z B t-1)]

theorem dom_I {C : ℝ} (hC : 0 < C) (hc : Hyp C) :
    ∀ᶠ B in atTop, ∀ t, ‖I B t‖ ≤ 2*D C^2*(1+t^2)⁻¹ := by
  filter_upwards [dom_Q hC hc, eventually_ge_atTop (4:ℝ)] with B hB hb t
  obtain ⟨h1,h2⟩ := scale_growth hb t
  have h3 : 1+t^2 ≤ 1+Z B t^2 := by
    exact add_le_add_right (sq_le_sq.mpr (h1.trans (le_abs_self _))) _
  have h4 := pow_le_pow_left₀ (by positivity : 0 ≤ |Q B (Z B t)| *(1+Z B t^2)) (hB (Z B t)) 2
  rw [mul_pow,sq_abs] at h4
  unfold I
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) h3 (by positivity)
    (by positivity)).trans ?_
  linarith

theorem energy {C : ℝ} (hC : 0 < C) (hc : Hyp C) :
    Tendsto (fun B : ℝ =>
      (∫ u in Set.Ici (0:ℝ), exp (4*exp (-B)*u) * (F B (exp u))^2) / B)
      atTop (𝓝 (∫ t : ℝ, q t ^ 2)) := by
  have h1 : Tendsto (fun B => ∫ t, I B t) atTop (𝓝 (∫ t : ℝ, q t ^ 2)) := by
    exact tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun B => (meas_I B).aestronglyMeasurable)
      ((dom_I hC hc).mono fun B hB => Eventually.of_forall hB)
      (integrable_inv_one_add_sq.const_mul (2*D C^2)) (Eventually.of_forall (near_I hC hc))
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
  exact (scale_energy hB).symm

end MovingEnergy
end

section
open MeasureTheory Real FourierTransform Set
open scoped Classical Convolution
noncomputable section
namespace MovingEnergy.Static

def a : ℝ := 1/(4*π)
def box (t : ℝ) := (Icc (-a) a).indicator (fun _ => (1:ℂ)) t
def tri (x : ℝ) := max (2*a-|x|) 0 / (2*a)
def T (x : ℝ) : ℂ := tri x
def P (x : ℝ) : ℂ := p x
def Q (x : ℝ) : ℂ := q x

lemma apos : 0<a := by unfold a;positivity
lemma box_int : Integrable box := (integrableOn_const (measure_Icc_lt_top (a:= -a) (b:=a)).ne).integrable_indicator measurableSet_Icc

lemma oscillate (c : ℝ) :
    ∫ v in -a..a, Complex.exp (↑(c*v)*Complex.I) = (2*a*sinc (c*a):ℝ) := by
  by_cases hz : c=0
  · simp [hz,intervalIntegral.integral_const];ring
  rw [intervalIntegral.integral_comp_mul_left (fun t : ℝ => Complex.exp (↑t*Complex.I)) hz,
    mul_neg,integral_exp_mul_I_eq_sinc,Complex.real_smul]
  push_cast
  field_simp [show (c:ℂ) ≠ 0 by exact_mod_cast hz]

lemma box_hat (x : ℝ) :
    𝓕 box x = (2*a*sinc (x/2):ℝ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let c := -2*π*x
  have h (v : ℝ) : Complex.exp (↑(-2*π*v*x)*Complex.I) • box v =
      (Icc (-a) a).indicator (fun t => Complex.exp (↑(c*t)*Complex.I)) v := by
    rw [show -2*π*v*x=c*v by unfold c;ring]
    by_cases hv : v ∈ Icc (-a) a <;> simp [box,hv]
  simp_rw [h]
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (show -a≤a by linarith [apos]),oscillate]
  rw [show c*a= -(x/2) by unfold c a;field_simp;ring,Real.sinc_neg]

lemma triangle (x : ℝ) :
    (box ⋆[ContinuousLinearMap.mul ℂ ℂ,volume] box) x = (max (2*a-|x|) 0:ℝ) := by
  let b := max (-a) (x-a)
  let d := min a (x+a)
  have he (t : ℝ) : box t * box (x-t) = (Icc b d).indicator (fun _ => (1:ℂ)) t := by
    have hm : t∈Icc b d ↔ t∈Icc (-a) a ∧ x-t∈Icc (-a) a := by
      simp only [mem_Icc,b,d,max_le_iff,le_min_iff]
      constructor <;> rintro ⟨⟨_,_⟩,_,_⟩ <;> constructor <;> constructor <;> linarith
    unfold box
    by_cases h : t ∈ Icc (-a) a <;> by_cases g : x-t ∈ Icc (-a) a <;> simp [hm,h,g]
  have hlen : d-b=2*a-|x| := by
    unfold d b
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h,min_eq_left (by linarith),max_eq_right (by linarith)]; ring
    rw [abs_of_nonpos h,min_eq_right (by linarith),max_eq_left (by linarith)];ring
  simp only [convolution_def,ContinuousLinearMap.mul_apply',he]
  rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,hlen,
    Complex.real_smul,mul_one]

lemma T_eq : T = (((2*a:ℝ):ℂ)⁻¹) • (box ⋆[ContinuousLinearMap.mul ℂ ℂ,volume] box) := by
  funext x
  rw [T,tri,Pi.smul_apply,triangle,Complex.ofReal_div,smul_eq_mul,div_eq_mul_inv,mul_comm]

lemma T_int : Integrable T := by
  rw [T_eq]
  exact (box_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) box_int).smul _

lemma T_hat : 𝓕 T = P := by
  have scale (z : ℂ) (f : ℝ → ℂ) : 𝓕 (z • f) = z • 𝓕 f := by
    funext t
    simp only [Real.fourier_real_eq_integral_exp_smul,Pi.smul_apply,smul_eq_mul]
    simp_rw [mul_left_comm _ z,integral_const_mul]
  rw [T_eq,scale]
  funext x
  rw [Pi.smul_apply,Real.fourier_mul_convolution_eq box_int box_int,box_hat,smul_eq_mul,P,p,a]
  push_cast
  field_simp
  ring
end MovingEnergy.Static
end
end

section
open MeasureTheory Real FourierTransform Set
open scoped Classical Convolution
noncomputable section
namespace MovingEnergy.Static

lemma T_cont : Continuous T := by unfold T tri;fun_prop
lemma T_even (x : ℝ) : T (-x)=T x := by simp [T,tri]

lemma P_cont : Continuous P := by
  unfold P p
  exact Complex.continuous_ofReal.comp
    (((Real.continuous_sinc.comp (continuous_id.div_const 2)).pow 2).div_const _)

lemma sinc_sq (x : ℝ) : sinc (x/2)^2*(1+x^2) ≤ 5 := by
  have hx := abs_sinc_le_one (x/2)
  have hy := abs_sin_le_one (x/2)
  have h : sinc (x/2)*x=2*sin (x/2) := by
    by_cases hz : x=0
    · simp [hz]
    rw [sinc_of_ne_zero (by positivity)]
    field_simp
  have ha := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hb := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at ha hb
  rw [mul_add,←mul_pow,h]; nlinarith

lemma P_int : Integrable P := by
  apply (integrable_inv_one_add_sq.const_mul (5/(2*π))).mono' P_cont.aestronglyMeasurable
  filter_upwards with x
  rw [P,Complex.norm_real,p,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (sinc_sq _) (by positivity)

lemma P_bdd : BddAbove (range (fun x => ‖P x‖)) := by
  refine ⟨1/(2*π),?_⟩
  rintro _ ⟨x,rfl⟩
  change ‖P x‖ ≤ 1/(2*π)
  rw [P,Complex.norm_real,p,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (x/2)) 2
  rw [sq_abs,one_pow] at h
  exact div_le_div_of_nonneg_right h (by positivity)

lemma P_hat : 𝓕 P = T := by
  have h := T_cont.fourierInv_fourier_eq T_int (by rw [T_hat];exact P_int)
  rw [T_hat] at h
  funext x
  simpa only [Real.fourierInv_eq_fourier_neg,neg_neg,T_even] using congrFun h (-x)

lemma Q_eq : Q = (P ⋆[ContinuousLinearMap.mul ℂ ℂ,volume] P) := by
  funext z
  simp only [Q,q,convolution_def,ContinuousLinearMap.mul_apply',P]
  norm_cast

lemma Q_cont : Continuous Q := by
  rw [Q_eq]
  exact P_bdd.continuous_convolution_right_of_integrable _ P_int P_cont
lemma Q_int : Integrable Q := by
  rw [Q_eq];exact P_int.integrable_convolution _ P_int

lemma Q_hat : 𝓕 Q = fun x => T x ^ 2 := by
  rw [Q_eq]
  funext x
  rw [Real.fourier_mul_convolution_eq P_int P_int,P_hat,pow_two]

end MovingEnergy.Static
end
end

section
open MeasureTheory Real FourierTransform Set
open scoped Classical Convolution
noncomputable section
namespace MovingEnergy.Static

lemma tent_cont : Continuous tri := by unfold tri;fun_prop

lemma tent_eq (n : ℕ) (hn : 0<n) :
    (fun x => tri x ^ n) =
    (Icc (-(2*a)) (2*a)).indicator fun x => ((2*a-|x|)/(2*a))^n := by
  funext x
  by_cases hx : x ∈ Icc (-(2*a)) (2*a)
  · rw [indicator_of_mem hx,tri,max_eq_left (sub_nonneg.mpr (abs_le.mpr hx))]
  rw [indicator_of_notMem hx,tri,max_eq_right
    (sub_nonpos.mpr (le_of_not_ge (fun h => hx (abs_le.mp h)))),zero_div,zero_pow hn.ne']

lemma T_power_int (n : ℕ) (hn : 0<n) : Integrable (fun x => T x ^ n) := by
  simp only [T,←Complex.ofReal_pow]
  apply Integrable.ofReal
  change Integrable (fun x => tri x ^ n)
  rw [tent_eq n hn]
  exact Continuous.integrableOn_Icc (by fun_prop) |>.integrable_indicator measurableSet_Icc

lemma moment_nat (n : ℕ) (hn : 0<n) :
    (∫ x, tri x ^ n) = 4*a/(n+1) := by
  have ha := apos
  rw [tent_eq n hn,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -(2*a) ≤ 2*a)]
  let F := fun x : ℝ => ((2*a-|x|)/(2*a))^n
  have hf : Continuous F := by unfold F;fun_prop
  have h1 : ∫ x in -(2*a)..0, F x = ∫ x in (0:ℝ)..2*a, F x := by
    have he : (fun x => F (0-x)) = F := by funext x;simp [F]
    have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=2*a) F 0
    rw [zero_sub,sub_self,he] at h
    exact h.symm
  have h2 : ∫ x in (0:ℝ)..2*a, F x = 2*a/(n+1) := by
    have he : ∫ x in (0:ℝ)..2*a, F x = ∫ x in (0:ℝ)..2*a, (2*a-x)^n/(2*a)^n := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by positivity)] at hx
      simp only [F,abs_of_nonneg hx.1,div_pow]
    rw [he,intervalIntegral.integral_div,intervalIntegral.integral_comp_sub_left
      (fun x => x^n) (2*a),sub_self,sub_zero,integral_pow,zero_pow (by omega),sub_zero,pow_succ]
    field_simp
  change (∫ x in -(2*a)..2*a, F x) = _
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-(2*a)) 0) (hf.intervalIntegrable 0 (2*a)),h1,h2]
  ring
end MovingEnergy.Static
end
end

section
open MeasureTheory Real FourierTransform Set
open scoped Classical Convolution
noncomputable section
namespace MovingEnergy.Static

lemma integrals (n : ℕ) (hn : 0<n) : (∫ x, T x ^ n) = ((4*a/(n+1):ℝ):ℂ) := by
  rw [←moment_nat n hn]
  simp only [T]
  norm_cast

lemma Q_neg (x : ℝ) : 𝓕 (fun y => T y ^ 2) (-x) = Q x := by
  rw [←Real.fourierInv_eq_fourier_neg]
  have h := Q_cont.fourierInv_fourier_eq Q_int (by rw [Q_hat];exact T_power_int 2 (by decide))
  rw [Q_hat] at h
  exact congrFun h x

lemma Q_bound : BddAbove (range (fun x => ‖Q x‖)) := by
  refine ⟨∫ t, ‖T t ^ 2‖,?_⟩
  rintro _ ⟨x,rfl⟩
  change ‖Q x‖ ≤ _
  rw [← Q_neg]
  exact Real.norm_fourier_le_integral_norm (fun t => T t ^ 2) (-x)

lemma Q_even (x : ℝ) : Q (-x) = Q x := by
  rw [←Q_neg,neg_neg,←Q_neg x,←Real.fourierInv_eq_fourier_neg,
    Real.fourierInv_eq_fourier_comp_neg]
  simp only [T_even]

lemma q_zero : q 0 = 1/(3*π) := by
  have h := Q_neg 0
  rw [neg_zero,Real.fourier_real_eq_integral_exp_smul] at h
  simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul] at h
  rw [integrals 2 (by decide),Q] at h
  apply Complex.ofReal_injective
  rw [←h,a]
  push_cast
  field_simp
  ring

lemma q_squared : (∫ z : ℝ, q z ^ 2) = 1/(5*π) := by
  let V := Q ⋆[ContinuousLinearMap.mul ℂ ℂ,volume] Q
  have hc : Continuous V := Q_bound.continuous_convolution_right_of_integrable _ Q_int Q_cont
  have hi : Integrable V := Q_int.integrable_convolution _ Q_int
  have hh : 𝓕 V = fun t => T t ^ 4 := by
    funext t
    unfold V
    rw [Real.fourier_mul_convolution_eq Q_int Q_int,Q_hat]
    ring
  have he := congrFun (hc.fourierInv_fourier_eq hi
    (by rw [hh];exact T_power_int 4 (by decide))) 0
  rw [hh,Real.fourierInv_eq_fourier_neg,neg_zero,Real.fourier_real_eq_integral_exp_smul] at he
  simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul] at he
  have hV : V 0 = (↑(∫ z : ℝ, q z ^ 2) : ℂ) := by
    simp only [V,convolution_def,ContinuousLinearMap.mul_apply',zero_sub,Q_even,pow_two]
    unfold Q
    norm_cast
  rw [integrals 4 (by decide),hV] at he
  apply Complex.ofReal_injective
  rw [←he,a]
  push_cast
  field_simp
  ring

end MovingEnergy.Static
end
end

theorem Conjectures.Goldbach.FixedEvenMovingExactCenterEnergy : (by
  classical
  exact let h := fun B t : ℝ => Real.exp (-Real.exp (-B) * Real.cosh (2*t))
    let g := fun B y : ℝ =>
      (∫ t : ℝ, h B t * Real.cos (t*y)) / (2*Real.pi)
    let M := fun B : ℝ => ∫ y : ℝ, Real.exp (y/2) * (g B y)^2
    let W : ℝ → ℝ → ℝ := fun B v : ℝ => if 0 < v then
      Real.rpow (2*v) (-1/2) * (g B (Real.log (2*v)))^2 / ((1/2)*M B) else 0
    let F : ℝ → ℝ → ℝ := fun B v : ℝ => ∫ x : ℝ, W B x * W B (v-x)
    ∀ C : ℝ, 0 < C →
    (∀ B : ℝ, 1 ≤ B → |2*Real.pi*M B - B| ≤ C ∧
      (∫ t : ℝ, |deriv (h B) t|) ≤ 2 ∧
      (∀ y : ℝ, 1/2 ≤ |y| → |g B y| ≤ C * Real.exp (-0.77*|y|) / |y|)) →
    Filter.Tendsto (fun B : ℝ => F B 1 / B) Filter.atTop (nhds (2/(3*Real.pi))) ∧
    Filter.Tendsto (fun B : ℝ =>
      (∫ τ in Set.Ici (0 : ℝ), Real.exp (4*Real.exp (-B)*τ) * (F B (Real.exp τ))^2) / B)
      Filter.atTop (nhds (1/(5*Real.pi)))) := by
  classical
  intro h g M W F C hC hc
  have hu := MovingEnergy.center hC hc
  have hv := MovingEnergy.energy hC hc
  rw [MovingEnergy.Static.q_zero, ← mul_div_assoc, mul_one] at hu
  rw [MovingEnergy.Static.q_squared] at hv
  exact ⟨hu,hv⟩
