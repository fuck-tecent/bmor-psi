import Conjectures.Tfc.Tf074.Tf072Contact
import Mathlib
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/

/- Adapted from Tf072 by kamyururi (b85dd8cba), Apache-2.0, with local module paths. -/
namespace TF075Prior

-- Conjectures.Tfc.Tf072.KernelGeometry
section
/- Logarithmic primitives, sign changes, weighted rows and radial mass constraints. -/

section
namespace Scout072
open MeasureTheory Set Filter
noncomputable section

def ballK (t s : ℝ) :=
  s + ((s-t)*((s+t)*Real.log (s+t)) - (s+t)*((s-t)*Real.log (s-t)))/(2*t)

theorem ballK_cont (t : ℝ) : Continuous (ballK t) := by
  have hp : Continuous (fun s : ℝ => (s+t)*Real.log (s+t)) :=
    Real.continuous_mul_log.comp (continuous_id.add continuous_const)
  have hm : Continuous (fun s : ℝ => (s-t)*Real.log (s-t)) :=
    Real.continuous_mul_log.comp (continuous_id.sub continuous_const)
  unfold ballK
  exact continuous_id.add ((((continuous_id.sub continuous_const).mul hp).sub
    ((continuous_id.add continuous_const).mul hm)).div_const _)

lemma K_logdiff {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hn : s ≠ t) :
    K t s = (s/t)*(Real.log (s+t) - Real.log (s-t)) := by
  rw [K,Real.log_div (by positivity) (abs_ne_zero.mpr (sub_ne_zero.mpr hn)),Real.log_abs]

theorem ballK_deriv {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hn : s ≠ t) :
    HasDerivAt (ballK t) (K t s) s := by
  have hp := ((hasDerivAt_id' s).add_const t)
  have hm := ((hasDerivAt_id' s).sub_const t)
  have hp' := (Real.hasDerivAt_mul_log (show s+t ≠ 0 by positivity)).comp s hp
  have hm' := (Real.hasDerivAt_mul_log (sub_ne_zero.mpr hn)).comp s hm
  have hd := (hasDerivAt_id' s).add (((hm.mul hp').sub (hp.mul hm')).div_const (2*t))
  rw [K_logdiff ht hs hn]
  convert hd using 1
  · rfl
  dsimp only [Function.comp_apply]
  field_simp
  ring

lemma K_interval {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (K t) volume a b := by
  have hp : IntervalIntegrable (fun s : ℝ => Real.log (s+t)) volume a b := by
    simpa using (intervalIntegral.intervalIntegrable_log'
      (a:=a+t) (b:=b+t)).comp_add_right t
  have hm : IntervalIntegrable (fun s : ℝ => Real.log (s-t)) volume a b := by
    simpa using (intervalIntegral.intervalIntegrable_log'
      (a:=a-t) (b:=b-t)).comp_sub_right t
  have hi : IntervalIntegrable (fun s : ℝ => (s/t)*(Real.log (s+t)-Real.log (s-t)))
      volume a b := (hp.sub hm).continuousOn_mul (g:=fun s => s/t) (by fun_prop)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hi ⊢
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne t)] with s hs hn
  exact (K_logdiff ht (ha.trans hs.1.le) hn).symm

lemma K_ball_integral_side {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b)
    (hs : b ≤ t ∨ t ≤ a) :
    (∫ s in a..b, K t s) = ballK t b-ballK t a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (ballK_cont t).continuousOn _ (K_interval ht ha hab)
  intro s hs'
  exact ballK_deriv ht (ha.trans hs'.1.le) (by rcases hs with h|h <;>
    linarith [hs'.1,hs'.2])

theorem K_ball_integral {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ s in a..b, K t s) = ballK t b-ballK t a := by
  rcases le_total b t with h|h
  · exact K_ball_integral_side ht ha hab (.inl h)
  rcases le_total t a with h'|h'
  · exact K_ball_integral_side ht ha hab (.inr h')
  rw [← intervalIntegral.integral_add_adjacent_intervals (K_interval ht ha h')
    (K_interval ht ht.le h),K_ball_integral_side ht ha h' (.inl le_rfl),
    K_ball_integral_side ht ht.le h (.inr le_rfl)]
  ring

theorem K_ball_set {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ s in Ioc a b, K t s) = ballK t b-ballK t a := by
  rw [← intervalIntegral.integral_of_le hab]
  exact K_ball_integral ht ha hab

lemma ballK_zero (t : ℝ) : ballK t 0 = 0 := by
  simp only [ballK,zero_add,zero_sub,Real.log_neg_eq_log]
  ring

lemma ballK_diag (t : ℝ) : ballK t t = t := by simp [ballK]

lemma ballK_log {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    ballK t s = s + (s^2-t^2)/(2*t)*Real.log ((s+t)/|s-t|) := by
  by_cases hn : s=t
  · subst s; simp only [ballK_diag,sub_self,zero_div,zero_mul,add_zero]
  rw [ballK,Real.log_div (by positivity) (abs_ne_zero.mpr (sub_ne_zero.mpr hn)),Real.log_abs]
  ring

theorem core_eq {t : ℝ} (ht : 0 < t) : core t = ballK t 1 := by
  rw [core,K_ball_set ht le_rfl zero_le_one,ballK_zero,sub_zero]

theorem core_one : core 1 = 1 := by rw [core_eq zero_lt_one,ballK_diag]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Set Filter
noncomputable section

lemma zlog_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    2*x ≤ Real.log ((1+x)/(1-x)) ∧
    Real.log ((1+x)/(1-x)) ≤ 2*x/(1-x^2) := by
  have h₁ := Real.sum_range_le_log_div hx hx' 1
  have h₂ := Real.log_div_le_sum_range_add hx hx' 0
  norm_num at h₁ h₂
  constructor
  · linarith
  · rw [mul_div_assoc]
    linarith

lemma log_ratio_bound {x y : ℝ} (hy : 0 ≤ y) (hxy : y < x) :
    2*y/x ≤ Real.log ((x+y)/(x-y)) ∧
    Real.log ((x+y)/(x-y)) ≤ 2*x*y/(x^2-y^2) := by
  have hx := hy.trans_lt hxy
  have h := zlog_bound (div_nonneg hy hx.le) ((div_lt_one hx).mpr hxy)
  have hne : 0 < x-y := sub_pos.mpr hxy
  have he : (1+y/x)/(1-y/x) = (x+y)/(x-y) := by field_simp
  rw [he] at h
  refine ⟨by rw [mul_div_assoc]; exact h.1,h.2.trans_eq ?_⟩
  have hsq : 0 < x^2-y^2 := by nlinarith
  have hlt : 0 < 1-(y/x)^2 := by
    have hly : y/x < 1 := (div_lt_one hx).mpr hxy
    nlinarith [div_nonneg hy hx.le]
  field_simp

lemma K_nonneg072 {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) : 0 ≤ K t s := by
  by_cases hn : s=t
  · simp [K,hn]
  unfold K
  refine mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div ?_).mpr ?_))
  · exact abs_pos.mpr (sub_ne_zero.mpr hn)
  · exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma K_scale072 {t s : ℝ} (ht : 0 < t) : K t s = K 1 (s/t) := by
  unfold K
  rw [div_one,show s/t-1=(s-t)/t by field_simp,show s/t+1=(s+t)/t by field_simp,abs_div,abs_of_pos ht,
    div_div_div_cancel_right₀ ht.ne']

lemma K1_deriv {s : ℝ} (hs : 1 < s) :
    HasDerivAt (K 1) (Real.log ((s+1)/(s-1)) - 2*s/(s^2-1)) s := by
  have hs' : 0 < s := by linarith
  have hm : 0 < s-1 := by linarith
  have hsq : 0 < s^2-1 := by nlinarith
  have h₁ := ((hasDerivAt_id' s).add_const 1).log (by positivity)
  have h₂ := ((hasDerivAt_id' s).sub_const 1).log hm.ne'
  have hd := (hasDerivAt_id' s).mul (h₁.sub h₂)
  rw [Real.log_div (by positivity) hm.ne']
  apply HasDerivAt.congr_of_eventuallyEq
    (f:=fun z : ℝ => z*(Real.log (z+1)-Real.log (z-1)))
  · convert hd using 1
    dsimp only [Pi.sub_apply]
    field_simp
    ring
  · filter_upwards [Ioi_mem_nhds hs] with y hy
    rw [K_logdiff zero_lt_one (zero_le_one.trans (mem_Ioi.mp hy).le)
      (mem_Ioi.mp hy).ne',div_one]

lemma K1_anti : AntitoneOn (K 1) (Ioi (1:ℝ)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s =>
    Real.log ((s+1)/(s-1)) - 2*s/(s^2-1)) (convex_Ioi _) ?_ ?_ ?_
  · intro x hx
    exact (K1_deriv hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (K1_deriv (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    have h := (log_ratio_bound zero_le_one (show 1 < x from interior_subset hx)).2
    simpa only [one_pow,mul_one] using sub_nonpos.mpr h

lemma K_peak_left {t a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbt : b < t) :
    K t a ≤ K t b := by
  have hb := ha.trans_le hab
  have ht := hb.trans hbt
  have ha' := hab.trans_lt hbt
  have hd : 0 < t-a := by linarith
  have hd' : 0 < t-b := by linarith
  unfold K
  rw [abs_of_neg (sub_neg.mpr ha'),abs_of_neg (sub_neg.mpr hbt),neg_sub,neg_sub]
  refine mul_le_mul (div_le_div_of_nonneg_right hab ht.le)
    (Real.log_le_log (by positivity) ((div_le_div_iff₀ hd hd').mpr ?_))
    (Real.log_nonneg ((one_le_div hd).mpr (by linarith))) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hab ht.le]

lemma K_peak_right {t s : ℝ} (ht : 1 < t) (hs : t < s) : K 1 s ≤ K t s := by
  have ht' := zero_lt_one.trans ht
  have hs' := ht'.trans hs
  rw [K_scale072 ht']
  exact K1_anti ((one_lt_div ht').mpr hs) (ht.trans hs) (div_le_self hs'.le ht.le)

lemma L_mono072 {h : ℝ → ℝ} {t a b : ℝ} (hn : 0 ≤ h t)
    (ha : 1 < a) (hab : a ≤ b) (hbt : b < t) : L h t a ≤ L h t b := by
  exact sub_le_sub (K_peak_left (zero_lt_one.trans ha) hab hbt)
    (mul_le_mul_of_nonneg_left (K1_anti ha (ha.trans_le hab) hab) hn)

lemma L_far_nonneg072 {h : ℝ → ℝ} {t s : ℝ} (hb : h t ≤ 1) (ht : 1 < t)
    (hs : t < s) : 0 ≤ L h t s := by
  exact sub_nonneg.mpr ((mul_le_of_le_one_left
    (K_nonneg072 zero_lt_one (zero_le_one.trans (ht.trans hs).le)) hb).trans (K_peak_right ht hs))

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def coeffD (f : ℝ → ℝ) (s : ℝ) := -(deriv f s * s)
def diffD (f : ℝ → ℝ) (a s : ℝ) := (f s-f (a*s))/(a-1)
def capD (f : ℝ → ℝ) (s : ℝ) := (min (f s) 1)^3

lemma coeffD_meas (f : ℝ → ℝ) : Measurable (coeffD f) :=
  ((measurable_deriv f).mul measurable_id).neg

lemma diffD_lim {f : ℝ → ℝ} {s : ℝ} (hd : DifferentiableAt ℝ f s) :
    Tendsto (fun a => diffD f a s) (𝓝[>] (1:ℝ)) (𝓝 (coeffD f s)) := by
  have hid : HasDerivAt (fun a : ℝ => a*s) s 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).mul_const s
  have hdf : HasDerivAt f (deriv f s) ((fun a : ℝ => a*s) 1) := by
    simpa using hd.hasDerivAt
  apply (((hdf.comp 1 hid).tendsto_slope.mono_left (nhdsGT_le_nhdsNE 1)).neg).congr'
  refine Eventually.of_forall fun a => ?_
  simp only [slope_def_field,Function.comp_apply,diffD,one_mul]
  ring

lemma ray_neg_mono {u : X → ℝ} (h : cap u) {R : ℝ} (hR : 0 < R)
    {e : X} (he : ‖e‖=1) : Monotone (fun s => -ray u R e (max 0 s)) := by
  intro s t hst
  apply neg_le_neg
  rcases (max_le_max le_rfl hst : max 0 s ≤ max 0 t).eq_or_lt with hm|hm
  · rw [hm]
  · apply le_of_lt
    apply pot_lt h
    rw [norm_smul,norm_smul,he,mul_one,mul_one,Real.norm_of_nonneg
        (mul_nonneg hR.le (le_max_left _ _)),Real.norm_of_nonneg
        (mul_nonneg hR.le (le_max_left _ _))]
    exact mul_lt_mul_of_pos_left hm hR

lemma ray_diff_ae {u : X → ℝ} (h : cap u) {R : ℝ} (hR : 0 < R)
    {e : X} (he : ‖e‖=1) :
    ∀ᵐ s ∂volume.restrict (Ioi (1:ℝ)), DifferentiableAt ℝ (ray u R e) s := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (ray_neg_mono h hR he).ae_differentiableAt] with s hs hd
  apply hd.neg.congr_of_eventuallyEq
  have hs' : 0 < s := zero_lt_one.trans hs
  filter_upwards [Ioi_mem_nhds hs'] with y hy
  simp only [Pi.neg_apply,max_eq_right (mem_Ioi.mp hy).le,neg_neg]

lemma diffD_cap_lim {f : ℝ → ℝ} {s : ℝ} (hd : DifferentiableAt ℝ f s)
    (hs : f s < 1) :
    Tendsto (fun a => diffD (capD f) a s) (𝓝[>] (1:ℝ)) (𝓝 (3*(f s)^2 * coeffD f s)) := by
  have hder := (hd.hasDerivAt.pow 3)
  have hder' : HasDerivAt (capD f) (3*(f s)^2 * deriv f s) s := by
    apply HasDerivAt.congr_of_eventuallyEq (f:=fun x => (f x)^3)
    · simpa using! hder
    · filter_upwards [hd.continuousAt.eventually (gt_mem_nhds hs)] with x hx
      unfold capD
      rw [min_eq_left (le_of_lt hx)]
  have hs' := diffD_lim hder'.differentiableAt
  unfold coeffD at hs' ⊢
  rw [hder'.deriv] at hs'
  convert hs' using 2
  ring

lemma ray_contD {u : X → ℝ} (h : cap u) (R : ℝ) (e : X) : Continuous (ray u R e) :=
  (pot_cont h).comp (by fun_prop)

lemma ray_scaledD (u : X → ℝ) (R : ℝ) (e : X) (a s : ℝ) :
    ray u R e (a*s) = pot u (a • ((R*s) • e)) := by
  unfold ray
  rw [smul_smul,mul_left_comm]

lemma ray_belowD {u : X → ℝ} {R : ℝ} (hc : contact u R) {e : X} (he : ‖e‖=1)
    {s : ℝ} (hs : 1 < s) : ray u R e s < 1 := by
  apply (hc.2 _).2.2.mp
  rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hc.1.le (zero_lt_one.trans hs).le),he,mul_one]
  exact lt_mul_of_one_lt_right hc.1 hs

lemma capD_one {u : X → ℝ} {R : ℝ} (hc : contact u R) {e : X} (he : ‖e‖=1)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) : capD (ray u R e) s = 1 := by
  have hn : ‖(R*s) • e‖ < R := by
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hc.1.le hs.le),he,mul_one]
    exact mul_lt_of_lt_one_right hc.1 hs'
  unfold capD ray
  rw [min_eq_right ((hc.2 _).2.1.mp hn).le,one_pow]

lemma capD_core_lim {u : X → ℝ} {R : ℝ} (hc : contact u R) {e : X} (he : ‖e‖=1)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    Tendsto (fun a => diffD (capD (ray u R e)) a s) (𝓝[>] (1:ℝ)) (𝓝 0) := by
  have hto : Tendsto (fun a => a*s) (𝓝[>] (1:ℝ)) (𝓝 s) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(1:ℝ)) (s:=Ioi (1:ℝ)))).mul_const s)
  apply tendsto_const_nhds.congr'
  filter_upwards [hto.eventually (Ioo_mem_nhds hs hs')] with a ha
  simp only [diffD,capD_one hc he hs hs',capD_one hc he ha.1 ha.2,sub_self,zero_div]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

def cross (h : ℝ → ℝ) (t c : ℝ) : Prop :=
  1 ≤ c ∧ c ≤ t ∧ (∀ x, 1 < x → x < c → L h t x ≤ 0) ∧
    ∀ x, c < x → x ≠ t → 0 ≤ L h t x

theorem exists_cross {h : ℝ → ℝ} {t : ℝ} (ht : 1 < t) (hn : 0 ≤ h t) (hb : h t ≤ 1) :
    ∃ c, cross h t c := by
  let S := {x : ℝ | x = 1 ∨ (1 < x ∧ x < t ∧ L h t x < 0)}
  have h1 : (1:ℝ) ∈ S := .inl rfl
  have hne : S.Nonempty := ⟨1,h1⟩
  have hmax : ∀ x ∈ S, x ≤ t := by
    rintro x (hx|hx)
    · exact hx.trans_le ht.le
    · exact hx.2.1.le
  have hbd : BddAbove S := ⟨t,hmax⟩
  have hlo := le_csSup hbd h1
  refine ⟨sSup S,hlo,csSup_le hne hmax,?_,?_⟩
  · intro x hx hxc
    by_contra! hl
    apply (not_le_of_gt hxc)
    refine csSup_le hne ?_
    rintro y (hy|⟨hy,hyt,hyl⟩)
    · exact hy.trans_le hx.le
    · by_contra! hxy
      exact (not_lt_of_ge (hl.le.trans (L_mono072 hn hx hxy.le hyt))) hyl
  · intro x hx hxt
    rcases hxt.lt_or_gt with hz|hz
    · by_contra! hl
      exact (not_le_of_gt hx) (le_csSup hbd (.inr ⟨hlo.trans_lt hx,hz,hl⟩))
    · exact L_far_nonneg072 hb ht hz

def ballL (h : ℝ → ℝ) (t s : ℝ) := ballK t s - h t * ballK 1 s

lemma K_Ioc_int {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn (K t) (Ioc a b) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (K_interval ht ha hab)

lemma L_Ioc_int (h : ℝ → ℝ) {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn (L h t) (Ioc a b) :=
  (K_Ioc_int ht ha hab).sub ((K_Ioc_int zero_lt_one ha hab).const_mul (h t))

lemma L_Ioc_eq (h : ℝ → ℝ) {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ s in Ioc a b, L h t s) = ballL h t b - ballL h t a := by
  unfold L ballL
  rw [integral_sub (K_Ioc_int ht ha hab) ((K_Ioc_int zero_lt_one ha hab).const_mul _),
    integral_const_mul,K_ball_set ht ha hab,K_ball_set zero_lt_one ha hab]
  ring

def crossClip (a b c : ℝ) := max a (min b c)

theorem L_abs_Ioc_eq {h : ℝ → ℝ} {t a b c : ℝ} (ht : 1 < t) (hc : cross h t c)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    (∫ s in Ioc a b, |L h t s|) =
      ballL h t a + ballL h t b - 2*ballL h t (crossClip a b c) := by
  let z := crossClip a b c
  have hz : a ≤ z := le_max_left _ _
  have hz' : z ≤ b := max_le hab (min_le_left _ _)
  have htp := zero_lt_one.trans ht
  have hap := zero_le_one.trans ha
  have hzp := hap.trans hz
  have h₁ : (∫ s in Ioc a z, |L h t s|) = -(ballL h t z-ballL h t a) := by
    rw [← L_Ioc_eq h htp hap hz,← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne z)]
      with s hs hs'
    have hsz : s < z := lt_of_le_of_ne hs.2 hs'
    have hsc : s < c := by
      rcases lt_max_iff.mp hsz with h'|h'
      · exact (not_lt_of_ge hs.1.le h').elim
      · exact h'.trans_le (min_le_right _ _)
    exact abs_of_nonpos (hc.2.2.1 s (ha.trans_lt hs.1) hsc)
  have h₂ : (∫ s in Ioc z b, |L h t s|) = ballL h t b-ballL h t z := by
    rw [← L_Ioc_eq h htp hzp hz']
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne t)]
      with s hs hs'
    have hcs : c < s := by
      have hm : min b c < s := (le_max_right _ _).trans_lt hs.1
      rcases min_lt_iff.mp hm with h'|h'
      · exact (not_lt_of_ge hs.2 h').elim
      · exact h'
    exact abs_of_nonneg (hc.2.2.2 s hcs hs')
  have hd : Disjoint (Ioc a z) (Ioc z b) :=
    Set.disjoint_left.mpr (fun _ hu hv => (not_lt_of_ge hu.2) hv.1)
  rw [← Ioc_union_Ioc_eq_Ioc hz hz',setIntegral_union hd measurableSet_Ioc
    (L_Ioc_int h htp hap hz).abs (L_Ioc_int h htp hzp hz').abs,h₁,h₂]
  dsimp only [z]
  ring

theorem ray_cross {u : X → ℝ} {R : ℝ} (hc : contact u R) {e : X} (he : ‖e‖=1)
    {t : ℝ} (ht : 1 < t) : ∃ c, cross (ray u R e) t c :=
  exists_cross ht (pot_nonneg _ _) (ray_belowD hc he ht).le

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

lemma ballK_cont_t (s : ℝ) : ContinuousOn (fun t => ballK t s) (Ioi (0:ℝ)) := by
  have hp : Continuous (fun t : ℝ => (s+t)*Real.log (s+t)) :=
    Real.continuous_mul_log.comp (continuous_const.add continuous_id)
  have hm : Continuous (fun t : ℝ => (s-t)*Real.log (s-t)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have hnum : Continuous (fun t : ℝ => (s-t)*((s+t)*Real.log (s+t)) -
      (s+t)*((s-t)*Real.log (s-t))) :=
    ((continuous_const.sub continuous_id).mul hp).sub ((continuous_const.add continuous_id).mul hm)
  exact continuousOn_const.add (hnum.continuousOn.div (g:=fun t : ℝ => 2*t)
    (by fun_prop) (fun x hx => mul_ne_zero (by norm_num) (mem_Ioi.mp hx).ne'))

def ballSlope (s t : ℝ) :=
  s/t - ((s^2+t^2)/(2*t^2))*(Real.log (s+t)-Real.log (s-t))

lemma ballK_deriv_t {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (hn : t ≠ s) :
    HasDerivAt (fun r => ballK r s) (ballSlope s t) t := by
  have hp := ((hasDerivAt_id' t).const_add s)
  have hm := ((hasDerivAt_id' t).const_sub s)
  have hp' := (Real.hasDerivAt_mul_log (show s+t ≠ 0 by positivity)).comp t hp
  have hm' := (Real.hasDerivAt_mul_log (sub_ne_zero.mpr hn.symm)).comp t hm
  have hnum := (hm.mul hp').sub (hp.mul hm')
  have hd := (hnum.div ((hasDerivAt_id' t).const_mul 2) (by positivity)).const_add s
  convert hd using 1
  · rfl
  · dsimp only [Function.comp_apply,Pi.sub_apply,Pi.mul_apply,ballSlope]
    field_simp
    ring

lemma ballSlope_nonpos {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (hn : t ≠ s) :
    ballSlope s t ≤ 0 := by
  have hc : 0 ≤ (s^2+t^2)/(2*t^2) := by positivity
  unfold ballSlope
  rw [sub_nonpos]
  rcases hn.lt_or_gt with hl|hg
  · have hpos := ht.trans hl
    have hlog := (log_ratio_bound ht.le hl).1
    rw [Real.log_div (by positivity) (sub_pos.mpr hl).ne'] at hlog
    apply le_trans _ (mul_le_mul_of_nonneg_left hlog hc)
    field_simp
    nlinarith
  · have hlog := (log_ratio_bound hs hg).1
    rw [Real.log_div (by positivity) (sub_pos.mpr hg).ne',add_comm t s,← Real.log_neg_eq_log (t-s),
      neg_sub] at hlog
    apply le_trans _ (mul_le_mul_of_nonneg_left hlog hc)
    field_simp
    nlinarith [pow_nonneg hs 3]

lemma ballK_anti_seg {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hab : a ≤ b)
    (hside : b ≤ s ∨ s ≤ a) : ballK b s ≤ ballK a s := by
  have hreg (x : ℝ) (hx : x ∈ interior (Icc a b)) : 0 < x ∧ x ≠ s := by
    rw [interior_Icc] at hx
    exact ⟨ha.trans hx.1,by rcases hside with h|h <;> linarith [hx.1,hx.2]⟩
  have hm : AntitoneOn (fun x => ballK x s) (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f':=ballSlope s) (convex_Icc _ _)
      ((ballK_cont_t s).mono (fun x hx => ha.trans_le hx.1)) ?_ ?_
    · intro x hx
      exact (ballK_deriv_t hs (hreg x hx).1 (hreg x hx).2).hasDerivWithinAt
    · intro x hx
      exact ballSlope_nonpos hs (hreg x hx).1 (hreg x hx).2
  exact hm ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

theorem ballK_anti {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hab : a ≤ b) :
    ballK b s ≤ ballK a s := by
  rcases le_total b s with h|h
  · exact ballK_anti_seg hs ha hab (.inl h)
  rcases le_total s a with h'|h'
  · exact ballK_anti_seg hs ha hab (.inr h')
  exact (ballK_anti_seg hs (ha.trans_le h') h (.inr le_rfl)).trans
    (ballK_anti_seg hs ha h' (.inl le_rfl))

theorem ballK_mono {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b) :
    ballK t a ≤ ballK t b := by
  apply sub_nonneg.mp
  rw [← K_ball_set ht ha hab]
  exact setIntegral_nonneg measurableSet_Ioc (fun x hx => K_nonneg072 ht (ha.trans hx.1.le))

lemma ballK_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) : 0 ≤ ballK t s :=
  (ballK_zero t).symm.trans_le (ballK_mono ht le_rfl hs)

theorem ballK_box {x X y Y t s : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (ht : t ∈ Icc x X) (hs : s ∈ Icc y Y) :
    ballK X y ≤ ballK t s ∧ ballK t s ≤ ballK x Y := by
  have ht' := hx.trans_le ht.1
  exact ⟨(ballK_anti hy ht' ht.2).trans (ballK_mono ht' hy hs.1),
    (ballK_anti (hy.trans hs.1) hx ht.1).trans (ballK_mono hx (hy.trans hs.1) hs.2)⟩

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

def shape (h : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 1 ≤ x → 0 ≤ h x ∧ h x ≤ 1) ∧ AntitoneOn h (Ici 1)

lemma ray_shape {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) : shape (ray u R e) := by
  refine ⟨fun x hx => ⟨pot_nonneg _ _,?_⟩,?_⟩
  · rcases hx.eq_or_lt with h|h
    · rw [← h,contact_one hc he]
    · exact (ray_belowD hc he h).le
  · intro x hx y hy hxy
    have hm := ray_neg_mono hu hc.1 he hxy
    simpa only [max_eq_right (zero_le_one.trans (mem_Ici.mp hx)),
      max_eq_right (zero_le_one.trans (mem_Ici.mp hy)),neg_le_neg_iff] using hm

lemma Q_anti {h g : ℝ → ℝ} (hh : shape h) (hg : shape g) :
    AntitoneOn (Q h g) (Ici (1:ℝ)) := by
  intro a ha b hb hab
  have hup := (hh.1 b hb).1
  have hvp := (hg.1 b hb).1
  have hx := hh.2 ha hb hab
  have hy := hg.2 ha hb hab
  exact add_le_add (add_le_add (pow_le_pow_left₀ hup hx 2)
    (mul_le_mul hx hy hvp (hup.trans hx))) (pow_le_pow_left₀ hvp hy 2)

def wcell (a b : ℝ) := min ((b-1)/a^3) ((a^2)⁻¹)
def envelope (h g : ℝ → ℝ) (a b : ℝ) := Q h g a * wcell a b

lemma wcell_nonneg {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : 0 ≤ wcell a b := by
  have ha' := zero_lt_one.trans_le ha
  exact le_min (div_nonneg (sub_nonneg.mpr (ha.trans hab)) (by positivity)) (by positivity)

lemma envelope_nonneg (h g : ℝ → ℝ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    0 ≤ envelope h g a b := mul_nonneg (Q_pos _ _ _) (wcell_nonneg ha hab)

lemma w_cell_ub {a b s : ℝ} (ha : 1 ≤ a) (hs : s ∈ Ioc a b) : w s ≤ wcell a b := by
  have hp := zero_lt_one.trans_le ha
  have h1 := ha.trans_lt hs.1
  apply le_min
  · have hsp := hp.trans hs.1
    exact (div_le_div_of_nonneg_right (sub_le_sub_right hs.2 1) (pow_nonneg hsp.le 3)).trans
      (div_le_div_of_nonneg_left (sub_nonneg.mpr (h1.le.trans hs.2))
        (pow_pos hp 3) (pow_le_pow_left₀ hp.le hs.1.le 3))
  · exact (w_le h1).trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ hp.le hs.1.le 2))

lemma cell_ub {h g : ℝ → ℝ} (hh : shape h) (hg : shape g)
    {a b s : ℝ} (ha : 1 ≤ a) (hs : s ∈ Ioc a b) :
    Q h g s * w s ≤ envelope h g a b :=
  mul_le_mul (Q_anti hh hg ha (ha.trans hs.1.le) hs.1.le) (w_cell_ub ha hs)
    (weight_pos (ha.trans_lt hs.1)).le (Q_pos _ _ _)

def turn (h : ℝ → ℝ) (t a b : ℝ) := ballL h t b - ballL h t a
def fee (h g : ℝ → ℝ) (t a b : ℝ) := envelope h g a b * |turn h t a b|
def reserve (h g : ℝ → ℝ) (t a b : ℝ) :=
  envelope h g a b * (2 * min (ballK t b - ballK t a) (h t*(ballK 1 b - ballK 1 a)))

lemma reserve_full (h g : ℝ → ℝ) (t a b : ℝ) :
    fee h g t a b + reserve h g t a b = envelope h g a b *
      ((ballK t b - ballK t a) + h t*(ballK 1 b - ballK 1 a)) := by
  have haux (x y : ℝ) : |x-y| + 2*min x y = x+y := by
    rcases le_total x y with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]; ring
  have ht : turn h t a b = (ballK t b - ballK t a) - h t*(ballK 1 b - ballK 1 a) := by
    unfold turn ballL; ring
  rw [fee,reserve,ht,← mul_add,haux]

lemma row_Ioc_int {h g : ℝ → ℝ} (hr : regularRow h g) {t a b : ℝ}
    (ht : 1 < t) (ha : 1 ≤ a) : IntegrableOn (row h g t) (Ioc a b) :=
  (hr t ht).mono_set (fun _ hx => ha.trans_lt hx.1)

lemma row_cell {h g : ℝ → ℝ} (hh : shape h) (hg : shape g) (hr : regularRow h g)
    {t a b : ℝ} (ht : 1 < t) (ha : 1 ≤ a) (hab : a ≤ b) :
    (∫ s in Ioc a b, row h g t s) ≤ envelope h g a b * ∫ s in Ioc a b, |L h t s| := by
  have hi := L_Ioc_int h (zero_lt_one.trans ht) (zero_le_one.trans ha) hab
  rw [← integral_const_mul]
  apply setIntegral_mono_on (row_Ioc_int hr ht ha) (hi.abs.const_mul _) measurableSet_Ioc
  intro s hs
  rw [row,mul_assoc,mul_comm (envelope h g a b)]
  exact mul_le_mul_of_nonneg_left (cell_ub hh hg ha hs) (abs_nonneg _)

theorem row_cell_side {h g : ℝ → ℝ} (hh : shape h) (hg : shape g) (hr : regularRow h g)
    {t a b c : ℝ} (ht : 1 < t) (ha : 1 ≤ a) (hab : a ≤ b) (hc : cross h t c)
    (hs : b ≤ c ∨ c ≤ a) :
    (∫ s in Ioc a b, row h g t s) ≤ fee h g t a b := by
  apply (row_cell hh hg hr ht ha hab).trans
  rw [fee,L_abs_Ioc_eq ht hc ha hab]
  apply mul_le_mul_of_nonneg_left _ (envelope_nonneg _ _ ha hab)
  unfold turn crossClip
  rcases hs with hx|hx
  · rw [min_eq_left hx,max_eq_right hab]
    linarith only [neg_le_abs (ballL h t b - ballL h t a)]
  · rw [max_eq_left ((min_le_right b c).trans hx)]
    linarith only [le_abs_self (ballL h t b - ballL h t a)]

theorem row_cell_any {h g : ℝ → ℝ} (hh : shape h) (hg : shape g) (hr : regularRow h g)
    {t a b : ℝ} (ht : 1 < t) (ha : 1 ≤ a) (hab : a ≤ b) :
    (∫ s in Ioc a b, row h g t s) ≤ fee h g t a b + reserve h g t a b := by
  have hp := zero_lt_one.trans ht
  have ha' := zero_le_one.trans ha
  have hi := K_Ioc_int hp ha' hab
  have hj := (K_Ioc_int zero_lt_one ha' hab).const_mul (h t)
  apply (row_cell hh hg hr ht ha hab).trans
  rw [reserve_full,← K_ball_set hp ha' hab,← K_ball_set zero_lt_one ha' hab,
    ← integral_const_mul (h t),← integral_add hi hj]
  apply mul_le_mul_of_nonneg_left _ (envelope_nonneg _ _ ha hab)
  apply setIntegral_mono_on (L_Ioc_int h hp ha' hab).abs (hi.add hj) measurableSet_Ioc
  intro s hs
  have hz := ha'.trans hs.1.le
  have h₁ := K_nonneg072 hp hz
  have h₂ := mul_nonneg (hh.1 t ht.le).1 (K_nonneg072 zero_lt_one hz)
  dsimp only [Pi.add_apply,L]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h₁,abs_of_nonneg h₂])

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Set Filter
noncomputable section

lemma w_neg_powers {s : ℝ} (hs : 0 < s) :
    w s = s ^ (-2:ℝ) - s ^ (-3:ℝ) := by
  rw [Real.rpow_neg hs.le,Real.rpow_neg hs.le, Real.rpow_two,
    show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast,w]
  field_simp

lemma w_far_int {m : ℝ} (hm : 0 < m) : IntegrableOn w (Ioi m) := by
  have h₂ := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hm
  have h₃ := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hm
  apply (h₂.sub h₃).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact (w_neg_powers (hm.trans hs)).symm

lemma w_far_mass {m : ℝ} (hm : 0 < m) :
    (∫ s in Ioi m, w s) = 1/m - 1/(2*m^2) := by
  have h₂ := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hm
  have h₃ := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hm
  rw [setIntegral_congr_fun (f:=w) (g:=fun s => s^(-2:ℝ)-s^(-3:ℝ)) measurableSet_Ioi
    (fun _ hs => w_neg_powers (hm.trans hs)),integral_sub h₂ h₃,
    integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hm,
    integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hm,
    show (-2:ℝ)+1 = -1 by norm_num,show (-3:ℝ)+1 = -2 by norm_num,
    Real.rpow_neg hm.le,Real.rpow_neg hm.le,Real.rpow_two,Real.rpow_one]
  ring

lemma K_far_anti {t m s : ℝ} (ht : 0 < t) (hm : t < m) (hs : m ≤ s) : K t s ≤ K t m := by
  rw [K_scale072 ht,K_scale072 ht (s:=m)]
  exact K1_anti ((one_lt_div ht).mpr hm) ((one_lt_div ht).mpr (hm.trans_le hs))
    (div_le_div_of_nonneg_right hs ht.le)

def tailFee (h g : ℝ → ℝ) (t m : ℝ) := K t m * Q h g m * (1/m - 1/(2*m^2))

theorem row_tail_fee {h g : ℝ → ℝ} (hh : shape h) (hg : shape g) (hr : regularRow h g)
    {t m : ℝ} (ht : 1 < t) (hm : t < m) :
    (∫ s in Ioi m, row h g t s) ≤ tailFee h g t m := by
  have hp := zero_lt_one.trans ht
  have h1 := ht.trans hm
  have hmp := hp.trans hm
  rw [tailFee,← w_far_mass hmp,← integral_const_mul]
  apply setIntegral_mono_on ((hr t ht).mono_set (Ioi_subset_Ioi h1.le))
    ((w_far_int hmp).const_mul _) measurableSet_Ioi
  intro s hs
  have hs' := mem_Ioi.mp hs
  have hn := K_nonneg072 zero_lt_one (hmp.trans hs').le
  have hL : |L h t s| ≤ K t m := by
    rw [abs_of_nonneg (L_far_nonneg072 (hh.1 t ht.le).2 ht (hm.trans hs'))]
    exact (sub_le_self _ (mul_nonneg (hh.1 t ht.le).1 hn)).trans (K_far_anti hp hm hs'.le)
  exact mul_le_mul_of_nonneg_right (mul_le_mul hL
    (Q_anti hh hg h1.le (h1.trans hs').le hs'.le) (Q_pos _ _ _)
    (K_nonneg072 hp hmp.le)) (weight_pos (h1.trans hs')).le

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Set Filter
noncomputable section

inductive Ledger (h g : ℝ → ℝ) (t C : ℝ) : ℝ → ℝ → ℝ → Prop
  | cell {a b p : ℝ} (hab : a ≤ b) (hf : fee h g t a b ≤ p)
      (hr : reserve h g t a b ≤ C) : Ledger h g t C a b p
  | join {a b d p q : ℝ} (left : Ledger h g t C a b p) (right : Ledger h g t C b d q) :
      Ledger h g t C a d (p+q)

lemma Ledger.ordered {h g : ℝ → ℝ} {t C a b p : ℝ} (hl : Ledger h g t C a b p) : a ≤ b := by
  induction hl with
  | cell hab _ _ => exact hab
  | join _ _ ih ij => exact ih.trans ij

def spent (C c a b : ℝ) := if a < c ∧ c < b then C else 0

lemma spent_nonneg {C : ℝ} (hC : 0 ≤ C) (c a b : ℝ) : 0 ≤ spent C c a b := by
  unfold spent
  split_ifs <;> first | exact le_rfl | exact hC

lemma spent_le {C : ℝ} (hC : 0 ≤ C) (c a b : ℝ) : spent C c a b ≤ C := by
  unfold spent
  split_ifs <;> first | exact le_rfl | exact hC

lemma spent_join {a b d C : ℝ} (hC : 0 ≤ C) (hab : a ≤ b) (hbd : b ≤ d) (c : ℝ) :
    spent C c a b + spent C c b d ≤ spent C c a d := by
  rcases lt_trichotomy b c with hb|hb|hb
  · have h₁ : ¬ (a < c ∧ c < b) := fun h => hb.asymm h.2
    have h₂ : (b < c ∧ c < d) ↔ (a < c ∧ c < d) :=
      ⟨fun h => ⟨hab.trans_lt h.1,h.2⟩,fun h => ⟨hb,h.2⟩⟩
    simp only [spent,ite_eq_right h₁,h₂,zero_add,le_refl]
  · subst c
    simpa [spent] using spent_nonneg hC b a d
  · have h₁ : ¬ (b < c ∧ c < d) := fun h => hb.asymm h.1
    have h₂ : (a < c ∧ c < b) ↔ (a < c ∧ c < d) :=
      ⟨fun h => ⟨h.1,h.2.trans_le hbd⟩,fun h => ⟨h.1,hb⟩⟩
    simp only [spent,ite_eq_right h₁,h₂,add_zero,le_refl]

theorem Ledger.bound {h g : ℝ → ℝ} (hh : shape h) (hg : shape g) (hr : regularRow h g)
    {t C c a b p : ℝ} (ht : 1 < t) (hC : 0 ≤ C) (hc : cross h t c)
    (hl : Ledger h g t C a b p) (ha : 1 ≤ a) :
    (∫ s in Ioc a b, row h g t s) ≤ p + spent C c a b := by
  induction hl with
  | @cell a b p hab hf he =>
    unfold spent
    split_ifs with hs
    · exact (row_cell_any hh hg hr ht ha hab).trans (add_le_add hf he)
    · rw [add_zero]
      have hside : b ≤ c ∨ c ≤ a := by
        rcases le_or_gt b c with h|h
        · exact .inl h
        · exact .inr (le_of_not_gt (fun h' => hs ⟨h',h⟩))
      exact (row_cell_side hh hg hr ht ha hab hc hside).trans hf
  | @join a b d p q hl hr' ih ij =>
    have hab := hl.ordered
    have hbd := hr'.ordered
    have hb := ha.trans hab
    have hd : Disjoint (Ioc a b) (Ioc b d) :=
      Set.disjoint_left.mpr (fun _ hu hv => (not_lt_of_ge hu.2) hv.1)
    rw [← Ioc_union_Ioc_eq_Ioc hab hbd,setIntegral_union hd measurableSet_Ioc
      (row_Ioc_int hr ht ha) (row_Ioc_int hr ht hb)]
    linarith only [ih ha,ij hb,spent_join hC hab hbd c]

def CertifiedAt (R : ℝ) (h g : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ m C p : ℝ, t < m ∧ 0 ≤ C ∧ Ledger h g t C 1 m p ∧
    R/Real.pi * (p + C + tailFee h g t m) ≤ (1589/1600)*w t

theorem certified_at_bound {R : ℝ} (hR : 0 < R) {h g : ℝ → ℝ}
    (hh : shape h) (hg : shape g) (hr : regularRow h g)
    {t : ℝ} (ht : 1 < t) (hb : CertifiedAt R h g t) :
    (R/Real.pi)/w t * (∫ s in Ioi (1:ℝ), row h g t s) ≤ 1589/1600 := by
  obtain ⟨m,C,p,hm,hC,hl,hb'⟩ := hb
  obtain ⟨c,hc⟩ := exists_cross ht (hh.1 t ht.le).1 (hh.1 t ht.le).2
  have ib := hr t ht
  have ha := ht.trans hm
  have hd : Disjoint (Ioc (1:ℝ) m) (Ioi m) :=
    Set.disjoint_left.mpr (fun _ hu hv => (not_lt_of_ge hu.2) hv)
  rw [div_mul_eq_mul_div,div_le_iff₀ (weight_pos ht)]
  apply le_trans _ hb'
  apply mul_le_mul_of_nonneg_left _ (div_pos hR Real.pi_pos).le
  rw [← Ioc_union_Ioi_eq_Ioi ha.le,setIntegral_union hd measurableSet_Ioi
    (ib.mono_set Ioc_subset_Ioi_self) (ib.mono_set (Ioi_subset_Ioi ha.le))]
  exact add_le_add ((hl.bound hh hg hr ht hC hc le_rfl).trans
    (add_le_add le_rfl (spent_le hC c 1 m))) (row_tail_fee hh hg hr ht hm)

def CertifiedRows : Prop :=
  ∀ u v, cap u → cap v → ∀ (R S : ℝ) (e : X), contact u R → contact v S → ‖e‖=1 →
  ∀ t, 1 < t → CertifiedAt S (ray u R e) (ray v S e) t

theorem rows_from_certified (h : CertifiedRows) : RowGoal := by
  intro u v hu hv R S e hc hd he t ht
  exact certified_at_bound hd.1 (ray_shape hu hc he) (ray_shape hv hd he)
    (ray_regular hc hd he (pot_cont hu) (pot_cont hv)) ht (h u v hu hv R S e hc hd he t ht)

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

lemma K_before {x y s : ℝ} (hs : 0 < s) (hx : s < x) (hy : x ≤ y) :
    K y s ≤ K x s := by
  have hxp := hs.trans hx
  have hyp := hxp.trans_le hy
  rw [K_scale072 hyp,K_scale072 hxp]
  exact K_peak_left (div_pos hs hyp) (div_le_div_of_nonneg_left hs.le hxp hy)
    ((div_lt_one hxp).mpr hx)

lemma K_after {x y s : ℝ} (hx : 0 < x) (hy : x ≤ y) (hs : y < s) :
    K x s ≤ K y s := by
  have hyp := hx.trans_le hy
  have hsp := hyp.trans hs
  rw [K_scale072 hx,K_scale072 hyp]
  exact K1_anti ((one_lt_div hyp).mpr hs) ((one_lt_div hx).mpr (hy.trans_lt hs))
    (div_le_div_of_nonneg_left hsp.le hx hy)

def cellK (t a b : ℝ) := ballK t b-ballK t a

lemma cellK_nonneg {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ cellK t a b := sub_nonneg.mpr (ballK_mono ht ha hab)

lemma cellK_before {x y a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ x) (hxy : x ≤ y) : cellK y a b ≤ cellK x a b := by
  have hx := (ha.trans_le hab).trans_le hb
  have hy := hx.trans_le hxy
  unfold cellK
  rw [← K_ball_set hx ha.le hab,← K_ball_set hy ha.le hab]
  apply integral_mono_ae (K_Ioc_int hy ha.le hab) (K_Ioc_int hx ha.le hab)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne b)]
    with s hs hn
  exact K_before (ha.trans hs.1) ((lt_of_le_of_ne hs.2 hn).trans_le hb) hxy

lemma cellK_after {x y a b : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (ha : y ≤ a) (hab : a ≤ b) : cellK x a b ≤ cellK y a b := by
  have hy := hx.trans_le hxy
  have hp := (hy.trans_le ha).le
  unfold cellK
  rw [← K_ball_set hx hp hab,← K_ball_set hy hp hab]
  apply setIntegral_mono_on (K_Ioc_int hx hp hab) (K_Ioc_int hy hp hab) measurableSet_Ioc
  exact fun s hs => K_after hx hxy (ha.trans_lt hs.1)

def lowCellK (T U a b : ℝ) :=
  if b ≤ T then cellK U a b else if U ≤ a then cellK T a b
  else max 0 (ballK U b - ballK T a)

def highCellK (T U a b : ℝ) :=
  if b ≤ T then cellK T a b else if U ≤ a then cellK U a b
  else ballK T b - ballK U a

lemma cellK_band {T U a b t : ℝ} (hT : 0 < T) (ht : t ∈ Icc T U)
    (ha : 0 < a) (hab : a ≤ b) :
    lowCellK T U a b ≤ cellK t a b ∧ cellK t a b ≤ highCellK T U a b := by
  have hp := hT.trans_le ht.1
  unfold lowCellK highCellK
  split_ifs with h₁ h₂
  · exact ⟨cellK_before ha hab (h₁.trans ht.1) ht.2,cellK_before ha hab h₁ ht.1⟩
  · exact ⟨cellK_after hT ht.1 (ht.2.trans h₂) hab,cellK_after hp ht.2 h₂ hab⟩
  · have hb := ha.le.trans hab
    exact ⟨max_le (cellK_nonneg hp ha.le hab)
      (sub_le_sub (ballK_anti hb hp ht.2) (ballK_anti ha.le hT ht.1)),
      sub_le_sub (ballK_anti hb hT ht.1) (ballK_anti ha.le hp ht.2)⟩

lemma w_band {T U t : ℝ} (hT : 1 < T) (ht : t ∈ Icc T U) :
    min (w T) (w U) ≤ w t := by
  have hp := zero_lt_one.trans hT
  have htp := hp.trans_le ht.1
  have hup := htp.trans_le ht.2
  let k := min (w T) (w U)
  have hk : 0 ≤ k := le_min (weight_pos hT).le (weight_pos
    ((hT.trans_le ht.1).trans_le ht.2)).le
  have hk₁ : k*T^3 ≤ T-1 := (le_div_iff₀ (by positivity : 0 < T^3)).mp (min_le_left _ _)
  have hk₂ : k*U^3 ≤ U-1 := (le_div_iff₀ (by positivity : 0 < U^3)).mp (min_le_right _ _)
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]
    exact min_le_left _ _
  change k ≤ (t-1)/t^3
  rw [le_div_iff₀ (by positivity)]
  have htU := sub_nonneg.mpr ht.2
  have htt := sub_nonneg.mpr ht.1
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (h.trans_le ht.2))
  have hUT := sub_nonneg.mpr (ht.1.trans ht.2)
  have haux : 0 ≤ k*(U-T)*(U-t)*(t-T)*(U+t+T) := by positivity
  linarith only [mul_le_mul_of_nonneg_left hk₁ htU,
    mul_le_mul_of_nonneg_left hk₂ htt,haux]

lemma grid_tail_fee {h g : ℝ → ℝ} {t U m : ℝ} (ht : 1 < t) (htu : t ≤ U) (hm : U < m) :
    tailFee h g t m ≤ tailFee h g U m := by
  have hp := zero_lt_one.trans ht
  have hm' := ht.trans (htu.trans_lt hm)
  have hmp := zero_lt_one.trans hm'
  have hw : 0 ≤ 1/m-1/(2*m^2) := by
    field_simp
    linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (K_after hp htu hm) (Q_pos _ _ _)) hw

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

def gridFee (h g : ℝ → ℝ) (T U a b : ℝ) :=
  envelope h g a b * max
    (highCellK T U a b - h U*cellK 1 a b)
    (h T*cellK 1 a b - lowCellK T U a b)

def gridReserve (h g : ℝ → ℝ) (T U a b : ℝ) :=
  envelope h g a b * (2*min (highCellK T U a b) (h T*cellK 1 a b))

lemma turn_cell (h : ℝ → ℝ) (t a b : ℝ) :
    turn h t a b = cellK t a b - h t*cellK 1 a b := by
  unfold turn cellK ballL
  ring

lemma grid_cell_bound {h g : ℝ → ℝ} (hh : shape h) {T U t a b : ℝ}
    (hT : 1 < T) (ht : t ∈ Icc T U) (ha : 1 ≤ a) (hab : a ≤ b) :
    fee h g t a b ≤ gridFee h g T U a b ∧
      reserve h g t a b ≤ gridReserve h g T U a b := by
  have hp := zero_lt_one.trans hT
  have ha' := zero_lt_one.trans_le ha
  have htp := hT.le.trans ht.1
  have hK := cellK_nonneg zero_lt_one ha'.le hab
  have h₁ := mul_le_mul_of_nonneg_right (hh.2 htp (htp.trans ht.2) ht.2) hK
  have h₂ := mul_le_mul_of_nonneg_right (hh.2 hT.le htp ht.1) hK
  have hcell := cellK_band hp ht ha' hab
  have he := envelope_nonneg h g ha hab
  constructor
  · rw [fee,gridFee,turn_cell]
    apply mul_le_mul_of_nonneg_left _ he
    rw [abs_le]
    constructor
    · rw [neg_le]
      rw [neg_sub]
      exact (sub_le_sub h₂ hcell.1).trans (le_max_right _ _)
    · exact (sub_le_sub hcell.2 h₁).trans (le_max_left _ _)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_min hcell.2 h₂) (by norm_num)) he

inductive GridLedger (h g : ℝ → ℝ) (T U C : ℝ) : ℝ → ℝ → ℝ → Prop
  | edge {a b p : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
      (hf : gridFee h g T U a b ≤ p) (hr : gridReserve h g T U a b ≤ C) :
      GridLedger h g T U C a b p
  | join {a b c p q : ℝ} (hl : GridLedger h g T U C a b p)
      (hr : GridLedger h g T U C b c q) : GridLedger h g T U C a c (p+q)

theorem GridLedger.point {h g : ℝ → ℝ} (hh : shape h) {T U t C a b p : ℝ}
    (hT : 1 < T) (ht : t ∈ Icc T U) (hl : GridLedger h g T U C a b p) :
    Ledger h g t C a b p := by
  induction hl with
  | @edge a b p ha hab hf hr =>
    have hb := grid_cell_bound (g:=g) hh hT ht ha hab
    exact .cell hab (hb.1.trans hf) (hb.2.trans hr)
  | join _ _ ih ij => exact .join ih ij

def middleSlab (S : ℝ) (h g : ℝ → ℝ) (T U : ℝ) : Prop :=
  1 < T ∧ T ≤ U ∧ ∃ m C p : ℝ, U < m ∧ 0 ≤ C ∧ GridLedger h g T U C 1 m p ∧
    (S/Real.pi)*(p+C+tailFee h g U m) ≤ (1589/1600)*min (w T) (w U)

inductive middleCertificate (S : ℝ) (h g : ℝ → ℝ) : ℝ → ℝ → Prop
  | slab {T U : ℝ} (hs : middleSlab S h g T U) : middleCertificate S h g T U
  | join {T U V : ℝ} (hl : middleCertificate S h g T U)
      (hr : middleCertificate S h g U V) : middleCertificate S h g T V

theorem middleSlab.point {S : ℝ} (hS : 0 < S) {h g : ℝ → ℝ} (hh : shape h)
    {T U t : ℝ} (hslab : middleSlab S h g T U) (ht : t ∈ Icc T U) :
    CertifiedAt S h g t := by
  obtain ⟨hT,_,m,C,p,hm,hC,hgri,hpay⟩ := hslab
  have htp := hT.trans_le ht.1
  refine ⟨m,C,p,ht.2.trans_lt hm,hC,hgri.point hh hT ht,?_⟩
  apply le_trans _ (hpay.trans (mul_le_mul_of_nonneg_left (w_band hT ht) (by norm_num)))
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (grid_tail_fee htp ht.2 hm)) (div_pos hS Real.pi_pos).le

theorem middleCertificate.point {S : ℝ} (hS : 0 < S) {h g : ℝ → ℝ} (hh : shape h)
    {T U t : ℝ} (hgrid : middleCertificate S h g T U) (ht : t ∈ Icc T U) :
    CertifiedAt S h g t := by
  induction hgrid with
  | slab hs => exact hs.point hS hh ht
  | @join T U V _ _ ih ij =>
    rcases le_total t U with h|h
    · exact ih ⟨ht.1,h⟩
    · exact ij ⟨h,ht.2⟩

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Set
noncomputable section

def jac (R : ℝ) (h g : ℝ → ℝ) (t : ℝ) :=
  R/Real.pi * ∫ s in Ioi (1:ℝ), K t s * (3*(h s)^2) * g s

def bdd (g : ℝ → ℝ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → |g t| ≤ C

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

lemma ray_density_D (u : X → ℝ) (R : ℝ) (e : X) (a s : ℝ) :
    rayDensity u e ((R*a)*s) = capD (ray u R e) (a*s) := by
  unfold capD ray rayDensity
  rw [mul_assoc]
  let z := (R*(a*s)) • e
  have hh : min ((pot u z)^2) 1 = (min (pot u z) 1)^2 := by
    rcases le_total (pot u z) 1 with ha|ha
    · rw [min_eq_left ha,min_eq_left]
      nlinarith [pot_nonneg u z]
    · rw [min_eq_right ha,min_eq_right] <;> nlinarith
  rw [hh,abs_of_nonneg (sq_nonneg _),← Real.rpow_two,← Real.rpow_mul
    (le_min (pot_nonneg _ _) zero_le_one),show (2:ℝ)*(3/2) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]

lemma ray_mass_scaled_D {u : X → ℝ} (h : cap u) {R : ℝ} (hR : 0 < R) {e : X}
    (he : ‖e‖=1) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IntegrableOn (fun s => K t s * capD (ray u R e) (a*s)) (Ioi (0:ℝ)) ∧
      ray u R e (a*t) = R*a/Real.pi * ∫ s in Ioi (0:ℝ), K t s * capD (ray u R e) (a*s) := by
  have hm := ray_integral h he (mul_pos hR ha) ht
  simp_rw [ray_density_D] at hm
  rw [show ray u R e (a*t) = ray u (R*a) e t by unfold ray; rw [mul_assoc]]
  exact hm

lemma ray_mass_D {u : X → ℝ} (h : cap u) {R : ℝ} (hR : 0 < R) {e : X}
    (he : ‖e‖=1) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s => K t s * capD (ray u R e) s) (Ioi (0:ℝ)) ∧
      ray u R e t = R/Real.pi * ∫ s in Ioi (0:ℝ), K t s * capD (ray u R e) s := by
  simpa only [one_mul,mul_one] using ray_mass_scaled_D h hR he zero_lt_one ht

lemma K_core_D {u : X → ℝ} (h : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (K t) (Ioc (0:ℝ) 1) := by
  obtain ⟨hi,_⟩ := ray_integral h he hc.1 ht
  apply (hi.mono_set (show Ioc 0 1 ⊆ Ioi (0:ℝ) from Ioc_subset_Ioi_self)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simp only [rayDensity_core hc he hs,mul_one]

lemma diffD_eq_integral {u : X → ℝ} (h : cap u) {R : ℝ} (hR : 0 < R) {e : X}
    (he : ‖e‖=1) {a t : ℝ} (ha : 1 < a) (ht : 0 < t) :
    IntegrableOn (fun s => K t s * diffD (capD (ray u R e)) a s) (Ioi (0:ℝ)) ∧
      diffD (ray u R e) a t = a*(R/Real.pi) *
        (∫ s in Ioi (0:ℝ), K t s * diffD (capD (ray u R e)) a s) - ray u R e t := by
  obtain ⟨hi,heq⟩ := ray_mass_D h hR he ht
  obtain ⟨hi',heq'⟩ := ray_mass_scaled_D h hR he (zero_lt_one.trans ha) ht
  simp only [diffD,← mul_div_assoc,mul_sub]
  refine ⟨(hi.sub hi').div_const _,?_⟩
  rw [integral_div,integral_sub hi hi',heq,heq']
  have hne := (sub_pos.mpr ha).ne'
  field_simp
  ring

lemma diffD_eq_split {u : X → ℝ} (h : cap u) {R : ℝ} (hR : 0 < R) {e : X}
    (he : ‖e‖=1) {a t : ℝ} (ha : 1 < a) (ht : 0 < t) :
    diffD (ray u R e) a t = a*(R/Real.pi) *
      ((∫ s in Ioc (0:ℝ) 1, K t s * diffD (capD (ray u R e)) a s) +
      (∫ s in Ioi (1:ℝ), K t s * diffD (capD (ray u R e)) a s)) - ray u R e t := by
  obtain ⟨hi,heq⟩ := diffD_eq_integral h hR he ha ht
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr (fun _ ha hb => (not_lt_of_ge ha.2) hb)
  rw [heq,← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 from zero_le_one),
    setIntegral_union hd measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
      (hi.mono_set (Ioi_subset_Ioi zero_le_one))]

lemma jac_meas_D {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (R : ℝ) :
    Measurable (jac R f g) := by
  have hi : Measurable (fun p : ℝ × ℝ => K p.1 p.2 * (3*(f p.2)^2)*g p.2) := by
    unfold K
    fun_prop
  exact measurable_const.mul (hi.stronglyMeasurable.integral_prod_right').measurable

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Set Filter
noncomputable section

lemma capD_inner {u : X → ℝ} {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    capD (ray u R e) s = 1 := by
  rcases hs.2.eq_or_lt with hz | hz
  · rw [hz,capD,contact_one hc he,min_self,one_pow]
  · exact capD_one hc he hs.1 hz

lemma capD_outer {u : X → ℝ} {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {s : ℝ} (hs : 1 < s) :
    capD (ray u R e) s = (ray u R e s)^3 := by
  rw [capD,min_eq_left (ray_belowD hc he hs).le]

theorem model_all {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s => K t s * (ray u R e s)^3) (Ioi (1:ℝ)) ∧
      ray u R e t = R/Real.pi * (ballK t 1 + exterior (ray u R e) t) := by
  obtain ⟨hi,hh⟩ := ray_mass_D hu hc.1 he ht
  let f := ray u R e
  let F := fun s => K t s * capD f s
  have hu' : IntegrableOn F (Ioc 0 1) := hi.mono_set Ioc_subset_Ioi_self
  have hv' : IntegrableOn F (Ioi 1) := hi.mono_set (Ioi_subset_Ioi zero_le_one)
  have ha : EqOn F (K t) (Ioc 0 1) := by
    intro s hs
    simp only [F,f,capD_inner hc he hs,mul_one]
  have hb : EqOn F (fun s => K t s * (f s)^3) (Ioi 1) := by
    intro s hs
    simp only [F,f,capD_outer hc he hs]
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge ha.2) hb
  refine ⟨(integrableOn_congr_fun hb measurableSet_Ioi).mp hv',?_⟩
  rw [hh,← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 from zero_le_one),
    setIntegral_union hd measurableSet_Ioi hu' hv',
    setIntegral_congr_fun measurableSet_Ioc ha,setIntegral_congr_fun measurableSet_Ioi hb,
    K_ball_set ht le_rfl zero_le_one,ballK_zero,sub_zero]
  rfl

theorem contact_eq {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    1 = R/Real.pi * (1 + exterior (ray u R e) 1) := by
  have hh := (model_all hu hc he zero_lt_one).2
  rwa [contact_one hc he,ballK_diag] at hh

lemma exterior_nonneg (u : X → ℝ) (R : ℝ) (e : X) {t : ℝ} (ht : 0 < t) :
    0 ≤ exterior (ray u R e) t := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro s hs
  exact mul_nonneg (K_nonneg072 ht (zero_le_one.trans (mem_Ioi.mp hs).le))
    (pow_nonneg (pot_nonneg _ _) _)

lemma radius_pi_le {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R) :
    R/Real.pi ≤ 1 := by
  have hp := div_pos hc.1 Real.pi_pos
  obtain ⟨e,he⟩ := unit_exists
  linarith only [contact_eq hu hc he, mul_nonneg hp.le (exterior_nonneg u R e zero_lt_one)]

lemma interior_K {s t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hs : 1 < s) :
    K t s ≤ K 1 s := by
  have hs' := zero_lt_one.trans hs
  rw [K_scale072 ht]
  exact K1_anti hs ((one_lt_div ht).mpr (ht'.trans_lt hs))
    (le_div_iff₀ ht |>.mpr (mul_le_of_le_one_right hs'.le ht'))

theorem core_pressure_le {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ray u R e t - 1 ≤ R/Real.pi * (ballK t 1 - 1) := by
  have hi : exterior (ray u R e) t ≤ exterior (ray u R e) 1 := by
    apply setIntegral_mono_on (model_all hu hc he ht).1
      (model_all hu hc he zero_lt_one).1 measurableSet_Ioi
    intro s hs
    exact mul_le_mul_of_nonneg_right (interior_K ht ht' hs) (pow_nonneg (pot_nonneg _ _) _)
  rw [(model_all hu hc he ht).2]
  linarith only [contact_eq hu hc he,mul_le_mul_of_nonneg_left hi (div_pos hc.1 Real.pi_pos).le]

lemma core_pressure_nonneg {u : X → ℝ} {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : 1 ≤ ray u R e t := by
  rcases ht'.eq_or_lt with h|h
  · rw [h,contact_one hc he]
  · apply le_of_lt
    apply (hc.2 _).2.1.mp
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hc.1.le ht.le),he,mul_one]
    exact mul_lt_of_lt_one_right hc.1 h

lemma contact_majorant {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t : ℝ} (ht : 0 < t) :
    R/Real.pi * ballK t 1 ≤ ray u R e t := by
  rw [(model_all hu hc he ht).2]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (exterior_nonneg u R e ht))
    (div_pos hc.1 Real.pi_pos).le

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Set Filter
noncomputable section

def db (t : ℝ) :=
  (1-t)*((1+t)*Real.log (1+t))-(1+t)*((1-t)*Real.log (1-t))

def primitivePressure (t : ℝ) := t/4 - t^3/12 - (1-t^2)*db t/8

lemma db_cont : Continuous db := by
  have h₁ : Continuous (fun t : ℝ => (1+t)*Real.log (1+t)) :=
    Real.continuous_mul_log.comp (continuous_const.add continuous_id)
  have h₂ : Continuous (fun t : ℝ => (1-t)*Real.log (1-t)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact ((continuous_const.sub continuous_id).mul h₁).sub
    ((continuous_const.add continuous_id).mul h₂)

lemma primitivePressure_cont : Continuous primitivePressure := by
  unfold primitivePressure
  have hc := db_cont
  fun_prop

lemma db_deriv {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    HasDerivAt db (2-2*t*(Real.log (1+t)-Real.log (1-t))) t := by
  have hp := (hasDerivAt_id' t).const_add 1
  have hm := (hasDerivAt_id' t).const_sub 1
  have hp' := (Real.hasDerivAt_mul_log (show 1+t ≠ 0 by positivity)).comp t hp
  have hm' := (Real.hasDerivAt_mul_log (sub_pos.mpr ht').ne').comp t hm
  have hd := (hm.mul hp').sub (hp.mul hm')
  convert hd using 1
  · rfl
  · dsimp only [Function.comp_apply]
    ring

lemma pressure_deriv {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    HasDerivAt primitivePressure (t*db t/2) t := by
  have id := hasDerivAt_id' t
  have hd := ((id.div_const 4).sub ((id.pow 3).div_const 12)).sub
    ((((id.pow 2).const_sub 1).mul (db_deriv ht ht')).div_const 8)
  convert hd using 1
  · rfl
  · norm_num [db]
    ring

lemma pressure_kernel {t : ℝ} (ht : 0 < t) :
    t^2*(ballK t 1 - 1) = t*db t/2 := by
  unfold db ballK
  field_simp
  ring

lemma pressure_kernel_int :
    IntegrableOn (fun t : ℝ => t^2*(ballK t 1 - 1)) (Ioc 0 1) := by
  have hc : Continuous (fun t : ℝ => t*db t/2) :=
    (continuous_id.mul db_cont).div_const _
  apply (hc.integrableOn_Icc (a:=0) (b:=1)).mono_set Ioc_subset_Icc_self |>.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (pressure_kernel hs.1).symm

lemma pressure_kernel_mass :
    (∫ t in Ioc (0:ℝ) 1, t^2*(ballK t 1 - 1)) = 1/6 := by
  have hc : Continuous (fun t : ℝ => t*db t/2) :=
    (continuous_id.mul db_cont).div_const _
  rw [setIntegral_congr_fun (g:=fun t : ℝ => t*db t/2) measurableSet_Ioc
    (fun _ hs => pressure_kernel hs.1),
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      primitivePressure_cont.continuousOn
      (fun _ hs => pressure_deriv hs.1 hs.2) (hc.intervalIntegrable 0 1)]
  norm_num [primitivePressure,db]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Set Filter
noncomputable section

def shellFactor (R : ℝ) :=
  (3:ℝ) * (volume : Measure X).real (Metric.ball 0 1) * R^3

lemma shellFactor_pos {R : ℝ} (hR : 0 < R) : 0 < shellFactor R := by
  have hv : 0 < (volume : Measure X).real (Metric.ball 0 1) := by
    apply ENNReal.toReal_pos
    · exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
    · exact measure_ball_lt_top.ne
  unfold shellFactor
  positivity

lemma scale_radial_int {R : ℝ} (hR : 0 < R) {f : X → ℝ} {F : ℝ → ℝ}
    (hf : Integrable f volume) (he : ∀ x : X, f (R • x) = F ‖x‖) :
    IntegrableOn (fun t : ℝ => t^2*F t) (Ioi (0:ℝ)) ∧
    (∫ x, f x) = shellFactor R * (∫ t in Ioi (0:ℝ), t^2*F t) := by
  have hh := hf.comp_smul hR.ne'
  simp_rw [he] at hh
  have hi := (integrable_fun_norm_addHaar (volume : Measure X) (f:=F)).mp hh
  have hp := Measure.integral_comp_smul volume f R
  simp_rw [he] at hp
  rw [integral_fun_norm_addHaar volume F] at hp
  simp only [X,finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul,nsmul_eq_mul,
    Nat.cast_ofNat,abs_of_pos (by positivity : 0 < (R^3)⁻¹)] at hi hp
  refine ⟨hi,?_⟩
  unfold shellFactor
  field_simp at hp
  linarith only [hp]

lemma radial_norm_at {u : X → ℝ} (hu : cap u) (R : ℝ) {e : X} (he : ‖e‖=1) (x : X) :
    pot u (R • x) = ray u R e ‖x‖ := by
  apply pot_radial hu
  rw [norm_smul,norm_smul,norm_mul,Real.norm_of_nonneg (norm_nonneg x),he,mul_one]

def energyRay (f : ℝ → ℝ) (t : ℝ) := (min ((f t)^2) 1)^2
def pressureRay (f : ℝ → ℝ) (t : ℝ) := max (f t - 1) 0

theorem energy_ray_mass {u : X → ℝ} (hu : cap u) {R : ℝ} (hR : 0 < R)
    {e : X} (he : ‖e‖=1) :
    IntegrableOn (fun t : ℝ => t^2*energyRay (ray u R e) t) (Ioi (0:ℝ)) ∧
    A u = shellFactor R * ∫ t in Ioi (0:ℝ), t^2*energyRay (ray u R e) t := by
  have hae : (fun x => |u x|^2) =ᵐ[volume] (fun x => (min ((pot u x)^2) 1)^2) := by
    filter_upwards [hu.2.2.2] with x hx
    rw [hx,sq_abs]
  rw [A,integral_congr_ae hae]
  apply scale_radial_int hR ((cap_A_int hu).congr hae)
  intro x
  simp only [energyRay,radial_norm_at hu R he x]

theorem pressure_ray_mass {u : X → ℝ} (hu : cap u) {R : ℝ} (hR : 0 < R)
    {e : X} (he : ‖e‖=1) :
    IntegrableOn (fun t : ℝ => t^2*pressureRay (ray u R e) t) (Ioi (0:ℝ)) ∧
    A u/8 = shellFactor R * ∫ t in Ioi (0:ℝ), t^2*pressureRay (ray u R e) t := by
  rw [← (cap_pressure hu).2]
  apply scale_radial_int hR (cap_pressure hu).1
  intro x
  simp only [pressureRay,radial_norm_at hu R he x]

lemma ray_mass_balance {u : X → ℝ} (hu : cap u) {R : ℝ} (hR : 0 < R)
    {e : X} (he : ‖e‖=1) :
    (∫ t in Ioi (0:ℝ), t^2*energyRay (ray u R e) t) =
    8 * ∫ t in Ioi (0:ℝ), t^2*pressureRay (ray u R e) t := by
  apply mul_left_cancel₀ (shellFactor_pos hR).ne'
  rw [← (energy_ray_mass hu hR he).2,mul_left_comm,
    ← (pressure_ray_mass hu hR he).2]
  ring

lemma pressure_integral_bound {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    (∫ t in Ioi (0:ℝ), t^2*pressureRay (ray u R e) t) ≤ R/Real.pi * (1/6) := by
  have hi := (pressure_ray_mass hu hc.1 he).1
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge ha.2) hb
  have hz : (∫ t in Ioi (1:ℝ), t^2*pressureRay (ray u R e) t) = 0 := by
    rw [setIntegral_congr_fun (g:=fun _ => (0:ℝ)) measurableSet_Ioi,integral_zero]
    intro s hs
    simp only [pressureRay,max_eq_right (sub_nonpos.mpr (ray_belowD hc he hs).le),mul_zero]
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 from zero_le_one),
    setIntegral_union hd measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
      (hi.mono_set (Ioi_subset_Ioi zero_le_one)),hz,add_zero,← pressure_kernel_mass,
      ← integral_const_mul (R/Real.pi)]
  apply setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self)
    (pressure_kernel_int.const_mul _) measurableSet_Ioc
  intro s hs
  rw [pressureRay,max_eq_left (sub_nonneg.mpr (core_pressure_nonneg hc he hs.1 hs.2)),
    mul_left_comm (R/Real.pi)]
  exact mul_le_mul_of_nonneg_left (core_pressure_le hu hc he hs.1 hs.2) (sq_nonneg _)

lemma total_mass_bound {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    (∫ t in Ioi (0:ℝ), t^2*energyRay (ray u R e) t) ≤ (4/3)*(R/Real.pi) := by
  rw [ray_mass_balance hu hc.1 he]
  linarith only [pressure_integral_bound hu hc he]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

lemma energy_inner {u : X → ℝ} {R : ℝ} (hc : contact u R) {e : X} (he : ‖e‖=1)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : energyRay (ray u R e) t = 1 := by
  have hn := core_pressure_nonneg hc he ht.1 ht.2
  rw [energyRay,min_eq_right (by nlinarith : 1 ≤ (ray u R e t)^2),one_pow]

lemma energy_outer {u : X → ℝ} {R : ℝ} (hc : contact u R) {e : X} (he : ‖e‖=1)
    {t : ℝ} (ht : 1 < t) : energyRay (ray u R e) t = (ray u R e t)^4 := by
  have hn : 0 ≤ ray u R e t := pot_nonneg _ _
  have hl := ray_belowD hc he ht
  rw [energyRay,min_eq_left (by nlinarith : (ray u R e t)^2 ≤ 1)]
  ring

lemma square_mass {a b : ℝ} (hab : a ≤ b) :
    (∫ t in Ioc a b, t^2) = (b^3-a^3)/3 := by
  rw [← intervalIntegral.integral_of_le hab,integral_pow]
  norm_num

theorem exterior_energy {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    IntegrableOn (fun t => t^2 * (ray u R e t)^4) (Ioi (1:ℝ)) ∧
      (∫ t in Ioi (1:ℝ), t^2 * (ray u R e t)^4) ≤ (4*(R/Real.pi)-1)/3 := by
  have hi := (energy_ray_mass hu hc.1 he).1
  have heq : EqOn (fun t => t^2*energyRay (ray u R e) t)
      (fun t => t^2*(ray u R e t)^4) (Ioi (1:ℝ)) := by
    intro t ht
    simp only [energy_outer hc he ht]
  have heq' : EqOn (fun t => t^2*energyRay (ray u R e) t)
      (fun t => t^2) (Ioc (0:ℝ) 1) := by
    intro t ht
    simp only [energy_inner hc he ht,mul_one]
  have hx := hi.mono_set (Ioi_subset_Ioi zero_le_one)
  refine ⟨(integrableOn_congr_fun heq measurableSet_Ioi).mp hx,?_⟩
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge ha.2) hb
  have hb := total_mass_bound hu hc he
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 from zero_le_one),
    setIntegral_union hd measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) hx,
    setIntegral_congr_fun measurableSet_Ioi heq,setIntegral_congr_fun measurableSet_Ioc heq',
    square_mass zero_le_one,one_pow,zero_pow (by decide : (3:ℕ) ≠ 0)] at hb
  linarith only [hb]

theorem radius_lower {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R) :
    1/4 ≤ R/Real.pi := by
  obtain ⟨e,he⟩ := unit_exists
  have hp : 0 ≤ ∫ t in Ioi (1:ℝ), t^2 * (ray u R e t)^4 :=
    setIntegral_nonneg measurableSet_Ioi (fun t _ => by positivity)
  linarith only [hp,(exterior_energy hu hc he).2]

theorem ray_fourth_bound {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {s : ℝ} (hs : 1 ≤ s) :
    (s^3 - 1)*(ray u R e s)^4 ≤ 4*(R/Real.pi)-1 := by
  obtain ⟨hi,hb⟩ := exterior_energy hu hc he
  have ht := ray_shape hu hc he
  have h₁ : IntegrableOn (fun t : ℝ => t^2) (Ioc 1 s) :=
    (show Continuous (fun t : ℝ => t^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hp : (s^3-1)/3*(ray u R e s)^4 ≤ (4*(R/Real.pi)-1)/3 := by
    calc
      _ = ∫ t in Ioc (1:ℝ) s, t^2*(ray u R e s)^4 := by
        rw [integral_mul_const,square_mass hs,one_pow]
      _ ≤ ∫ t in Ioc (1:ℝ) s, t^2*(ray u R e t)^4 := by
        apply setIntegral_mono_on (h₁.mul_const _) (hi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
        intro t htt
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (ht.1 s hs).1 (ht.2 htt.1.le hs htt.2) 4) (sq_nonneg _)
      _ ≤ ∫ t in Ioi (1:ℝ), t^2*(ray u R e t)^4 :=
        setIntegral_mono_set hi (Eventually.of_forall (fun t => by dsimp; positivity))
          (Eventually.of_forall fun _ hx => hx.1)
      _ ≤ _ := hb
  linarith only [hp]

theorem ray_fourth_explicit {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {s : ℝ} (hs : 1 < s) :
    (ray u R e s)^4 ≤ 3/(s^3-1) := by
  have h3 : 0 < s^3-1 := sub_pos.mpr (one_lt_pow₀ hs (by decide))
  rw [le_div_iff₀ h3,mul_comm]
  linarith only [ray_fourth_bound hu hc he hs.le,radius_pi_le hu hc]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set TfcTf000 HalfspacePolarization PolarizationOrbit
open scoped ENNReal
noncomputable section

def trial (R : ℝ) : X → ℝ := (Metric.ball 0 R).indicator (fun _ => 1)
def testProfile (R : ℝ) : ℝ → ℝ := (Iio R).indicator (fun _ => 1)

lemma trial_norm (R : ℝ) (x : X) : trial R x = testProfile R ‖x‖ := by
  simp only [trial,testProfile,indicator,Metric.mem_ball,dist_zero_right,mem_Iio]

lemma trial_A (R : ℝ) (x : X) : |trial R x|^2 = trial R x := by
  unfold trial
  by_cases hx : x ∈ Metric.ball (0:X) R <;> simp [hx]

lemma trial_density (R : ℝ) (x : X) : |trial R x| ^ ((3:ℝ)/2) = trial R x := by
  unfold trial
  by_cases hx : x ∈ Metric.ball (0:X) R <;>
    simp [hx,Real.zero_rpow (by norm_num : (3:ℝ)/2 ≠ 0)]

lemma trial_mass {R : ℝ} (hR : 0 < R) : A (trial R) = shellFactor R/3 := by
  unfold A
  simp_rw [trial_A]
  unfold trial
  rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_one,
    Measure.real,Measure.addHaar_ball volume _ hR.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [shellFactor,X,finrank_euclideanSpace_fin,Measure.real]
  ring

lemma trial_int (R : ℝ) : Integrable (trial R) volume :=
  (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball

lemma trial_row_int (R : ℝ) (x : X) :
    Integrable (fun y => k (x-y) * testProfile R ‖y‖) volume := by
  have hk : Measurable k := rieszKernel_measurable 3 1
  have hs : Measurable (testProfile R) := measurable_const.indicator measurableSet_Iio
  have hp := ck_pos
  apply ((nearK_int.comp_sub_left x).add ((trial_int R).const_mul ck)).mono'
    ((by fun_prop : Measurable (fun y => k (x-y) * testProfile R ‖y‖)).aestronglyMeasurable)
  refine Eventually.of_forall fun y => ?_
  simp only [Pi.add_apply,Real.norm_eq_abs,← trial_norm]
  by_cases hy : y ∈ Metric.ball (0:X) R
  · rw [trial,indicator_of_mem hy,mul_one,mul_one,abs_of_nonneg (k_nonneg _)]
    rcases lt_or_ge ‖x-y‖ 1 with hl|hl
    · rw [nearK,indicator_of_mem (show x-y ∈ Metric.ball 0 1 by simpa [Metric.mem_ball] using hl)]
      exact le_add_of_nonneg_right hp.le
    · have hle := k_far_bound zero_lt_one hl
      rw [one_pow,div_one] at hle
      exact le_add_of_nonneg_of_le (nearK_nonneg _) hle
  · rw [trial,indicator_of_notMem hy,mul_zero,mul_zero,abs_zero,add_zero]
    exact nearK_nonneg _

lemma trial_radial (R : ℝ) (x y : X) (he : ‖x‖ = ‖y‖) :
    pot (trial R) x = pot (trial R) y := by
  by_cases hxy : x=y
  · exact congrArg _ hxy
  obtain ⟨n,_,hs⟩ := BallRadial.exists_reflection_of_same_center_norm (a := 0)
    hxy (by simpa using he)
  rw [inner_zero_right] at hs
  have hnorm (z : X) : ‖reflection n 0 z‖ = ‖z‖ := by
    simpa only [reflection,zero_smul,sub_zero,map_zero,add_zero] using reflection_sub_norm n 0 z 0
  let f : X → ℝ := fun z => k (y-z) * |trial R z|^((3:ℝ)/2)
  change (∫ z, k (x-z) * |trial R z|^((3:ℝ)/2) ∂lebesgue 3) = ∫ z, f z ∂lebesgue 3
  rw [← (reflection_measurePreserving n 0).integral_comp (reflection_measurableEmbedding n 0) f]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only [f]
  rw [← hs,kernel_simplify,kernel_simplify,reflection_sub_norm,trial_norm,trial_norm,hnorm]

lemma trial_field {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    pot (trial R) ((R*t) • pole) = R/Real.pi * ballK t 1 := by
  have hs : Measurable (testProfile R) := measurable_const.indicator measurableSet_Iio
  obtain ⟨_,hh⟩ := normalized_polar hs hR ht (trial_row_int R _)
  unfold pot
  simp_rw [trial_density,trial_norm]
  rw [hh]
  have he : (fun s => K t s * testProfile R (R*s)) = (Iio 1).indicator (K t) := by
    funext s
    by_cases hs : s < 1
    · rw [testProfile,indicator_of_mem (show R*s ∈ Iio R from mul_lt_of_lt_one_right hR hs),
        indicator_of_mem (show s ∈ Iio 1 from hs),mul_one]
    · have hl : R ≤ R*s := le_mul_of_one_le_right hR.le (le_of_not_gt hs)
      rw [testProfile,indicator_of_notMem (show R*s ∉ Iio R from not_lt.mpr hl),
        indicator_of_notMem (show s ∉ Iio 1 from hs),mul_zero]
  rw [he,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo,K_ball_set ht le_rfl zero_le_one,ballK_zero,sub_zero]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

lemma core_mean_072 :
    (∫ t in Ioc (0:ℝ) 1, t^2 * ballK t 1) = 1/2 := by
  have hi : IntegrableOn (fun t : ℝ => t^2) (Ioc 0 1) :=
    (show Continuous (fun t : ℝ => t^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsum := integral_add pressure_kernel_int hi
  rw [pressure_kernel_mass,square_mass zero_le_one] at hsum
  have he (t : ℝ) : t^2*(ballK t 1 - 1) + t^2 = t^2 * ballK t 1 := by ring
  simp_rw [he] at hsum
  rw [hsum]
  norm_num

lemma trial_scaled {R : ℝ} (hR : 0 < R) :
    (fun x : X => pot (trial R) (R • x) * trial R (R • x)) =ᵐ[volume]
      (fun x : X => ((Iio 1).indicator (fun s => R/Real.pi*ballK s 1)) ‖x‖) := by
  filter_upwards [(volume : Measure X).ae_ne 0] with x hx
  have ht := norm_pos_iff.mpr hx
  have hnorm : ‖R • x‖ = ‖(R*‖x‖) • pole‖ := by
    rw [norm_smul,norm_smul,norm_mul,pole_norm,Real.norm_of_nonneg ht.le,mul_one]
  rw [trial_radial R _ _ hnorm,trial_field hR ht,trial_norm,norm_smul,
    Real.norm_of_nonneg hR.le,testProfile]
  by_cases hs : ‖x‖ < 1
  · rw [indicator_of_mem (show R*‖x‖ ∈ Iio R from mul_lt_of_lt_one_right hR hs),
      indicator_of_mem (show ‖x‖ ∈ Iio 1 from hs),mul_one]
  · have hl : R ≤ R*‖x‖ := le_mul_of_one_le_right hR.le (le_of_not_gt hs)
    rw [indicator_of_notMem (show R*‖x‖ ∉ Iio R from not_lt.mpr hl),
      indicator_of_notMem (show ‖x‖ ∉ Iio 1 from hs),mul_zero]

lemma trial_energy {R : ℝ} (hR : 0 < R) :
    D (trial R) = shellFactor R * (R/Real.pi) * (1/2) := by
  have hp := Measure.integral_comp_smul volume (fun y => pot (trial R) y * trial R y) R
  rw [integral_congr_ae (trial_scaled hR),integral_fun_norm_addHaar volume
    ((Iio 1).indicator (fun s => R/Real.pi*ballK s 1))] at hp
  simp only [X,finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul,nsmul_eq_mul,
    Nat.cast_ofNat,abs_of_pos (by positivity : 0 < (R^3)⁻¹)] at hp
  have he : (fun t : ℝ => t^2 * ((Iio 1).indicator (fun s => R/Real.pi*ballK s 1)) t) =
      (Iio 1).indicator (fun s => R/Real.pi*(s^2*ballK s 1)) := by
    funext s
    rw [← indicator_mul_right (Iio (1:ℝ)) (fun z => z^2)]
    exact congrArg (fun f : ℝ → ℝ => (Iio 1).indicator f s) (funext fun z => by ring)
  rw [he,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,← integral_Ioc_eq_integral_Ioo,
    integral_const_mul,core_mean_072] at hp
  unfold D
  simp_rw [trial_density]
  unfold shellFactor
  have hp' := congrArg (fun z => R^3*z) hp
  rw [mul_inv_cancel_left₀ (by positivity)] at hp'
  linarith only [hp']

def testR : ℝ := 3*Real.pi/4

lemma testR_pos : 0 < testR := by unfold testR; positivity
lemma testR_ratio : testR / Real.pi = 3/4 := by
  have h := Real.pi_pos
  unfold testR
  field_simp

theorem trial_feasible : feasible (trial testR) := by
  refine ⟨memLp_indicator_const _ measurableSet_ball.nullMeasurableSet _
    (.inr measure_ball_lt_top.ne),?_,?_,?_⟩
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Metric.ball (0:X) testR <;> simp [trial,hx]
  · intro he
    have hz : A (trial testR) = 0 := by
      unfold A
      rw [integral_congr_ae (g:=fun _ => (0:ℝ)) _,integral_zero]
      filter_upwards [he] with x hx
      simp only [hx,abs_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    rw [trial_mass testR_pos] at hz
    linarith [shellFactor_pos testR_pos]
  · rw [trial_mass testR_pos,trial_energy testR_pos,testR_ratio]
    ring

theorem cap_trial_comparison {u : X → ℝ} (hu : cap u) :
    A u ≤ shellFactor testR/3 := by
  have h := hu.1.2 _ trial_feasible
  rw [cap_D_eq hu,trial_mass testR_pos,trial_energy testR_pos,testR_ratio] at h
  linarith only [h]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Set Filter
noncomputable section

def radialLoad (f : ℝ → ℝ) := 1 + 3*(∫ t in Ioi (1:ℝ), t^2 * (f t)^4)

lemma load_ge_one (f : ℝ → ℝ) : 1 ≤ radialLoad f := by
  have hp : 0 ≤ ∫ t in Ioi (1:ℝ), t^2 * (f t)^4 :=
    setIntegral_nonneg measurableSet_Ioi (fun t _ => by positivity)
  unfold radialLoad
  linarith

lemma load_le_pressure {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    radialLoad (ray u R e) ≤ 4*(R/Real.pi) := by
  unfold radialLoad
  linarith only [(exterior_energy hu hc he).2]

lemma load_eq {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    A u = shellFactor R * radialLoad (ray u R e) / 3 := by
  obtain ⟨hi,ha⟩ := energy_ray_mass hu hc.1 he
  have heq : EqOn (fun t => t^2*energyRay (ray u R e) t)
      (fun t => t^2*(ray u R e t)^4) (Ioi (1:ℝ)) := by
    intro t ht
    simp only [energy_outer hc he ht]
  have heq' : EqOn (fun t => t^2*energyRay (ray u R e) t)
      (fun t => t^2) (Ioc (0:ℝ) 1) := by
    intro t ht
    simp only [energy_inner hc he ht,mul_one]
  have hx := hi.mono_set (Ioi_subset_Ioi zero_le_one)
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge ha.2) hb
  rw [ha,← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 from zero_le_one),
    setIntegral_union hd measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) hx,
    setIntegral_congr_fun measurableSet_Ioi heq,setIntegral_congr_fun measurableSet_Ioc heq',
    square_mass zero_le_one,one_pow,zero_pow (by decide : (3:ℕ) ≠ 0),radialLoad]
  ring

lemma load_scaled {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    radialLoad (ray u R e) * (R/Real.pi)^3 ≤ ((3:ℝ)/4)^3 := by
  have hs := cap_trial_comparison hu
  rw [load_eq hu hc he] at hs
  have hp := Real.pi_pos
  have hv : 0 < 3 * (volume : Measure X).real (Metric.ball 0 1) := by
    simpa [shellFactor] using shellFactor_pos (R:=1) zero_lt_one
  have hb : radialLoad (ray u R e) * R^3 ≤ testR^3 := by
    apply le_of_mul_le_mul_left _ hv
    unfold shellFactor at hs
    linarith only [hs]
  rw [← testR_ratio,div_pow,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hb (by positivity)

theorem radius_upper {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R) :
    R/Real.pi ≤ 3/4 := by
  obtain ⟨e,he⟩ := unit_exists
  have hp := div_pos hc.1 Real.pi_pos
  have h₃ := (le_mul_of_one_le_left (pow_nonneg hp.le 3)
    (load_ge_one (ray u R e))).trans (load_scaled hu hc he)
  by_contra! hg
  exact (not_lt_of_ge h₃) (pow_lt_pow_left₀ hg (by norm_num) (by decide))

lemma load_fourth {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    (radialLoad (ray u R e))^4 ≤ 27 := by
  have hm := (zero_le_one.trans (load_ge_one (ray u R e)))
  have h₃ := pow_le_pow_left₀ hm (load_le_pressure hu hc he) 3
  linarith only [mul_le_mul_of_nonneg_left h₃ hm,load_scaled hu hc he]

lemma load_explicit {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    radialLoad (ray u R e) ≤ 57/25 := by
  by_contra! hg
  have h₄ := pow_lt_pow_left₀ hg (by norm_num : (0:ℝ) ≤ 57/25) (by decide : (4:ℕ) ≠ 0)
  linarith only [h₄,load_fourth hu hc he]

lemma ext_explicit {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    (∫ t in Ioi (1:ℝ), t^2 * (ray u R e t)^4) ≤ 32/75 := by
  have h := load_explicit hu hc he
  unfold radialLoad at h
  linarith only [h]

theorem universal_ray_bound {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {s : ℝ} (hs : 1 ≤ s) :
    (s^3-1)*(ray u R e s)^4 ≤ 32/25 := by
  have hi := (exterior_energy hu hc he).1
  have ht := ray_shape hu hc he
  have h₁ : IntegrableOn (fun t : ℝ => t^2) (Ioc 1 s) :=
    (show Continuous (fun t : ℝ => t^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hp : (s^3-1)/3*(ray u R e s)^4 ≤ 32/75 := by
    calc
      _ = ∫ t in Ioc (1:ℝ) s, t^2*(ray u R e s)^4 := by
        rw [integral_mul_const,square_mass hs,one_pow]
      _ ≤ ∫ t in Ioc (1:ℝ) s, t^2*(ray u R e t)^4 := by
        apply setIntegral_mono_on (h₁.mul_const _) (hi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
        intro t htt
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (ht.1 s hs).1 (ht.2 htt.1.le hs htt.2) 4) (sq_nonneg _)
      _ ≤ ∫ t in Ioi (1:ℝ), t^2*(ray u R e t)^4 :=
        setIntegral_mono_set hi (Eventually.of_forall (fun t => by dsimp; positivity))
          (Eventually.of_forall fun _ hx => hx.1)
      _ ≤ _ := ext_explicit hu hc he
  linarith only [hp]

end
end Scout072
end
end

end TF075Prior
