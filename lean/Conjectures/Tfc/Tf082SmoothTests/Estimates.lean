import Conjectures.Tfc.Tf082SmoothTests.GroundProfile

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section
namespace TF082.Seq
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)
open Real

/-- The nonnegative exponential Taylor remainder, with no small-argument restriction. -/
def rem (x : ℝ) := exp x - 1 - x

lemma rem_nn (x : ℝ) : 0 ≤ rem x := by
  unfold rem
  linarith only [add_one_le_exp x]

lemma rem_sq {x : ℝ} (hx : 0 ≤ x) : x^2/2 ≤ rem x := by
  unfold rem
  linarith only [quadratic_le_exp_of_nonneg hx]

lemma rem_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : rem x ≤ rem y := by
  have h' := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add, add_sub_cancel] at h'
  unfold rem
  nlinarith only [h',mul_le_mul_of_nonneg_right (one_le_exp hx) (sub_nonneg.mpr h)]

lemma rem_half {x : ℝ} (hx : 0 ≤ x) :
    exp (x/2) * (x^2 / 8) ≤ rem x := by
  have he : exp x = exp (x/2) * exp (x/2) := by rw [← exp_add,add_halves]
  have h := mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg (by positivity : 0 ≤ x/2))
    (exp_pos (x/2)).le
  have h' := add_one_le_exp (x/2)
  have hj := mul_le_mul_of_nonneg_right (one_le_exp (by positivity : 0 ≤ x/2)) hx
  rw [rem, he]
  nlinarith only [h,h',hj]

def minor (z : ℝ) := max 0 (1/2 - |z|)

lemma rem_minor (z : ℝ) : z^2 * minor z ≤ rem z := by
  by_cases h : 1/2 ≤ |z|
  · rw [minor,max_eq_left (sub_nonpos.mpr h),mul_zero]
    exact rem_nn z
  have h' : |z| ≤ 1 := by linarith
  have he := (abs_le.mp (exp_bound h' (show 0 < 3 by decide))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  rw [minor,max_eq_right (by linarith : 0 ≤ 1/2 - |z|),rem]
  have h3 : |z|^3 = |z| * z^2 := by rw [pow_succ, sq_abs, mul_comm]
  rw [h3] at he
  nlinarith only [he,mul_nonneg (abs_nonneg z) (sq_nonneg z)]

/-- The two perturbations control both tails of log-amplitude. -/
def error (e s a : ℝ) := rem (-e * log a) + rem (s*e * log a)

lemma rem_both {e s c : ℝ} (he : 0 < e) (hc : 0 < c) (h1 : c ≤ 1)
    (hs : c ≤ s) (a : ℝ) : rem (c*e*|log a|) ≤ error e s a := by
  unfold error
  rcases le_total (log a) 0 with h|h
  · apply le_add_of_le_of_nonneg _ (rem_nn _)
    apply rem_mono (by positivity)
    rw [abs_of_nonpos h]
    nlinarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg he.le (neg_nonneg.mpr h))]
  · apply le_add_of_nonneg_of_le (rem_nn _)
    apply rem_mono (by positivity)
    rw [abs_of_nonneg h]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs he.le) h

lemma error_sq {e s c : ℝ} (he : 0 < e) (hc : 0 < c) (h1 : c ≤ 1)
    (hs : c ≤ s) (a : ℝ) : (c^2*e^2/2) * mom a ≤ a^2 * error e s a := by
  have h := (rem_sq (show 0 ≤ c*e*|log a| by positivity)).trans (rem_both he hc h1 hs a)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (sq_nonneg a))
  rw [mom,mul_pow,mul_pow,sq_abs]
  exact le_of_eq (by ring)

lemma exp_sub_le (x : ℝ) : exp x - 1 ≤ x * exp x := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add,add_neg_cancel,exp_zero] at h
  linarith only [h]

/-- Far-kernel radial compensation vanishes quantitatively with the two excess moments. -/
lemma perturb_scalar {e s c : ℝ} (he : 0 < e) (hc : 0 < c) (h1 : c ≤ 1)
    (hs : c ≤ s) (hsmall : 4*e ≤ c) (a : ℝ) :
    (1 + 2 * |log a|) * (exp (2*e^2*|log a|) - 1) ≤
      6*exp 2*e^2 + 48/c^2 * error e s a := by
  let r := |log a|
  have hr : 0 ≤ r := abs_nonneg _
  have he' := rem_both he hc h1 hs a
  have hp := mul_le_mul_of_nonneg_left (exp_sub_le (2*e^2*r)) (by positivity : 0 ≤ 1+2*r)
  refine hp.trans ?_
  by_cases h : r ≤ 1
  · have he1 : e ≤ 1 := by linarith
    have he2 : 2*e^2*r ≤ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg e),sq_le_sq₀ he.le zero_le_one |>.mpr he1]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) ((rem_nn _).trans he'))
    calc
      _ ≤ (1+2*1) * (2*e^2*1 * exp 2) := by gcongr
      _ = _ := by ring
  · have hgt : 1 ≤ r := (not_le.mp h).le
    have hb : 2*e^2*r ≤ c*e*r/2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hsmall (mul_nonneg he.le hr)]
    have hx : exp (c*e*r/2) * ((c*e*r)^2/8) ≤ error e s a :=
      (rem_half (by positivity : 0 ≤ c*e*r)).trans he'
    apply le_add_of_nonneg_of_le (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 48/c^2))
    calc
      _ ≤ (3*r) * (2*e^2*r * exp (c*e*r/2)) := by
        apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hb) (by positivity)
      _ = _ := by field_simp; ring
end TF082.Seq
end
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section
namespace TF082.Seq
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)
open Real

def tilt (r a : ℝ) := a^2 * exp (r * log a)
def bump (r a : ℝ) := a^2 * rem (r * log a)
def mass (r : ℝ) (f : X → ℝ) := ∫ x, tilt r (f x)
def excess (e s : ℝ) (f : X → ℝ) := mass (-e) f + mass (s*e) f - 1
def absent (f : X → ℝ) := ∫ x, |ent (f x)|
def caps (e s : ℝ) (f : X → ℝ) :=
  Integrable (fun x => tilt (-e) (f x)) volume ∧ Integrable (fun x => tilt (s*e) (f x)) volume

lemma tilt_eq {r : ℝ} (hr : 0 < 2+r) (a : ℝ) : tilt r a = |a|^(2+r) := by
  by_cases ha : a = 0
  · simp [ha,tilt,Real.zero_rpow hr.ne']
  rw [tilt,Real.rpow_add (abs_pos.mpr ha),Real.rpow_def_of_pos (abs_pos.mpr ha) r,
    Real.log_abs,Real.rpow_two,sq_abs,mul_comm r]

lemma caps_of_powers {e s : ℝ} (he : 0 < e) (h1 : e < 1) (hs : 0 < s)
    {f : X → ℝ} (hn : ∀ x, 0 ≤ f x)
    (hp : Integrable (fun x => (f x)^(2-e)) volume ∧
      Integrable (fun x => (f x)^(2+s*e)) volume) : caps e s f := by
  unfold caps
  simp_rw [tilt_eq (show 0 < 2 + -e by linarith),tilt_eq (show 0 < 2 + s*e by positivity),
    fun x => abs_of_nonneg (hn x),← sub_eq_add_neg]
  exact hp

lemma bump_eq (r a : ℝ) : bump r a = tilt r a - a^2 - r * ent a := by
  unfold bump tilt rem ent
  ring

lemma bump_int {f : X → ℝ} (hf : valid f) {r : ℝ}
    (hp : Integrable (fun x => tilt r (f x)) volume) :
    Integrable (fun x => bump r (f x)) volume ∧
    (∫ x, bump r (f x)) = mass r f - 1 ∧ 1 ≤ mass r f := by
  have hb : Integrable (fun x => bump r (f x)) volume := by
    simp_rw [bump_eq]
    exact (hp.sub hf.mem.integrable_sq).sub ((ent_int hf).const_mul r)
  have he : (∫ x, bump r (f x)) = mass r f - 1 := by
    simp_rw [bump_eq]
    have hd : Integrable (fun x => tilt r (f x) - (f x)^2) volume := hp.sub hf.mem.integrable_sq
    rw [integral_sub hd ((ent_int hf).const_mul r),
      integral_sub hp hf.mem.integrable_sq,integral_const_mul]
    change mass r f - A f - r * Ent f = _
    rw [hf.2.2.2.2.1,hf.2.2.2.2.2.1,mul_zero,sub_zero]
  refine ⟨hb,he,sub_nonneg.mp ?_⟩
  rw [← he]
  exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (rem_nn _)

lemma error_int {f : X → ℝ} (hf : valid f) {e s : ℝ} (hp : caps e s f) :
    Integrable (fun x => (f x)^2 * error e s (f x)) volume ∧
    (∫ x, (f x)^2 * error e s (f x)) = excess e s f - 1 ∧ 1 ≤ excess e s f := by
  obtain ⟨hi,ha,hl⟩ := bump_int hf hp.1
  obtain ⟨hj,hb,hr⟩ := bump_int hf hp.2
  have hx (x : X) : (f x)^2 * error e s (f x) = bump (-e) (f x) + bump (s*e) (f x) :=
    mul_add _ _ _
  simp_rw [hx]
  rw [integral_add hi hj,ha,hb,excess]
  exact ⟨hi.add hj,by ring,by linarith⟩

lemma M_bound {f : X → ℝ} (hf : valid f) {e s c : ℝ} (hp : caps e s f)
    (he : 0 < e) (hc : 0 < c) (h1 : c ≤ 1) (hs : c ≤ s) :
    c^2 * e^2 / 2 * M f ≤ excess e s f - 1 := by
  obtain ⟨hi,hj,_⟩ := error_int hf hp
  have hv : Integrable (fun x => mom (f x)) volume := hf.2.2.2.2.2.2
  rw [← hj]
  change c^2 * e^2/2 * (∫ x, mom (f x)) ≤ _
  rw [← integral_const_mul]
  exact integral_mono (hv.const_mul _) hi (fun x => error_sq he hc h1 hs (f x))

lemma abs_bound {f : X → ℝ} (hf : valid f) {δ : ℝ} (hδ : 0 < δ) :
    absent f ≤ 1/δ + δ * M f := by
  have hv : Integrable (fun x => mom (f x)) volume := hf.2.2.2.2.2.2
  have hu := hf.mem.integrable_sq.const_mul (1/δ)
  have hm := hv.const_mul δ
  have hl (a : ℝ) : |ent a| ≤ 1/δ*a^2 + δ*mom a := by
    have h : |log a| ≤ 1/δ + δ*(log a)^2 := by
      apply (mul_le_mul_iff_right₀ hδ).mp
      rw [mul_add,mul_div_cancel₀ _ hδ.ne']
      nlinarith only [sq_nonneg (1 - δ * |log a|),
        show (δ * |log a|)^2 = δ^2*(log a)^2 by rw [mul_pow,sq_abs],
        mul_nonneg hδ.le (abs_nonneg (log a))]
    rw [ent,abs_mul,abs_of_nonneg (sq_nonneg a),mom,mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a)]
  have h' := integral_mono (ent_int hf).abs (hu.add hm) (fun x => hl (f x))
  rw [integral_add' hu hm,integral_const_mul,integral_const_mul] at h'
  change absent f ≤ 1/δ*A f + δ*M f at h'
  rwa [hf.2.2.2.2.1,mul_one] at h'

/-- Pointwise integral lower test; vanishing profiles pose no log-continuity issue. -/
def test (r a : ℝ) := mom a * minor (r * log a)
lemma test_nn (r a : ℝ) : 0 ≤ test r a :=
  mul_nonneg (sq_nonneg _) (le_max_left _ _)

lemma test_bound (r a : ℝ) : test r a ≤ mom a := by
  apply mul_le_of_le_one_right (sq_nonneg _)
  exact max_le zero_le_one (by linarith only [abs_nonneg (r*log a)])

lemma test_minor (r a : ℝ) : r^2 * test r a ≤ bump r a := by
  have h := mul_le_mul_of_nonneg_left (rem_minor (r * log a)) (sq_nonneg a)
  rw [test,mom,bump]
  nlinarith only [h]

lemma test_limit {r a : ℕ → ℝ} {b : ℝ} (hr : Tendsto r atTop (𝓝 0))
    (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun n => test (r n) (a n)) atTop (𝓝 (mom b/2)) := by
  have hm : Tendsto (fun n => mom (a n)) atTop (𝓝 (mom b)) :=
    ((Real.continuous_mul_log.tendsto _).comp ha).pow 2
  by_cases h : b = 0
  · have h0 : mom b = 0 := by simp [h,mom]
    rw [h0] at hm
    rw [h0,zero_div]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
      (fun n => test_nn _ _) (fun n => test_bound _ _)
  · have hc : Continuous minor := by unfold minor; fun_prop
    have ht := hm.mul ((hc.tendsto _).comp (hr.mul (ha.log h)))
    simpa only [Function.comp_def,zero_mul,minor,abs_zero,sub_zero,
      max_eq_right (by norm_num : (0:ℝ) ≤ 1/2),mul_one_div,test] using ht

lemma test_int {f : X → ℝ} (hf : valid f) (r : ℝ) :
    Integrable (fun x => test r (f x)) volume := by
  have hm : Measurable (test r) := by unfold test mom minor; fun_prop
  have hi : Integrable (fun x => mom (f x)) volume := hf.2.2.2.2.2.2
  apply hi.mono' (hm.comp_aemeasurable hf.1).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (test_nn r (f x))]
  exact test_bound r (f x)

lemma test_lower {f : X → ℝ} (hf : valid f) {r : ℝ}
    (hp : Integrable (fun x => tilt r (f x)) volume) :
    r^2 * (∫ x, test r (f x)) ≤ mass r f - 1 := by
  obtain ⟨hi,he,_⟩ := bump_int hf hp
  rw [← he,← integral_const_mul]
  exact integral_mono ((test_int hf r).const_mul _) hi (fun x => test_minor _ _)

lemma test_pass {F : ℕ → X → ℝ} {f : X → ℝ} {r : ℕ → ℝ}
    (hf : ∀ n, valid (F n)) (hv : valid f)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hr : Tendsto r atTop (𝓝 0)) {a : ℝ} (ha : a < M f/2) :
    ∀ᶠ n in atTop, a < ∫ x, test (r n) (F n x) := by
  have hi : Integrable (fun x => mom (f x)) volume := hv.2.2.2.2.2.2
  have h : a < ∫ x, mom (f x)/2 := by rw [integral_div]; exact ha
  apply lower_pass (fun n => test_int (hf n) (r n)) (hi.div_const 2)
    (fun _ => .of_forall fun _ => test_nn _ _) _ h
  filter_upwards [hl] with x hx
  exact test_limit hr hx
end TF082.Seq
end
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section
namespace TF082.Seq
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)
open Real

open TF086transfer (rk)

def factor (α a : ℝ) := exp (2 * α * |log a|)
def price (α a : ℝ) := factor α a * entropyCost a
def line (α : ℝ) (f : X → ℝ) (z : X × X) := factor α (f z.1) * row f z
def slack (α : ℝ) (f : X → ℝ) (z : X × X) :=
  (f z.1)^2 * (f z.2)^2 + line α f z + line α f z.swap - hiFar α f z

lemma sigma_pos : 0 < σ := by unfold σ; positivity

lemma factor_ge {α : ℝ} (hα : 0 ≤ α) (a : ℝ) : 1 ≤ factor α a :=
  one_le_exp (by positivity)

lemma price_repr (α a : ℝ) :
    price α a = σ * a^2 * ((1 + 2*|log a|) * factor α a) := by
  rw [price,entropyCost,ent,abs_mul,abs_of_nonneg (sq_nonneg a)]
  ring

lemma price_nn (α a : ℝ) : 0 ≤ price α a := by
  have := sigma_pos
  rw [price_repr,factor]
  positivity

lemma price_ge {α : ℝ} (hα : 0 ≤ α) (a : ℝ) : entropyCost a ≤ price α a := by
  have := sigma_pos
  exact le_mul_of_one_le_left (by unfold entropyCost; positivity) (factor_ge hα a)

lemma price_diff {e s c : ℝ} (he : 0 < e) (hc : 0 < c) (h1 : c ≤ 1)
    (hs : c ≤ s) (hsmall : 4*e ≤ c) (a : ℝ) :
    price (e^2) a ≤ entropyCost a + (σ * (6*exp 2*e^2) * a^2 +
      (σ * (48/c^2)) * (a^2 * error e s a)) := by
  have hh := mul_le_mul_of_nonneg_left (perturb_scalar he hc h1 hs hsmall a)
    (mul_nonneg sigma_pos.le (sq_nonneg a))
  rw [price_repr,entropyCost,ent,abs_mul,abs_of_nonneg (sq_nonneg a),factor]
  linarith only [hh]

lemma price_int {f : X → ℝ} (hf : valid f) {e s c : ℝ} (hp : caps e s f)
    (he : 0 < e) (hc : 0 < c) (h1 : c ≤ 1) (hs : c ≤ s) (hsmall : 4*e ≤ c) :
    Integrable (fun x => price (e^2) (f x)) volume ∧
    (∫ x, price (e^2) (f x)) ≤ (∫ x, entropyCost (f x)) +
      (σ * (6*exp 2*e^2) + (σ * (48/c^2)) * (excess e s f - 1)) := by
  obtain ⟨hi,hj,_⟩ := error_int hf hp
  have hu := hf.mem.integrable_sq.const_mul (σ * (6*exp 2*e^2))
  have hv := hi.const_mul (σ * (48/c^2))
  have hw := entropyCost_int hf
  have hm : Measurable (price (e^2)) := by unfold price factor entropyCost ent; fun_prop
  have h : Integrable (fun x => price (e^2) (f x)) volume := by
    apply (hw.add (hu.add hv)).mono' (hm.comp_aemeasurable hf.1).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (price_nn _ _)]
    exact price_diff he hc h1 hs hsmall _
  refine ⟨h,?_⟩
  have h' := integral_mono h (hw.add (hu.add hv))
    (fun x => price_diff he hc h1 hs hsmall (f x))
  rw [integral_add' hw (hu.add hv),integral_add' hu hv,integral_const_mul,integral_const_mul,
    hj] at h'
  have ha : (∫ x, (f x)^2) = 1 := hf.2.2.2.2.1
  rwa [ha,mul_one] at h'

set_option maxHeartbeats 600000 in
lemma line_int {f : X → ℝ} (hf : valid f) {α : ℝ}
    (hp : Integrable (fun x => price α (f x)) volume) :
    Integrable (line α f) μ ∧ (∫ z, line α f z ∂μ) = ∫ x, price α (f x) := by
  have hm : Measurable (factor α) := by unfold factor; fun_prop
  have hh : AEStronglyMeasurable (line α f) μ :=
    ((hm.comp_aemeasurable hf.1.comp_fst).aestronglyMeasurable).mul (row_int hf).1.1
  have he (x : X) : (∫ y : X, line α f (x,y)) = price α (f x) := by
    change (∫ y : X, factor α (f x) * row f (x,y)) = _
    rw [integral_const_mul,(row_fiber f x).2]; rfl
  have hi : Integrable (line α f) μ := by
    apply (integrable_prod_iff hh).mpr
    refine ⟨.of_forall (fun x => (row_fiber f x).1.const_mul (factor α (f x))), ?_⟩
    have h (x y : X) : 0 ≤ line α f (x,y) :=
      mul_nonneg (exp_pos _).le (fee_nn _ (norm_nonneg _))
    simp_rw [Real.norm_eq_abs,fun x y => abs_of_nonneg (h x y),he]
    exact hp
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  exact integral_congr_ae (.of_forall he)

lemma amp_product {a : ℝ} (ha : 0 < a) : 1 ≤ a^2 * (amp a)^2 := by
  have h : a⁻¹ ≤ amp a := by
    rw [amp,← exp_log ha,log_exp,← exp_neg]
    exact exp_le_exp.mpr (neg_le_abs _)
  have hi : 1 ≤ a * amp a := by rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ ha).mp h
  rw [← mul_pow]
  exact one_le_pow₀ hi

set_option maxHeartbeats 800000 in
lemma far_weight {a b r α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ≤ a)
    (hr : 1 ≤ r) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    r^α * (a*b/r^3) ≤ a^2*b^2 + factor α a * fee a r := by
  rcases ha.eq_or_lt with hzero|ha
  · simp [← hzero,fee]
  have hrp := zero_lt_one.trans_le hr
  by_cases hl : amp a ^ 2 < r
  · have hw : r^α ≤ r := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr h1
    have ht : (1/r^2)^2 ≤ factor α a * fee a r := by
      rw [fee,show rk (amp a^2) r = amp a^2*(r^4)⁻¹ by simp [rk,indicator,hl,hl.not_ge]]
      calc
        _ = 1 * (r^4)⁻¹ := by field_simp
        _ ≤ (factor α a * (a^2 * amp a^2)) * (r^4)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact one_le_mul_of_one_le_of_one_le (factor_ge h0 _) (amp_product ha)
        _ = _ := by ring
    calc
      _ ≤ r * (a*b/r^3) := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = (a*b) * (1/r^2) := by field_simp
      _ ≤ (a*b)^2 + (1/r^2)^2 := TF086transfer.mul_le_add_sq _ _
      _ ≤ _ := by rw [mul_pow]; exact add_le_add le_rfl ht
  · have hle := le_of_not_gt hl
    have hw : r^α ≤ factor α a := by
      apply (Real.rpow_le_rpow hrp.le hle h0).trans
      rw [Real.rpow_def_of_pos (by have := amp_ge a; positivity),Real.log_pow,amp,Real.log_exp,
        factor]
      apply le_of_eq
      congr 1
      push_cast
      ring
    have hk : rk (amp a ^ 2) r = (r ^ 3)⁻¹ := by simp [rk,indicator,hr,hle,hl]
    rw [fee,hk,← div_eq_mul_inv]
    apply le_add_of_nonneg_of_le (by positivity)
    exact mul_le_mul hw (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
      (by positivity) (exp_pos _).le

lemma slack_nn {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (f : X → ℝ) {z : X × X}
    (hx : 0 ≤ f z.1) (hy : 0 ≤ f z.2) : 0 ≤ slack α f z := by
  have hp : 0 ≤ factor α (f z.1) * fee (f z.1) ‖z.1-z.2‖ :=
    mul_nonneg (exp_pos _).le (fee_nn _ (norm_nonneg _))
  have hq : 0 ≤ factor α (f z.2) * fee (f z.2) ‖z.1-z.2‖ :=
    mul_nonneg (exp_pos _).le (fee_nn _ (norm_nonneg _))
  apply sub_nonneg.mpr
  simp only [hiFar,far,line,row,Prod.fst_swap,Prod.snd_swap,norm_sub_rev z.2 z.1]
  split
  · next hr =>
    rcases le_total (f z.2) (f z.1) with h|h
    · exact (far_weight hx hy h hr h0 h1).trans (le_add_of_nonneg_right hq)
    · rw [mul_comm (f z.1) (f z.2),mul_comm (f z.1 ^ 2),add_right_comm]
      exact (far_weight hy hx h hr h0 h1).trans (le_add_of_nonneg_right hp)
  · rw [mul_zero]
    exact add_nonneg (add_nonneg (by positivity) hp) hq

lemma slack_int {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) {f : X → ℝ} (hf : valid f)
    (hp : Integrable (fun x => price α (f x)) volume) (hi : Integrable (hiFar α f) μ) :
    Integrable (slack α f) μ ∧ (∀ᵐ z ∂μ, 0 ≤ slack α f z) ∧
    (∫ z, slack α f z ∂μ) = 1 + 2 * (∫ x, price α (f x)) - ∫ z, hiFar α f z ∂μ := by
  have hq : Integrable (fun z : X × X => f z.1^2 * f z.2^2) μ :=
    hf.mem.integrable_sq.mul_prod hf.mem.integrable_sq
  obtain ⟨hr,he⟩ := line_int hf hp
  have hs : Integrable (fun z => line α f z.swap) μ := integrable_swap_iff.mpr hr
  refine ⟨((hq.add hr).add hs).sub hi,?_,?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.2.1,
      Measure.quasiMeasurePreserving_snd.ae hf.2.1] with z hx hy
    exact slack_nn h0 h1 f hx hy
  · change (∫ z, ((fun z : X × X => f z.1^2*f z.2^2) + line α f +
        (fun z : X × X => line α f z.swap)) z - hiFar α f z ∂μ) = _
    rw [integral_sub ((hq.add hr).add hs) hi, integral_add' (hq.add hr) hs,
      integral_add' hq hr,integral_prod_mul (fun x => f x^2) (fun x => f x^2),
      integral_prod_swap,he]
    change A f * A f + _ + _ - _ = _
    rw [hf.2.2.2.2.1]; ring

lemma hiFar_upper {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) {f : X → ℝ} (hf : valid f)
    (hp : Integrable (fun x => price α (f x)) volume) (hi : Integrable (hiFar α f) μ) :
    (∫ z, hiFar α f z ∂μ) ≤ 1 + 2 * (∫ x, price α (f x)) := by
  obtain ⟨_,hn,he⟩ := slack_int h0 h1 hf hp hi
  rw [← sub_nonneg,← he]
  exact integral_nonneg_of_ae hn
end TF082.Seq
end
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section
namespace TF082.Seq
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)
open Real

def proxy (e s c a : ℝ) := a^2 + c*e*|ent a| + a^2 * error e s a
def spread (e s c : ℝ) (f : X → ℝ) := excess e s f + c*e * absent f

lemma proxy_int {f : X → ℝ} (hf : valid f) {e s : ℝ} (hp : caps e s f) (c : ℝ) :
    Integrable (fun x => proxy e s c (f x)) volume ∧
    (∫ x, proxy e s c (f x)) = spread e s c f := by
  obtain ⟨hi,hj,_⟩ := error_int hf hp
  have hm := (ent_int hf).abs.const_mul (c*e)
  have ha := hf.mem.integrable_sq
  have hv : Integrable (fun x => (f x)^2 + c*e*|ent (f x)|) volume := ha.add hm
  refine ⟨hv.add hi,?_⟩
  unfold proxy
  rw [integral_add hv hi,integral_add ha hm,integral_const_mul,hj]
  change A f + c*e*absent f + _ = _
  rw [hf.2.2.2.2.1,spread]; ring

lemma spread_pos {f : X → ℝ} (hf : valid f) {e s c : ℝ} (hp : caps e s f)
    (he : 0 < e) (hc : 0 < c) : 0 < spread e s c f := by
  exact add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (error_int hf hp).2.2)
    (mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _))

lemma proxy_lower {e s c : ℝ} (he : 0 < e) (hc : 0 < c) (h1 : c ≤ 1) (hs : c ≤ s) (a : ℝ) :
    a^2 * exp (c*e*|log a|) ≤ proxy e s c a := by
  have h := rem_both he hc h1 hs a
  unfold rem at h
  rw [proxy,ent,abs_mul,abs_of_nonneg (sq_nonneg a)]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a)]

lemma exp_tangent {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) (ht1 : t ≤ 1) (x : ℝ) :
    exp (t*x) ≤ exp (t*log m) * ((1-t) + t/m * exp x) := by
  have hj := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (x-log m)) (sub_nonneg.mpr ht1)
    ht (sub_add_cancel 1 t)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one,exp_sub,exp_log hm] at hj
  rw [show t*x = t*log m + t*(x-log m) by ring,exp_add]
  exact mul_le_mul_of_nonneg_left (hj.trans_eq (by ring)) (exp_pos _).le

lemma six_envelope {α : ℝ} (ha : 0 ≤ α) (a : ℝ) :
    (1 + α/σ)*a^2 + (2*(α/σ)) * price α a ≤
      (1 + α/σ + 2*α) * (a^2 * exp (6*α*|log a|)) := by
  have hσ := sigma_pos
  have h0 : 1 ≤ factor α a := factor_ge ha a
  have h1 : (1+4*α*|log a|)*factor α a ≤ exp (6*α*|log a|) := by
    unfold factor
    rw [show 6*α*|log a| = 4*α*|log a|+2*α*|log a| by ring,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (4*α*|log a|)])
      (exp_pos _).le
  have h2 : factor α a ≤ exp (6*α*|log a|) :=
    (le_mul_of_one_le_left (exp_pos _).le (by
      linarith only [show 0 ≤ 4*α*|log a| by positivity] : 1 ≤ 1+4*α*|log a|)).trans h1
  have h3 : 1 + 4*α*|log a| * factor α a ≤ exp (6*α*|log a|) := by
    linarith only [h0,h1]
  rw [price_repr,show 2*(α/σ) * (σ * a^2 * ((1+2*|log a|) * factor α a)) =
    2*α * a^2 * ((1+2*|log a|) * factor α a) by field_simp]
  linarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg a),
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*α*a^2),
    mul_le_mul_of_nonneg_left (h0.trans h2) (by positivity : 0 ≤ α/σ*a^2)]

lemma price_tangent {e s c m : ℝ} (he : 0 < e) (hc : 0 < c) (h1 : c ≤ 1) (hs : c ≤ s)
    (hsm : 6*e ≤ c) (hm : 0 < m) (a : ℝ) :
    (1 + e^2/σ)*a^2 + (2*(e^2/σ)) * price (e^2) a ≤
      ((1 + e^2/σ + 2*e^2) * exp (6*e/c * log m)) *
        ((1 - 6*e/c)*a^2 + (6*e/c/m) * proxy e s c a) := by
  have hσ := sigma_pos
  have h := exp_tangent hm (by positivity : 0 ≤ 6*e/c) ((div_le_one hc).mpr hsm)
    (c*e*|log a|)
  rw [show 6*e/c*(c*e*|log a|) = 6*e^2*|log a| by field_simp] at h
  apply (six_envelope (sq_nonneg e) a).trans
  rw [mul_assoc (1 + e^2/σ + 2*e^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg a))
  apply le_trans (le_of_eq (show a^2 * (exp (6*e/c*log m) *
      ((1-6*e/c) + 6*e/c/m * exp (c*e*|log a|))) =
    exp (6*e/c*log m) * ((1-6*e/c)*a^2 + (6*e/c/m) * (a^2 * exp (c*e*|log a|))) by ring))
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (proxy_lower he hc h1 hs a) (by positivity))) (exp_pos _).le

set_option maxHeartbeats 700000 in
lemma tangent_integral {f : X → ℝ} (hf : valid f) {e s c : ℝ} (hp : caps e s f)
    (he : 0 < e) (hc : 0 < c) (h1 : c ≤ 1) (hs : c ≤ s) (hsm : 6*e ≤ c) :
    (1 + e^2/σ) + (2*(e^2/σ)) * (∫ x, price (e^2) (f x)) ≤
      (1 + e^2/σ + 2*e^2) * exp (6*e/c * log (spread e s c f)) := by
  have hm := spread_pos hf hp he hc
  have hi := (price_int hf hp he hc h1 hs (by linarith)).1
  obtain ⟨hu,hv⟩ := proxy_int hf hp c
  let q := (1 + e^2/σ + 2*e^2) * exp (6*e/c * log (spread e s c f))
  have hL := hf.mem.integrable_sq.const_mul (1+e^2/σ)
  have hR := hi.const_mul (2*(e^2/σ))
  have hA := hf.mem.integrable_sq.const_mul (1-6*e/c)
  have hB := hu.const_mul (6*e/c/spread e s c f)
  have h := integral_mono (hL.add hR) ((hA.add hB).const_mul q)
    (fun x => price_tangent he hc h1 hs hsm hm (f x))
  rw [integral_add' hL hR,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_add' hA hB,integral_const_mul,integral_const_mul,hv] at h
  have hA1 : (∫ x, f x ^ 2) = 1 := hf.2.2.2.2.1
  rw [hA1,mul_one,mul_one,div_mul_cancel₀ _ hm.ne',sub_add_cancel,mul_one] at h
  exact h

lemma far_tangent {f : X → ℝ} (hf : valid f) {e s c : ℝ} (hp : caps e s f)
    (he : 0 < e) (hc : 0 < c) (h1 : c ≤ 1) (hs : c ≤ s) (hsm : 6*e ≤ c)
    (hi : Integrable (hiFar (e^2) f) μ) :
    1 + e^2/σ * (∫ z, hiFar (e^2) f z ∂μ) ≤
      (1 + e^2/σ + 2*e^2) * exp (6*e/c * log (spread e s c f)) := by
  have hσ := sigma_pos
  have he' : e ≤ 1 := by linarith
  have hF := hiFar_upper (sq_nonneg e) (by nlinarith : e^2 ≤ 1) hf
    (price_int hf hp he hc h1 hs (by linarith)).1 hi
  apply le_trans _ (tangent_integral hf hp he hc h1 hs hsm)
  linarith only [mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ e^2/σ)]
end TF082.Seq
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
noncomputable section
namespace TF082.Seq

def den (e s : ℝ) (f : X → ℝ) :=
  (mass (-e) f)^(TF082Q.ea e s) * (mass (s*e) f)^(TF082Q.eb e s)

end TF082.Seq
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
noncomputable section
namespace TF082.Seq

theorem den_pos {e s : ℝ} {f : X → ℝ} (hf : valid f) (hc : caps e s f) :
    0 < den e s f :=
  mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le (bump_int hf hc.1).2.2) _)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le (bump_int hf hc.2).2.2) _)

theorem den_log {e s : ℝ} {f : X → ℝ} (hf : valid f) (hc : caps e s f) :
    Real.log (den e s f) =
    TF082Q.ea e s * Real.log (mass (-e) f) + TF082Q.eb e s * Real.log (mass (s*e) f) := by
  have hm := zero_lt_one.trans_le (bump_int hf hc.1).2.2
  have hn := zero_lt_one.trans_le (bump_int hf hc.2).2.2
  rw [den,Real.log_mul (by positivity) (by positivity),Real.log_rpow hm,Real.log_rpow hn]

theorem quotient_eq {e s : ℝ} (he : 0 < e) (he' : e < 1) (hs : 0 < s) (f : X → ℝ) :
    TF082Q.quotient e s f = TF082Q.interact (e^2) f / den e s f := by
  unfold TF082Q.quotient den mass
  simp_rw [tilt_eq (show 0 < 2 + -e by linarith),tilt_eq (show 0 < 2 + s*e by positivity),
    ← sub_eq_add_neg]

theorem mass_limits {F : ℕ → X → ℝ} {e s : ℕ → ℝ}
    (hf : ∀ n, valid (F n)) (hc : ∀ n, caps (e n) (s n) (F n))
    (hm : Tendsto (fun n => excess (e n) (s n) (F n)) atTop (𝓝 1)) :
    Tendsto (fun n => mass (-(e n)) (F n)) atTop (𝓝 1) ∧
    Tendsto (fun n => mass (s n*e n) (F n)) atTop (𝓝 1) := by
  have h₁ n := (bump_int (hf n) (hc n).1).2.2
  have h₂ n := (bump_int (hf n) (hc n).2).2.2
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm h₁
      (fun n => by unfold excess; linarith only [h₂ n])
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm h₂
      (fun n => by unfold excess; linarith only [h₁ n])

theorem log_mul_ge {x : ℝ} (hx : 0 < x) : x - 1 ≤ x * Real.log x := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hx)) hx.le
  rw [Real.log_inv,mul_sub,mul_inv_cancel₀ hx.ne'] at h
  linarith

private theorem scaled_log_ge {r e m b : ℝ} (he : 0 < e) (hm : 0 < m)
    (hb : (r*e)^2 * b ≤ m-1) : r^2 * b / m ≤ Real.log m / e^2 := by
  rw [div_le_div_iff₀ hm (pow_pos he 2)]
  nlinarith only [hb.trans (log_mul_ge hm)]

theorem den_minor {f : X → ℝ} {e s b : ℝ} (he : 0 < e)
    (hf : valid f) (hc : caps e s f) (hu : 0 ≤ TF082Q.ea e s)
    (hv : 0 ≤ TF082Q.eb e s) (hb : b ≤ ∫ x, test (-e) (f x))
    (hb' : b ≤ ∫ x, test (s*e) (f x)) :
    TF082Q.ea e s * (b / mass (-e) f) +
    TF082Q.eb e s * (s^2 * b / mass (s*e) f) ≤ Real.log (den e s f) / e^2 := by
  have hm := zero_lt_one.trans_le (bump_int hf hc.1).2.2
  have hn := zero_lt_one.trans_le (bump_int hf hc.2).2.2
  have h₁ := (mul_le_mul_of_nonneg_left hb (sq_nonneg (-e))).trans (test_lower hf hc.1)
  have h₂ := (mul_le_mul_of_nonneg_left hb' (sq_nonneg (s*e))).trans (test_lower hf hc.2)
  have h₃ : b / mass (-e) f ≤ Real.log (mass (-e) f) / e^2 := by
    simpa using (scaled_log_ge (r := -1) (b := b) he hm (by simpa using h₁))
  rw [den_log hf hc,add_div,mul_div_assoc (TF082Q.ea e s),mul_div_assoc (TF082Q.eb e s)]
  exact add_le_add (mul_le_mul_of_nonneg_left h₃ hu)
    (mul_le_mul_of_nonneg_left (scaled_log_ge he hn h₂) hv)

theorem weight_limits {e s : ℕ → ℝ} {t : ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t)) (ht : 0 < t) :
    Tendsto (fun j => TF082Q.ea (e j) (s j)) atTop (𝓝 (t/(1+t))) ∧
    Tendsto (fun j => TF082Q.eb (e j) (s j)) atTop (𝓝 (1/(1+t))) := by
  have h := hs.const_add 1
  have hp := h.const_mul 3
  have hd : 1+t ≠ 0 := by positivity
  have hd' : 3*(1+t) ≠ 0 := by positivity
  have hu := (he.const_mul 2).div hp hd'
  constructor
  · simpa [TF082Q.ea] using ((hs.div h hd).add hu).add ((hs.mul (he.pow 2)).div hp hd')
  · simpa [TF082Q.eb] using (((tendsto_const_nhds (x := (1:ℝ))).div h hd).sub hu).add
      ((he.pow 2).div hp hd')

theorem den_lower {F : ℕ → X → ℝ} {f : X → ℝ} {e s : ℕ → ℝ} {t : ℝ}
    (ht : 0 < t) (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hp : ∀ n, 0 < e n) (hf : ∀ n, valid (F n)) (hv : valid f)
    (hc : ∀ n, caps (e n) (s n) (F n))
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hm : Tendsto (fun n => excess (e n) (s n) (F n)) atTop (𝓝 1))
    (a : ℝ) (ha : a < t*M f/2) :
    ∀ᶠ n in atTop, a < Real.log (den (e n) (s n) (F n)) / (e n)^2 := by
  have ha' : a/t < M f/2 := (div_lt_iff₀ ht).mpr (by linarith)
  obtain ⟨b,hb,hb'⟩ := exists_between ha'
  have hn : Tendsto (fun n => -(e n)) atTop (𝓝 0) := by simpa using he.neg
  have hq : Tendsto (fun n => s n*e n) atTop (𝓝 0) := by simpa using hs.mul he
  have hn' := test_pass hf hv hl hn hb'
  have hq' := test_pass hf hv hl hq hb'
  obtain ⟨hm₁,hm₂⟩ := mass_limits hf hc hm
  obtain ⟨hu,hv'⟩ := weight_limits he hs ht
  have hh := (hu.mul ((tendsto_const_nhds (x := b)).div hm₁ one_ne_zero)).add
    (hv'.mul (((hs.pow 2).mul_const b).div hm₂ one_ne_zero))
  have hh' : a < t/(1+t)*(b/1) + 1/(1+t)*(t^2*b/1) := by
    apply ((div_lt_iff₀ ht).mp hb).trans_le
    apply le_of_eq
    have hd : 0 < 1+t := by positivity
    field_simp
  filter_upwards [hn',hq',hu.eventually_const_lt (by positivity : 0 < t/(1+t)),
    hv'.eventually_const_lt (by positivity : 0 < 1/(1+t)),hh.eventually_const_lt hh']
    with n h₁ h₂ h₃ h₄ h₅
  exact h₅.trans_le (den_minor (hp n) (hf n) (hc n) h₃.le h₄.le h₁.le h₂.le)

end TF082.Seq
end
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section
namespace TF082.Seq
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)
open Real

open TfcTf000.AlphaZero
open TF082Q (data profile scaled profile_regular profile_positive ea eb)

def fringe (e : ℝ) (f : X → ℝ) := ∫ z, hiFar (e^2) f z ∂μ
def edge (e : ℝ) (f : X → ℝ) := ∫ z, hiNear (e^2) f z ∂μ
def jet (e : ℝ) := (kernelMassFactor 3 (e^2) - 1) / e^2

lemma edge_nn (e : ℝ) (f : X → ℝ) : 0 ≤ edge e f :=
  integral_nonneg (fun z => mul_nonneg (by positivity) (near_nn f z))

lemma jet_limit {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hp : ∀ n, 0 < e n) :
    Tendsto (fun n => jet (e n)) atTop (𝓝 TF082Q.κ) := by
  have hα : Tendsto (fun n => e n ^ 2) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [zero_pow (by decide : 2 ≠ 0)] using he.pow 2,
      .of_forall fun n => pow_pos (hp n) 2⟩
  rw [← TF082Q.first_eq]
  exact (kernelMassFactor_first_order (by decide : 1 ≤ 3)).comp hα

lemma den_ge {e s : ℝ} {f : X → ℝ} (hf : valid f) (hp : caps e s f)
    (h1 : 0 ≤ ea e s) (h2 : 0 ≤ eb e s) : 1 ≤ den e s f :=
  one_le_mul_of_one_le_of_one_le (one_le_rpow (bump_int hf hp.1).2.2 h1)
    (one_le_rpow (bump_int hf hp.2).2.2 h2)

lemma den_log_floor {e s d : ℝ} {f : X → ℝ} (hf : valid f) (hp : caps e s f)
    (hd : 0 < d) (h1 : d ≤ ea e s) (h2 : d ≤ eb e s) :
    d * log (excess e s f) ≤ log (den e s f) := by
  have ha := (bump_int hf hp.1).2.2
  have hb := (bump_int hf hp.2).2.2
  have hA := zero_lt_one.trans_le ha
  have hB := zero_lt_one.trans_le hb
  have hm : excess e s f ≤ mass (-e) f * mass (s*e) f := by
    rw [excess]
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (zero_lt_one.trans_le (error_int hf hp).2.2) hm) hd.le)
  rw [Real.log_mul hA.ne' hB.ne',den,Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hA,Real.log_rpow hB,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 (Real.log_nonneg ha))
    (mul_le_mul_of_nonneg_right h2 (Real.log_nonneg hb))

lemma weight_floor {e s c b : ℝ} (he : 0 < e) (he1 : e < 1)
    (hc : 0 < c) (hc1 : c ≤ 1) (hs : c ≤ s) (hb : s ≤ b) :
    c / (3*(1+b)) ≤ ea e s ∧ c / (3*(1+b)) ≤ eb e s := by
  have hsp := hc.trans_le hs
  have hbp := hsp.trans_le hb
  have h : c/(3*(1+b)) ≤ c/(3*(1+s)) :=
    div_le_div_of_nonneg_left hc.le (by positivity) (by gcongr)
  constructor
  · apply h.trans
    rw [ea]
    field_simp
    nlinarith only [hs,he,hsp,mul_nonneg hsp.le (sq_nonneg e)]
  · apply h.trans
    rw [eb]
    field_simp
    nlinarith only [hc1,he1,sq_nonneg e]

lemma profile_caps {a b : ℝ} {e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hd : data a b e s u y) (j : ℕ) :
    caps (e j) (s j) (profile e u y j) := by
  obtain ⟨he,h1,hs,_⟩ := hd j
  obtain ⟨_,_,hn,hp⟩ := profile_regular ha hd j
  exact caps_of_powers he h1 (ha.trans_le hs) hn hp

lemma quotient_den {e s : ℝ} (he : 0 < e) (h1 : e < 1) (hs : 0 < s) (f : X → ℝ) :
    TF082Q.quotient e s f = TF082Q.interact (e^2) f / den e s f := by
  rw [TF082Q.quotient,den,mass,mass]
  simp_rw [tilt_eq (show 0 < 2 + -e by linarith),tilt_eq (show 0 < 2 + s*e by positivity),
    ← sub_eq_add_neg]

lemma massfactor_pos {e : ℝ} (he : 0 < e) (h1 : e < 1) : 0 < kernelMassFactor 3 (e^2) := by
  rw [kernelMassFactor_eq_rieszConstant (by decide) (pow_pos he 2)]
  have hs := sphereCoefficient_pos (by decide : 1 ≤ 3)
  have hr := TfcTf000.rieszConstant_pos (N := 3) (pow_pos he 2)
    (by norm_num; nlinarith)
  positivity

lemma profile_log {a b : ℝ} {e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hd : data a b e s u y) (j : ℕ) :
    let f := profile e u y j
    0 < 1 + (e j)^2/σ * (fringe (e j) f - edge (e j) f/2) ∧
    scaled e s u y j * (e j)^2 + log (den (e j) (s j) f) =
      log (kernelMassFactor 3 ((e j)^2)) +
        log (1 + (e j)^2/σ * (fringe (e j) f - edge (e j) f/2)) := by
  let f := profile e u y j
  obtain ⟨he,h1,hs,_⟩ := hd j
  have hf : valid f := (profile_regular ha hd j).1
  have hp : caps (e j) (s j) f := profile_caps ha hd j
  have hA := zero_lt_one.trans_le (bump_int hf hp.1).2.2
  have hB := zero_lt_one.trans_le (bump_int hf hp.2).2.2
  have hD : 0 < den (e j) (s j) f := by unfold den; positivity
  have hK := massfactor_pos he h1
  have hi : TF082Q.quotient (e j) (s j) f =
      kernelMassFactor 3 ((e j)^2) *
        (1 + (e j)^2/σ * (fringe (e j) f - edge (e j) f/2)) / den (e j) (s j) f := by
    rw [quotient_den he h1 (ha.trans_le hs), (profile_identity ha hd j).2.2]
    rfl
  have hq : 0 < TF082Q.quotient (e j) (s j) f := profile_positive ha hd j
  rw [hi] at hq
  have hpos := (div_pos_iff_of_pos_right hD).mp hq
  have hp' := pos_of_mul_pos_right hpos hK.le
  refine ⟨hp',?_⟩
  change log (TF082Q.quotient (e j) (s j) f) / (e j)^2 * (e j)^2 + _ = _
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 he.ne'),hi,Real.log_div hpos.ne' hD.ne',
    Real.log_mul hK.ne' hp'.ne',sub_add_cancel]
end TF082.Seq
end
end

section
open Filter
open scoped Topology

namespace TF082.Seq

theorem log_cap {e c d m T B U : ℝ} (he : 0 < e) (hc : 0 < c) (hd : 0 < d)
    (hm : 1 ≤ m) (hT : 0 ≤ T) (hU : c^2*e^2/2 * U ≤ m-1)
    (hTU : ∀ δ : ℝ, 0 < δ → T ≤ 1/δ + δ*U) (hsmall : 24*e ≤ c*d)
    (h : d*Real.log m ≤ B*e^2 + (6*e/c)*Real.log (m+c*e*T)) :
    Real.log m ≤ (2/d)*(B + 288/(c^2*d))*e^2 := by
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hL : 0 ≤ Real.log m := Real.log_nonneg hm
  have hmT : 0 < m+c*e*T := add_pos_of_pos_of_nonneg hm0 (by positivity)
  have hL₂ : Real.log (m+c*e*T) ≤ Real.log m+c*e*T/m := by
    have hh := Real.log_le_sub_one_of_pos (div_pos hmT hm0)
    rw [Real.log_div hmT.ne' hm0.ne',add_div,div_self hm0.ne'] at hh
    linarith only [hh]
  have hfrac : (m-1)/m ≤ Real.log m := by
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hm0)
    rw [Real.log_inv] at hh
    rw [sub_div,div_self hm0.ne',one_div]
    linarith only [hh]
  have hc6 : 6*e/c ≤ d/4 := by
    apply (div_le_iff₀ hc).mpr
    linarith only [hsmall]
  let δ := c^2*d/48
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hh₁ : d*Real.log m ≤ B*e^2+(d/4)*Real.log m+6*e^2*T/m := by
    calc
      _ ≤ B*e^2+(6*e/c)*Real.log (m+c*e*T) := h
      _ ≤ B*e^2+(6*e/c)*(Real.log m+c*e*T/m) := by
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hL₂ (show 0 ≤ 6*e/c by positivity))
      _ = B*e^2+(6*e/c)*Real.log m+6*e^2*T/m := by field_simp; ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hc6 hL]
  have hh₂ : 6*e^2*T/m ≤ (288/(c^2*d))*e^2+(d/4)*Real.log m := by
    calc
      _ = (6*e^2/m)*T := by ring
      _ ≤ (6*e^2/m)*(1/δ+δ*U) :=
        mul_le_mul_of_nonneg_left (hTU δ hδ) (by positivity)
      _ = ((6/δ)*e^2)/m + (12*δ/(c^2*m))*(c^2*e^2/2*U) := by
        field_simp [hc.ne',hm0.ne',hδ.ne']
        ring
      _ ≤ (6/δ)*e^2+(12*δ/(c^2*m))*(m-1) := by
        exact add_le_add (div_le_self (by positivity) hm)
          (mul_le_mul_of_nonneg_left hU (by positivity))
      _ = (288/(c^2*d))*e^2+(d/4)*((m-1)/m) := by
        dsimp [δ]
        field_simp [hc.ne',hd.ne',hm0.ne']
        ring
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hfrac (show 0 ≤ d/4 by positivity))
  have hlast : Real.log m*d ≤ 2*(B+288/(c^2*d))*e^2 := by
    linear_combination 2*hh₁ + 2*hh₂
  calc
    _ ≤ (2*(B+288/(c^2*d))*e^2)/d := (le_div_iff₀ hd).2 hlast
    _ = _ := by ring

theorem m_sub_one_cap {m a : ℝ} (hm : 1 ≤ m) (hlog : Real.log m ≤ a) (ha : a ≤ 1) :
    m-1 ≤ 2*a := by
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hz : 0 ≤ Real.log m := Real.log_nonneg hm
  have h1 : Real.log m ≤ 1 := hlog.trans ha
  have he := Real.abs_exp_sub_one_sub_id_le (show |Real.log m| ≤ 1 by rwa [abs_of_nonneg hz])
  rw [Real.exp_log hm0] at he
  have h2 := (abs_le.mp he).2
  have h3 := mul_le_mul_of_nonneg_left h1 hz
  nlinarith only [hlog,h2,h3]

theorem m_sub_one_eventually {ι : Type*} {l : Filter ι} {e m : ι → ℝ} {C : ℝ}
    (he : Tendsto e l (𝓝 0)) (hm : ∀ᶠ i in l, 1 ≤ m i)
    (hlog : ∀ᶠ i in l, Real.log (m i) ≤ C*(e i)^2) :
    ∀ᶠ i in l, m i-1 ≤ 2*C*(e i)^2 := by
  have ht : Tendsto (fun i => C*(e i)^2) l (𝓝 0) := by
    simpa using (he.pow 2).const_mul C
  filter_upwards [hm,hlog,ht.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))] with i hi hl hr
  have hz := m_sub_one_cap hi hl (show C*(e i)^2 < 1 from hr).le
  linarith only [hz]

end TF082.Seq
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section
namespace TF082.Seq
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)
open Real

open TfcTf000.AlphaZero
open TF082Q (data profile scaled profile_regular profile_positive ea eb)

variable {a b t : ℝ} {e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}

lemma sharp_upper (ha : 0 < a) (hd : data a b e s u y) (j : ℕ) :
    let f := profile e u y j
    scaled e s u y j + log (den (e j) (s j) f) / (e j)^2 ≤
      jet (e j) + (fringe (e j) f - edge (e j) f/2) / σ := by
  let f := profile e u y j
  have he := (hd j).1
  have hK := massfactor_pos he (hd j).2.1
  obtain ⟨hp,hl⟩ := profile_log ha hd j
  have h0 := log_le_sub_one_of_pos hp
  have h1 := log_le_sub_one_of_pos hK
  have h2 := add_le_add h1 h0
  rw [← hl] at h2
  have h3 := div_le_div_of_nonneg_right h2 (sq_nonneg (e j))
  apply (le_trans (le_of_eq _) h3).trans_eq
  · unfold jet
    have := sigma_pos
    field_simp
    ring
  · field_simp

set_option maxHeartbeats 800000 in
lemma log_upper (ha : 0 < a) (hd : data a b e s u y) (j : ℕ)
    {c d L U : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hca : c ≤ a)
    (hd0 : 0 < d) (hd1 : d ≤ c/(3*(1+b)))
    (hsm : 6*e j ≤ c) (hl : L ≤ scaled e s u y j) (hu : jet (e j) ≤ U) :
    let f := profile e u y j
    d * log (excess (e j) (s j) f) ≤
      (U + 1/σ + 2 - L)*(e j)^2 + (6*e j/c) * log (spread (e j) (s j) c f) := by
  let f := profile e u y j
  obtain ⟨he,h1,hs,hb,_⟩ := hd j
  have hf := (profile_regular ha hd j).1
  have hp := profile_caps ha hd j
  have hK := massfactor_pos he h1
  have hσ := sigma_pos
  obtain ⟨hpos,heq⟩ := profile_log ha hd j
  obtain ⟨hw1,hw2⟩ := weight_floor he h1 hc hc1 (hca.trans hs) hb
  have hfloor := den_log_floor hf hp hd0 (hd1.trans hw1) (hd1.trans hw2)
  have htan := far_tangent hf hp he hc hc1 (hca.trans hs) hsm (profile_identity ha hd j).2.1
  have hraw : 1 + (e j)^2 / σ * (fringe (e j) f - edge (e j) f / 2) ≤
      (1 + (e j)^2/σ + 2*(e j)^2) * exp (6*e j/c * log (spread (e j) (s j) c f)) := by
    apply le_trans _ htan
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_self _ (div_nonneg (edge_nn _ _) zero_le_two)) (by positivity))
  have hlog := Real.log_le_log hpos hraw
  rw [Real.log_mul (by positivity) (exp_pos _).ne',Real.log_exp] at hlog
  have hbase := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (e j)^2/σ + 2*(e j)^2)
  have hjet := (div_le_iff₀ (pow_pos he 2)).mp hu
  have kl := (Real.log_le_sub_one_of_pos hK).trans hjet
  have hbase' : log (1 + (e j)^2/σ + 2*(e j)^2) ≤ (1/σ+2)*(e j)^2 := by
    apply hbase.trans_eq
    ring
  dsimp only
  unfold f at hlog
  linarith only [heq,kl,hbase',hlog,hfloor,mul_le_mul_of_nonneg_right hl (sq_nonneg (e j))]

lemma excess_budget (ha : 0 < a) (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b e s u y) :
    ∃ C : ℝ, ∀ᶠ j in atTop, excess (e j) (s j) (profile e u y j) - 1 ≤ C * (e j)^2 := by
  let c := min 1 a
  have hc : 0 < c := lt_min zero_lt_one ha
  have hc1 : c ≤ 1 := min_le_left _ _
  have hca : c ≤ a := min_le_right _ _
  have hb := ha.trans_le ((hd 0).2.2.1.trans (hd 0).2.2.2.1)
  let d := c / (3*(1+b))
  have hd0 : 0 < d := by unfold d; positivity
  let L := TF082Q.S t - 1
  let U := TF082Q.κ + 1
  let B := U + 1/σ + 2 - L
  have hlow := TF082Q.lower_sup ha he hs hd L (by dsimp [L]; linarith)
  have hup := (jet_limit he (fun j => (hd j).1)).eventually_lt_const
    (show TF082Q.κ < U by dsimp [U]; linarith)
  have hsm := he.eventually_lt_const (show 0 < c / 6 by positivity)
  have hsm' := he.eventually_lt_const (show 0 < c*d/24 by positivity)
  let m := fun j => excess (e j) (s j) (profile e u y j)
  have hm (j : ℕ) : 1 ≤ m j := (error_int (profile_regular ha hd j).1 (profile_caps ha hd j)).2.2
  have hlog : ∀ᶠ j in atTop, log (m j) ≤ (2/d)*(B + 288/(c^2*d))*(e j)^2 := by
    filter_upwards [hlow,hup,hsm,hsm'] with j hl hu h1 h2
    have hf := (profile_regular ha hd j).1
    have hp := profile_caps ha hd j
    have ht : 0 ≤ absent (profile e u y j) := integral_nonneg (fun _ => abs_nonneg _)
    exact log_cap (hd j).1 hc hd0 (hm j) ht
      (M_bound hf hp (hd j).1 hc hc1 (hca.trans (hd j).2.2.1))
      (fun δ hδ => abs_bound hf hδ) (by linarith only [h2])
      (log_upper ha hd j hc hc1 hca hd0 le_rfl (by linarith only [h1]) hl.le hu.le)
  exact ⟨_,m_sub_one_eventually he (.of_forall hm) hlog⟩
end TF082.Seq
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082.Seq
open TF086transfer (μ far far_eq far_int adm_iff)

/-- Clip the unweighted row deficit instead of taking a limit of a divergent
amplitude factor. This gives an integrable lower bound at every index. -/
def clippedGap (α : ℝ) (f : X → ℝ) (z : X × X) :=
  max 0 (gap f z + far f f z - hiFar α f z)

lemma clippedGap_int {α : ℝ} {f : X → ℝ} (hf : valid f) (hi : Integrable (hiFar α f) μ) :
    Integrable (clippedGap α f) μ := by
  have he := ((adm_iff f).mpr hf).1
  have hz : Integrable (fun _ : X × X => (0:ℝ)) μ := integrable_zero _ _ _
  exact hz.sup (((gap_int hf).1.add (far_int he he)).sub hi)

lemma clippedGap_le {α : ℝ} {f : X → ℝ} (hα : 0 ≤ α) {z : X × X}
    (hz : 0 ≤ slack α f z) : clippedGap α f z ≤ slack α f z := by
  have hh (y : X × X) : row f y ≤ line α f y :=
    le_mul_of_one_le_left (fee_nn _ (norm_nonneg _)) (factor_ge hα _)
  refine max_le hz ?_
  rw [gap,sub_add_cancel,slack]
  exact sub_le_sub (add_le_add (add_le_add le_rfl (hh z)) (hh z.swap)) le_rfl

lemma clippedGap_tendsto {F : ℕ → X → ℝ} {f : X → ℝ} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hv : valid f)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    ∀ᵐ z ∂μ, Tendsto (fun n => clippedGap (e n^2) (F n) z) atTop (𝓝 (gap f z)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hl,
    Measure.quasiMeasurePreserving_snd.ae hl,(gap_int hv).2.1] with z hx hy hz
  have ht : Tendsto (fun n => far (F n) (F n) z) atTop (𝓝 (far f f z)) := by
    unfold far
    by_cases h : 1 ≤ ‖z.1-z.2‖
    · simp only [h,ite_true]; exact (hx.mul hy).div_const _
    · simp [h]
  have hp : Tendsto (fun n => hiFar (e n^2) (F n) z) atTop (𝓝 (far f f z)) := by
    by_cases h : 1 ≤ ‖z.1-z.2‖
    · have hne := (zero_lt_one.trans_le h).ne'
      have hu := (tendsto_const_nhds (x := ‖z.1-z.2‖)).rpow (he.pow 2) (.inl hne)
      simpa only [hiFar,zero_pow (by decide : 2 ≠ 0),Real.rpow_zero,one_mul] using hu.mul ht
    · simp [hiFar,far,h]
  have hg : Tendsto (fun n => gap (F n) z) atTop (𝓝 (gap f z)) :=
    ((((hx.pow 2).mul (hy.pow 2)).add
      (fee_tendsto (norm_nonneg (z.1-z.2)) hx)).add
      (fee_tendsto (norm_nonneg (z.2-z.1)) hy)).sub ht
  have hg' := (tendsto_const_nhds (x := (0:ℝ))).max ((hg.add ht).sub hp)
  rw [add_sub_cancel_right,max_eq_right hz] at hg'
  exact hg'

theorem hiFar_pass {F : ℕ → X → ℝ} {f : X → ℝ} {e s : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (he : Tendsto e atTop (𝓝 0)) (hp : ∀ n, 0 < e n)
    (hs : ∀ n, c ≤ s n) (hf : ∀ n, valid (F n)) (hr : ∀ n, decreasing (F n))
    (hv : valid f) (hcap : ∀ n, caps (e n) (s n) (F n))
    (hi : ∀ n, Integrable (hiFar (e n^2) (F n)) μ) (hM : ∀ n, M (F n) ≤ C)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hm : Tendsto (fun n => excess (e n) (s n) (F n)) atTop (𝓝 1))
    (a : ℝ) (ha : (∫ z, fr 1 f z) < a) :
    ∀ᶠ n in atTop, (∫ z, hiFar (e n^2) (F n) z ∂μ) < a := by
  let d := (a - (∫ z, fr 1 f z))/4
  have hdp : 0 < d := by unfold d; linarith
  have hδ : (∫ z, gap f z ∂μ) - d < ∫ z, gap f z ∂μ := sub_lt_self _ hdp
  have hh := lower_pass (fun n => clippedGap_int (hf n) (hi n)) (gap_int hv).1
    (fun n => .of_forall fun _ => le_max_left _ _) (clippedGap_tendsto he hv hl) hδ
  have hcost := (ent_limit hf hr hM hl).2.2
  have h₁ := ((he.pow 2).const_mul (6*Real.exp 2)).const_mul σ
  have h₂ := (hm.sub_const 1).const_mul (σ * (48/c^2))
  have hupper := hcost.add (h₁.add h₂)
  simp only [zero_pow (by decide : 2 ≠ 0),sub_self,mul_zero,add_zero] at hupper
  have hsmall : ∀ᶠ n in atTop, 4*e n ≤ c :=
    (he.const_mul 4).eventually_le_const (by linarith)
  filter_upwards [hh,hsmall,hupper.eventually_lt_const
    (show (∫ x, entropyCost (f x)) < (∫ x, entropyCost (f x)) + d by linarith)]
    with n hn hsmall' hu
  obtain ⟨hpi,hpb⟩ := price_int (hf n) (hcap n) (hp n) hc hc1 (hs n) hsmall'
  have hs1 : e n^2 ≤ 1 := by nlinarith only [hp n,hsmall',hc1]
  obtain ⟨hsi,hsn,hse⟩ := slack_int (sq_nonneg (e n)) hs1 (hf n) hpi (hi n)
  have hsl := integral_mono_ae (clippedGap_int (hf n) (hi n)) hsi
    (hsn.mono fun _ hz => clippedGap_le (sq_nonneg _) hz)
  have hlow := hn.trans_le hsl
  have hhigh := hpb.trans_lt hu
  rw [hse,(gap_int hv).2.2] at hlow
  unfold d at hlow hhigh
  linarith only [hlow,hhigh,ha]

end TF082.Seq
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
noncomputable section
namespace TF082.Seq
open TF082Q (data profile scaled)

lemma value_eq {f : X → ℝ} (hf : valid f) (t : ℝ) :
    TF082Q.F t f = TF082Q.κ + ((∫ z, fr 1 f z) - (H f).toReal/2) / σ - t*M f/2 := by
  change J TF082Q.κ f - t*M f/2 = _
  rw [J,hf.2.2.2.2.1,mul_one]
  have hσ := sigma_pos
  field_simp
  ring

private lemma upper_step {F₀ K N R D W T E G B δ r : ℝ} (hδ : 0 < δ)
    (hval : F₀ = K + (R - N/2) / σ - D) (hr : r = F₀ + 5*δ)
    (hT : T < K+δ) (hN : N-2*σ*δ < E) (hR : G < R+σ*δ)
    (hD : D-δ < B) (hw : W + B ≤ T + (G - E/2)/σ) : W < r := by
  have hσ := sigma_pos
  have hh : (G-E/2)/σ < (R-N/2)/σ + 2*δ := by
    rw [div_lt_iff₀ hσ,add_mul,div_mul_cancel₀ _ hσ.ne']
    linarith only [hN,hR]
  linarith only [hδ,hval,hr,hT,hD,hw,hh]

theorem upper_join {a b t : ℝ} {e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (he : Tendsto e atTop (𝓝 0)) (hd : data a b e s u y)
    {i : ℕ → ℕ} (hi : StrictMono i) {f : X → ℝ} (hf : valid f)
    (hn : ∀ r : ℝ, r < (H f).toReal →
      ∀ᶠ n in atTop, r < edge (e (i n)) (profile e u y (i n)))
    (hr : ∀ r : ℝ, (∫ z, fr 1 f z) < r →
      ∀ᶠ n in atTop, fringe (e (i n)) (profile e u y (i n)) < r)
    (hdn : ∀ r : ℝ, r < t*M f/2 → ∀ᶠ n in atTop, r <
      Real.log (den (e (i n)) (s (i n)) (profile e u y (i n))) / (e (i n))^2)
    (r : ℝ) (hr' : TF082Q.F t f < r) :
    ∀ᶠ n in atTop, scaled e s u y (i n) < r := by
  let δ := (r-TF082Q.F t f)/5
  have hδ : 0 < δ := div_pos (sub_pos.mpr hr') (by norm_num)
  have hσ := sigma_pos
  have hj := (jet_limit he (fun n => (hd n).1)).comp hi.tendsto_atTop
  have hj' := hj.eventually_lt_const (lt_add_of_pos_right _ hδ)
  have hn' := hn _ (sub_lt_self _ (show 0 < 2*σ*δ by positivity))
  have hr'' := hr _ (lt_add_of_pos_right _ (show 0 < σ*δ by positivity))
  have hdn' := hdn _ (sub_lt_self _ hδ)
  have hrδ : r = TF082Q.F t f + 5*δ := by unfold δ; ring
  filter_upwards [hj',hn',hr'',hdn'] with n h₁ h₂ h₃ h₄
  exact upper_step hδ (value_eq hf t) hrδ h₁ h₂ h₃ h₄ (sharp_upper ha hd (i n))

end TF082.Seq
end
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section
namespace TF082.Seq
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)
open Real

open TfcTf000.AlphaZero
open TF082Q (data profile scaled profile_regular profile_positive ea eb)

variable {a b t : ℝ} {e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}

lemma always_cap {g : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ j in atTop, g j ≤ C) :
    ∃ D : ℝ, ∀ j, g j ≤ D := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨D,hD⟩ := ((Set.finite_Iio N).image g).bddAbove
  refine ⟨max C D,fun j => ?_⟩
  rcases le_or_gt N j with h|h
  · exact (hN j h).trans (le_max_left _ _)
  · exact (hD (mem_image_of_mem g h)).trans (le_max_right _ _)

lemma excess_limit (ha : 0 < a) (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b e s u y) :
    Tendsto (fun j => excess (e j) (s j) (profile e u y j)) atTop (𝓝 1) := by
  obtain ⟨C,hC⟩ := excess_budget ha he hs hd
  have ht : Tendsto (fun j => 1 + C*(e j)^2) atTop (𝓝 1) := by
    simpa using ((he.pow 2).const_mul C).const_add 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact .of_forall fun j => (error_int (profile_regular ha hd j).1 (profile_caps ha hd j)).2.2
  · filter_upwards [hC] with j hj
    linarith only [hj]

lemma profile_M_budget (ha : 0 < a) (he : Tendsto e atTop (𝓝 0))
    (hs : Tendsto s atTop (𝓝 t)) (hd : data a b e s u y) :
    ∃ C : ℝ, ∀ j, M (profile e u y j) ≤ C := by
  let c := min 1 a
  have hc : 0 < c := lt_min zero_lt_one ha
  have hc1 : c ≤ 1 := min_le_left _ _
  have hca : c ≤ a := min_le_right _ _
  obtain ⟨C,hC⟩ := excess_budget ha he hs hd
  apply always_cap (C := 2*C/c^2)
  filter_upwards [hC] with j hj
  have hp := (hd j).1
  have hm := (M_bound (profile_regular ha hd j).1 (profile_caps ha hd j) hp hc hc1
    (hca.trans (hd j).2.2.1)).trans hj
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < c^2 * (e j)^2 / 2)).mp
  apply hm.trans_eq
  field_simp

lemma price_base {f : X → ℝ} (hf : valid f) :
    (∫ x, entropyCost (f x)) = σ*(2 * absent f + 1) := by
  unfold entropyCost
  rw [integral_const_mul,integral_add ((ent_int hf).abs.const_mul 2) hf.mem.integrable_sq,
    integral_const_mul]
  change σ*(2*absent f + A f) = _
  rw [hf.2.2.2.2.1]

lemma fringe_budget (ha : 0 < a) (he : Tendsto e atTop (𝓝 0))
    (hs : Tendsto s atTop (𝓝 t)) (hd : data a b e s u y) :
    ∃ D : ℝ, ∀ j, fringe (e j) (profile e u y j) ≤ D := by
  let c := min 1 a
  have hc : 0 < c := lt_min zero_lt_one ha
  have hc1 : c ≤ 1 := min_le_left _ _
  have hca : c ≤ a := min_le_right _ _
  have hσ := sigma_pos
  obtain ⟨C,hC⟩ := profile_M_budget ha he hs hd
  have hsm := he.eventually_lt_const (show 0 < c/4 by positivity)
  have hlim := (excess_limit ha he hs hd).eventually_lt_const (by norm_num : (1:ℝ) < 2)
  apply always_cap (C := 1 + 2*(σ*(2*(1+C)+1) + (σ*(6*exp 2) + σ*(48/c^2))))
  filter_upwards [hsm,hlim] with j hj hj'
  have hf := (profile_regular ha hd j).1
  have hp := profile_caps ha hd j
  obtain ⟨h0,h1,hs',_⟩ := hd j
  have he' : (e j)^2 ≤ 1 := by nlinarith only [h0,h1]
  obtain ⟨hi,hk⟩ := price_int hf hp h0 hc hc1 (hca.trans hs') (by linarith only [hj])
  have ht := hiFar_upper (sq_nonneg _) he' hf hi (profile_identity ha hd j).2.1
  apply ht.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply hk.trans
  rw [price_base hf]
  apply add_le_add
  · have ha' := abs_bound hf zero_lt_one
    rw [div_one,one_mul] at ha'
    have hh := ha'.trans (add_le_add (le_refl 1) (hC j))
    gcongr
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) he') hσ.le
    · apply mul_le_of_le_one_right (by positivity)
      linarith only [hj']

lemma profile_den_ge (ha : 0 < a) (hd : data a b e s u y) (j : ℕ) :
    1 ≤ den (e j) (s j) (profile e u y j) := by
  let c := min 1 a
  have hc : 0 < c := lt_min zero_lt_one ha
  have hc1 : c ≤ 1 := min_le_left _ _
  have hca : c ≤ a := min_le_right _ _
  obtain ⟨he,h1,hs,hb,_⟩ := hd j
  have hbp := ha.trans_le (hs.trans hb)
  obtain ⟨hL,hR⟩ := weight_floor he h1 hc hc1 (hca.trans hs) hb
  exact den_ge (profile_regular ha hd j).1 (profile_caps ha hd j)
    (le_trans (by positivity) hL) (le_trans (by positivity) hR)

lemma edge_budget (ha : 0 < a) (he : Tendsto e atTop (𝓝 0))
    (hs : Tendsto s atTop (𝓝 t)) (hd : data a b e s u y) :
    ∃ D : ℝ, ∀ j, edge (e j) (profile e u y j) ≤ D := by
  let L := TF082Q.S t - 1
  let U := TF082Q.κ + 1
  have hlow := TF082Q.lower_sup ha he hs hd L (by dsimp [L]; linarith)
  have hup := (jet_limit he (fun j => (hd j).1)).eventually_lt_const
    (show TF082Q.κ < U by dsimp [U]; linarith)
  obtain ⟨D,hD⟩ := fringe_budget ha he hs hd
  apply always_cap (C := 2*(D - (L-U)*σ))
  filter_upwards [hlow,hup] with j hj hj'
  have hp := sharp_upper ha hd j
  have h0 := div_nonneg (Real.log_nonneg (profile_den_ge ha hd j)) (sq_nonneg (e j))
  have hq : L-U ≤ (fringe (e j) (profile e u y j) - edge (e j) (profile e u y j)/2)/σ := by
    linarith only [hj,hj',hp,h0]
  linarith only [(le_div_iff₀ sigma_pos).mp hq,hD j]
end TF082.Seq
end
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section
namespace TF082.Seq
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)
open Real

open TfcTf000.AlphaZero
open TF082Q (data profile scaled profile_regular profile_positive ea eb)

set_option maxHeartbeats 1000000 in
/-- Every subsequence of the actual normalized densities has a further
strong L² and a.e. limit. The finite-α quotients have upper limit at most
the limiting profile's critical penalized value, without assuming a uniform
bound on the perturbed moments or a limiting optimizer. -/
theorem upper_sub {a b t : ℝ} {e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b e s u y) (sub : ℕ → ℕ) (hsub : StrictMono sub) :
    ∃ (j : ℕ → ℕ) (f : X → ℝ), StrictMono j ∧ valid f ∧ decreasing f ∧
      Tendsto (fun n => eLpNorm (fun x => profile e u y (sub (j n)) x - f x)
        (ENNReal.ofReal 2) volume) atTop (𝓝 0) ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => profile e u y (sub (j n)) x) atTop (𝓝 (f x))) ∧
      (∀ r : ℝ, TF082Q.F t f < r → ∀ᶠ n in atTop, scaled e s u y (sub (j n)) < r) := by
  have ht : 0 < t := ha.trans_le (ge_of_tendsto' hs fun n => (hd n).2.2.1)
  obtain ⟨C,hC⟩ := profile_M_budget ha he hs hd
  obtain ⟨D,hD⟩ := edge_budget ha he hs hd
  obtain ⟨j,f,hj,hf,hr,hstrong,hl,hn⟩ := profile_compact ha hd he hC hD hsub
  refine ⟨j,f,hj,hf,hr,hstrong,hl,?_⟩
  let i := fun n => sub (j n)
  have hi : StrictMono i := hsub.comp hj
  let c := min 1 a
  have hc : 0 < c := lt_min zero_lt_one ha
  have hc1 : c ≤ 1 := min_le_left _ _
  have hca : c ≤ a := min_le_right _ _
  have he' : Tendsto (fun n => e (i n)) atTop (𝓝 0) := he.comp hi.tendsto_atTop
  have hs' : Tendsto (fun n => s (i n)) atTop (𝓝 t) := hs.comp hi.tendsto_atTop
  have hp (n : ℕ) : 0 < e (i n) := (hd (i n)).1
  have hsp (n : ℕ) : c ≤ s (i n) := hca.trans (hd (i n)).2.2.1
  have hF (n : ℕ) := (profile_regular ha hd (i n)).1
  have hR (n : ℕ) := profile_decreasing ha hd (i n)
  have hcap (n : ℕ) := profile_caps ha hd (i n)
  have hfar (n : ℕ) := (profile_identity ha hd (i n)).2.1
  have hm : Tendsto (fun n => excess (e (i n)) (s (i n)) (profile e u y (i n)))
      atTop (𝓝 1) := (excess_limit ha he hs hd).comp hi.tendsto_atTop
  have hfar' := hiFar_pass hc hc1 he' hp hsp hF hR hf hcap hfar (fun n => hC (i n)) hl hm
  have hd' := den_lower ht he' hs' hp hF hf hcap hl hm
  exact upper_join ha he hd hi hf hn hfar' hd'
end TF082.Seq
end
end
