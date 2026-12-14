import Conjectures.Tfc.Tf082SmoothTests.Energy

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082
open TF086transfer (μ rk rk_nonneg rk_math far far_trick far_int far_eq adm_iff)

def amp (a : ℝ) := Real.exp |Real.log a|

theorem amp_ge (a : ℝ) : 1 ≤ amp a := Real.one_le_exp (abs_nonneg _)

theorem amp_inv {a : ℝ} (ha : 0 < a) : (amp a ^ 4)⁻¹ ≤ a ^ 2 := by
  have e : a⁻¹ ≤ amp a := by
    calc a⁻¹ = Real.exp (-Real.log a) := by rw [Real.exp_neg,Real.exp_log ha]
         _ ≤ amp a := Real.exp_le_exp.mpr (neg_le_abs _)
  have ha' := amp_ge a
  have hb : a⁻¹ ≤ amp a ^ 2 := e.trans (by nlinarith)
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← inv_pow]
  exact pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ (by positivity) ha).mpr hb) _

def fee (a r : ℝ) := a ^ 2 * rk (amp a ^ 2) r

theorem fee_nn (a : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ fee a r :=
  mul_nonneg (sq_nonneg _) (rk_nonneg (one_le_pow₀ (amp_ge a)) hr)

theorem far_one {a b r : ℝ} (ha : 0 ≤ a) (h : b ≤ a) (hr : 1 ≤ r) :
    a * b / r^3 ≤ a^2 * b^2 + fee a r := by
  rcases ha.eq_or_lt with he|hp
  · simp [← he,fee]
  by_cases hl : amp a ^ 2 < r
  · apply (le_trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity : 0 ≤ r^3)))
    apply (far_trick (amp_ge a) hl a b).trans
    rw [add_comm, mul_comm (a^2) (b^2)]
    exact add_le_add (mul_le_mul_of_nonneg_left (amp_inv hp) (sq_nonneg _)) le_rfl
  · have he : rk (amp a ^ 2) r = (r ^ 3)⁻¹ := by simp [rk,indicator,hr,le_of_not_gt hl,hl]
    rw [fee,he,← div_eq_mul_inv]
    apply le_add_of_nonneg_of_le (by positivity)
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

def row (f : X → ℝ) (z : X × X) := fee (f z.1) ‖z.1-z.2‖

theorem far_pair (f : X → ℝ) {z : X × X} (hx : 0 ≤ f z.1) (hy : 0 ≤ f z.2) :
    far f f z ≤ f z.1^2 * f z.2^2 + row f z + row f z.swap := by
  have hp := fee_nn (f z.1) (norm_nonneg (z.1-z.2))
  have hq := fee_nn (f z.2) (norm_nonneg (z.1-z.2))
  simp only [row,far,Prod.fst_swap,Prod.snd_swap,norm_sub_rev z.2 z.1]
  split
  · next hr =>
    rcases le_total (f z.2) (f z.1) with h|h
    · exact (far_one hx h hr).trans (le_add_of_nonneg_right hq)
    · rw [mul_comm,mul_comm (f z.1 ^ 2),add_right_comm]
      exact (far_one hy h hr).trans (le_add_of_nonneg_right hp)
  · positivity

def entropyCost (a : ℝ) := σ * (2 * |ent a| + a ^ 2)

theorem entropyCost_int {f : X → ℝ} (hf : valid f) :
    Integrable (fun x => entropyCost (f x)) volume := by
  have hmf : MemLp (fun x => f x * Real.log (f x)) 2 volume :=
    (memLp_two_iff_integrable_sq (hf.1.mul hf.1.log).aestronglyMeasurable).mpr hf.2.2.2.2.2.2
  have hi : Integrable (fun x => ent (f x)) volume := by
    apply (hf.mem.integrable_mul hmf).congr
    exact .of_forall fun x => by simp only [ent,Pi.mul_apply]; ring
  exact ((hi.abs.const_mul 2).add hf.mem.integrable_sq).const_mul σ

set_option maxHeartbeats 800000 in
theorem row_fiber (f : X → ℝ) (x : X) :
    Integrable (fun y : X => row f (x,y)) volume ∧
    (∫ y : X, row f (x,y)) = entropyCost (f x) := by
  have hk := rk_math (R := amp (f x)^2) (one_le_pow₀ (amp_ge _))
  constructor
  · exact (hk.1.comp_sub_left x).const_mul (f x ^ 2)
  · change (∫ y : X, f x ^ 2 * rk (amp (f x) ^ 2) ‖x-y‖) = _
    rw [integral_const_mul,integral_sub_left_eq_self
      (fun z : X => rk (amp (f x) ^ 2) ‖z‖) volume x,hk.2,sphere_factor,
      Real.log_pow,amp,Real.log_exp,entropyCost,ent,abs_mul,abs_of_nonneg (sq_nonneg (f x))]
    norm_num
    ring

theorem row_int {f : X → ℝ} (hf : valid f) :
    Integrable (row f) μ ∧ (∫ z, row f z ∂μ) = ∫ x, entropyCost (f x) := by
  have hm : Measurable (fun z : ℝ × ℝ => fee z.1 z.2) := by
    unfold fee
    refine Measurable.mul (show Measurable (fun z : ℝ × ℝ => z.1 ^ 2) by fun_prop) ?_
    simp only [amp]
    apply Measurable.add
    · exact Measurable.ite (by measurability) (by fun_prop) measurable_const
    · exact Measurable.ite (by measurability) (by fun_prop) measurable_const
  have hh : AEStronglyMeasurable (row f) μ :=
    (hm.comp_aemeasurable (hf.1.comp_fst.prodMk
      (show AEMeasurable (fun z : X × X => ‖z.1-z.2‖) μ from by fun_prop))).aestronglyMeasurable
  have hi : Integrable (row f) μ := by
    apply (integrable_prod_iff hh).mpr
    refine ⟨.of_forall (fun x => (row_fiber f x).1), ?_⟩
    have h : (fun x : X => ∫ y : X, ‖row f (x,y)‖) = fun x => entropyCost (f x) := by
      funext x
      have hp (y : X) : 0 ≤ row f (x,y) := fee_nn _ (norm_nonneg _)
      simp_rw [Real.norm_eq_abs,fun y => abs_of_nonneg (hp y)]
      exact (row_fiber f x).2
    rw [h]
    exact entropyCost_int hf
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  exact integral_congr_ae (.of_forall fun x => (row_fiber f x).2)

theorem far_upper {f : X → ℝ} (hf : valid f) :
    (∫ z, fr 1 f z) ≤ 1 + 2 * ∫ x, entropyCost (f x) := by
  have he := ((adm_iff f).mpr hf).1
  have hq : Integrable (fun z : X × X => f z.1^2 * f z.2^2) μ :=
    hf.mem.integrable_sq.mul_prod hf.mem.integrable_sq
  have hr := (row_int hf).1
  have hs : Integrable (fun z => row f z.swap) μ := integrable_swap_iff.mpr hr
  rw [← far_eq he]
  apply (integral_mono_ae (far_int he he) ((hq.add hr).add hs) ?_).trans
  · rw [integral_add' (hq.add hr) hs,integral_add' hq hr,integral_prod_mul
       (fun x => f x^2) (fun x => f x^2),integral_prod_swap,(row_int hf).2]
    change A f * A f + _ + _ ≤ _
    rw [hf.2.2.2.2.1]; linarith
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.2.1,
      Measure.quasiMeasurePreserving_snd.ae hf.2.1] with z hx hy
    exact far_pair f hx hy

theorem cost_bound {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    2 * entropyCost a ≤ σ * ((2 + 4 / δ) * a^2 + δ * mom a) := by
  have h : 4 * |Real.log a| ≤ 4 / δ + δ * Real.log a ^ 2 := by
    apply (mul_le_mul_iff_right₀ hδ).mp
    rw [mul_add, mul_div_cancel₀ _ hδ.ne']
    nlinarith only [sq_nonneg (δ * |Real.log a| - 2),
      show (δ * |Real.log a|)^2 = δ^2 * Real.log a ^ 2 by rw [mul_pow,sq_abs]]
  have hs : 0 < σ := by unfold σ; positivity
  rw [entropyCost,ent,abs_mul,abs_of_nonneg (sq_nonneg a),mom,mul_pow,← mul_assoc,
    mul_comm 2 σ,mul_assoc σ]
  apply mul_le_mul_of_nonneg_left _ hs.le
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg a)]

theorem J_upper {f : X → ℝ} (hf : valid f) (κ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    J κ f + (H f).toReal/(2*σ) ≤ κ + 1/σ + 2 + 4/δ + δ * M f := by
  have hv : Integrable (fun x => mom (f x)) volume := hf.2.2.2.2.2.2
  have hq := hf.mem.integrable_sq.const_mul (2 + 4 / δ)
  have hi := hv.const_mul δ
  have he := integral_mono ((entropyCost_int hf).const_mul 2) ((hq.add hi).const_mul σ)
    (fun x => cost_bound hδ (f x))
  simp only [Pi.add_apply,integral_const_mul] at he
  rw [integral_add hq hi,integral_const_mul,integral_const_mul] at he
  change 2 * (∫ x, entropyCost (f x)) ≤ σ * ((2 + 4/δ) * A f + δ * M f) at he
  rw [hf.2.2.2.2.1,mul_one] at he
  have hs : 0 < σ := by unfold σ; positivity
  have hl : (∫ z, fr 1 f z)/σ ≤ 1/σ + (2+4/δ+δ*M f) := by
    apply (div_le_iff₀ hs).mpr
    rw [add_mul,div_mul_cancel₀ _ hs.ne',mul_comm _ σ]
    exact (far_upper hf).trans (add_le_add le_rfl he)
  rw [J,hf.2.2.2.2.1,mul_one]
  linarith only [hl]

theorem coercive {f : X → ℝ} (hf : valid f) (κ : ℝ) {t : ℝ} (ht : 0 < t) :
    J κ f - t*M f/2 + (H f).toReal/(2*σ) + (t/4)*M f ≤ κ + 1/σ + 2 + 16/t := by
  have h := J_upper hf κ (show 0 < t/4 by positivity)
  rw [div_div_eq_mul_div] at h
  norm_num at h ⊢
  linarith only [h]

theorem mass_budget {f : X → ℝ} (hf : valid f) {t κ L : ℝ} (ht : 0 < t)
    (hL : L ≤ J κ f - t*M f/2) :
    M f ≤ (κ + 1/σ + 2 + 16/t - L)/(t/4) ∧
    (H f).toReal ≤ (κ + 1/σ + 2 + 16/t - L)*(2*σ) := by
  have hs : 0 < σ := by unfold σ; positivity
  have hm : 0 ≤ M f := integral_nonneg fun _ => sq_nonneg _
  have hp := coercive hf κ ht
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < t/4)).mpr
    linarith only [hp,hL,show 0 ≤ (H f).toReal/(2*σ) by positivity]
  · apply (div_le_iff₀ (by positivity : 0 < 2*σ)).mp
    linarith only [hp,hL,show 0 ≤ t/4 * M f by positivity]

end TF082
end


open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082


def decreasing (f : X → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, AntitoneOn g (Ioi 0) ∧ ∀ᵐ x ∂volume, f x = g ‖x‖

theorem radial_decay {f : X → ℝ} (hf : valid f) (hr : decreasing f)
    {R : ℝ} (hR : 0 < R) :
    ∀ᵐ x ∂volume, R < ‖x‖ → (R^3*U) * f x^2 ≤ 1 := by
  obtain ⟨g,hg,he⟩ := hr
  filter_upwards [hf.2.1,he] with x hx hxg
  intro hxr
  have hi : IntegrableOn (fun _ : X => f x^2) (closedBall 0 R) volume :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hj := hf.mem.integrable_sq
  have hle : ∀ᵐ y ∂volume.restrict (closedBall (0:X) R), f x ^ 2 ≤ f y ^ 2 := by
    filter_upwards [ae_restrict_of_ae he,ae_restrict_of_ae (volume.ae_ne (0:X)),
      ae_restrict_mem (μ := volume) measurableSet_closedBall] with y hy hy0 hyR
    have hy' : ‖y‖ ≤ R := by simpa using hyR
    apply pow_le_pow_left₀ hx _ _
    rw [hxg,hy]
    exact hg (norm_pos_iff.mpr hy0) (hR.trans hxr) (hy'.trans hxr.le)
  have hb := (integral_mono_ae hi hj.integrableOn hle).trans
    (setIntegral_le_integral hj (.of_forall fun y => sq_nonneg _))
  rw [setIntegral_const,Measure.addHaar_real_closedBall _ _ hR.le,smul_eq_mul] at hb
  change _ ≤ A f at hb
  rw [hf.2.2.2.2.1] at hb
  simpa [X,U] using hb

theorem radius_choice (T : ℝ) : ∃ R : ℝ, 0 < R ∧ (Real.exp T)^2 ≤ R^3 * U := by
  have hp : 0 < U := by
    unfold U
    have hs : 0 < σ := by unfold σ; positivity
    linarith only [sphere_factor,hs]
  let R := max 1 ((Real.exp T)^2 / U)
  have hr : 1 ≤ R := le_max_left _ _
  refine ⟨R,by linarith, (div_le_iff₀ hp).mp ?_⟩
  exact (le_max_right _ _).trans (le_self_pow₀ hr (by decide))

theorem small_tail {f : X → ℝ} (hf : valid f) (hr : decreasing f)
    {T R : ℝ} (hR : 0 < R) (hv : (Real.exp T)^2 ≤ R^3 * U) :
    ∀ᵐ x ∂volume, R < ‖x‖ → f x = 0 ∨ Real.log (f x) ≤ -T := by
  filter_upwards [hf.2.1,radial_decay hf hr hR] with x hx hb
  intro hxr
  rcases hx.eq_or_lt with he|hp
  · exact Or.inl he.symm
  right
  have h := (mul_le_mul_of_nonneg_right hv (sq_nonneg (f x))).trans (hb hxr)
  rw [← mul_pow] at h
  rw [Real.log_le_iff_le_exp hp,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos T),mul_comm]
  nlinarith only [h,sq_nonneg (Real.exp T * f x - 1)]

theorem cost_outside {a T : ℝ} (ht : 0 < T) (h : T ≤ |Real.log a|) :
    a^2 ≤ (1 / T^2) * mom a ∧ |ent a| ≤ (1/T) * mom a := by
  have hp := sq_nonneg a
  rw [mom,mul_pow,ent,abs_mul,abs_of_nonneg hp,← sq_abs (Real.log a)]
  constructor
  · rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity : 0 < T^2)]
    gcongr
  · rw [one_div,inv_mul_eq_div,le_div_iff₀ ht,mul_assoc,sq |Real.log a|]
    gcongr

theorem uniform_tail {f : X → ℝ} (hf : valid f) (hr : decreasing f)
    {T R : ℝ} (ht : 0 < T) (hR : 0 < R) (hv : (Real.exp T)^2 ≤ R^3 * U) :
    (∫ x in (closedBall (0:X) R)ᶜ, f x^2) ≤ (1/T^2) * M f := by
  have hm : Integrable (fun x => mom (f x)) volume := hf.2.2.2.2.2.2
  have hc := hm.const_mul (1/T^2)
  have h : ∀ᵐ x ∂volume, (closedBall (0:X) R)ᶜ.indicator (fun x => f x^2) x ≤
      (1/T^2) * mom (f x) := by
    filter_upwards [small_tail hf hr hR hv] with x hx
    by_cases h : x ∈ (closedBall (0:X) R)ᶜ
    · rw [indicator_of_mem h]
      rcases hx (by simpa using h) with he|hl
      · simp [he,mom]
      · exact (cost_outside ht ((show T ≤ -Real.log (f x) by linarith).trans (neg_le_abs _))).1
    · rw [indicator_of_notMem h,mom]; positivity
  rw [← integral_indicator measurableSet_closedBall.compl]
  exact (integral_mono_ae (hf.mem.integrable_sq.indicator measurableSet_closedBall.compl) hc h).trans_eq
    (integral_const_mul _ _)

theorem uniform_inner {f : X → ℝ} (hf : valid f) {T : ℝ} (ht : 0 < T)
    {s : Set X} (hs : MeasurableSet s) (hs' : volume s ≠ ⊤) :
    (∫ x in s, f x^2) ≤ volume.real s * (Real.exp T)^2 + (1/T^2) * M f := by
  have hm : Integrable (fun x => mom (f x)) volume := hf.2.2.2.2.2.2
  have hc := hm.const_mul (1/T^2)
  have hj : Integrable (s.indicator (fun _ => Real.exp T ^ 2)) volume :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hs')
  have h : ∀ᵐ x ∂volume, s.indicator (fun x => f x^2) x ≤
      s.indicator (fun _ => Real.exp T ^ 2) x + (1/T^2) * mom (f x) := by
    filter_upwards [hf.2.1] with x hx
    by_cases h : x ∈ s
    · rw [indicator_of_mem h,indicator_of_mem h]
      by_cases he : f x ≤ Real.exp T
      · exact (pow_le_pow_left₀ hx he 2).trans (le_add_of_nonneg_right (by unfold mom; positivity))
      · have hh := ((Real.log_le_iff_le_exp (lt_trans (Real.exp_pos T) (not_le.mp he))).not.mpr he)
        exact (cost_outside ht ((le_of_not_ge hh).trans (le_abs_self _))).1.trans
          (le_add_of_nonneg_left (sq_nonneg _))
    · rw [indicator_of_notMem h,indicator_of_notMem h,mom]; positivity
  rw [← integral_indicator hs]
  apply (integral_mono_ae (hf.mem.integrable_sq.indicator hs) (hj.add hc) h).trans_eq
  rw [integral_add' hj hc,integral_indicator hs,setIntegral_const,smul_eq_mul,integral_const_mul]
  rfl
end TF082
end


open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082


theorem l1_closed {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {F : ℕ → Y → ℝ} {f : Y → ℝ} {C : ℝ}
    (hi : ∀ n, Integrable (F n) ν)
    (ht : ∀ᵐ y ∂ν, Tendsto (fun n => F n y) atTop (𝓝 (f y)))
    (hb : ∀ n, (∫ y, ‖F n y‖ ∂ν) ≤ C) : Integrable f ν := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hi n).1) ht,?_⟩
  change (∫⁻ y, ‖f y‖ₑ ∂ν) < ⊤
  have hh : (∫⁻ y, ‖f y‖ₑ ∂ν) = ∫⁻ y, liminf (fun n => ‖F n y‖ₑ) atTop ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [ht] with y hy
    simpa only [ofReal_norm] using (ENNReal.tendsto_ofReal hy.norm).liminf_eq.symm
  rw [hh]
  apply lt_of_le_of_lt (lintegral_liminf_le' (fun n => (hi n).aemeasurable.eNorm))
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := C))
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  filter_upwards with n
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
  exact ENNReal.ofReal_le_ofReal (hb n)

theorem l1_pass {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {F : ℕ → Y → ℝ} {f : Y → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (F n) ν)
    (ht : ∀ᵐ y ∂ν, Tendsto (fun n => F n y) atTop (𝓝 (f y)))
    (hb : ∀ ε : ℝ, 0 < ε → ∃ b : Y → ℝ, Integrable b ν ∧ (∀ x, 0 ≤ b x) ∧
      ∀ n, ∃ d : Y → ℝ, Integrable d ν ∧ (∀ x, 0 ≤ d x) ∧
        (∫ y, d y ∂ν) ≤ ε ∧ ∀ᵐ y ∂ν, ‖F n y‖ ≤ b y + d y) :
    Integrable f ν ∧ Tendsto (fun n => ∫ x, ‖F n x - f x‖ ∂ν) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, F n x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
  obtain ⟨b,hbi,_,hc⟩ := hb 1 zero_lt_one
  have hi (n : ℕ) : Integrable (F n) ν := by
    obtain ⟨d,hdi,_,_,hd⟩ := hc n
    exact (hbi.add hdi).mono' (hm n) hd
  have hfi : Integrable f ν := by
    apply l1_closed (C := (∫ x, b x ∂ν) + 1) hi ht
    intro n
    obtain ⟨d,hdi,_,he,hd⟩ := hc n
    apply (integral_mono_ae (hi n).norm (hbi.add hdi) hd).trans
    rw [integral_add' hbi hdi]
    exact add_le_add le_rfl he
  have hl : Tendsto (fun n => ∫ x, ‖F n x - f x‖ ∂ν) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨B,hBi,hBp,hD⟩ := hb (ε/2) (by positivity)
    let g := fun x => B x + ‖f x‖
    have hg : Integrable g ν := hBi.add hfi.norm
    have hgp (x : Y) : 0 ≤ g x := add_nonneg (hBp x) (norm_nonneg _)
    let G := fun n x => min ‖F n x - f x‖ (g x)
    have hiG (n : ℕ) : Integrable (G n) ν := ((hi n).sub hfi).norm.inf hg
    have hG : Tendsto (fun n => ∫ x, G n x ∂ν) atTop (𝓝 (∫ _x : Y, (0:ℝ) ∂ν)) := by
      apply tendsto_integral_of_dominated_convergence g (fun n => (hiG n).1) hg
      · intro n
        filter_upwards with x
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ G n x from le_min (norm_nonneg _) (hgp x))]
        exact min_le_right _ _
      · filter_upwards [ht] with x hx
        simpa only [G,sub_self,norm_zero,min_eq_left (hgp x)] using
          ((hx.sub_const (f x)).norm.min (tendsto_const_nhds (x := g x)))
    rw [integral_zero] at hG
    filter_upwards [hG.eventually_lt_const (half_pos hε)] with n hn
    obtain ⟨d,hdi,hdp,hde,hd⟩ := hD n
    have h : (∫ x, ‖F n x - f x‖ ∂ν) ≤ (∫ x, G n x ∂ν) + ∫ x, d x ∂ν := by
      rw [← integral_add (hiG n) hdi]
      apply integral_mono_ae ((hi n).sub hfi).norm ((hiG n).add hdi)
      filter_upwards [hd] with x hx
      change ‖F n x - f x‖ ≤ min _ (g x) + d x
      rw [← min_add_add_right]
      apply le_min (le_add_of_nonneg_right (hdp x))
      unfold g
      linarith only [hx,norm_sub_le (F n x) (f x)]
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    linarith only [hn,h,hde]
  refine ⟨hfi,hl,?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hl.eventually_lt_const hε] with n hn
  rw [dist_eq_norm,← integral_sub (hi n) hfi]
  exact (norm_integral_le_integral_norm _).trans_lt hn

theorem observable_pass {F : ℕ → X → ℝ} {f : X → ℝ} {C : ℝ}
    (hf : ∀ n, valid (F n)) (hr : ∀ n, decreasing (F n)) (hb : ∀ n, M (F n) ≤ C)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    {u : ℝ → ℝ} (hu : Continuous u) (hs : ∀ a, ‖u a‖ ≤ a^2 + |ent a|) :
    Integrable (fun x => u (f x)) volume ∧
    Tendsto (fun n => ∫ x, ‖u (F n x) - u (f x)‖) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, u (F n x)) atTop (𝓝 (∫ x, u (f x))) := by
  apply l1_pass (fun n => (hu.measurable.comp_aemeasurable (hf n).1).aestronglyMeasurable)
  · filter_upwards [hl] with x hx using (hu.tendsto _).comp hx
  intro ε hε
  let T := max 1 (2*C/ε)
  have hT : 1 ≤ T := le_max_left _ _
  have ht := zero_lt_one.trans_le hT
  obtain ⟨R,hR,hv⟩ := radius_choice T
  obtain ⟨p,_,hp⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc 0 (Real.exp T)).Nonempty from ⟨0,le_rfl,(Real.exp_pos T).le⟩) hu.norm.continuousOn
  let B := (closedBall (0:X) R).indicator (fun _ => ‖u p‖)
  have hBp (x : X) : 0 ≤ B x := indicator_nonneg (fun _ _ => norm_nonneg _) _
  refine ⟨B,(integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne),hBp,?_⟩
  intro n
  let d := fun x => 2/T * mom (F n x)
  have hd (x : X) : 0 ≤ d x := by unfold d mom; positivity
  refine ⟨d,((hf n).2.2.2.2.2.2).const_mul _,hd,?_,?_⟩
  · unfold d
    rw [integral_const_mul]
    change 2/T * M (F n) ≤ ε
    rw [div_mul_eq_mul_div,div_le_iff₀ ht]
    linarith only [hb n,(div_le_iff₀ hε).mp (show 2*C/ε ≤ T from le_max_right _ _)]
  · filter_upwards [(hf n).2.1,small_tail (hf n) (hr n) hR hv] with x hx hx'
    by_cases h : T ≤ |Real.log (F n x)|
    · obtain ⟨ha,he⟩ := cost_outside ht h
      have h' : 1/T^2 ≤ 1/T := one_div_le_one_div_of_le ht (by nlinarith)
      have h'' := ha.trans (mul_le_mul_of_nonneg_right h' (show 0 ≤ mom (F n x) from sq_nonneg _))
      apply le_add_of_nonneg_of_le (hBp x)
      unfold d
      rw [show 2/T = 1/T + 1/T by ring,add_mul]
      exact (hs (F n x)).trans (add_le_add h'' he)
    by_cases he : F n x = 0
    · apply (hs _).trans
      rw [he]
      simpa [ent] using (add_nonneg (hBp x) (hd x))
    have hxR : x ∈ closedBall (0:X) R := by
      by_contra hn
      have he' := (hx' (by simpa using hn)).resolve_left he
      exact h (by linarith [neg_le_abs (Real.log (F n x))])
    have hxT := (Real.log_le_iff_le_exp (hx.lt_of_ne (Ne.symm he))).mp
      ((le_abs_self _).trans (not_le.mp h).le)
    unfold B
    rw [indicator_of_mem hxR]
    exact (hp (show F n x ∈ Icc 0 (Real.exp T) from ⟨hx,hxT⟩)).trans
      (le_add_of_nonneg_right (hd x))

theorem sq_limit {F : ℕ → X → ℝ} {f : X → ℝ} {C : ℝ}
    (hf : ∀ n, valid (F n)) (hr : ∀ n, decreasing (F n)) (hb : ∀ n, M (F n) ≤ C)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    MemLp f 2 volume ∧ (∀ᵐ x ∂volume, 0 ≤ f x) ∧ A f = 1 ∧
    Tendsto (fun n => eLpNorm (fun x => F n x - f x) (ENNReal.ofReal 2) volume)
      atTop (𝓝 0) := by
  have hmem := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hf n).mem.aestronglyMeasurable) hl
  obtain ⟨hi,hd,ha⟩ := observable_pass hf hr hb hl (u := fun a => a^2)
    (by fun_prop) (fun a => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg a)]
                               exact le_add_of_nonneg_right (abs_nonneg _))
  have hfi := (memLp_two_iff_integrable_sq hmem).mpr hi
  have hp : ∀ᵐ x ∂volume, 0 ≤ f x := by
    filter_upwards [hl,ae_all_iff.mpr (fun n => (hf n).2.1)] with x hx hx'
    exact ge_of_tendsto hx (.of_forall hx')
  have h1 : A f = 1 :=
    tendsto_nhds_unique ha (tendsto_const_nhds.congr fun n => (hf n).2.2.2.2.1.symm)
  refine ⟨hfi,hp,h1,?_⟩
  have hs : Tendsto (fun n => ∫ x, (F n x - f x)^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    · intro n; exact integral_nonneg fun x => sq_nonneg _
    · intro n
      apply integral_mono_ae ((hf n).mem.sub hfi).integrable_sq
        (((hf n).mem.integrable_sq.sub hi).norm)
      filter_upwards [(hf n).2.1,hp] with x hn hx
      change (F n x - f x)^2 ≤ ‖(F n x)^2 - (f x)^2‖
      rw [Real.norm_eq_abs]
      rcases le_total (F n x) (f x) with h|h
      · nlinarith only [neg_le_abs ((F n x)^2 - (f x)^2),
          mul_le_mul_of_nonneg_left h hn]
      · nlinarith only [le_abs_self ((F n x)^2 - (f x)^2),
          mul_le_mul_of_nonneg_left h hx]
  have h := ENNReal.tendsto_ofReal hs.sqrt
  simp only [Real.sqrt_zero,ENNReal.ofReal_zero] at h
  refine h.congr fun n => ?_
  rw [ENNReal.ofReal_ofNat]
  change _ = eLpNorm (F n - f) 2 volume
  rw [((hf n).mem.sub hfi).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp [Real.sqrt_eq_rpow,Real.norm_eq_abs,Pi.sub_apply]

theorem ent_cont : Continuous ent := by
  have h : ent = fun x => x * (x * Real.log x) := by
    funext x; rw [ent,sq,mul_assoc]
  rw [h]
  exact continuous_id.mul Real.continuous_mul_log

theorem ent_int {f : X → ℝ} (hf : valid f) : Integrable (fun x => ent (f x)) volume := by
  have hmf : MemLp (fun x => f x * Real.log (f x)) 2 volume :=
    (memLp_two_iff_integrable_sq (hf.1.mul hf.1.log).aestronglyMeasurable).mpr hf.2.2.2.2.2.2
  apply (hf.mem.integrable_mul hmf).congr
  exact .of_forall fun x => by simp only [ent,Pi.mul_apply]; ring

theorem cost_identity {f : X → ℝ} (hf : MemLp f 2 volume)
    (hi : Integrable (fun x => ent (f x)) volume) (ha : A f = 1) :
    (∫ x, entropyCost (f x)) = σ * (2 * (∫ x, |ent (f x)|) + 1) := by
  unfold entropyCost
  rw [integral_const_mul,integral_add (hi.abs.const_mul 2) hf.integrable_sq, integral_const_mul]
  rw [← ha]
  rfl

theorem ent_limit {F : ℕ → X → ℝ} {f : X → ℝ} {C : ℝ}
    (hf : ∀ n, valid (F n)) (hr : ∀ n, decreasing (F n)) (hb : ∀ n, M (F n) ≤ C)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Integrable (fun x => ent (f x)) volume ∧ Ent f = 0 ∧
    Tendsto (fun n => ∫ x, entropyCost (F n x)) atTop (𝓝 (∫ x, entropyCost (f x))) := by
  obtain ⟨hm,_,ha,_⟩ := sq_limit hf hr hb hl
  obtain ⟨hi,_,he⟩ := observable_pass hf hr hb hl ent_cont (fun a => by
    rw [Real.norm_eq_abs]; exact le_add_of_nonneg_left (sq_nonneg _))
  obtain ⟨_,_,hd⟩ := observable_pass hf hr hb hl ent_cont.abs (fun a => by
    rw [Real.norm_eq_abs,abs_abs]; exact le_add_of_nonneg_left (sq_nonneg _))
  refine ⟨hi,tendsto_nhds_unique he (tendsto_const_nhds.congr fun n =>
    (hf n).2.2.2.2.2.1.symm),?_⟩
  rw [cost_identity hm hi ha]
  refine (((hd.const_mul 2).add_const 1).const_mul σ).congr fun n => ?_
  exact (cost_identity (hf n).mem (ent_int (hf n)) (hf n).2.2.2.2.1).symm

end TF082
end


open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082

open TF086transfer (μ near near_nn H_iff adm_iff)

theorem lower_pass {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {F : ℕ → Y → ℝ} {f : Y → ℝ}
    (hi : ∀ n, Integrable (F n) ν) (hf : Integrable f ν)
    (hp : ∀ n, ∀ᵐ x ∂ν, 0 ≤ F n x)
    (hl : ∀ᵐ x ∂ν, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    {a : ℝ} (ha : a < ∫ x, f x ∂ν) :
    ∀ᶠ n in atTop, a < ∫ x, F n x ∂ν := by
  have hmin : Tendsto (fun n => ∫ x, min (F n x) (f x) ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence f (fun n => ((hi n).inf hf).1) hf
    · intro n
      filter_upwards [ae_all_iff.mpr hp,hl] with x hx hx'
      have h := ge_of_tendsto hx' (.of_forall hx)
      change ‖min (F n x) (f x)‖ ≤ f x
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hx n) h)]
      exact min_le_right _ _
    · filter_upwards [hl] with x hx
      simpa using hx.min (tendsto_const_nhds (x := f x))
  filter_upwards [hmin.eventually_const_lt ha] with n hn
  exact hn.trans_le (integral_mono ((hi n).inf hf) (hi n) (fun x => min_le_left _ _))

theorem weight_bound {f : X → ℝ} (hr : decreasing f)
    (hf : MemLp f 2 volume) (hn : ∀ᵐ x ∂volume, 0 ≤ f x)
    (ha : A f = 1) (he : Integrable (fun x => ent (f x)) volume) :
    Integrable (fun x => W x * (f x)^2) volume := by
  obtain ⟨g,hg,hg'⟩ := hr
  apply ((hf.integrable_sq.const_mul (1+Real.log 3)).add (he.abs.const_mul 2)).mono'
    (((show Measurable W by unfold W; fun_prop).aestronglyMeasurable).mul
      hf.integrable_sq.aestronglyMeasurable)
  filter_upwards [hn,hg'] with x hx hxg
  simp only [Pi.mul_apply,Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (W_nonneg x),ent,abs_mul,abs_of_nonneg (sq_nonneg (f x))]
  rcases hx.eq_or_lt with h|hp
  · simp [← h]
  have hw : W x ≤ 1+Real.log 3 + 2*|Real.log (f x)| := by
    unfold W
    by_cases h : ‖x‖ ≤ 1
    · linarith only [Real.log_le_log (show 0 < 2+‖x‖ by positivity)
        (show 2 + ‖x‖ ≤ 3 by linarith),abs_nonneg (Real.log (f x))]
    have hR := not_le.mp h
    have ht : 0 < ‖x‖ := zero_lt_one.trans hR
    have hi : IntegrableOn (fun _ : X => f x^2) (closedBall 0 ‖x‖) volume :=
      integrableOn_const measure_closedBall_lt_top.ne
    have hj := hf.integrable_sq
    have hle : ∀ᵐ y ∂volume.restrict (closedBall (0:X) ‖x‖), f x ^ 2 ≤ f y ^ 2 := by
      filter_upwards [ae_restrict_of_ae hg',ae_restrict_of_ae (volume.ae_ne (0:X)),
        ae_restrict_mem (μ := volume) measurableSet_closedBall] with y hy hy0 hyR
      apply pow_le_pow_left₀ hp.le _ _
      rw [hxg,hy]
      exact hg (norm_pos_iff.mpr hy0) ht (mem_closedBall_zero_iff.mp hyR)
    have hb := (integral_mono_ae hi hj.integrableOn hle).trans
      (setIntegral_le_integral hj (.of_forall fun y => sq_nonneg _))
    rw [setIntegral_const,Measure.addHaar_real_closedBall _ _ ht.le,smul_eq_mul] at hb
    change _ ≤ A f at hb
    rw [ha] at hb
    have hU : 1 ≤ U := by
      unfold U; have hs := sphere_factor
      unfold σ at hs
      linarith only [hs,Real.pi_gt_three]
    have hh : ‖x‖ * (f x)^2 ≤ 1 := by
      have ho : ‖x‖ ≤ ‖x‖^3 * U :=
        (le_self_pow₀ hR.le (by decide : (3:ℕ) ≠ 0)).trans
          (le_mul_of_one_le_right (by positivity) hU)
      exact (mul_le_mul_of_nonneg_right ho (sq_nonneg _)).trans (by simpa [X,U] using hb)
    have hl := Real.log_nonpos (by positivity) hh
    rw [Real.log_mul ht.ne' (by positivity),Real.log_pow] at hl
    norm_num at hl
    have hw := Real.log_le_log (show 0 < 2+‖x‖ by positivity)
      (show 2 + ‖x‖ ≤ 3 * ‖x‖ by linarith)
    rw [Real.log_mul (by norm_num) ht.ne'] at hw
    linarith only [hl,hw,neg_le_abs (Real.log (f x))]
  nlinarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg (f x))]

theorem near_limit {F : ℕ → X → ℝ} {f : X → ℝ}
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    ∀ᵐ z ∂μ, Tendsto (fun n => near (F n) (F n) z) atTop (𝓝 (near f f z)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hl,
    Measure.quasiMeasurePreserving_snd.ae hl] with z hx hy
  unfold near
  by_cases h : ‖z.1-z.2‖ < 1
  · simp only [h,ite_true]
    exact ((hx.sub hy).mul (hx.sub hy)).div_const _
  · simp [h]

theorem limit_valid {F : ℕ → X → ℝ} {f : X → ℝ} {C D : ℝ}
    (hf : ∀ n, valid (F n)) (hr : ∀ n, decreasing (F n)) (hb : ∀ n, M (F n) ≤ C)
    (hd : ∀ n, (H (F n)).toReal ≤ D)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hg : decreasing f) : valid f := by
  obtain ⟨hm,hp,ha,_⟩ := sq_limit hf hr hb hl
  obtain ⟨hi,he,_⟩ := ent_limit hf hr hb hl
  refine ⟨hm.aemeasurable,hp,(H_iff hm).mp ?_,weight_bound hg hm hp ha hi,ha,he,?_⟩
  · apply l1_closed (C := D) (fun n => ((adm_iff _).mpr (hf n)).1.2.1) (near_limit hl)
    intro n
    simp_rw [Real.norm_eq_abs,fun z => abs_of_nonneg (near_nn (F n) z)]
    rw [TF086transfer.H_eq ((adm_iff _).mpr (hf n)).1]
    exact hd n
  · apply l1_closed (C := C) (F := fun n x => mom (F n x)) (fun n => (hf n).2.2.2.2.2.2)
    · filter_upwards [hl] with x hx using ((Real.continuous_mul_log.tendsto _).comp hx).pow 2
    · intro n
      simp only [mom,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ))]
      exact hb n

end TF082
end


open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082

open TF086transfer (μ rk far far_eq far_int adm_iff)

theorem fee_tendsto {a : ℕ → ℝ} {b r : ℝ} (hr : 0 ≤ r)
    (h : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun n => fee (a n) r) atTop (𝓝 (fee b r)) := by
  by_cases hg : 1 ≤ r
  · have hrp := zero_lt_one.trans_le hg
    have he (x : ℝ) : fee x r = x^2 * (min r (amp x ^ 2) * (r^4)⁻¹) := by
      by_cases hx : r ≤ amp x ^ 2
      · simp only [fee,rk,indicator,mem_Icc,mem_Ioi,hg,hx,and_self,ite_true,
          hx.not_gt,ite_false,add_zero,min_eq_left hx]
        field_simp
      · have ht := not_le.mp hx
        simp [fee,rk,indicator,hx,ht,min_eq_right ht.le]
    simp_rw [he]
    by_cases hb : b = 0
    · simp only [hb,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul]
      have hh := (h.pow 2).mul_const (r * (r^4)⁻¹)
      rw [hb,show (0:ℝ)^2=0 by norm_num,zero_mul] at hh
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      · intro n; dsimp only; rw [← he]; exact fee_nn _ hr
      · intro n; dsimp only; gcongr; exact min_le_left _ _
    · exact (h.pow 2).mul (((tendsto_const_nhds (x := r)).min
        (((Real.continuous_exp.tendsto _).comp (h.log hb).abs).pow 2)).mul_const _)
  · have hh (x : ℝ) : fee x r = 0 := by
      have hxr : ¬ amp x ^ 2 < r :=
        (le_trans (not_le.mp hg).le (one_le_pow₀ (amp_ge _))).not_gt
      simp [fee,rk,indicator,hg,hxr]
    simp [hh]

def gap (f : X → ℝ) (z : X × X) :=
  f z.1^2 * f z.2^2 + row f z + row f z.swap - far f f z

theorem gap_int {f : X → ℝ} (hf : valid f) :
    Integrable (gap f) μ ∧ (∀ᵐ z ∂μ, 0 ≤ gap f z) ∧
    (∫ z, gap f z ∂μ) = 1 + 2 * (∫ x, entropyCost (f x)) - ∫ z, fr 1 f z := by
  have he := ((adm_iff f).mpr hf).1
  have hq : Integrable (fun z : X × X => f z.1^2 * f z.2^2) μ :=
    hf.mem.integrable_sq.mul_prod hf.mem.integrable_sq
  have hr := (row_int hf).1
  have hs : Integrable (fun z => row f z.swap) μ := integrable_swap_iff.mpr hr
  refine ⟨((hq.add hr).add hs).sub (far_int he he),?_,?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.2.1,
      Measure.quasiMeasurePreserving_snd.ae hf.2.1] with z hx hy
    exact sub_nonneg.mpr (far_pair f hx hy)
  · change (∫ z, ((fun z : X × X => f z.1^2*f z.2^2) + row f + (fun z : X × X => row f z.swap)) z - far f f z ∂μ) = _
    rw [integral_sub ((hq.add hr).add hs) (far_int he he), integral_add' (hq.add hr) hs,
      integral_add' hq hr,integral_prod_mul (fun x => f x^2) (fun x => f x^2),
      integral_prod_swap,(row_int hf).2,far_eq he]
    change A f * A f + _ + _ - _ = _
    rw [hf.2.2.2.2.1]; ring

theorem far_limit {F : ℕ → X → ℝ} {f : X → ℝ} {C : ℝ}
    (hf : ∀ n, valid (F n)) (hr : ∀ n, decreasing (F n)) (hb : ∀ n, M (F n) ≤ C)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x))) (hg : valid f) :
    Tendsto (fun n => ∫ z, fr 1 (F n) z) atTop (𝓝 (∫ z, fr 1 f z)) := by
  have ht : ∀ᵐ z ∂μ, Tendsto (fun n => far (F n) (F n) z) atTop (𝓝 (far f f z)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hl,
      Measure.quasiMeasurePreserving_snd.ae hl] with z hx hy
    unfold far
    by_cases h : 1 ≤ ‖z.1-z.2‖
    · simp only [h,ite_true]; exact (hx.mul hy).div_const _
    · simp [h]
  have hd : ∀ᵐ z ∂μ, Tendsto (fun n => gap (F n) z) atTop (𝓝 (gap f z)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hl,
      Measure.quasiMeasurePreserving_snd.ae hl,ht] with z hx hy hz
    exact ((((hx.pow 2).mul (hy.pow 2)).add
      (fee_tendsto (norm_nonneg (z.1-z.2)) hx)).add
      (fee_tendsto (norm_nonneg (z.2-z.1)) hy)).sub hz
  have he (n : ℕ) := ((adm_iff _).mpr (hf n)).1
  have he' := ((adm_iff _).mpr hg).1
  have hp (n : ℕ) : ∀ᵐ z ∂μ, 0 ≤ far (F n) (F n) z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hf n).2.1,
      Measure.quasiMeasurePreserving_snd.ae (hf n).2.1] with z hx hy
    unfold far; split <;> positivity
  have hcost := (ent_limit hf hr hb hl).2.2
  rw [tendsto_order]
  constructor
  · intro a ha
    rw [← far_eq he'] at ha
    filter_upwards [lower_pass (fun n => far_int (he n) (he n)) (far_int he' he') hp ht ha]
      with n hn
    rwa [far_eq (he n)] at hn
  · intro a ha
    let d := (a - (∫ z, fr 1 f z))/4
    have hdp : 0 < d := by unfold d; linarith
    have hδ : (∫ z, gap f z ∂μ) - d < ∫ z, gap f z ∂μ := sub_lt_self _ hdp
    have hh := lower_pass (fun n => (gap_int (hf n)).1) (gap_int hg).1
      (fun n => (gap_int (hf n)).2.1) hd hδ
    filter_upwards [hh,hcost.eventually_lt_const
      (show (∫ x, entropyCost (f x)) < (∫ x, entropyCost (f x)) + d by linarith)]
      with n hn hc
    rw [(gap_int hg).2.2,(gap_int (hf n)).2.2] at hn
    unfold d at hn hc
    linarith

end TF082
end


-- Reused under renamed namespace from Goldbach c16c29f, lean/Conjectures/Tfc/Tf039/CriticalProfileHelly.lean.
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual positive-radius Helly extraction

F042 / TF029, original Sections 1 and 3. The classical monotone-function
selection is paid using compact countable products at positive rational
radii, a real right-supremum extension and the countable discontinuities
of antitone functions. Convergence is a CONCLUSION. Bounds and antitonicity
are the source's radial-envelope inputs, which the actual original-state
consumer must separately pay. No original ground existence, maximizing
limit, spatial compactness or analytic Helly oracle is assumed here.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace TF082.Helly

abbrev PositiveRat := {q : ℚ // 0 < q}

private def rightValues (g : PositiveRat → ℝ) (r : ℝ) : Set ℝ :=
  {v | ∃ q : PositiveRat, r < (q.1 : ℝ) ∧ g q = v}

private theorem rightValues_nonempty (g : PositiveRat → ℝ) {r : ℝ} (hr : 0 < r) :
    (rightValues g r).Nonempty := by
  obtain ⟨q, hrq, hqr⟩ := exists_rat_btwn (lt_add_one r)
  have hq : 0 < q := by exact_mod_cast hr.trans hrq
  exact ⟨g ⟨q, hq⟩, ⟨⟨q, hq⟩, hrq, rfl⟩⟩

private theorem rightValues_bddAbove {g : PositiveRat → ℝ} (hg : Antitone g)
    {r : ℝ} (hr : 0 < r) : BddAbove (rightValues g r) := by
  obtain ⟨q, hhalfq, hqr⟩ := exists_rat_btwn (half_lt_self hr)
  have hq : 0 < q := by exact_mod_cast (half_pos hr).trans hhalfq
  refine ⟨g ⟨q, hq⟩, ?_⟩
  rintro v ⟨s, hrs, rfl⟩
  apply hg
  change q ≤ s.1
  exact_mod_cast (hqr.trans hrs).le

/-- The common subsequence is first selected at EVERY positive rational radius. -/
theorem rational_helly_subsequence {f : ℕ → ℝ → ℝ}
    (hanti : ∀ n, AntitoneOn (f n) (Ioi 0))
    (hnonneg : ∀ n r, 0 < r → 0 ≤ f n r)
    (hbound : ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ n, f n r ≤ C) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ g : PositiveRat → ℝ,
      Antitone g ∧ (∀ q, 0 ≤ g q) ∧
      ∀ q : PositiveRat, Tendsto (fun n => f (sigma n) (q.1 : ℝ)) atTop (𝓝 (g q)) := by
  classical
  choose C hC using (fun q : PositiveRat => hbound (q.1 : ℝ) (by exact_mod_cast q.2))
  let seq : ℕ → PositiveRat → ℝ := fun n q => f n (q.1 : ℝ)
  let K : Set (PositiveRat → ℝ) := {v | ∀ q, v q ∈ Icc 0 (C q)}
  have hcompact : IsCompact K := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hmember (n : ℕ) : seq n ∈ K := fun q =>
    ⟨hnonneg n (q.1 : ℝ) (by exact_mod_cast q.2), hC q n⟩
  obtain ⟨g, hg, sigma, hsigma, hlim⟩ := hcompact.tendsto_subseq (x := seq) hmember
  have hq (q : PositiveRat) :
      Tendsto (fun n => f (sigma n) (q.1 : ℝ)) atTop (𝓝 (g q)) := by
    simpa only [Function.comp_def, seq] using ((continuous_apply q).tendsto g).comp hlim
  have hganti : Antitone g := by
    intro a b hab
    apply le_of_tendsto_of_tendsto' (hq b) (hq a)
    intro n
    exact hanti (sigma n) (by
      change (0 : ℝ) < (a.1 : ℝ)
      exact_mod_cast a.2) (by
      change (0 : ℝ) < (b.1 : ℝ)
      exact_mod_cast b.2)
      (by
        have hrat : a.1 ≤ b.1 := hab
        exact_mod_cast hrat)
  exact ⟨sigma, hsigma, g, hganti, fun q => (hg q).1, hq⟩

/-- Genuine real-radius Helly theorem: the exceptional set is proved
countable and the SAME rationally selected subsequence converges everywhere
else. Only explicit source monotonicity/local bounds are inputs. -/
theorem positive_radius_helly_subsequence {f : ℕ → ℝ → ℝ}
    (hanti : ∀ n, AntitoneOn (f n) (Ioi 0))
    (hnonneg : ∀ n r, 0 < r → 0 ≤ f n r)
    (hbound : ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ n, f n r ≤ C) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ F : ℝ → ℝ,
      AntitoneOn F (Ioi 0) ∧ (∀ r, 0 < r → 0 ≤ F r) ∧
      Set.Countable {r : ℝ | 0 < r ∧ ¬ ContinuousWithinAt F (Ioi 0) r} ∧
      ∀ r : ℝ, 0 < r → ContinuousWithinAt F (Ioi 0) r →
        Tendsto (fun n => f (sigma n) r) atTop (𝓝 (F r)) := by
  obtain ⟨sigma, hsigma, g, hganti, hgnonneg, hq⟩ :=
    rational_helly_subsequence hanti hnonneg hbound
  let F : ℝ → ℝ := fun r => sSup (rightValues g r)
  have hFanti : AntitoneOn F (Ioi 0) := by
    intro a ha b hb hab
    apply csSup_le_csSup (rightValues_bddAbove hganti ha) (rightValues_nonempty g hb)
    rintro v ⟨q, hbq, heq⟩
    exact ⟨q, hab.trans_lt hbq, heq⟩
  have hFnonneg (r : ℝ) (hr : 0 < r) : 0 ≤ F r := by
    obtain ⟨v, q, hrq, rfl⟩ := rightValues_nonempty g hr
    exact (hgnonneg q).trans (le_csSup (rightValues_bddAbove hganti hr) ⟨q, hrq, rfl⟩)
  refine ⟨sigma, hsigma, F, hFanti, hFnonneg, ?_, ?_⟩
  · simpa only [mem_Ioi] using hFanti.countable_not_continuousWithinAt
  · intro r hr hcontinuity
    have hcont : ContinuousAt F r := hcontinuity.continuousAt (isOpen_Ioi.mem_nhds hr)
    apply tendsto_order.mpr
    constructor
    · intro a har
      obtain ⟨v, ⟨q, hrq, rfl⟩, haq⟩ := exists_lt_of_lt_csSup (rightValues_nonempty g hr) har
      have hqpos : 0 < (q.1 : ℝ) := by exact_mod_cast q.2
      filter_upwards [(hq q).eventually (lt_mem_nhds haq)] with n hn
      exact hn.trans_le (hanti (sigma n) hr hqpos hrq.le)
    · intro b hrb
      have hnear : ∀ᶠ s : ℝ in 𝓝[<] r, 0 < s ∧ s < r ∧ F s < b := by
        have hp : ∀ᶠ s : ℝ in 𝓝[<] r, 0 < s :=
          (lt_mem_nhds hr).filter_mono nhdsWithin_le_nhds
        have hf : ∀ᶠ s : ℝ in 𝓝[<] r, F s < b :=
          (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hrb)
        filter_upwards [hp, self_mem_nhdsWithin, hf] with s hs hsr hfs
        exact ⟨hs, hsr, hfs⟩
      obtain ⟨s, hs, hsr, hfs⟩ := hnear.exists
      obtain ⟨q, hsq, hqr⟩ := exists_rat_btwn hsr
      have hqpos : 0 < q := by exact_mod_cast hs.trans hsq
      let qp : PositiveRat := ⟨q, hqpos⟩
      have hgb : g qp < b :=
        (le_csSup (rightValues_bddAbove hganti hs) (show g qp ∈ rightValues g s from
          ⟨qp, hsq, rfl⟩)).trans_lt hfs
      filter_upwards [(hq qp).eventually (gt_mem_nhds hgb)] with n hn
      exact (hanti (sigma n) (by
        change (0 : ℝ) < (q : ℝ)
        exact_mod_cast hqpos) hr hqr.le).trans_lt hn

end TF082.Helly
end

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082

theorem radial_extract {F : ℕ → X → ℝ}
    (hf : ∀ n, valid (F n)) (hr : ∀ n, decreasing (F n)) :
    ∃ (j : ℕ → ℕ) (f : X → ℝ), StrictMono j ∧ decreasing f ∧
      ∀ᵐ x ∂volume, Tendsto (fun n => F (j n) x) atTop (𝓝 (f x)) := by
  choose g hg he using hr
  let u := fun n r => max (g n r) 0
  have hu (n : ℕ) : AntitoneOn (u n) (Ioi 0) := fun _ ha _ hb hab =>
    max_le_max (hg n ha hb hab) le_rfl
  have hp (n : ℕ) (r : ℝ) : 0 ≤ u n r := le_max_right _ _
  have hu' (n : ℕ) : ∀ᵐ x ∂volume, F n x = u n ‖x‖ := by
    filter_upwards [he n,(hf n).2.1] with x hx hx'
    rw [show u n ‖x‖ = max (g n ‖x‖) 0 by rfl,← hx,max_eq_left hx']
  have hb (r : ℝ) (hr' : 0 < r) : ∃ C : ℝ, ∀ n, u n r ≤ C := by
    let B := closedBall (0:X) r
    have hv : 0 < volume.real B :=
      ENNReal.toReal_pos (measure_closedBall_pos _ _ hr').ne' measure_closedBall_lt_top.ne
    refine ⟨1 + 1/volume.real B, fun n => ?_⟩
    have hi : IntegrableOn (fun _ : X => u n r ^ 2) B volume :=
      integrableOn_const measure_closedBall_lt_top.ne
    have hj := (hf n).mem.integrable_sq
    have hle : ∀ᵐ y ∂volume.restrict B, u n r ^ 2 ≤ F n y ^ 2 := by
      filter_upwards [ae_restrict_of_ae (hu' n),ae_restrict_of_ae (volume.ae_ne (0:X)),
        ae_restrict_mem (μ := volume) (show MeasurableSet B from measurableSet_closedBall)]
          with y hy hy0 hyR
      rw [hy]
      exact pow_le_pow_left₀ (hp n r) (hu n (norm_pos_iff.mpr hy0) hr'
        (mem_closedBall_zero_iff.mp hyR)) _
    have hq := (integral_mono_ae hi hj.integrableOn hle).trans
      (setIntegral_le_integral hj (.of_forall fun y => sq_nonneg _))
    rw [setIntegral_const,smul_eq_mul,mul_comm] at hq
    change _ ≤ A (F n) at hq
    rw [(hf n).2.2.2.2.1] at hq
    nlinarith only [(le_div_iff₀ hv).mpr hq,sq_nonneg (u n r - 1)]
  obtain ⟨j,hj,v,hv,_,hd,ht⟩ := TF082.Helly.positive_radius_helly_subsequence
    hu (fun n r _ => hp n r) hb
  refine ⟨j,fun x => v ‖x‖,hj,⟨v,hv,.of_forall fun _ => rfl⟩,?_⟩
  let D := {r : ℝ | 0 < r ∧ ¬ ContinuousWithinAt v (Ioi 0) r}
  let : Countable D := hd.to_subtype
  have hd' : ∀ᵐ x : X ∂volume, ∀ r : D, ‖x‖ ≠ r.1 := ae_all_iff.mpr (fun r => sphere_ae r.1)
  filter_upwards [ae_all_iff.mpr hu',volume.ae_ne (0:X),hd'] with x hx hx' hxD
  have hs := norm_pos_iff.mpr hx'
  have hc : ContinuousWithinAt v (Ioi 0) ‖x‖ := by
    by_contra hn
    exact hxD ⟨‖x‖,hs,hn⟩ rfl
  exact (ht ‖x‖ hs hc).congr (fun n => (hx (j n)).symm)

end TF082
end


open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082

open TF086transfer (μ near near_nn H_iff adm_iff)

theorem upper_pass {F : ℕ → X → ℝ} {f : X → ℝ} {C κ t L : ℝ} (ht : 0 < t)
    (hf : ∀ n, valid (F n)) (hr : ∀ n, decreasing (F n)) (hb : ∀ n, M (F n) ≤ C)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x))) (hg : valid f)
    (hv : Tendsto (fun n => J κ (F n) - t * M (F n) / 2) atTop (𝓝 L)) :
    L ≤ J κ f - t * M f / 2 := by
  by_contra! h
  let d := (L - (J κ f - t * M f / 2))/4
  have hd : 0 < d := by unfold d; linarith only [h]
  have hs : 0 < σ := by unfold σ; positivity
  have he (n : ℕ) := ((adm_iff _).mpr (hf n)).1
  have he' := ((adm_iff _).mpr hg).1
  have hH : ∀ᶠ n in atTop, (H f).toReal/(2*σ) - d < (H (F n)).toReal/(2*σ) := by
    have ha : (∫ z, near f f z ∂μ) - d*(2*σ) < ∫ z, near f f z ∂μ :=
      sub_lt_self _ (by positivity)
    filter_upwards [lower_pass (fun n => (he n).2.1) he'.2.1
      (fun n => .of_forall (near_nn (F n))) (near_limit hl) ha] with n hn
    rw [TF086transfer.H_eq he',TF086transfer.H_eq (he n)] at hn
    rw [lt_div_iff₀ (by positivity : 0 < 2*σ),sub_mul,div_mul_cancel₀ _ (by positivity)]
    exact hn
  have hM : ∀ᶠ n in atTop, t*M f/2 - d < t*M (F n)/2 := by
    have hlim : ∀ᵐ x ∂volume, Tendsto (fun n => mom (F n x)) atTop (𝓝 (mom (f x))) := by
      filter_upwards [hl] with x hx using ((Real.continuous_mul_log.tendsto _).comp hx).pow 2
    have ha : M f - 2*d/t < M f := sub_lt_self _ (by positivity)
    filter_upwards [lower_pass (F := fun n x => mom (F n x)) (f := fun x => mom (f x))
      (fun n => (hf n).2.2.2.2.2.2) hg.2.2.2.2.2.2
      (fun n => .of_forall (fun x => sq_nonneg _)) hlim ha] with n hn
    change M f - 2*d/t < M (F n) at hn
    have hx := mul_lt_mul_of_pos_right hn ht
    rw [sub_mul,div_mul_cancel₀ _ ht.ne'] at hx
    linarith only [hx]
  have hF := far_limit hf hr hb hl hg
  have hF' := hF.div_const σ
  obtain ⟨n,hn,hm,ha,hb'⟩ := (hH.and (hM.and
    ((hF'.eventually_lt_const (lt_add_of_pos_right _ hd)).and
      (hv.eventually_const_lt (sub_lt_self _ hd))))).exists
  have hd' : d*4 = L - (J κ f - t * M f / 2) := by unfold d; ring
  unfold J at hb' hd'
  rw [(hf n).2.2.2.2.1] at hb'
  rw [hg.2.2.2.2.1] at hd'
  linarith only [hn,hm,ha,hb',hd']

theorem radial_compact {F : ℕ → X → ℝ} {κ t L : ℝ} (ht : 0 < t)
    (hf : ∀ n, valid (F n)) (hr : ∀ n, decreasing (F n))
    (hv : Tendsto (fun n => J κ (F n) - t * M (F n) / 2) atTop (𝓝 L)) :
    ∃ (j : ℕ → ℕ) (f : X → ℝ), StrictMono j ∧ valid f ∧ decreasing f ∧
      L ≤ J κ f - t * M f / 2 ∧
      Tendsto (fun n => eLpNorm (fun x => F (j n) x - f x) (ENNReal.ofReal 2) volume)
        atTop (𝓝 0) ∧
      ∀ᵐ x ∂volume, Tendsto (fun n => F (j n) x) atTop (𝓝 (f x)) := by
  obtain ⟨s,hs⟩ := hv.bddBelow_range
  obtain ⟨j,f,hj,hg,hl⟩ := radial_extract hf hr
  have hb (n : ℕ) := mass_budget (κ := κ) (L := s) (hf (j n)) ht (hs (mem_range_self (j n)))
  have hf' := fun n => hf (j n)
  have hr' := fun n => hr (j n)
  have hM := fun n => (hb n).1
  have hH := fun n => (hb n).2
  have hi := limit_valid hf' hr' hM hH hl hg
  exact ⟨j,f,hj,hi,hg,upper_pass ht hf' hr' hM hl hi (hv.comp hj.tendsto_atTop),
    (sq_limit hf' hr' hM hl).2.2.2,hl⟩

theorem some_valid : ∃ f : X → ℝ, valid f := by
  let φ : ContDiffBump (0:X) := ⟨1,2,by norm_num,by norm_num⟩
  have hφ : ∀ k : ℕ, ContDiff ℝ k (φ : X → ℝ) := fun k => φ.contDiff (n := k)
  have hs := smooth_space hφ φ.hasCompactSupport
  have hm := (Smooth082.smooth_test hφ φ.hasCompactSupport).2.2.2
  have hp : 0 < A (φ : X → ℝ) := by
    apply integral_pos_of_integrable_nonneg_ne_zero (φ.continuous.pow 2) hs.1.integrable_sq
      (fun x => sq_nonneg _) (x := (0:X))
    change (φ (0:X))^2 ≠ 0
    rw [φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)]
    norm_num
  obtain ⟨f,hf,_⟩ := normalize_value 0 0 hs (.of_forall fun x => φ.nonneg) hm hp
  exact ⟨f,hf⟩

theorem maximizing_sequence (κ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ (F : ℕ → X → ℝ) (L : ℝ), (∀ n, valid (F n)) ∧
      Tendsto (fun n => J κ (F n) - t*M (F n)/2) atTop (𝓝 L) ∧
      (∀ g, valid g → J κ g - t*M g/2 ≤ L) := by
  let V := {a : ℝ | ∃ f, valid f ∧ a = J κ f - t*M f/2}
  obtain ⟨f,hf⟩ := some_valid
  have hn : V.Nonempty := ⟨_,f,hf,rfl⟩
  have hb : BddAbove V := by
    refine ⟨κ + 1/σ + 2 + 16/t,?_⟩
    rintro a ⟨g,hg,rfl⟩
    have hs : 0 < σ := by unfold σ; positivity
    have hm : 0 ≤ M g := integral_nonneg fun x => sq_nonneg _
    exact (le_add_of_nonneg_right (show 0 ≤ (H g).toReal/(2*σ) by positivity)).trans
      ((le_add_of_nonneg_right (show 0 ≤ t/4 * M g by positivity)).trans (coercive hg κ ht))
  obtain ⟨u,_,hu,hv⟩ := exists_seq_tendsto_sSup hn hb
  choose F hF hEq using hv
  exact ⟨F,sSup V,hF,hu.congr hEq,fun g hg => le_csSup hb ⟨g,hg,rfl⟩⟩

theorem radial_existence_iff (κ : ℝ) {t : ℝ} (ht : 0 < t) :
    (∃ f : X → ℝ, valid f ∧ decreasing f ∧
      ∀ g, valid g → J κ g - t*M g/2 ≤ J κ f - t*M f/2) ↔
    (∀ g, valid g → ∀ a : ℝ, a < J κ g - t*M g/2 →
      ∃ f, valid f ∧ decreasing f ∧ a < J κ f - t*M f/2) := by
  constructor
  · rintro ⟨f,hf,hr,hm⟩ g hg a ha
    exact ⟨f,hf,hr,ha.trans_le (hm g hg)⟩
  intro h
  obtain ⟨G,L,hG,hL,hb⟩ := maximizing_sequence κ ht
  have he := fun n : ℕ => h (G n) (hG n) (J κ (G n) - t*M (G n)/2 - 1/(n+1:ℝ))
    (sub_lt_self _ (by positivity))
  choose F hf hr hval using he
  have h0 : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : Tendsto (fun n => J κ (F n) - t*M (F n)/2) atTop (𝓝 L) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (h := fun _ => L)
      (show Tendsto (fun n => J κ (G n) - t*M (G n)/2 - 1/(n+1:ℝ)) atTop (𝓝 L) from
        by simpa only [sub_zero] using hL.sub h0) tendsto_const_nhds
    · exact fun n => (hval n).le
    · exact fun n => hb _ (hf n)
  obtain ⟨_,f,_,hi,hd,ha,_⟩ := radial_compact ht hf hr hv
  exact ⟨f,hi,hd,fun g hg => (hb g hg).trans ha⟩
end TF082
end


open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082

open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace rk rk_math rk_nonneg)

def clip (f : X → ℝ) (T : ℝ) (x : X) := min (f x) (Real.exp T)

theorem clip_nn {f : X → ℝ} (hf : valid f) (T : ℝ) :
    ∀ᵐ x ∂volume, 0 ≤ clip f T x := by
  filter_upwards [hf.2.1] with x hx
  exact le_min hx (Real.exp_pos _).le

theorem clip_le (f : X → ℝ) (T : ℝ) (x : X) : clip f T x ≤ f x := min_le_left _ _

theorem clip_near (f : X → ℝ) (T : ℝ) (z : X × X) :
    near (clip f T) (clip f T) z ≤ near f f z := by
  unfold near
  split
  · apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← sq,← sq,sq_le_sq]
    simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (f z.1 - f z.2)),clip] using
      abs_min_sub_min_le_max (f z.1) (Real.exp T) (f z.2) (Real.exp T)
  · exact le_rfl

theorem clip_space {f : X → ℝ} (hf : valid f) (T : ℝ) : Espace (clip f T) := by
  have he := ((adm_iff _).mpr hf).1
  have hm : MemLp (clip f T) 2 volume := by
    apply hf.mem.mono' (hf.1.aestronglyMeasurable.inf
      (aestronglyMeasurable_const (b := Real.exp T)))
    filter_upwards [clip_nn hf T] with x hx
    change ‖clip f T x‖ ≤ f x
    rw [Real.norm_eq_abs,abs_of_nonneg hx]
    exact clip_le _ _ _
  refine ⟨hm,he.2.1.mono' (near_meas hm.aestronglyMeasurable hm.aestronglyMeasurable) ?_,?_⟩
  · filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (near_nn _ _)]
    exact clip_near f T z
  · have hw : Measurable W := by unfold W; fun_prop
    apply he.2.2.mono' ((hm.aestronglyMeasurable.pow 2).mul hw.aestronglyMeasurable)
    filter_upwards [clip_nn hf T] with x hx
    change ‖(clip f T x)^2 * W x‖ ≤ f x^2 * W x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (W_nonneg _))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (clip_le _ _ _) _) (W_nonneg _)

theorem clip_area {f : X → ℝ} (hf : valid f) (T : ℝ) : 0 < A (clip f T) ∧ A (clip f T) ≤ 1 := by
  have hi := (clip_space hf T).1.integrable_sq
  constructor
  · apply (integral_pos_iff_support_of_nonneg_ae (.of_forall fun x => sq_nonneg _) hi).mpr
    have ha : 0 < ∫ x, f x^2 := by change 0 < A f; rw [hf.2.2.2.2.1]; exact zero_lt_one
    have hp := (integral_pos_iff_support_of_nonneg_ae (.of_forall fun x => sq_nonneg _)
      hf.mem.integrable_sq).mp ha
    apply hp.trans_le
    apply measure_mono
    intro x hx
    have hne : f x ≠ 0 := by simpa [mem_support] using hx
    simp only [mem_support,clip]
    rcases le_total (f x) (Real.exp T) with h|h
    · rw [min_eq_left h]; exact pow_ne_zero _ hne
    · rw [min_eq_right h]; positivity
  · rw [← hf.2.2.2.2.1]
    apply integral_mono_ae hi hf.mem.integrable_sq
    filter_upwards [clip_nn hf T] with x hx
    exact pow_le_pow_left₀ hx (clip_le _ _ _) _

theorem clip_mom_le {T : ℝ} (ht : 0 ≤ T) (a : ℝ) :
    mom (min a (Real.exp T)) ≤ mom a := by
  rcases le_total a (Real.exp T) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,mom,mom,Real.log_exp]
  have hl : T ≤ Real.log a := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h)).mpr h
  exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos T).le ht)
    (mul_le_mul h hl ht ((Real.exp_pos _).le.trans h)) _

theorem clip_mom {f : X → ℝ} (hf : valid f) {T : ℝ} (ht : 0 ≤ T) :
    Integrable (fun x => mom (clip f T x)) volume := by
  have h : Continuous mom := Real.continuous_mul_log.pow 2
  apply hf.2.2.2.2.2.2.mono' (h.measurable.comp_aemeasurable
    (clip_space hf T).1.aemeasurable).aestronglyMeasurable
  filter_upwards with x
  change ‖mom (clip f T x)‖ ≤ mom (f x)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ mom (clip f T x) from sq_nonneg _)]
  exact clip_mom_le ht _

theorem clip_ent {f : X → ℝ} (hf : valid f) {T : ℝ} (ht : 0 ≤ T) :
    Integrable (fun x => ent (clip f T x)) volume := by
  have hh := (clip_space hf T).1
  have hmf : MemLp (fun x => clip f T x * Real.log (clip f T x)) 2 volume :=
    (memLp_two_iff_integrable_sq (hh.aemeasurable.mul hh.aemeasurable.log).aestronglyMeasurable).mpr
      (clip_mom hf ht)
  apply (hh.integrable_mul hmf).congr
  exact .of_forall fun x => by simp only [ent,Pi.mul_apply]; ring

theorem clip_H {f : X → ℝ} (hf : valid f) (T : ℝ) : (H (clip f T)).toReal ≤ (H f).toReal := by
  have he := ((adm_iff _).mpr hf).1
  have hh := clip_space hf T
  rw [← TF086transfer.H_eq he,← TF086transfer.H_eq hh]
  exact integral_mono hh.2.1 he.2.1 (clip_near f T)

end TF082
end


open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082

open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace rk rk_math rk_nonneg)

def defect (T a : ℝ) := a^2 - min a (Real.exp T)^2

theorem defect_nonneg (T a : ℝ) : 0 ≤ defect T a := by
  rcases le_total a (Real.exp T) with h|h
  · simp [defect,min_eq_left h]
  rw [defect,min_eq_right h]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (Real.exp_pos T).le h _)

theorem defect_major {T : ℝ} (ht : 0 ≤ T) (a : ℝ) :
    a - min a (Real.exp T) ≤ defect T a := by
  rcases le_total a (Real.exp T) with h|h
  · simp [defect,min_eq_left h]
  rw [defect,min_eq_right h]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ a + Real.exp T - 1 by linarith [Real.one_le_exp ht])]

theorem k_major {r : ℝ} (hr : 1 ≤ r) (b : ℝ) : b / r^3 ≤ b^2 + rk 1 r := by
  rw [div_eq_mul_inv]
  apply (TF086transfer.mul_le_add_sq _ _).trans
  apply add_le_add le_rfl
  rcases hr.eq_or_lt with he|he
  · norm_num [← he,rk]
  · simp only [rk,indicator,mem_Icc,mem_Ioi,he.not_ge,and_false,ite_false,he,
      ite_true,zero_add,one_mul,← inv_pow,← pow_mul]
    rw [inv_pow,inv_pow]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    exact pow_le_pow_right₀ hr (by decide)

theorem pair_defect {T r : ℝ} (ht : 0 ≤ T) (hr : 1 ≤ r) {a b : ℝ} (hb : 0 ≤ b) :
    (a - min a (Real.exp T)) * b/r^3 ≤ defect T a * (b^2 + rk 1 r) := by
  rw [mul_div_assoc]
  exact mul_le_mul (defect_major ht a) (k_major hr b) (by positivity) (defect_nonneg T a)

def loss (f : X → ℝ) (T : ℝ) (z : X × X) :=
  defect T (f z.1) * ((f z.2)^2 + rk 1 ‖z.1-z.2‖)

theorem loss_nn (f : X → ℝ) (T : ℝ) (z : X × X) : 0 ≤ loss f T z :=
  mul_nonneg (defect_nonneg _ _) (add_nonneg (sq_nonneg _) (rk_nonneg le_rfl (norm_nonneg _)))

theorem clip_far_le {f : X → ℝ} {T : ℝ} (ht : 0 ≤ T) {z : X × X}
    (hx : 0 ≤ f z.1) (hy : 0 ≤ f z.2) :
    far f f z - far (clip f T) (clip f T) z ≤ loss f T z + loss f T z.swap := by
  unfold far
  by_cases hr : 1 ≤ ‖z.1-z.2‖
  · simp only [hr,ite_true,loss,Prod.fst_swap,Prod.snd_swap,norm_sub_rev z.2 z.1,clip]
    apply le_trans _ (add_le_add (pair_defect (a := f z.1) ht hr hy) (pair_defect (a := f z.2) ht hr hx))
    rw [← sub_div,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_nonneg (sub_nonneg.mpr (min_le_left (f z.1) (Real.exp T)))
      (sub_nonneg.mpr (min_le_left (f z.2) (Real.exp T)))]
  simp only [hr,ite_false,sub_self]
  exact add_nonneg (loss_nn _ _ _) (loss_nn _ _ _)

theorem loss_int {f : X → ℝ} (hf : valid f) (T : ℝ) :
    Integrable (loss f T) μ ∧ (∫ z, loss f T z ∂μ) = (1-A (clip f T)) * (1+σ) := by
  have hδ : Integrable (fun x => defect T (f x)) volume :=
    hf.mem.integrable_sq.sub (clip_space hf T).1.integrable_sq
  have hm : Measurable (fun z : X × X => rk 1 ‖z.1-z.2‖) := by
    simp only [rk,indicator,mem_Icc,mem_Ioi]
    exact Measurable.add (Measurable.ite (by measurability) (by fun_prop) measurable_const)
      (Measurable.ite (by measurability) (by fun_prop) measurable_const)
  have hs : AEStronglyMeasurable (loss f T) μ :=
    hδ.1.comp_fst.mul (hf.mem.integrable_sq.1.comp_snd.add hm.aestronglyMeasurable)
  have hp (x : X) : Integrable (fun y : X => f y ^2 + rk 1 ‖x-y‖) volume :=
    hf.mem.integrable_sq.add ((rk_math le_rfl).1.comp_sub_left x)
  have he (x : X) : (∫ y : X, loss f T (x,y)) = defect T (f x) * (1 + σ) := by
    change (∫ y : X, defect T (f x) * (f y ^2 + rk 1 ‖x-y‖)) = _
    rw [integral_const_mul,integral_add hf.mem.integrable_sq
        ((rk_math le_rfl).1.comp_sub_left x),
      integral_sub_left_eq_self (fun z : X => rk 1 ‖z‖) volume x,(rk_math le_rfl).2,
      sphere_factor,Real.log_one,zero_add,mul_one]
    change defect T (f x) * (A f + σ) = _
    rw [hf.2.2.2.2.1]
  have hi : Integrable (loss f T) μ := by
    apply (integrable_prod_iff hs).mpr
    refine ⟨.of_forall fun x => (hp x).const_mul (defect T (f x)),?_⟩
    simp_rw [Real.norm_eq_abs,fun x y => abs_of_nonneg (loss_nn f T (x,y)),he]
    exact hδ.mul_const _
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp_rw [he,integral_mul_const]
  change (∫ x, f x^2 - clip f T x ^ 2) * (1+σ) = _
  rw [integral_sub hf.mem.integrable_sq (clip_space hf T).1.integrable_sq]
  change (A f - A (clip f T)) * (1 + σ) = _
  rw [hf.2.2.2.2.1]

theorem clip_far {f : X → ℝ} (hf : valid f) {T : ℝ} (ht : 0 ≤ T) :
    (∫ z, fr 1 f z) - (∫ z, fr 1 (clip f T) z) ≤ 2 * ((1-A (clip f T)) * (1+σ)) := by
  have he := ((adm_iff _).mpr hf).1
  have hh := clip_space hf T
  have hL := (loss_int hf T).1
  have hS : Integrable (fun z => loss f T z.swap) μ := integrable_swap_iff.mpr hL
  rw [← far_eq he,← far_eq hh,← integral_sub (far_int he he) (far_int hh hh)]
  apply (integral_mono_ae ((far_int he he).sub (far_int hh hh)) (hL.add hS) ?_).trans_eq
  · rw [integral_add' hL hS,integral_prod_swap,(loss_int hf T).2,two_mul]
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.2.1,
      Measure.quasiMeasurePreserving_snd.ae hf.2.1] with z hx hy
    exact clip_far_le ht hx hy

theorem clip_J {f : X → ℝ} (hf : valid f) {T : ℝ} (ht : 0 ≤ T) (κ : ℝ) :
    J κ f - J κ (clip f T) ≤ (κ + 2*(1+σ)/σ)*(1-A (clip f T)) := by
  have hs : 0 < σ := by unfold σ; positivity
  have he := div_le_div_of_nonneg_right (clip_far hf ht) hs.le
  have hd := div_le_div_of_nonneg_right (clip_H hf T) (by positivity : 0 ≤ 2*σ)
  rw [sub_div] at he
  rw [J,J,hf.2.2.2.2.1]
  ring_nf at he hd ⊢
  linarith only [he,hd]

end TF082
end


open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082

open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace rk rk_math rk_nonneg)


theorem clip_scalar {T t D : ℝ} (ht : 0 < t) (hT : 1 ≤ T)
    (hD : D + 1 ≤ t/4*T) (he : 2/3 ≤ t/4*T) (a : ℝ) :
    (D+1) * defect T a + 2/3 * (ent a - ent (min a (Real.exp T))) ≤
      t/2 * (mom a - mom (min a (Real.exp T))) := by
  rcases le_total a (Real.exp T) with h|h
  · simp [defect,min_eq_left h]
  have hp := (Real.exp_pos T).trans_le h
  have hs : T ≤ Real.log a := (Real.le_log_iff_exp_le hp).mpr h
  have hT' : 0 ≤ T := zero_le_one.trans hT
  have hs' := hT'.trans hs
  have hd : 0 ≤ a^2 - (Real.exp T)^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (Real.exp_pos _).le h _)
  have hc : 0 ≤ a^2 * Real.log a - (Real.exp T)^2*T :=
    sub_nonneg.mpr (mul_le_mul (sub_nonneg.mp hd) hs hT' (sq_nonneg _))
  have hi : T * (a^2 - (Real.exp T)^2) ≤
      a^2 * Real.log a ^2 - (Real.exp T)^2*T^2 := by
    have hv := mul_le_mul_of_nonneg_right (show T ≤ T^2 by nlinarith) hd
    have hj := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT' hs 2) (sq_nonneg a)
    nlinarith only [hv,hj]
  have hj : T * (a^2 * Real.log a - (Real.exp T)^2*T) ≤
      a^2 * Real.log a ^2 - (Real.exp T)^2*T^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg (sq_nonneg a) hs')]
  simp only [defect,min_eq_right h,ent,mom,mul_pow,Real.log_exp]
  nlinarith only [mul_le_mul_of_nonneg_right hD hd,mul_le_mul_of_nonneg_right he hc,
    mul_le_mul_of_nonneg_left hi ht.le,mul_le_mul_of_nonneg_left hj ht.le]

theorem clip_gain {T t D : ℝ} (ht : 0 < t) (hT : 1 ≤ T)
    (hD : D + 1 ≤ t/4*T) (he : 2/3 ≤ t/4*T) {f : X → ℝ} (hf : valid f) :
    (D+1)*(1-A (clip f T)) + 2/3*(0 - Ent (clip f T)) ≤ t/2*(M f - M (clip f T)) := by
  have ha := zero_le_one.trans hT
  have hδ := hf.mem.integrable_sq.sub (clip_space hf T).1.integrable_sq
  have h₁ := (ent_int hf).sub (clip_ent hf ha)
  have h₂ := hf.2.2.2.2.2.2.sub (clip_mom hf ha)
  have hw := integral_mono ((hδ.const_mul (D+1)).add (h₁.const_mul (2/3)))
    (h₂.const_mul (t/2)) (fun x => clip_scalar ht hT hD he (f x))
  rw [integral_add' (hδ.const_mul _) (h₁.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul,integral_sub' hf.mem.integrable_sq
      (clip_space hf T).1.integrable_sq,integral_sub' (ent_int hf) (clip_ent hf ha),
      integral_sub' hf.2.2.2.2.2.2 (clip_mom hf ha)] at hw
  change (D+1)*(A f-A (clip f T)) + 2/3*(Ent f - Ent (clip f T)) ≤
    t/2*(M f - M (clip f T)) at hw
  rw [hf.2.2.2.2.1,hf.2.2.2.2.2.1] at hw
  exact hw

theorem normalize_lower {B J E M V t : ℝ} (hb : 0 < B) (hB : B ≤ 1) (ht : 0 < t)
    (h : J/B - (Real.log B - 2*E/B)/3 - (t/2)*(M/B-(E/B)^2) ≤ V) :
    J + 2/3 * E - t/2 * M ≤ B*V := by
  have hlog := mul_nonpos_of_nonneg_of_nonpos hb.le (Real.log_nonpos hb.le hB)
  have he := mul_nonneg (mul_nonneg hb.le ht.le) (sq_nonneg (E/B))
  apply le_trans _ (mul_le_mul_of_nonneg_left h hb.le)
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hb.ne',← mul_div_assoc,mul_sub,
    mul_div_cancel₀ _ hb.ne',← mul_assoc,mul_sub,mul_right_comm B (t/2) (M/B),
    mul_div_cancel₀ _ hb.ne']
  nlinarith only [he,hlog]

theorem renorm_clip {κ t T : ℝ} (ht : 0 < t) (hT : 0 ≤ T) {f : X → ℝ} (hf : valid f)
    (hmax : ∀ g, valid g → J κ g - t*M g/2 ≤ J κ f - t*M f/2) :
    J κ (clip f T) + 2/3 * Ent (clip f T) - t/2 * M (clip f T) ≤
      A (clip f T) * (J κ f - t*M f/2) := by
  obtain ⟨hb,hB⟩ := clip_area hf T
  obtain ⟨g,hg,hval⟩ := normalize_value κ t (clip_space hf T) (clip_nn hf T) (clip_mom hf hT) hb
  exact normalize_lower hb hB ht (hval.symm.trans_le (hmax g hg))

end TF082
end


open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082

open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace rk rk_math rk_nonneg)


/-- Quantitative threshold: clipping has a strict advantage above exp T whenever
    t*T/4 dominates both the affine entropy slope and the loss in J. -/
theorem max_le_exp {κ t T : ℝ} (ht : 0 < t) {f : X → ℝ} (hf : valid f)
    (hmax : ∀ g, valid g → J κ g - t*M g/2 ≤ J κ f - t*M f/2)
    (hT : 1 ≤ T)
    (hD : κ + 2*(1+σ)/σ - (J κ f - t*M f/2) + 1 ≤ t/4*T)
    (he : 2/3 ≤ t/4*T) : ∀ᵐ x ∂volume, f x ≤ Real.exp T := by
  have ht' := zero_le_one.trans hT
  have hJ := clip_J hf ht' κ
  have hg := clip_gain ht hT hD he hf
  have hr := renorm_clip ht ht' hf hmax
  have ha : A (clip f T) = 1 := by
    apply le_antisymm (clip_area hf T).2
    linarith only [hJ,hg,hr]
  have hi : Integrable (fun x => defect T (f x)) volume :=
    hf.mem.integrable_sq.sub (clip_space hf T).1.integrable_sq
  have h0 : (∫ x, defect T (f x)) = 0 := by
    change (∫ x, f x ^ 2 - clip f T x ^ 2) = 0
    rw [integral_sub hf.mem.integrable_sq (clip_space hf T).1.integrable_sq]
    change A f - A (clip f T) = 0
    rw [ha,hf.2.2.2.2.1,sub_self]
  have hz := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun x => defect_nonneg T (f x)) hi).mp h0
  filter_upwards [hz] with x hx
  change defect T (f x) = 0 at hx
  by_contra! h
  rw [defect,min_eq_right h.le] at hx
  exact (sub_pos.mpr (pow_lt_pow_left₀ h (Real.exp_pos _).le (by decide : (2:ℕ) ≠ 0))).ne' hx

theorem bounded_maximizers (κ a L : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, a ≤ t → ∀ f, valid f → L ≤ J κ f - t*M f/2 →
      (∀ g, valid g → J κ g - t*M g/2 ≤ J κ f - t*M f/2) → ∀ᵐ x ∂volume, f x ≤ C := by
  let D := κ + 2*(1+σ)/σ - L
  let T := max 1 ((|D|+1)/(a/4))
  have hT : 1 ≤ T := le_max_left _ _
  have hA : |D|+1 ≤ a/4*T := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < a/4)).mp (le_max_right _ _)
  refine ⟨Real.exp T,Real.exp_pos _,?_⟩
  intro t ht f hf hL hm
  have hB := hA.trans (mul_le_mul_of_nonneg_right
    (show a/4 ≤ t/4 by linarith) (zero_le_one.trans hT))
  apply max_le_exp (ha.trans_le ht) hf hm hT
  · have hd := le_abs_self D
    unfold D at hB hd
    linarith only [hL,hB,hd]
  · linarith only [hB,abs_nonneg D]

theorem optimizer_bounded {κ t : ℝ} (ht : 0 < t) {f : X → ℝ} (hf : valid f)
    (hmax : ∀ g, valid g → J κ g - t*M g/2 ≤ J κ f - t*M f/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x ∂volume, f x ≤ C := by
  obtain ⟨C,hC,hh⟩ := bounded_maximizers κ t (J κ f - t*M f/2) ht
  exact ⟨C,hC,hh t le_rfl f hf le_rfl hmax⟩

def centered (f : X → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, AntitoneOn g (Ici 0) ∧ ∀ᵐ x ∂volume, f x = g ‖x‖

theorem centered_of_bounded {f : X → ℝ} (hr : decreasing f)
    {C : ℝ} (hb : ∀ᵐ x ∂volume, f x ≤ C) : centered f := by
  obtain ⟨g,hg,he⟩ := hr
  let u := fun r => if r = 0 then C else min (g r) C
  refine ⟨u,?_,?_⟩
  · intro x hx y _ hxy
    rcases (show 0 ≤ x from hx).eq_or_lt with h|h
    · rw [← h]
      by_cases hy : y = 0
      · rw [hy]
      · simp [u,hy]
    · have hy := h.trans_le hxy
      simp only [u,h.ne',hy.ne',ite_false]
      exact min_le_min (hg h hy hxy) le_rfl
  · filter_upwards [he,hb,volume.ae_ne (0:X)] with x hx hb' hx0
    simp only [u,(norm_pos_iff.mpr hx0).ne',ite_false,← hx,min_eq_left hb']

theorem optimizer_centered {κ t : ℝ} (ht : 0 < t) {f : X → ℝ} (hf : valid f)
    (hr : decreasing f) (hmax : ∀ g, valid g → J κ g - t*M g/2 ≤ J κ f - t*M f/2) :
    centered f := by
  obtain ⟨_,_,hc⟩ := optimizer_bounded ht hf hmax
  exact centered_of_bounded hr hc

theorem centered_existence_iff (κ : ℝ) {t : ℝ} (ht : 0 < t) :
    (∃ f : X → ℝ, valid f ∧ centered f ∧
      ∀ g, valid g → J κ g - t*M g/2 ≤ J κ f - t*M f/2) ↔
    (∀ g, valid g → ∀ a : ℝ, a < J κ g - t*M g/2 →
      ∃ f, valid f ∧ decreasing f ∧ a < J κ f - t*M f/2) := by
  rw [← radial_existence_iff κ ht]
  constructor
  · rintro ⟨f,hf,⟨g,hg,he⟩,hm⟩
    exact ⟨f,hf,⟨g,hg.mono Ioi_subset_Ici_self,he⟩,hm⟩
  · rintro ⟨f,hf,hr,hm⟩
    exact ⟨f,hf,optimizer_centered ht hf hr hm,hm⟩
end TF082
end
