import Conjectures.Tfc.Tf086SmoothTests.Upstream.Energy
/-
SPDX-License-Identifier: Apache-2.0
Original author: kamyururi (KamyuRuri), Goldbach Proofs, PR 10170.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests/Compactness.lean
Modified by mili-ux for TF086. Moved to a local module directory,
updated dependency paths and isolated names under Tf086LocalProof.
The mathematical proofs and original notices are preserved.
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/

namespace Tf086LocalProof

section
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
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF086compact
abbrev Y := Lp ℝ 2 (volume : Measure ℝ)
abbrev ν : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
def K (s : ℝ) : ℝ := Real.exp (-(3/2)*|s|) / (1 - Real.exp (-2*|s|))
def E (h : ℝ → ℝ) (z : ℝ × ℝ) := K (z.1-z.2) * (h z.1-h z.2) * (h z.1-h z.2)
def ρ (x : ℝ) := Real.exp (-|x|)
def conv (w h : ℝ → ℝ) (x : ℝ) := ∫ y, w (x-y) * h y
theorem K_nonneg (s : ℝ) : 0 ≤ K s := by
  refine div_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ?_)
  rw [Real.exp_le_one_iff]
  linarith [abs_nonneg s]

theorem truncate (R : ℝ) (hR : 0 < R) :
    ∃ w : ℝ → ℝ, Measurable w ∧ Integrable w volume ∧ MemLp w 2 volume ∧
      (∀ s, 0 ≤ w s ∧ w s ≤ K s) ∧ (∫ s, w s) = R := by
  let c := Real.exp (-(3/2)) / 2
  have hc : 0 < c := by unfold c; positivity
  let δ := Real.exp (-(R/c))
  have hd : 0 < δ := Real.exp_pos _
  have hd1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  let w := (Ioc δ 1).indicator (fun s => c * s⁻¹)
  have hm : Measurable w := by unfold w; apply Measurable.indicator _ measurableSet_Ioc; fun_prop
  have hcont : ContinuousOn (fun s => c * s⁻¹) (Icc δ 1) :=
    continuousOn_const.mul (continuousOn_id.inv₀ (fun s hs => (hd.trans_le hs.1).ne'))
  refine ⟨w, hm, ((hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self).integrable_indicator
    measurableSet_Ioc, ?_, ?_, ?_⟩
  · apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    have h := (((hcont.pow 2).integrableOn_Icc (μ := (volume : Measure ℝ))).mono_set
      Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
    refine h.congr (.of_forall fun x => ?_)
    unfold w
    by_cases hx : x ∈ Ioc δ 1
    · simp [hx]
    · simp [hx]
  · intro s
    unfold w
    by_cases hs : s ∈ Ioc δ 1
    · rw [indicator_of_mem hs]
      have hsp := hd.trans hs.1
      refine ⟨by positivity, ?_⟩
      have hp : 0 < 1 - Real.exp (-2*s) := sub_pos.mpr
        (Real.exp_lt_one_iff.mpr (by linarith))
      have hle : 1 - Real.exp (-2*s) ≤ 2*s := by linarith [Real.add_one_le_exp (-2*s)]
      rw [K, abs_of_pos hsp, ← div_eq_mul_inv, div_le_div_iff₀ hsp hp]
      refine (mul_le_mul_of_nonneg_left hle hc.le).trans ?_
      unfold c
      rw [show Real.exp (-(3/2)) / 2 * (2*s) = Real.exp (-(3/2)) * s by ring]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hs.2])) hsp.le
    · rw [indicator_of_notMem hs]
      exact ⟨le_rfl, K_nonneg _⟩
  · unfold w
    rw [integral_indicator measurableSet_Ioc, integral_const_mul,
      ← intervalIntegral.integral_of_le hd1, integral_inv (by
        rw [uIcc_of_le hd1]
        exact fun h => hd.not_ge h.1), one_div, Real.log_inv]
    unfold δ
    rw [Real.log_exp, neg_neg, mul_div_cancel₀ _ hc.ne']

theorem l2pair {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [Real.inner_apply, hx, hy]

theorem l2sq {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖^2 = ∫ x, (f x)^2 := by
  rw [← real_inner_self_eq_norm_sq, l2pair]
  simp only [sq]

theorem weak_extract {H : ℕ → ℝ → ℝ} (hH : ∀ n, MemLp (H n) 2 volume)
    {B : ℝ} (hB : ∀ n, (∫ x, (H n x)^2) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ w : ℝ → ℝ, MemLp w 2 volume →
      ∃ L : ℝ, Tendsto (fun n => ∫ x, w x * H (φ n) x) atTop (𝓝 L) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let F := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ Y ((hH n).toLp _))
  have hF (n : ℕ) : F n ∈ WeakDual.toStrongDual ⁻¹'
      closedBall (0 : StrongDual ℝ Y) (Real.sqrt B) := by
    change (InnerProductSpace.toDual ℝ Y ((hH n).toLp _)) ∈ closedBall _ _
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact Real.le_sqrt_of_sq_le (by rw [l2sq]; exact hB n)
  obtain ⟨L, _, φ, hφ, ht⟩ := WeakDual.isSeqCompact_closedBall ℝ Y 0 (Real.sqrt B) hF
  refine ⟨φ, hφ, fun w hw => ⟨L (hw.toLp w), ?_⟩⟩
  refine (((WeakDual.eval_continuous (hw.toLp w)).tendsto L).comp ht).congr'
    (.of_forall fun n => ?_)
  change inner ℝ ((hH (φ n)).toLp _) (hw.toLp w) = _
  rw [real_inner_comm, l2pair]

theorem ρ_le (x : ℝ) : ρ x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
theorem ρ_pos (x : ℝ) : 0 < ρ x := Real.exp_pos _
theorem ρ_cont : Continuous ρ := by unfold ρ; fun_prop

theorem ρ_int : Integrable ρ volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · apply (integrableOn_exp_Iic 0).congr_fun _ measurableSet_Iic
    intro x hx
    simp [ρ, abs_of_nonpos (show x ≤ 0 from hx)]
  · apply (integrableOn_exp_neg_Ioi 0).congr_fun _ measurableSet_Ioi
    intro x hx
    simp [ρ, abs_of_pos (show 0 < x from hx)]

theorem weight_mem {g : ℝ → ℝ} (hg : MemLp g 2 volume) :
    MemLp (fun x => ρ x * g x) 2 volume := by
  refine hg.mono (ρ_cont.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (ρ_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (ρ_le _)

theorem row_mem {w : ℝ → ℝ} (hm : Measurable w) (hw : MemLp w 2 volume) (x : ℝ) :
    MemLp (fun y => w (x-y)) 2 volume :=
  (memLp_two_iff_integrable_sq (by apply Measurable.aestronglyMeasurable; fun_prop)).mpr (hw.integrable_sq.comp_sub_left x)

theorem conv_meas {w h : ℝ → ℝ} (hm : Measurable w) (hh : MemLp h 2 volume) :
    AEStronglyMeasurable (conv w h) volume := by
  have hm' : Measurable (fun z : ℝ × ℝ => w (z.1-z.2)) := by fun_prop
  have hh' : AEStronglyMeasurable (fun z : ℝ × ℝ => w (z.1-z.2) * h z.2) ν :=
    hm'.aestronglyMeasurable.mul hh.aestronglyMeasurable.comp_snd
  exact hh'.integral_prod_right'

theorem conv_bound {w h : ℝ → ℝ} (hm : Measurable w) (hw : MemLp w 2 volume)
    (hh : MemLp h 2 volume) (x : ℝ) :
    |conv w h x| ≤ (∫ s, (w s)^2) + ∫ y, (h y)^2 := by
  have hi := hw.integrable_sq.comp_sub_left x
  have hj := hh.integrable_sq
  unfold conv
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_sub_left_eq_self (fun s => (w s)^2) volume x, ← integral_add hi hj]
  refine integral_mono ((row_mem hm hw x).integrable_mul hh).norm (hi.add hj) ?_
  intro y
  change ‖w (x-y) * h y‖ ≤ (w (x-y))^2 + (h y)^2
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (w (x-y) + h y)],
    by nlinarith [sq_nonneg (w (x-y) - h y)]⟩

def D (w f h : ℝ → ℝ) (x : ℝ) := ρ x * (conv w f x - conv w h x)^2

private theorem point_kernel {a b c d u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) :
    u * (a - c)^2 - 2 * (a - c) * (u*b - u*d) ≤
      2 * (v * (a - b) * (a - b) + v * (c - d) * (c - d)) := by
  have hv := hu.trans huv
  nlinarith only [mul_nonneg hu (sq_nonneg (b - d)),
    mul_le_mul_of_nonneg_right huv (sq_nonneg ((a-b)-(c-d))),
    mul_nonneg hv (sq_nonneg ((a-b)+(c-d)))]

theorem coerce_estimate {w f h : ℝ → ℝ} (hm : Measurable w) (hi : Integrable w volume)
    (hw : MemLp w 2 volume) (hk : ∀ s, 0 ≤ w s ∧ w s ≤ K s)
    (hf : MemLp f 2 volume) (hh : MemLp h 2 volume)
    (ef : Integrable (E f) ν) (eh : Integrable (E h) ν)
    (hd : Integrable (D w f h) volume) :
    ((∫ s, w s) - 1) * (∫ x, (ρ x * f x - ρ x * h x)^2) ≤
      2 * ((∫ z, E f z ∂ν) + (∫ z, E h z ∂ν)) + ∫ x, D w f h x := by
  have hi' : Integrable (fun x => (ρ x * f x - ρ x * h x)^2) volume :=
    ((weight_mem hf).sub (weight_mem hh)).integrable_sq
  have hj : Integrable (fun x => (∫ y, E f (x,y)) + (∫ y, E h (x,y))) volume :=
    ef.integral_prod_left.add eh.integral_prod_left
  rw [← integral_const_mul, integral_prod (E f) ef, integral_prod (E h) eh,
      ← integral_add ef.integral_prod_left eh.integral_prod_left,
      ← integral_const_mul,
      ← integral_add (hj.const_mul 2) hd]
  apply integral_mono_ae (hi'.const_mul _) (((ef.integral_prod_left.add
    eh.integral_prod_left).const_mul 2).add hd)
  filter_upwards [ef.prod_right_ae, eh.prod_right_ae] with x hfx hhx
  let g := f x - h x
  let q := conv w f x - conv w h x
  let L := ∫ s, w s
  let J := 2 * ((∫ y, E f (x,y)) + (∫ y, E h (x,y)))
  have hJ : 0 ≤ J := by
    have hp (u : ℝ → ℝ) : 0 ≤ (∫ y, E u (x,y)) :=
      integral_nonneg fun y => by
        unfold E; rw [mul_assoc]; exact mul_nonneg (K_nonneg _) (mul_self_nonneg _)
    exact mul_nonneg (by norm_num) (add_nonneg (hp _) (hp _))
  have hrow : L * g ^ 2 - 2 * g * q ≤ J := by
    have hf' : Integrable (fun y => w (x-y) * f y) volume := (row_mem hm hw x).integrable_mul hf
    have hh' : Integrable (fun y => w (x-y) * h y) volume := (row_mem hm hw x).integrable_mul hh
    have hsub : Integrable (fun y => w (x-y) * f y - w (x-y) * h y) volume := hf'.sub hh'
    unfold L q J conv
    rw [← integral_sub_left_eq_self w volume x, ← integral_mul_const,
      ← integral_sub hf' hh', ← integral_const_mul, ← integral_sub ((hi.comp_sub_left x).mul_const _)
        (hsub.const_mul _), ← integral_add hfx hhx, ← integral_const_mul]
    refine integral_mono (((hi.comp_sub_left x).mul_const _).sub (hsub.const_mul _))
      ((hfx.add hhx).const_mul 2) (fun y => ?_)
    exact point_kernel (a := f x) (b := f y) (c := h x) (d := h y)
      (hk (x-y)).1 (hk (x-y)).2
  have hb : (L - 1) * g^2 ≤ J + q^2 := by nlinarith [sq_nonneg (g-q)]
  have hp := ρ_pos x
  have hl := ρ_le x
  have h2 : (ρ x)^2 ≤ ρ x := by nlinarith
  change (L - 1) * (ρ x * f x - ρ x * h x)^2 ≤ J + ρ x * q^2
  rw [← mul_sub, mul_pow, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hb (sq_nonneg (ρ x))).trans (by
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left hJ (h2.trans hl))
      (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)))

theorem D_vanish {H : ℕ → ℝ → ℝ} {w : ℝ → ℝ} {B : ℝ}
    (hm : Measurable w) (hw : MemLp w 2 volume)
    (hH : ∀ n, MemLp (H n) 2 volume) (hB : ∀ n, (∫ x, (H n x)^2) ≤ B)
    (hweak : ∀ v : ℝ → ℝ, MemLp v 2 volume →
      ∃ L : ℝ, Tendsto (fun n => ∫ x, v x * H n x) atTop (𝓝 L)) :
    (∀ m n, Integrable (D w (H m) (H n)) volume) ∧
    Tendsto (fun p : ℕ × ℕ => ∫ x, D w (H p.1) (H p.2) x) atTop (𝓝 0) := by
  let M := (∫ s, (w s)^2) + B
  have hi := ρ_int.mul_const ((2 * M)^2)
  have hme (m n : ℕ) : AEStronglyMeasurable (D w (H m) (H n)) volume :=
    ρ_cont.aestronglyMeasurable.mul (((conv_meas hm (hH m)).sub (conv_meas hm (hH n))).pow 2)
  have hbd (m n : ℕ) (x : ℝ) : ‖D w (H m) (H n) x‖ ≤ ρ x * (2 * M)^2 := by
    have hb (i : ℕ) : |conv w (H i) x| ≤ M :=
      (conv_bound hm hw (hH i) x).trans (add_le_add_right (hB i) _)
    rw [D, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ρ_pos x).le (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (ρ_pos x).le
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact (abs_sub _ _).trans (by linarith [hb m, hb n])
  refine ⟨fun m n => hi.mono' (hme m n) (.of_forall (hbd m n)), ?_⟩
  have ht : Tendsto (fun p : ℕ × ℕ => ∫ x, D w (H p.1) (H p.2) x) atTop
      (𝓝 (∫ _x : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun p => hme p.1 p.2)
      (.of_forall fun p => .of_forall (hbd p.1 p.2)) hi (.of_forall fun x => ?_)
    obtain ⟨L, hL⟩ := hweak _ (row_mem hm hw x)
    have h1 : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_fst
    have h2 : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_snd
    have h := (((hL.comp h1).sub (hL.comp h2)).pow 2).const_mul (ρ x)
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    exact h
  simpa using ht

theorem weight_cauchy {H : ℕ → ℝ → ℝ} {B M : ℝ}
    (hH : ∀ n, MemLp (H n) 2 volume) (hB : ∀ n, (∫ x, (H n x)^2) ≤ B)
    (hE : ∀ n, Integrable (E (H n)) ν) (hM : ∀ n, (∫ z, E (H n) z ∂ν) ≤ M)
    (hweak : ∀ v : ℝ → ℝ, MemLp v 2 volume →
      ∃ L : ℝ, Tendsto (fun n => ∫ x, v x * H n x) atTop (𝓝 L)) :
    CauchySeq (fun n => (weight_mem (hH n)).toLp _) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let R := 1 + (4 * |M| + 1) / ε^2
  have hR : 1 < R := by unfold R; exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨w, hm, hi, hw, hk, hwR⟩ := truncate R (by linarith)
  obtain ⟨hd, ht⟩ := D_vanish hm hw hH hB hweak
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with p hp
  change (∫ x, D w (H p.1) (H p.2) x) < 1 at hp
  have h := coerce_estimate hm hi hw hk (hH p.1) (hH p.2) (hE p.1) (hE p.2) (hd p.1 p.2)
  rw [hwR] at h
  have hs : (R - 1) * ε^2 = 4 * |M| + 1 := by
    unfold R
    rw [add_sub_cancel_left, div_mul_cancel₀ _ (by positivity)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  rw [dist_eq_norm, ← MemLp.toLp_sub, l2sq]
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hR.le)
  rw [hs]
  exact h.trans_lt (by linarith [hM p.1, hM p.2, le_abs_self M])

private theorem local_weight {I : Set ℝ} (hI : MeasurableSet I) {R : ℝ}
    (hR : ∀ x ∈ I, |x| ≤ R) {f : ℝ → ℝ} (hf : MemLp (fun x => ρ x * f x) 2 volume) :
    MemLp (I.indicator f) 2 volume := by
  have hm : AEStronglyMeasurable f volume := by
    have he : f = (fun x => (ρ x * f x) / ρ x) := by
      funext x
      rw [mul_comm, mul_div_cancel_right₀ _ (ρ_pos x).ne']
    rw [he]
    exact (hf.aemeasurable.div ρ_cont.measurable.aemeasurable).aestronglyMeasurable
  refine (hf.const_mul (Real.exp R)).mono (hm.indicator hI) (.of_forall fun x => ?_)
  by_cases hi : x ∈ I
  · rw [indicator_of_mem hi, ← mul_assoc, norm_mul, Real.norm_eq_abs (Real.exp R * ρ x), abs_of_pos
      (mul_pos (Real.exp_pos _) (ρ_pos _))]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [ρ, ← Real.exp_add, Real.one_le_exp_iff]
    linarith [hR x hi]
  · rw [indicator_of_notMem hi, norm_zero]
    exact norm_nonneg _

private theorem local_restore {H : ℕ → ℝ → ℝ} {h : ℝ → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) {R : ℝ} (hR : ∀ x ∈ I, |x| ≤ R)
    (hH : ∀ n, MemLp (fun x => ρ x * H n x) 2 volume)
    (hh : MemLp (fun x => ρ x * h x) 2 volume)
    (ht : Tendsto (fun n => (hH n).toLp _) atTop (𝓝 (hh.toLp _))) :
    Tendsto (fun n => ∫ x in I, (H n x - h x)^2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x in I, (H n x)^2) atTop (𝓝 (∫ x in I, (h x)^2)) := by
  have hi (n : ℕ) := local_weight hI hR (hH n)
  have hj := local_weight hI hR hh
  have hb (n : ℕ) : dist ((hi n).toLp _) (hj.toLp _) ≤
      Real.exp R * dist ((hH n).toLp _) (hh.toLp _) := by
    rw [dist_eq_norm, dist_eq_norm, ← Real.norm_of_nonneg (Real.exp_pos R).le, ← norm_smul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub ((hi n).toLp _) (hj.toLp _), (hi n).coeFn_toLp,
      hj.coeFn_toLp, Lp.coeFn_smul (Real.exp R) ((hH n).toLp _ - hh.toLp _),
      Lp.coeFn_sub ((hH n).toLp _) (hh.toLp _), (hH n).coeFn_toLp, hh.coeFn_toLp]
      with x hx hy hz ht' ha hb hc
    rw [hx, ht', Pi.sub_apply, Pi.smul_apply, ha, Pi.sub_apply, hy, hz, hb, hc, smul_eq_mul]
    by_cases hx' : x ∈ I
    · rw [indicator_of_mem hx', indicator_of_mem hx', ← mul_sub, ← mul_assoc,
        norm_mul, Real.norm_eq_abs (Real.exp R * ρ x), abs_of_pos (mul_pos (Real.exp_pos _) (ρ_pos _))]
      refine le_mul_of_one_le_left (norm_nonneg _) ?_
      rw [ρ, ← Real.exp_add, Real.one_le_exp_iff]
      linarith [hR x hx']
    · rw [indicator_of_notMem hx', indicator_of_notMem hx', sub_self, norm_zero]
      exact norm_nonneg _
  have ht' : Tendsto (fun n => (hi n).toLp _) atTop (𝓝 (hj.toLp _)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hu := (tendsto_iff_dist_tendsto_zero.mp ht).const_mul (Real.exp R)
    rw [mul_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => dist_nonneg) hb
  have hs {f : ℝ → ℝ} (hf : MemLp (I.indicator f) 2 volume) :
      ‖hf.toLp _‖ ^ 2 = ∫ x in I, (f x)^2 := by
    rw [l2sq, ← integral_indicator hI]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ I <;> simp [hx]
  constructor
  · have hu := ((tendsto_iff_dist_tendsto_zero.mp ht').pow 2)
    rw [zero_pow (by decide : 2 ≠ 0)] at hu
    refine hu.congr' (.of_forall fun n => ?_)
    dsimp only
    rw [dist_eq_norm, ← MemLp.toLp_sub, l2sq, ← integral_indicator hI]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ I <;> simp [hx]
  · have hu := ht'.norm.pow 2
    rw [hs hj] at hu
    exact hu.congr' (.of_forall fun n => hs (hi n))

private theorem limit_bound {H : ℕ → ℝ → ℝ} {B : ℝ} {h : ℝ → ℝ}
    (hH : ∀ n, MemLp (H n) 2 volume) (hB : ∀ n, (∫ x, (H n x)^2) ≤ B)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => H n x) atTop (𝓝 (h x))) :
    MemLp h 2 volume ∧ (∫ x, (h x)^2) ≤ B := by
  have hB' := (integral_nonneg (fun x => sq_nonneg (H 0 x))).trans (hB 0)
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hH n).aestronglyMeasurable) ht
  have hb : (∫⁻ x, ENNReal.ofReal ((h x)^2)) ≤ ENNReal.ofReal B := by
    calc
      _ = (∫⁻ x, liminf (fun n => ENNReal.ofReal ((H n x)^2)) atTop) := by
        apply lintegral_congr_ae
        filter_upwards [ht] with x hx using (ENNReal.tendsto_ofReal (hx.pow 2)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal ((H n x)^2)) atTop :=
        lintegral_liminf_le' (fun n => (hH n).integrable_sq.aemeasurable.ennreal_ofReal)
      _ ≤ ENNReal.ofReal B := by
        refine liminf_le_of_frequently_le (Eventually.frequently (.of_forall fun n => ?_))
        change (∫⁻ x, ENNReal.ofReal ((H n x)^2)) ≤ _
        rw [← ofReal_integral_eq_lintegral_ofReal (hH n).integrable_sq
          (.of_forall fun _ => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hB n)
  have hp : 0 ≤ᵐ[volume] (fun x => (h x)^2) := .of_forall fun _ => sq_nonneg _
  have hi : Integrable (fun x => (h x)^2) volume :=
    ⟨hm.pow 2, (hasFiniteIntegral_iff_ofReal hp).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp] at hb
  exact ⟨(memLp_two_iff_integrable_sq hm).mpr hi, (ENNReal.ofReal_le_ofReal_iff hB').mp hb⟩

/-- Local compactness of the maximal Mellin kinetic form. One and the same
subsequence converges a.e. on the line and strongly on every bounded window.
The limit may lose mass at infinity. -/
theorem local_compactness {H : ℕ → ℝ → ℝ} {B M : ℝ}
    (hH : ∀ n, MemLp (H n) 2 volume) (hB : ∀ n, (∫ x, (H n x)^2) ≤ B)
    (hE : ∀ n, Integrable (E (H n)) ν) (hM : ∀ n, (∫ z, E (H n) z ∂ν) ≤ M) :
    ∃ (φ : ℕ → ℕ) (h : ℝ → ℝ), StrictMono φ ∧ MemLp h 2 volume ∧ (∫ x, (h x)^2) ≤ B ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => H (φ n) x) atTop (𝓝 (h x))) ∧
      ∀ I : Set ℝ, MeasurableSet I → ∀ R : ℝ, (∀ x ∈ I, |x| ≤ R) →
        Tendsto (fun n => ∫ x in I, (H (φ n) x - h x)^2) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ x in I, (H (φ n) x)^2) atTop (𝓝 (∫ x in I, (h x)^2)) := by
  obtain ⟨σ, hs, hw⟩ := weak_extract hH hB
  let A := fun n => H (σ n)
  have ha (n : ℕ) : MemLp (fun x => ρ x * A n x) 2 volume := weight_mem (hH (σ n))
  have hc : CauchySeq (fun n => (ha n).toLp _) :=
    weight_cauchy (H := A) (fun n => hH (σ n)) (fun n => hB (σ n))
      (fun n => hE (σ n)) (fun n => hM (σ n)) hw
  obtain ⟨u, ht⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨τ, htau, hae⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  let h := fun x => u x / ρ x
  have he : (fun x => ρ x * h x) = (u : ℝ → ℝ) := by
    funext x
    exact mul_div_cancel₀ _ (ρ_pos x).ne'
  have hi : MemLp (fun x => ρ x * h x) 2 volume := by rw [he]; exact Lp.memLp u
  have hu : hi.toLp _ = u := by
    apply Lp.ext
    exact hi.coeFn_toLp.trans (EventuallyEq.of_eq he)
  have hh : ∀ᵐ x ∂volume, Tendsto (fun n => H ((σ ∘ τ) n) x) atTop (𝓝 (h x)) := by
    have he' : ∀ᵐ x ∂volume, ∀ n, ((ha n).toLp _ : Y) x = ρ x * A n x :=
      ae_all_iff.mpr fun n => (ha n).coeFn_toLp
    filter_upwards [hae, he'] with x hx hxe
    refine (hx.div_const (ρ x)).congr' (.of_forall fun n => ?_)
    change ((ha (τ n)).toLp _ : Y) x / ρ x = A (τ n) x
    rw [hxe, mul_comm, mul_div_cancel_right₀ _ (ρ_pos x).ne']
  obtain ⟨hl, hlb⟩ := limit_bound (H := H ∘ (σ ∘ τ)) (fun n => hH _) (fun n => hB _) hh
  refine ⟨σ ∘ τ, h, hs.comp htau, hl, hlb, hh, ?_⟩
  intro I hI R hR
  apply local_restore (H := A ∘ τ) hI hR (fun n => ha (τ n)) hi
  rw [hu]
  exact ht.comp htau.tendsto_atTop
end TF086compact
namespace TF086c
private theorem oneSign_zero {w : ℝ → ℝ} (hw : Integrable w volume)
    (hz : (∫ t, w t) = 0) (hs : (∀ᵐ t ∂volume, 0 ≤ w t) ∨ (∀ᵐ t ∂volume, w t ≤ 0)) :
    w =ᵐ[volume] (fun _ => 0) := by
  rcases hs with hs | hs
  · exact (integral_eq_zero_iff_of_nonneg_ae hs hw).mp hz
  · have hw' : 0 ≤ᵐ[volume] fun t => -w t := hs.mono fun t ht => neg_nonneg.mpr ht
    have hz' : (∫ t, -w t) = 0 := by rw [integral_neg, hz, neg_zero]
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hw' hw.neg).mp hz'] with t ht
    exact neg_eq_zero.mp ht

/-- The two tangent moments exclude any continuous monotone ratio to a positive
    profile, with no need to evaluate the entropy moment explicitly. -/
theorem exclude_mono {A ψ h u : ℝ → ℝ} (hA : ∀ t, 0 < A t)
    (hψ : StrictAnti ψ) (hu : Continuous u) (hmono : Monotone u ∨ Antitone u)
    (he : ∀ᵐ t ∂volume, h t = A t * u t)
    (hi : Integrable (fun t => A t * h t) volume)
    (hj : Integrable (fun t => A t * ψ t * h t) volume)
    (h0 : (∫ t, A t * h t) = 0) (h1 : (∫ t, A t * ψ t * h t) = 0) :
    h =ᵐ[volume] (fun _ => 0) := by
  have aux (hs : (∀ t, 0 ≤ u t) ∨ (∀ t, u t ≤ 0)) :
      h =ᵐ[volume] (fun _ => 0) := by
    have hw : (fun t => A t * h t) =ᵐ[volume] (fun _ => 0) := by
      apply oneSign_zero hi h0
      rcases hs with hs | hs
      · left
        filter_upwards [he] with t ht
        rw [ht]
        exact mul_nonneg (hA t).le (mul_nonneg (hA t).le (hs t))
      · right
        filter_upwards [he] with t ht
        rw [ht]
        exact mul_nonpos_of_nonneg_of_nonpos (hA t).le
          (mul_nonpos_of_nonneg_of_nonpos (hA t).le (hs t))
    filter_upwards [hw] with t ht using (mul_eq_zero.mp ht).resolve_left (hA t).ne'
  by_cases hp : ∀ t, 0 ≤ u t
  · exact aux (.inl hp)
  by_cases hn : ∀ t, u t ≤ 0
  · exact aux (.inr hn)
  push Not at hp hn
  obtain ⟨x, hx⟩ := hp
  obtain ⟨y, hy⟩ := hn
  obtain ⟨r, hr⟩ := intermediate_value_univ x y hu (show 0 ∈ Icc (u x) (u y) from ⟨hx.le,hy.le⟩)
  let w := fun t => A t * ψ t * h t - ψ r * (A t * h t)
  have hwi : Integrable w volume := hj.sub (hi.const_mul (ψ r))
  have hw0 : (∫ t, w t) = 0 := by
    unfold w
    rw [integral_sub hj (hi.const_mul (ψ r)), integral_const_mul, h0, h1, mul_zero, sub_zero]
  have heq (t : ℝ) (ht : h t = A t * u t) :
      w t = (A t)^2 * ((ψ t - ψ r) * (u t - u r)) := by
    unfold w
    rw [ht, hr]
    ring
  have hw : w =ᵐ[volume] (fun _ => 0) := by
    apply oneSign_zero hwi hw0
    rcases hmono with hm | hm
    · right
      filter_upwards [he] with t ht
      rw [heq t ht]
      apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      rcases le_total t r with htr | hrt
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hψ.antitone htr))
          (sub_nonpos.mpr (hm htr))
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hψ.antitone hrt))
          (sub_nonneg.mpr (hm hrt))
    · left
      filter_upwards [he] with t ht
      rw [heq t ht]
      apply mul_nonneg (sq_nonneg _)
      rcases le_total t r with htr | hrt
      · exact mul_nonneg (sub_nonneg.mpr (hψ.antitone htr)) (sub_nonneg.mpr (hm htr))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hψ.antitone hrt))
          (sub_nonpos.mpr (hm hrt))
  filter_upwards [hw, he] with t ht he'
  change w t = 0 at ht
  rw [heq t he'] at ht
  rcases mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ (hA t).ne')) with hp | hp
  · have hetr := hψ.injective (sub_eq_zero.mp hp)
    rw [he', hetr, hr, mul_zero]
  · rw [he', sub_eq_zero.mp hp, hr, mul_zero]

/-- A constant times the centred conformal profile C/(R² + r²)^(3/2).
    The dilation direction is the last spherical coordinate times the profile,
    up to the harmless factor 3/2. -/
def logBubble (C R t : ℝ) := Real.log (C / (R ^ 2 + Real.exp (2 * t)) ^ (3 / 2 : ℝ))
def pole (R t : ℝ) := (R ^ 2 - Real.exp (2 * t)) / (R ^ 2 + Real.exp (2 * t))

theorem exclude_spherical {A h : ℝ → ℝ} {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hA : ∀ t, 0 < A t) (hA2 : MemLp A 2 volume)
    (hψ2 : MemLp (fun t => A t * (2 * logBubble C R t + 1)) 2 volume)
    (hh : MemLp h 2 volume) (a b : ℝ)
    (he : ∀ᵐ t ∂volume, h t = A t * (a + b * pole R t))
    (h0 : (∫ t, A t * h t) = 0)
    (h1 : (∫ t, A t * (2 * logBubble C R t + 1) * h t) = 0) :
    h =ᵐ[volume] (fun _ => 0) := by
  have hz : StrictAnti (pole R) := by
    intro s t hst
    have hl : Real.exp (2 * s) < Real.exp (2 * t) := Real.exp_lt_exp.mpr (by linarith)
    unfold pole
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_lt_mul_of_pos_left hl (sq_pos_of_pos hR)]
  have hψ : StrictAnti (fun t => 2 * logBubble C R t + 1) := by
    intro s t hst
    have hl : Real.exp (2 * s) < Real.exp (2 * t) := Real.exp_lt_exp.mpr (by linarith)
    apply add_lt_add_left
    apply mul_lt_mul_of_pos_left _ (by norm_num)
    apply Real.log_lt_log (by positivity)
    apply div_lt_div_of_pos_left hC (by positivity)
    exact Real.rpow_lt_rpow (by positivity) (by linarith) (by norm_num)
  refine exclude_mono hA hψ ?_ ?_ he (hA2.integrable_mul hh) (hψ2.integrable_mul hh) h0 h1
  · unfold pole
    fun_prop (disch := intros; positivity)
  · rcases le_total b 0 with hb | hb
    · left
      intro s t hst
      exact add_le_add_right (mul_le_mul_of_nonpos_left (hz.antitone hst) hb) a
    · right
      intro s t hst
      exact add_le_add_right (mul_le_mul_of_nonneg_left (hz.antitone hst) hb) a

private theorem perturb_sq {w v : ℝ → ℝ} (hw : MemLp w 2 volume)
    (hv : MemLp v 2 volume) (ε : ℝ) :
    (∫ t, (w t + ε * v t)^2) = (∫ t, (w t)^2) +
        (2 * ε) * (∫ t, v t * w t) + ε^2 * (∫ t, (v t)^2) := by
  have hi := hw.integrable_sq
  have hj : Integrable (fun t => (2 * ε) * (v t * w t)) volume :=
    (hv.integrable_mul hw).const_mul _
  have hk := hv.integrable_sq.const_mul (ε^2)
  have eq (t : ℝ) : (w t + ε * v t)^2 =
      (w t)^2 + (2 * ε) * (v t * w t) + ε^2 * (v t)^2 := by ring
  simp only [eq]
  have hij : Integrable (fun t => w t ^ 2 + (2 * ε) * (v t * w t)) volume := hi.add hj
  rw [integral_add hij hk, integral_add hi hj, integral_const_mul, integral_const_mul]

/-- Pass a tangent moment to an a.e. limit by Fatou on squared perturbations.
    The first factor has no norm loss; the second needs only an L² bound. -/
theorem pass_tangent {H V : ℕ → ℝ → ℝ} {h v : ℝ → ℝ} {C : ℝ}
    (hC : 0 < C) (hH : ∀ n, MemLp (H n) 2 volume) (hV : ∀ n, MemLp (V n) 2 volume)
    (hh : MemLp h 2 volume) (hv : MemLp v 2 volume)
    (hHt : ∀ᵐ t ∂volume, Tendsto (fun n => H n t) atTop (𝓝 (h t)))
    (hVt : ∀ᵐ t ∂volume, Tendsto (fun n => V n t) atTop (𝓝 (v t)))
    (hHn : ∀ n, (∫ t, (H n t)^2) ≤ ∫ t, (h t)^2)
    (hVn : ∀ n, (∫ t, (V n t)^2) ≤ C)
    (hm : ∀ n, (∫ t, V n t * H n t) = 0) : (∫ t, v t * h t) = 0 := by
  have hhn : 0 ≤ (∫ t, (h t)^2) := integral_nonneg fun _ => sq_nonneg _
  have hbound (ε : ℝ) : (∫ t, (h t + ε * v t)^2) ≤ (∫ t, (h t)^2) + ε^2 * C := by
    let W := fun (n : ℕ) (t : ℝ) => (H n t + ε * V n t)^2
    have hWi (n : ℕ) : Integrable (W n) volume :=
      ((hH n).add ((hV n).const_mul ε)).integrable_sq
    have hWe (n : ℕ) : (∫ t, W n t) ≤ (∫ t, (h t)^2) + ε^2 * C := by
      unfold W
      rw [perturb_sq (hH n) (hV n), hm n, mul_zero, add_zero]
      exact add_le_add (hHn n) (mul_le_mul_of_nonneg_left (hVn n) (sq_nonneg ε))
    have hi : Integrable (fun t => (h t + ε * v t)^2) volume :=
      (hh.add (hv.const_mul ε)).integrable_sq
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (∫ t, (h t)^2) + ε^2 * C)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
    calc
      _ = ∫⁻ t, liminf (fun n => ENNReal.ofReal (W n t)) atTop := by
        apply lintegral_congr_ae
        filter_upwards [hHt, hVt] with t ht vt
        exact (ENNReal.tendsto_ofReal ((ht.add (vt.const_mul ε)).pow 2)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ t, ENNReal.ofReal (W n t)) atTop :=
        lintegral_liminf_le' (fun n => (hWi n).aemeasurable.ennreal_ofReal)
      _ ≤ ENNReal.ofReal ((∫ t, (h t)^2) + ε^2 * C) := by
        refine liminf_le_of_frequently_le ?_
        apply Eventually.frequently
        refine Eventually.of_forall fun n => ?_
        change (∫⁻ t, ENNReal.ofReal (W n t)) ≤ _
        rw [← ofReal_integral_eq_lintegral_ofReal (hWi n)
          (Eventually.of_forall fun _ => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hWe n)
  let ε := (∫ t, v t * h t) / C
  have heq : (∫ t, v t * h t) = ε * C := (div_mul_cancel₀ _ hC.ne').symm
  have hl := hbound ε
  rw [perturb_sq hh hv, heq] at hl
  have hvn : 0 ≤ (∫ t, (v t)^2) := integral_nonneg fun _ => sq_nonneg _
  have hε : ε = 0 := by
    by_contra hn
    nlinarith [mul_nonneg (sq_nonneg ε) hvn, mul_pos (sq_pos_of_ne_zero hn) hC]
  rw [heq, hε, zero_mul]

/-- The sharp zero-penalty trial dominates the variance of any penalized maximizer. -/
theorem penalty_trial {M M₀ J J₀ τ : ℝ} (hτ : 0 < τ) (hsharp : J ≤ J₀)
    (hmax : J₀ - τ * M₀ / 2 ≤ J - τ * M / 2) : M ≤ M₀ := by
  apply le_of_mul_le_mul_left _ hτ
  linarith

def tangent (A ℓ : ℝ → ℝ) (t : ℝ) := A t * (2 * ℓ t + 1)

theorem tangent_memLp {A ℓ : ℝ → ℝ} (ha : MemLp A 2 volume)
    (haℓ : MemLp (fun t => A t * ℓ t) 2 volume) : MemLp (tangent A ℓ) 2 volume := by
  have heq : tangent A ℓ = (fun t => 2 * (A t * ℓ t)) + A := by
    funext t
    simp only [tangent, Pi.add_apply]
    ring
  rw [heq]
  exact (haℓ.const_mul 2).add ha

theorem tangent_sq {A ℓ : ℝ → ℝ} (ha : MemLp A 2 volume)
    (haℓ : MemLp (fun t => A t * ℓ t) 2 volume)
    (hn : (∫ t, (A t)^2) = 1) (he : (∫ t, (A t)^2 * ℓ t) = 0) :
    (∫ t, (tangent A ℓ t)^2) = 1 + 4 * (∫ t, (A t * ℓ t)^2) := by
  have heq (t : ℝ) : tangent A ℓ t = A t + 2 * (A t * ℓ t) := by unfold tangent; ring
  have hmul (t : ℝ) : A t * ℓ t * A t = A t ^ 2 * ℓ t := by ring
  simp only [heq]
  rw [perturb_sq ha haℓ]
  simp only [hmul, he, hn]
  ring

/-- The two tangent moments exclude an arbitrary finite-energy a.e. limit in the
    radial degree-zero and degree-one spherical subspace. There is no assumption
    of strong convergence or mass retention for the normalized zero modes H. -/
theorem exclude_limit {A L H : ℕ → ℝ → ℝ} {a h : ℝ → ℝ} {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R) (ha : ∀ t, 0 < a t)
    (hA : ∀ n, MemLp (A n) 2 volume)
    (hAL : ∀ n, MemLp (fun t => A n t * L n t) 2 volume)
    (hH : ∀ n, MemLp (H n) 2 volume)
    (ha2 : MemLp a 2 volume)
    (haL : MemLp (fun t => a t * logBubble C R t) 2 volume)
    (hh : MemLp h 2 volume)
    (hAt : ∀ᵐ t ∂volume, Tendsto (fun n => A n t) atTop (𝓝 (a t)))
    (hLt : ∀ᵐ t ∂volume, Tendsto (fun n => L n t) atTop (𝓝 (logBubble C R t)))
    (hHt : ∀ᵐ t ∂volume, Tendsto (fun n => H n t) atTop (𝓝 (h t)))
    (hAn : ∀ n, (∫ t, (A n t)^2) = 1)
    (hEn : ∀ n, (∫ t, (A n t)^2 * L n t) = 0)
    (han : (∫ t, (a t)^2) = 1) (hae : (∫ t, (a t)^2 * logBubble C R t) = 0)
    (hM : ∀ n, (∫ t, (A n t * L n t)^2) ≤ ∫ t, (a t * logBubble C R t)^2)
    (hHn : ∀ n, (∫ t, (H n t)^2) ≤ 1)
    (hm0 : ∀ n, (∫ t, A n t * H n t) = 0)
    (hm1 : ∀ n, (∫ t, A n t * (2 * L n t + 1) * H n t) = 0)
    (p q : ℝ) (hmode : ∀ᵐ t ∂volume, h t = a t * (p + q * pole R t)) :
    h =ᵐ[volume] (fun _ => 0) := by
  have aux {W : ℕ → ℝ → ℝ} {w : ℝ → ℝ}
      (hW : ∀ n, MemLp (W n) 2 volume) (hw : MemLp w 2 volume)
      (hWt : ∀ᵐ t ∂volume, Tendsto (fun n => W n t) atTop (𝓝 (w t)))
      (hWn : ∀ n, (∫ t, (W n t)^2) ≤ ∫ t, (w t)^2)
      (hm : ∀ n, (∫ t, W n t * H n t) = 0) : (∫ t, w t * h t) = 0 := by
    have hz := pass_tangent zero_lt_one hW hH hw hh hWt hHt hWn hHn (by
      intro n
      simpa only [mul_comm] using hm n)
    simpa only [mul_comm] using hz
  refine exclude_spherical hC hR ha ha2 (tangent_memLp ha2 haL) hh p q hmode ?_ ?_
  · exact aux hA ha2 hAt (fun n => by rw [han, hAn n]) hm0
  · refine aux (W := fun n => tangent (A n) (L n)) (w := tangent a (logBubble C R))
      (fun n => tangent_memLp (hA n) (hAL n)) (tangent_memLp ha2 haL) ?_ ?_ hm1
    · filter_upwards [hAt, hLt] with t ht lt
      exact ht.mul ((lt.const_mul 2).add_const 1)
    · intro n
      rw [tangent_sq (hA n) (hAL n) (hAn n) (hEn n), tangent_sq ha2 haL han hae]
      linarith [hM n]

private theorem positive_fatou {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {F : ℕ → Y → ℝ} {f : Y → ℝ} {M : ℝ}
    (hi : ∀ n, Integrable (F n) ν)
    (hp : ∀ n, ∀ᵐ y ∂ν, 0 ≤ F n y)
    (ht : ∀ᵐ y ∂ν, Tendsto (fun n => F n y) atTop (𝓝 (f y)))
    (hl : Tendsto (fun n => ∫ y, F n y ∂ν) atTop (𝓝 M)) :
    Integrable f ν ∧ (∫ y, f y ∂ν) ≤ M := by
  have hM := ge_of_tendsto hl (.of_forall fun n => integral_nonneg_of_ae (hp n))
  have hf : 0 ≤ᵐ[ν] f := by
    filter_upwards [ht, ae_all_iff.mpr hp] with y hy hy'
    exact ge_of_tendsto hy (.of_forall hy')
  have he : (∫⁻ y, ENNReal.ofReal (f y) ∂ν) ≤ ENNReal.ofReal M := by
    calc
      _ = ∫⁻ y, liminf (fun n => ENNReal.ofReal (F n y)) atTop ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [ht] with y hy using (ENNReal.tendsto_ofReal hy).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ y, ENNReal.ofReal (F n y) ∂ν) atTop :=
        lintegral_liminf_le' (fun n => (hi n).aemeasurable.ennreal_ofReal)
      _ = ENNReal.ofReal M := by
        apply Tendsto.liminf_eq
        refine (ENNReal.tendsto_ofReal hl).congr' (.of_forall fun n => ?_)
        exact ofReal_integral_eq_lintegral_ofReal (hi n) (hp n)
  have hfi : Integrable f ν :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable) ht,
      (hasFiniteIntegral_iff_ofReal hf).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hf] at he
  exact ⟨hfi, (ENNReal.ofReal_le_ofReal_iff hM).mp he⟩

def increments (k h : ℝ → ℝ) (z : ℝ × ℝ) :=
  k (z.1-z.2) * (h z.1-h z.2) * (h z.1-h z.2)

private theorem increment_limit {H : ℕ → ℝ → ℝ} {h : ℝ → ℝ}
    (k : ℝ → ℝ) (ht : ∀ᵐ t ∂volume, Tendsto (fun n => H n t) atTop (𝓝 (h t))) :
    ∀ᵐ z ∂(volume : Measure ℝ).prod volume,
      Tendsto (fun n => increments k (H n) z) atTop (𝓝 (increments k h z)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
    Measure.quasiMeasurePreserving_snd.ae ht] with z hz hz'
  exact ((hz.sub hz').const_mul _).mul (hz.sub hz')

/-- A localized loss-of-mass estimate. A potential uniformly bounded from below
    and at least one outside a fixed window suffices. No global strong convergence
    of the unit vectors is assumed. -/
theorem escape_bound {H V : ℕ → ℝ → ℝ} {h v k : ℝ → ℝ} {C : ℝ} {I : Set ℝ}
    (hk : ∀ r, 0 ≤ k r) (hC : 0 ≤ C) (hI : MeasurableSet I)
    (hH : ∀ n, MemLp (H n) 2 volume)
    (hN : ∀ n, (∫ t, (H n t)^2) = 1)
    (hJ : ∀ n, Integrable (increments k (H n)) ((volume : Measure ℝ).prod volume))
    (hV : ∀ n, Integrable (fun t => V n t * (H n t)^2) volume)
    (hT : ∀ n, (∫ z, increments k (H n) z ∂(volume : Measure ℝ).prod volume) +
      (∫ t, V n t * (H n t)^2) = 0)
    (hl : ∀ n, ∀ᵐ t ∂volume, 1 - C ≤ V n t ∧ (t ∉ I → 1 ≤ V n t))
    (hHt : ∀ᵐ t ∂volume, Tendsto (fun n => H n t) atTop (𝓝 (h t)))
    (hVt : ∀ᵐ t ∂volume, Tendsto (fun n => V n t) atTop (𝓝 (v t)))
    (hIt : Tendsto (fun n => ∫ t in I, (H n t)^2) atTop (𝓝 (∫ t in I, (h t)^2))) :
    MemLp h 2 volume ∧ (∫ t, (h t)^2) ≤ 1 ∧ ¬ h =ᵐ[volume] (fun _ => 0) ∧
    Integrable (increments k h) ((volume : Measure ℝ).prod volume) ∧
    Integrable (fun t => v t * (h t)^2) volume ∧
    (∫ z, increments k h z ∂(volume : Measure ℝ).prod volume) +
      (∫ t, v t * (h t)^2) ≤ (∫ t, (h t)^2) - 1 := by
  let ν : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let J := fun n => ∫ z, increments k (H n) z ∂ν
  let W := fun (p u : ℝ → ℝ) t =>
    p t * (u t)^2 - (u t)^2 + C * I.indicator (fun s => (u s)^2) t
  have hHi (n : ℕ) := (hH n).integrable_sq
  have hWi (n : ℕ) : Integrable (W (V n) (H n)) volume :=
    ((hV n).sub (hHi n)).add (((hHi n).indicator hI).const_mul _)
  have hWp (n : ℕ) : ∀ᵐ t ∂volume, 0 ≤ W (V n) (H n) t := by
    filter_upwards [hl n] with t ht
    unfold W
    by_cases hti : t ∈ I
    · rw [indicator_of_mem hti]
      nlinarith [mul_le_mul_of_nonneg_right ht.1 (sq_nonneg (H n t))]
    · rw [indicator_of_notMem hti]
      nlinarith [mul_le_mul_of_nonneg_right (ht.2 hti) (sq_nonneg (H n t))]
  have hWe (n : ℕ) : (∫ t, W (V n) (H n) t) =
      C * (∫ t in I, (H n t)^2) - 1 - J n := by
    have hi : Integrable (fun t => V n t * (H n t)^2 - (H n t)^2) volume :=
      (hV n).sub (hHi n)
    unfold W
    rw [integral_add hi (((hHi n).indicator hI).const_mul C),
      integral_sub (hV n) (hHi n), integral_const_mul, integral_indicator hI, hN n]
    unfold J ν
    linarith [hT n]
  have hJp (n : ℕ) (z : ℝ × ℝ) : 0 ≤ increments k (H n) z := by
    rw [increments, mul_assoc]
    exact mul_nonneg (hk _) (mul_self_nonneg _)
  have hJb (n : ℕ) : J n ∈ Icc 0 C := by
    refine ⟨integral_nonneg (hJp n), ?_⟩
    have hB : (∫ t in I, (H n t)^2) ≤ 1 :=
      (setIntegral_le_integral (hHi n) (.of_forall fun _ => sq_nonneg _)).trans (hN n).le
    have h0 := integral_nonneg_of_ae (hWp n)
    rw [hWe] at h0
    nlinarith [mul_le_mul_of_nonneg_left hB hC]
  obtain ⟨b, hb, φ, hφ, hJt⟩ := isCompact_Icc.tendsto_subseq hJb
  have hsub := hφ.tendsto_atTop
  have hWt : Tendsto (fun n => ∫ t, W (V (φ n)) (H (φ n)) t) atTop
      (𝓝 (C * (∫ t in I, (h t)^2) - 1 - b)) := by
    simp only [hWe]
    exact (((hIt.comp hsub).const_mul C).sub_const 1).sub hJt
  obtain ⟨hKi, hKe⟩ := positive_fatou (fun n => hJ (φ n))
    (fun n => .of_forall (hJp (φ n))) (f := increments k h)
    ((increment_limit k hHt).mono fun _ hz => hz.comp hsub) hJt
  obtain ⟨hwi, hwe⟩ := positive_fatou (fun n => hWi (φ n))
    (fun n => hWp (φ n)) (f := W v h) (by
      filter_upwards [hHt, hVt] with t ht vt
      have ht2 := (ht.comp hsub).pow 2
      have ht3 := ((vt.comp hsub).mul ht2).sub ht2
      unfold W
      by_cases hti : t ∈ I
      · simp only [indicator_of_mem hti]
        exact ht3.add (ht2.const_mul C)
      · simp only [indicator_of_notMem hti, mul_zero, add_zero]
        exact ht3) hWt
  obtain ⟨hhi, hhe⟩ := positive_fatou hHi
    (fun _ => .of_forall fun _ => sq_nonneg _) (f := fun t => (h t)^2)
    (hHt.mono fun _ ht => ht.pow 2) (M := 1) (by simp only [hN]; exact tendsto_const_nhds)
  have hh : MemLp h 2 volume := (memLp_two_iff_integrable_sq
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hH n).aestronglyMeasurable) hHt)).mpr hhi
  have hvi : Integrable (fun t => v t * (h t)^2) volume := by
    refine ((hwi.sub ((hhi.indicator hI).const_mul C)).add hhi).congr (.of_forall fun t => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, W]
    ring
  have hsi : Integrable (fun t => v t * (h t)^2 - (h t)^2) volume := hvi.sub hhi
  unfold W at hwe
  rw [integral_add hsi ((hhi.indicator hI).const_mul C), integral_sub hvi hhi,
    integral_const_mul, integral_indicator hI] at hwe
  have hfinal : (∫ z, increments k h z ∂ν) + (∫ t, v t * (h t)^2) ≤
      (∫ t, (h t)^2) - 1 := by unfold ν; linarith
  refine ⟨hh, hhe, ?_, hKi, hvi, hfinal⟩
  intro hz
  have h0 : (∫ t, (h t)^2) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with t ht
    simp [ht]
  have h0' : (∫ t, v t * (h t)^2) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with t ht
    simp [ht]
  have hpos : 0 ≤ (∫ z, increments k h z ∂ν) := by
    apply integral_nonneg
    intro z
    rw [increments, mul_assoc]
    exact mul_nonneg (hk _) (mul_self_nonneg _)
  linarith only [hpos, h0', h0, hfinal]
end TF086c
namespace TF086compact
/-- A normalized null sequence with uniformly confining lower bound has a
nonvanishing limit of nonpositive limiting energy. No prior kinetic bound,
weak convergence or compactness assumption is needed. -/
theorem extract_nonzero {H V : ℕ → ℝ → ℝ} {v : ℝ → ℝ} {C R : ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) (hR : ∀ x ∈ I, |x| ≤ R)
    (hH : ∀ n, MemLp (H n) 2 volume) (hN : ∀ n, (∫ t, (H n t)^2) = 1)
    (hJ : ∀ n, Integrable (E (H n)) ν)
    (hV : ∀ n, Integrable (fun t => V n t * (H n t)^2) volume)
    (hT : ∀ n, (∫ z, E (H n) z ∂ν) + (∫ t, V n t * (H n t)^2) = 0)
    (hl : ∀ n, ∀ᵐ t ∂volume, 1 - C ≤ V n t ∧ (t ∉ I → 1 ≤ V n t))
    (hVt : ∀ᵐ t ∂volume, Tendsto (fun n => V n t) atTop (𝓝 (v t))) :
    ∃ (φ : ℕ → ℕ) (h : ℝ → ℝ), StrictMono φ ∧ MemLp h 2 volume ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => H (φ n) x) atTop (𝓝 (h x))) ∧
      ¬ h =ᵐ[volume] (fun _ => 0) ∧ (∫ t, (h t)^2) ≤ 1 ∧
      Integrable (E h) ν ∧ Integrable (fun t => v t * (h t)^2) volume ∧
      (∫ z, E h z ∂ν) + (∫ t, v t * (h t)^2) ≤ (∫ t, (h t)^2) - 1 := by
  have hM (n : ℕ) : (∫ z, E (H n) z ∂ν) ≤ C - 1 := by
    have hb : (∫ t, (1-C) * (H n t)^2) ≤ (∫ t, V n t * (H n t)^2) := by
      apply integral_mono_ae ((hH n).integrable_sq.const_mul _) (hV n)
      filter_upwards [hl n] with t ht using mul_le_mul_of_nonneg_right ht.1 (sq_nonneg _)
    rw [integral_const_mul, hN] at hb
    linarith [hT n]
  obtain ⟨φ, h, hφ, hh, hb, ht, hloc⟩ :=
    local_compactness hH (fun n => (hN n).le) hJ hM
  obtain ⟨_, _, hn, hi, hj, he⟩ := TF086c.escape_bound (H := H ∘ φ) (V := V ∘ φ)
    (v := v) K_nonneg (abs_nonneg C) hI
    (fun n => hH _) (fun n => hN _) (fun n => hJ _) (fun n => hV _) (fun n => hT _)
    (fun n => (hl (φ n)).mono fun x hx =>
      ⟨(sub_le_sub_left (le_abs_self C) 1).trans hx.1, hx.2⟩) ht
    (hVt.mono fun x hx => hx.comp hφ.tendsto_atTop) (hloc I hI R hR).2
  exact ⟨φ, h, hφ, hh, ht, hn, hb, hi, hj, he⟩

/-- On a unit interval a pointwise lower bound is also a lower bound for
the integral of a nonnegative function on the whole line. -/
theorem unit_lower {f : ℝ → ℝ} (hf : Integrable f volume) (hn : ∀ x, 0 ≤ f x)
    {t b : ℝ} (hl : ∀ x ∈ Icc (t-1) t, b ≤ f x) : b ≤ ∫ x, f x := by
  calc
    _ = ∫ _x in Icc (t-1) t, b := by
      rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul, sub_sub_cancel,
          max_eq_left zero_le_one, one_mul]
    _ ≤ ∫ x in Icc (t-1) t, f x := by
      apply integral_mono_ae (integrableOn_const (s := Icc (t-1) t)
        (by exact measure_Icc_lt_top.ne)) hf.integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hl x hx
    _ ≤ ∫ x, f x := setIntegral_le_integral hf (.of_forall hn)

theorem log_upper {A L : ℝ → ℝ} {c : ℝ}
    (hA : ∀ t, A t = Real.exp (c + 3/2*t + L t))
    (hm : Antitone L) (hi : Integrable (fun t => (A t)^2) volume)
    (hb : (∫ t, (A t)^2) ≤ 1) (t : ℝ) : c + 3/2*t + L t ≤ 3/2 := by
  have hu : Real.exp (c + 3/2*t + L t - 3/2) ^ 2 ≤ 1 := by
    refine (unit_lower hi (fun _ => sq_nonneg _) (t := t) ?_).trans hb
    intro s hs
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    rw [hA, Real.exp_le_exp]
    linarith [hm hs.2, hs.1]
  have he : Real.exp (c + 3/2*t + L t - 3/2) ≤ 1 := by
    nlinarith
  exact sub_nonpos.mp (Real.exp_le_one_iff.mp he)

/-- A uniform log-square moment and nonincreasing log-profile force
uniform decay of the transported density, simultaneously at both ends. -/
theorem log_tail (c M D : ℝ) : ∃ R : ℝ, 0 ≤ R ∧
    ∀ A L : ℝ → ℝ, (∀ t, A t = Real.exp (c + 3/2*t + L t)) →
      Antitone L → Integrable (fun t => (A t)^2) volume → (∫ t, (A t)^2) ≤ 1 →
      Integrable (fun t => (A t * L t)^2) volume → (∫ t, (A t * L t)^2) ≤ M →
      ∀ t, R < |t| → c + 3/2*t + L t ≤ D := by
  let N := (|M| + 1) / Real.exp (D - 3/2)
  have hNp : 0 < N := by unfold N; positivity
  let R := 3 + |c| + |D| + N
  refine ⟨R, by unfold R; positivity, ?_⟩
  intro A L hA hm hi hb hj hM t ht
  by_contra! he
  have hlow (s : ℝ) (hs : s ∈ Icc (t-1) t) : D - 3/2 ≤ c + 3/2*s + L s := by
    linarith [hm hs.2, hs.1]
  have hmid : ∃ s ∈ Icc (t-1) t, |L s| ≤ N := by
    by_contra! hbig
    have hh : (|M| + 1)^2 ≤ M := by
      refine (unit_lower hj (fun _ => sq_nonneg _) (t := t) ?_).trans hM
      intro s hs
      rw [← sq_abs (A s * L s), abs_mul, hA, abs_of_pos (Real.exp_pos _)]
      apply pow_le_pow_left₀ (by positivity)
      have h1 : |M| + 1 ≤ Real.exp (D - 3/2) * |L s| := by
        rw [mul_comm]
        exact (div_le_iff₀ (Real.exp_pos _)).mp (hbig s hs).le
      exact h1.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (hlow s hs)) (abs_nonneg _))
    nlinarith [le_abs_self M, abs_nonneg M]
  obtain ⟨s, hs, hsl⟩ := hmid
  have hupper := log_upper hA hm hi hb s
  have hlower := hlow s hs
  apply ht.not_ge
  unfold R
  rcases abs_le.mp hsl with ⟨hs1, hs2⟩
  apply abs_le.mpr
  constructor <;> linarith [hs.1, hs.2, neg_le_abs c, le_abs_self c, neg_le_abs D,
    abs_nonneg c, abs_nonneg D]

def pot (cM F τ : ℝ) (L : ℝ → ℝ) (t : ℝ) :=
  cM - 2*t + 2*(F - (2/3)*(L t + 1) + (τ/2)*((L t)^2 + 3*L t + 1))

theorem confine (c cM F₀ M : ℝ) : ∃ C R : ℝ, 0 ≤ R ∧
    ∀ (A L : ℝ → ℝ) (F τ : ℝ), (∀ t, A t = Real.exp (c + 3/2*t + L t)) →
      Antitone L → Integrable (fun t => (A t)^2) volume → (∫ t, (A t)^2) ≤ 1 →
      Integrable (fun t => (A t * L t)^2) volume → (∫ t, (A t * L t)^2) ≤ M →
      F₀ ≤ F → 0 ≤ τ → τ ≤ 1 →
      ∀ t, 1 - C ≤ pot cM F τ L t ∧ (t ∉ Icc (-R) R → 1 ≤ pot cM F τ L t) := by
  let b := cM + 2 * F₀ - 4/3 + (4/3)*c - 5/4
  obtain ⟨R, hR, ht⟩ := log_tail c M ((3/4)*(b-1))
  refine ⟨3-b, R, hR, ?_⟩
  intro A L F τ hA hm hi hb hj hM hF hτ hτ1 t
  have hl : b - (4/3)*(c + 3/2*t + L t) ≤ pot cM F τ L t := by
    unfold b pot
    nlinarith [mul_nonneg hτ (sq_nonneg (L t + 3/2))]
  constructor
  · linarith [log_upper hA hm hi hb t]
  · intro h
    have hs : R < |t| := lt_of_not_ge (fun h' => h (abs_le.mp h'))
    linarith [ht A L hA hm hi hb hj hM t hs]

/-- Match the exact transported radial definitions of the frozen statement.
Strict positivity on positive radii is an explicit input: the real logarithm at zero equals zero. -/
theorem transport_log {σ : ℝ} (hσ : 0 < σ) {fr : ℝ → ℝ}
    (hf : ∀ r : ℝ, 0 < r → 0 < fr r) (hm : AntitoneOn fr (Ioi 0)) :
    let L := fun t : ℝ => Real.log (fr (Real.exp t))
    let A := fun t : ℝ => Real.sqrt σ * Real.exp ((3/2)*t) * fr (Real.exp t)
    (∀ t, A t = Real.exp (Real.log (Real.sqrt σ) + 3/2*t + L t)) ∧ Antitone L := by
  dsimp only
  constructor
  · intro t
    rw [Real.exp_add, Real.exp_add, Real.exp_log (Real.sqrt_pos_of_pos hσ),
      Real.exp_log (hf _ (Real.exp_pos _))]
  · intro x y hxy
    exact Real.log_le_log (hf _ (Real.exp_pos _))
      (hm (mem_Ioi.mpr (Real.exp_pos _)) (mem_Ioi.mpr (Real.exp_pos _))
        (Real.exp_le_exp.mpr hxy))

theorem pot_limit {L : ℕ → ℝ → ℝ} {ℓ : ℝ → ℝ} {F τ : ℕ → ℝ} {f cM : ℝ}
    (hf : Tendsto F atTop (𝓝 f)) (hτ : Tendsto τ atTop (𝓝 0))
    (hL : ∀ᵐ x ∂volume, Tendsto (fun n => L n x) atTop (𝓝 (ℓ x))) :
    ∀ᵐ x ∂volume, Tendsto (fun n => pot cM (F n) (τ n) (L n) x) atTop
      (𝓝 (pot cM f 0 ℓ x)) := by
  filter_upwards [hL] with x hx
  unfold pot
  exact (((hf.sub ((hx.add_const 1).const_mul (2/3))).add
    ((hτ.div_const 2).mul (((hx.pow 2).add (hx.const_mul 3)).add_const 1))).const_mul 2).const_add _

open TF086c in
/-- Sequence-level obstruction at a zero-penalty sharp profile. The only
profile-convergence input is a.e. convergence of its logarithm; no assumption
on the convergence of the normalized null vectors is used. -/
theorem obstruction {A L H : ℕ → ℝ → ℝ} {a ℓ : ℝ → ℝ}
    {F J τ : ℕ → ℝ} {c cM J₀ : ℝ}
    (hτ : ∀ n, 0 < τ n ∧ τ n ≤ 1) (ht : Tendsto τ atTop (𝓝 0))
    (hA : ∀ n, MemLp (A n) 2 volume)
    (hAL : ∀ n, MemLp (fun t => A n t * L n t) 2 volume)
    (ha : MemLp a 2 volume) (haL : MemLp (fun t => a t * ℓ t) 2 volume)
    (hAe : ∀ n t, A n t = Real.exp (c + 3/2*t + L n t))
    (hae : ∀ t, a t = Real.exp (c + 3/2*t + ℓ t))
    (hLm : ∀ n, Antitone (L n))
    (hLt : ∀ᵐ t ∂volume, Tendsto (fun n => L n t) atTop (𝓝 (ℓ t)))
    (hAn : ∀ n, (∫ t, (A n t)^2) = 1)
    (hEn : ∀ n, (∫ t, (A n t)^2 * L n t) = 0)
    (han : (∫ t, (a t)^2) = 1) (hen : (∫ t, (a t)^2 * ℓ t) = 0)
    (hF : ∀ n, F n = J n - τ n * (∫ t, (A n t * L n t)^2) / 2)
    (hsharp : ∀ n, J n ≤ J₀)
    (hmax : ∀ n, J₀ - τ n * (∫ t, (a t * ℓ t)^2) / 2 ≤ F n)
    (hH : ∀ n, MemLp (H n) 2 volume)
    (hN : ∀ n, (∫ t, (H n t)^2) = 1)
    (hK : ∀ n, Integrable (E (H n)) ν)
    (hV : ∀ n, Integrable (fun t => pot cM (F n) (τ n) (L n) t * (H n t)^2) volume)
    (hT : ∀ n, (∫ z, E (H n) z ∂ν) +
      (∫ t, pot cM (F n) (τ n) (L n) t * (H n t)^2) = 0)
    (hm0 : ∀ n, (∫ t, A n t * H n t) = 0)
    (hm1 : ∀ n, (∫ t, A n t * (2 * L n t + 1) * H n t) = 0) :
    ∃ h : ℝ → ℝ, MemLp h 2 volume ∧ ¬ h =ᵐ[volume] (fun _ => 0) ∧
      Integrable (E h) ν ∧ Integrable (fun t => pot cM J₀ 0 ℓ t * (h t)^2) volume ∧
      (∫ z, E h z ∂ν) + (∫ t, pot cM J₀ 0 ℓ t * (h t)^2) ≤ 0 ∧
      (∫ t, a t * h t) = 0 ∧ (∫ t, a t * (2 * ℓ t + 1) * h t) = 0 := by
  let M := ∫ t, (a t * ℓ t)^2
  have hM : 0 ≤ M := integral_nonneg (fun _ => sq_nonneg _)
  have hMn (n : ℕ) : (∫ t, (A n t * L n t)^2) ≤ M :=
    penalty_trial (hτ n).1 (hsharp n) ((hmax n).trans_eq (hF n))
  have hf (n : ℕ) : J₀ - M / 2 ≤ F n := by
    refine le_trans ?_ (hmax n)
    change J₀ - M / 2 ≤ J₀ - τ n * M / 2
    linarith [mul_le_of_le_one_left hM (hτ n).2]
  have hft : Tendsto F atTop (𝓝 J₀) := by
    have h0 := ((ht.mul_const M).div_const 2).const_sub J₀
    rw [zero_mul, zero_div, sub_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds hmax ?_
    intro n
    change F n ≤ J₀
    rw [hF n]
    exact (sub_le_self _ (div_nonneg (mul_nonneg (hτ n).1.le
      (integral_nonneg fun _ => sq_nonneg _)) (by norm_num))).trans (hsharp n)
  obtain ⟨C, R, _, hb⟩ := confine c cM (J₀ - M / 2) M
  obtain ⟨φ, h, hφ, hh, hHt, hn, h1, hi, hj, he⟩ := extract_nonzero
    (C := C) (R := R) (I := Icc (-R) R) measurableSet_Icc (fun _ hx => abs_le.mpr hx)
    hH hN hK hV hT (fun n => .of_forall (hb _ _ _ _ (hAe n) (hLm n)
      (hA n).integrable_sq (hAn n).le (hAL n).integrable_sq (hMn n)
      (hf n) (hτ n).1.le (hτ n).2)) (pot_limit hft ht hLt)
  have hAt : ∀ᵐ t ∂volume, Tendsto (fun n => A n t) atTop (𝓝 (a t)) := by
    filter_upwards [hLt] with t ht'
    simp only [hAe, hae]
    exact (ht'.const_add _).rexp
  have aux {W : ℕ → ℝ → ℝ} {w : ℝ → ℝ}
      (hW : ∀ n, MemLp (W n) 2 volume) (hw : MemLp w 2 volume)
      (hWt : ∀ᵐ t ∂volume, Tendsto (fun n => W n t) atTop (𝓝 (w t)))
      (hWn : ∀ n, (∫ t, (W n t)^2) ≤ ∫ t, (w t)^2)
      (hm : ∀ n, (∫ t, W n t * H n t) = 0) : (∫ t, w t * h t) = 0 := by
    have hz := pass_tangent (H := W ∘ φ) (V := H ∘ φ) zero_lt_one
      (fun n => hW _) (fun n => hH _) hw hh
      (hWt.mono fun _ hw' => hw'.comp hφ.tendsto_atTop) hHt
      (fun n => hWn _) (fun n => (hN _).le) (by
        intro n
        simpa only [Function.comp_apply, mul_comm] using hm (φ n))
    simpa only [mul_comm] using hz
  refine ⟨h, hh, hn, hi, hj, he.trans (sub_nonpos.mpr h1), ?_, ?_⟩
  · exact aux hA ha hAt (fun n => by rw [han, hAn n]) hm0
  · refine aux (W := fun n => tangent (A n) (L n)) (w := tangent a ℓ)
      (fun n => tangent_memLp (hA n) (hAL n)) (tangent_memLp ha haL) ?_ ?_ hm1
    · filter_upwards [hAt, hLt] with t ht' lt
      exact ht'.mul ((lt.const_mul 2).add_const 1)
    · intro n
      rw [tangent_sq (hA n) (hAL n) (hAn n) (hEn n), tangent_sq ha haL han hen]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (hMn n) (by norm_num : (0:ℝ) ≤ 4)) _
end TF086compact
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF086compact
abbrev X3 := EuclideanSpace ℝ (Fin 3)
def ampl (fr : ℝ → ℝ) (t : ℝ) := Real.sqrt (4 * Real.pi) * Real.exp (3/2*t) * fr (Real.exp t)
def logs (fr : ℝ → ℝ) (t : ℝ) := Real.log (fr (Real.exp t))

theorem polar3 (u : ℝ → ℝ) :
    ((∫ x : X3, u ‖x‖) = ∫ t, (4 * Real.pi) * (Real.exp t)^3 * u (Real.exp t)) ∧
    (Integrable (fun x : X3 => u ‖x‖) volume →
      Integrable (fun t => (4 * Real.pi) * (Real.exp t)^3 * u (Real.exp t)) volume) := by
  have hv : volume.real (ball (0 : X3) 1) = Real.pi * 4 / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three,
       ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  have hdim : Module.finrank ℝ X3 = 3 := by simp [X3]
  let G := fun r : ℝ => r^2 * u r
  have he : (fun t => (4 * Real.pi) * (Real.exp t)^3 * u (Real.exp t)) =
      (fun t => 4 * Real.pi * (Real.exp t • G (Real.exp t))) := by
    funext t
    simp only [G, smul_eq_mul]
    ring
  constructor
  · rw [he, integral_const_mul, integral_comp_exp, integral_fun_norm_addHaar volume u, hdim, hv]
    simp only [G, show (3:ℕ) - 1 = 2 by decide, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  · intro hi
    rw [integrable_fun_norm_addHaar volume, hdim] at hi
    rw [he]
    exact ((integrable_comp_exp G).mpr hi).const_mul _

theorem ampl_sq (fr : ℝ → ℝ) (t : ℝ) :
    (ampl fr t)^2 = (4 * Real.pi) * (Real.exp t)^3 * (fr (Real.exp t))^2 := by
  unfold ampl
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  rw [show (↑(2:ℕ):ℝ) * (3/2*t) = ↑(3:ℕ) * t by norm_num; ring]

theorem transport_integral {f : X3 → ℝ} {fr : ℝ → ℝ}
    (hr : ∀ᵐ x ∂volume, f x = fr ‖x‖) (W : ℝ → ℝ) :
    ((∫ t, (ampl fr t)^2 * W (fr (Real.exp t))) = ∫ x, (f x)^2 * W (f x)) ∧
    (Integrable (fun x => (f x)^2 * W (f x)) volume →
      Integrable (fun t => (ampl fr t)^2 * W (fr (Real.exp t))) volume) := by
  let u := fun r : ℝ => (fr r)^2 * W (fr r)
  have he : (fun x => (f x)^2 * W (f x)) =ᵐ[volume] (fun x => u ‖x‖) := by
    filter_upwards [hr] with x hx
    simp only [hx, u]
  have hh : (fun t => (ampl fr t)^2 * W (fr (Real.exp t))) =
      (fun t => (4 * Real.pi) * (Real.exp t)^3 * u (Real.exp t)) := by
    funext t
    rw [ampl_sq]
    unfold u
    ring
  obtain ⟨h1, h2⟩ := polar3 u
  constructor
  · exact (congrArg (fun g : ℝ → ℝ => ∫ t, g t) hh).trans
      (h1.symm.trans (integral_congr_ae he).symm)
  · rw [hh, integrable_congr he]
    exact h2

theorem transport_moments {f : X3 → ℝ} {fr : ℝ → ℝ}
    (hr : ∀ᵐ x ∂volume, f x = fr ‖x‖) (hm : AntitoneOn fr (Ioi 0))
    (hf : MemLp f 2 volume) (hB : (∫ x, (f x)^2) = 1)
    (hE : (∫ x, (f x)^2 * Real.log (f x)) = 0)
    (hM : Integrable (fun x => (f x)^2 * (Real.log (f x))^2) volume) :
    MemLp (ampl fr) 2 volume ∧ MemLp (fun t => ampl fr t * logs fr t) 2 volume ∧
      (∫ t, (ampl fr t)^2) = 1 ∧ (∫ t, (ampl fr t)^2 * logs fr t) = 0 ∧
      (∫ t, (ampl fr t * logs fr t)^2) = ∫ x, (f x)^2 * (Real.log (f x))^2 := by
  have hanti : Antitone (fun t => fr (Real.exp t)) :=
    fun _ _ h => hm (mem_Ioi.mpr (Real.exp_pos _)) (mem_Ioi.mpr (Real.exp_pos _))
      (Real.exp_le_exp.mpr h)
  have hme := hanti.measurable
  have ha : Measurable (ampl fr) := by
    unfold ampl
    have h1 : Measurable (fun t : ℝ => Real.sqrt (4 * Real.pi) * Real.exp (3/2*t)) := by fun_prop
    exact h1.mul hme
  have hl : Measurable (logs fr) := hme.log
  obtain ⟨hb, hbi⟩ := transport_integral hr (fun _ => 1)
  simp only [mul_one] at hb hbi
  obtain ⟨hmm, hmi⟩ := transport_integral hr (fun y => (Real.log y)^2)
  refine ⟨(memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr (hbi hf.integrable_sq),
    (memLp_two_iff_integrable_sq (ha.mul hl).aestronglyMeasurable).mpr ?_, hb.trans hB,
    (transport_integral hr Real.log).1.trans hE, ?_⟩
  · simpa only [Pi.mul_apply, mul_pow, logs] using hmi hM
  · simpa only [Pi.mul_apply, mul_pow, logs] using hmm
end TF086compact
end
end

end Tf086LocalProof
