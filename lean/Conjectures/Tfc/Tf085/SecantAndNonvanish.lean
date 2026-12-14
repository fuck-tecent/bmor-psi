import Conjectures.Tfc.Tf042
import Conjectures.Tfc.Tf082SmoothTests.Maximizer

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

noncomputable section

namespace TF085

/-! ### Section 1: Espace closure and bilinear form for J -/

private def Jbilin (κ : ℝ) (u h : TF082.X → ℝ) : ℝ :=
  κ * (∫ x, u x * h x) -
    (∫ z, TF086transfer.near u h z ∂TF086transfer.μ) / (2 * TF082.σ) +
    (∫ z, TF086transfer.far u h z ∂TF086transfer.μ) / TF082.σ

private lemma sigma_pos : 0 < TF082.σ := by
  unfold TF082.σ
  positivity

private lemma espace_const_mul {u : TF082.X → ℝ} (hu : TF086transfer.Espace u) (c : ℝ) :
    TF086transfer.Espace (fun x => c * u x) := by
  refine ⟨hu.1.const_mul c, ?_, ?_⟩
  · refine (hu.2.1.const_mul (c ^ 2)).congr (.of_forall fun z => ?_)
    by_cases hlt : ‖z.1 - z.2‖ < 1 <;> simp only [TF086transfer.near, hlt, ite_true, ite_false] <;> ring
  · refine (hu.2.2.const_mul (c ^ 2)).congr (.of_forall fun x => ?_)
    ring

private lemma espace_sub {u w : TF082.X → ℝ}
    (hu : TF086transfer.Espace u) (hw : TF086transfer.Espace w) :
    TF086transfer.Espace (fun x => u x - w x) := by
  have h := TF086transfer.step_space hu hw (-1)
  have heq : TF086transfer.step u w (-1) = fun x => u x - w x := by
    funext x
    simp [TF086transfer.step, sub_eq_add_neg]
  rwa [heq] at h

private lemma espace_add {u w : TF082.X → ℝ}
    (hu : TF086transfer.Espace u) (hw : TF086transfer.Espace w) :
    TF086transfer.Espace (fun x => u x + w x) := by
  have h := TF086transfer.step_space hu hw 1
  have heq : TF086transfer.step u w 1 = fun x => u x + w x := by
    funext x
    simp [TF086transfer.step]
  rwa [heq] at h

private lemma near_abs_le (u : TF082.X → ℝ) (z : TF082.X × TF082.X) :
    TF086transfer.near (fun x => |u x|) (fun x => |u x|) z ≤ TF086transfer.near u u z := by
  unfold TF086transfer.near
  split
  · apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← sq, ← sq, sq_le_sq]
    exact abs_abs_sub_abs_le_abs_sub (u z.1) (u z.2)
  · exact le_rfl

private lemma espace_abs {u : TF082.X → ℝ} (hu : TF086transfer.Espace u) :
    TF086transfer.Espace (fun x => |u x|) := by
  have hm : MemLp (fun x => |u x|) 2 volume := hu.1.abs
  refine ⟨hm, ?_, ?_⟩
  · refine hu.2.1.mono'
      (TF086transfer.near_meas hm.aestronglyMeasurable hm.aestronglyMeasurable)
      (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (TF086transfer.near_nn _ z)]
    exact near_abs_le u z
  · refine hu.2.2.congr (.of_forall fun x => ?_)
    dsimp only
    rw [sq_abs]

private lemma Jbilin_diag {κ : ℝ} {u : TF082.X → ℝ} (hu : TF086transfer.Espace u) :
    Jbilin κ u u = TF082.J κ u := by
  rw [← TF086transfer.J_eq hu]
  rfl

private lemma near_symm_integral (u h : TF082.X → ℝ) :
    (∫ z, TF086transfer.near h u z ∂TF086transfer.μ) =
      ∫ z, TF086transfer.near u h z ∂TF086transfer.μ := by
  refine integral_congr_ae (.of_forall fun z => ?_)
  unfold TF086transfer.near
  split <;> ring

private lemma far_symm_integral (u h : TF082.X → ℝ) :
    (∫ z, TF086transfer.far h u z ∂TF086transfer.μ) =
      ∫ z, TF086transfer.far u h z ∂TF086transfer.μ := by
  have hswap : ∀ z : TF082.X × TF082.X,
      TF086transfer.far h u z = TF086transfer.far u h z.swap := by
    intro z
    simp only [TF086transfer.far, Prod.fst_swap, Prod.snd_swap, norm_sub_rev z.2 z.1, mul_comm]
  simp_rw [hswap]
  exact integral_prod_swap _

private lemma Jbilin_eq_polar {κ : ℝ} {u h : TF082.X → ℝ}
    (hu : TF086transfer.Espace u) (hh : TF086transfer.Espace h) :
    (TF082.J κ (fun x => u x + h x) - TF082.J κ (fun x => u x - h x)) / 4 = Jbilin κ u h := by
  have hplus : TF086transfer.step u h 1 = fun x => u x + h x := by
    funext x; simp [TF086transfer.step]
  have hminus : TF086transfer.step u h (-1) = fun x => u x - h x := by
    funext x; simp [TF086transfer.step, sub_eq_add_neg]
  have hp := TF086transfer.J_eq (TF086transfer.step_space hu hh 1) κ
  have hm := TF086transfer.J_eq (TF086transfer.step_space hu hh (-1)) κ
  have ha (v : TF082.X → ℝ) : (∫ x, v x * v x) = TF082.A v := by simp [TF082.A, sq]
  have h1 : TF082.J κ (fun x => u x + h x) =
      κ * (TF082.A u + 1 * (2 * ∫ x, u x * h x) + 1 ^ 2 * TF082.A h) -
        ((∫ z, TF086transfer.near u u z ∂TF086transfer.μ) +
          1 * ((∫ z, TF086transfer.near u h z ∂TF086transfer.μ) +
            (∫ z, TF086transfer.near h u z ∂TF086transfer.μ)) +
          1 ^ 2 * (∫ z, TF086transfer.near h h z ∂TF086transfer.μ)) / (2 * TF082.σ) +
        ((∫ z, TF086transfer.far u u z ∂TF086transfer.μ) +
          1 * ((∫ z, TF086transfer.far u h z ∂TF086transfer.μ) +
            (∫ z, TF086transfer.far h u z ∂TF086transfer.μ)) +
          1 ^ 2 * (∫ z, TF086transfer.far h h z ∂TF086transfer.μ)) / TF082.σ := by
    rw [← hplus, ← hp]
    simp only [TF086transfer.J, ha, (TF086transfer.expand_near hu hh 1).2,
      TF086transfer.expand_area hu hh 1, TF086transfer.expand_far hu hh 1]
  have h2 : TF082.J κ (fun x => u x - h x) =
      κ * (TF082.A u + (-1) * (2 * ∫ x, u x * h x) + (-1) ^ 2 * TF082.A h) -
        ((∫ z, TF086transfer.near u u z ∂TF086transfer.μ) +
          (-1) * ((∫ z, TF086transfer.near u h z ∂TF086transfer.μ) +
            (∫ z, TF086transfer.near h u z ∂TF086transfer.μ)) +
          (-1) ^ 2 * (∫ z, TF086transfer.near h h z ∂TF086transfer.μ)) / (2 * TF082.σ) +
        ((∫ z, TF086transfer.far u u z ∂TF086transfer.μ) +
          (-1) * ((∫ z, TF086transfer.far u h z ∂TF086transfer.μ) +
            (∫ z, TF086transfer.far h u z ∂TF086transfer.μ)) +
          (-1) ^ 2 * (∫ z, TF086transfer.far h h z ∂TF086transfer.μ)) / TF082.σ := by
    rw [← hminus, ← hm]
    simp only [TF086transfer.J, ha, (TF086transfer.expand_near hu hh (-1)).2,
      TF086transfer.expand_area hu hh (-1), TF086transfer.expand_far hu hh (-1)]
  rw [h1, h2, near_symm_integral u h, far_symm_integral u h]
  unfold Jbilin
  ring

private lemma Jbilin_sub_div {κ : ℝ} {u w h : TF082.X → ℝ} {Z : ℝ}
    (hu : TF086transfer.Espace u) (hw : TF086transfer.Espace w)
    (hh : TF086transfer.Espace h) :
    Jbilin κ (fun x => (u x - w x) / Z) h = (Jbilin κ u h - Jbilin κ w h) / Z := by
  have h1 : (∫ x, (u x - w x) / Z * h x) = ((∫ x, u x * h x) - ∫ x, w x * h x) / Z := by
    have huh : Integrable (fun x => u x * h x) volume := hu.1.integrable_mul hh.1
    have hwh : Integrable (fun x => w x * h x) volume := hw.1.integrable_mul hh.1
    rw [← integral_sub huh hwh, ← integral_div]
    refine integral_congr_ae (.of_forall fun x => ?_)
    ring
  have h2 : (∫ z, TF086transfer.near (fun x => (u x - w x) / Z) h z ∂TF086transfer.μ) =
      ((∫ z, TF086transfer.near u h z ∂TF086transfer.μ) -
        ∫ z, TF086transfer.near w h z ∂TF086transfer.μ) / Z := by
    have hnu := TF086transfer.near_int hu.1.aestronglyMeasurable hh.1.aestronglyMeasurable
      hu.2.1 hh.2.1
    have hnw := TF086transfer.near_int hw.1.aestronglyMeasurable hh.1.aestronglyMeasurable
      hw.2.1 hh.2.1
    rw [← integral_sub hnu hnw, ← integral_div]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hlt : ‖z.1 - z.2‖ < 1 <;> simp only [TF086transfer.near, hlt, ite_true, ite_false] <;> ring
  have h3 : (∫ z, TF086transfer.far (fun x => (u x - w x) / Z) h z ∂TF086transfer.μ) =
      ((∫ z, TF086transfer.far u h z ∂TF086transfer.μ) -
        ∫ z, TF086transfer.far w h z ∂TF086transfer.μ) / Z := by
    rw [← integral_sub (TF086transfer.far_int hu hh) (TF086transfer.far_int hw hh), ← integral_div]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hge : 1 ≤ ‖z.1 - z.2‖ <;> simp only [TF086transfer.far, hge, ite_true, ite_false] <;> ring
  unfold Jbilin
  rw [h1, h2, h3]
  ring

private lemma J_abs_sub_eq {κ : ℝ} {u : TF082.X → ℝ} (hu : TF086transfer.Espace u) :
    TF082.J κ (fun x => |u x|) - TF082.J κ u =
      ((∫ z, TF086transfer.near u u z ∂TF086transfer.μ) -
        (∫ z, TF086transfer.near (fun x => |u x|) (fun x => |u x|) z ∂TF086transfer.μ)) /
          (2 * TF082.σ) +
      ((∫ z, TF086transfer.far (fun x => |u x|) (fun x => |u x|) z ∂TF086transfer.μ) -
        (∫ z, TF086transfer.far u u z ∂TF086transfer.μ)) / TF082.σ := by
  have ha := espace_abs hu
  rw [← TF086transfer.J_eq ha, ← TF086transfer.J_eq hu]
  unfold TF086transfer.J
  have hsq : (∫ x, |u x| * |u x|) = ∫ x, u x * u x := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [← sq, ← sq, sq_abs]
  rw [hsq]
  ring

private lemma J_le_J_abs {κ : ℝ} {u : TF082.X → ℝ} (hu : TF086transfer.Espace u) :
    TF082.J κ u ≤ TF082.J κ (fun x => |u x|) := by
  have ha := espace_abs hu
  rw [← sub_nonneg, J_abs_sub_eq hu]
  have hnear : (∫ z, TF086transfer.near (fun x => |u x|) (fun x => |u x|) z ∂TF086transfer.μ) ≤
      ∫ z, TF086transfer.near u u z ∂TF086transfer.μ :=
    integral_mono ha.2.1 hu.2.1 (near_abs_le u)
  have hfar : (∫ z, TF086transfer.far u u z ∂TF086transfer.μ) ≤
      ∫ z, TF086transfer.far (fun x => |u x|) (fun x => |u x|) z ∂TF086transfer.μ := by
    refine integral_mono (TF086transfer.far_int hu hu) (TF086transfer.far_int ha ha) fun z => ?_
    unfold TF086transfer.far
    split
    · apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← abs_mul]
      exact le_abs_self _
    · exact le_rfl
  have hσ := sigma_pos
  exact add_nonneg (div_nonneg (sub_nonneg.mpr hnear) (by positivity))
    (div_nonneg (sub_nonneg.mpr hfar) hσ.le)

/-! ### Section 2: Secant functions, MVT, and scalar inequalities -/

private def QFn (s S a : ℝ) : ℝ :=
  a * (S - (2 / 3) * Real.log a + (s / 2) * ((Real.log a) ^ 2 + Real.log a))

private def QDeriv (s S a : ℝ) : ℝ :=
  S - (2 / 3) * (Real.log a + 1) + (s / 2) * ((Real.log a) ^ 2 + 3 * Real.log a + 1)

private def qSec (s S a c : ℝ) : ℝ :=
  if a = c then QDeriv s S a else (QFn s S a - QFn s S c) / (a - c)

private lemma qSec_mul_sub (s S a c : ℝ) :
    qSec s S a c * (a - c) = QFn s S a - QFn s S c := by
  unfold qSec
  by_cases h : a = c
  · simp [h]
  · simp only [h, ite_false]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)

private lemma QFn_hasDerivAt (s S : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (QFn s S) (QDeriv s S a) a := by
  have hlog : HasDerivAt Real.log a⁻¹ a := Real.hasDerivAt_log ha.ne'
  have hsq : HasDerivAt (fun x => (Real.log x) ^ 2) (2 * Real.log a * a⁻¹) a := by
    have h := hlog.pow 2
    convert h using 1
    ring
  have hinner : HasDerivAt
      (fun x => S - (2 / 3) * Real.log x + (s / 2) * ((Real.log x) ^ 2 + Real.log x))
      (0 - (2 / 3) * a⁻¹ + (s / 2) * (2 * Real.log a * a⁻¹ + a⁻¹)) a :=
    ((hasDerivAt_const a S).sub (hlog.const_mul (2 / 3))).add ((hsq.add hlog).const_mul (s / 2))
  have hprod := (hasDerivAt_id' a).mul hinner
  have hfun : QFn s S = (fun x => x) *
      (fun x => S - (2 / 3) * Real.log x + (s / 2) * ((Real.log x) ^ 2 + Real.log x)) := by
    funext x
    rfl
  rw [hfun]
  refine hprod.congr_deriv ?_
  unfold QDeriv
  field_simp [ha.ne']
  ring

private lemma QFn_continuousOn (s S : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (QFn s S) (Icc a b) := by
  unfold QFn
  have hlog : ContinuousOn Real.log (Icc a b) :=
    continuousOn_id.log fun x hx => (ha.trans_le hx.1).ne'
  exact continuousOn_id.mul
    ((continuousOn_const.sub (continuousOn_const.mul hlog)).add
      (continuousOn_const.mul ((hlog.pow 2).add hlog)))

private lemma QDeriv_continuousOn (s S : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (QDeriv s S) (Icc a b) := by
  unfold QDeriv
  have hlog : ContinuousOn Real.log (Icc a b) :=
    continuousOn_id.log fun x hx => (ha.trans_le hx.1).ne'
  exact (continuousOn_const.sub (continuousOn_const.mul (hlog.add continuousOn_const))).add
    (continuousOn_const.mul (((hlog.pow 2).add (continuousOn_const.mul hlog)).add
      continuousOn_const))

private lemma qSec_mvt (s S : ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ ξ : ℝ, min a c ≤ ξ ∧ ξ ≤ max a c ∧ 0 < ξ ∧ qSec s S a c = QDeriv s S ξ := by
  rcases lt_trichotomy a c with hlt | heq | hgt
  · have hcont := QFn_continuousOn s S (b := c) ha
    have hdiff : ∀ x ∈ Ioo a c, HasDerivAt (QFn s S) (QDeriv s S x) x :=
      fun x hx => QFn_hasDerivAt s S (ha.trans hx.1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (QFn s S) (QDeriv s S) hlt hcont hdiff
    refine ⟨ξ, (min_eq_left hlt.le).symm ▸ hξ.1.le, (max_eq_right hlt.le).symm ▸ hξ.2.le,
      ha.trans hξ.1, ?_⟩
    unfold qSec
    rw [ite_eq_right hlt.ne, hslope]
    have hne : a - c ≠ 0 := sub_ne_zero.mpr hlt.ne
    have hne' : c - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    field_simp [hne, hne']
    ring
  · refine ⟨a, by simp [heq], by simp [heq], ha, ?_⟩
    simp [qSec, heq]
  · have hcont := QFn_continuousOn s S (b := a) hc
    have hdiff : ∀ x ∈ Ioo c a, HasDerivAt (QFn s S) (QDeriv s S x) x :=
      fun x hx => QFn_hasDerivAt s S (hc.trans hx.1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (QFn s S) (QDeriv s S) hgt hcont hdiff
    refine ⟨ξ, (min_eq_right hgt.le).symm ▸ hξ.1.le, (max_eq_left hgt.le).symm ▸ hξ.2.le,
      hc.trans hξ.1, ?_⟩
    unfold qSec
    rw [ite_eq_right hgt.ne', ← hslope]

private lemma qSec_measurable (s S : ℝ) :
    Measurable (fun p : ℝ × ℝ => qSec s S p.1 p.2) := by
  have hq1 : Measurable (fun p : ℝ × ℝ => QDeriv s S p.1) := by
    unfold QDeriv; fun_prop
  have hq2 : Measurable (fun p : ℝ × ℝ => (QFn s S p.1 - QFn s S p.2) / (p.1 - p.2)) := by
    unfold QFn; fun_prop
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  exact Measurable.ite hdiag hq1 hq2

private lemma QDeriv_lower_const {s : ℝ} (hs : 0 < s) (S : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → 0 ≤ QDeriv s S a + C := by
  let b : ℝ := 3 * s / 2 - 2 / 3
  let C : ℝ := |S - 2 / 3 + s / 2| + b ^ 2 / (2 * s)
  refine ⟨C, by positivity, fun a _ => ?_⟩
  have hsq : 0 ≤ (s / 2) * (Real.log a + b / s) ^ 2 := by positivity
  have hid : QDeriv s S a =
      (s / 2) * (Real.log a + b / s) ^ 2 + (S - 2 / 3 + s / 2) - b ^ 2 / (2 * s) := by
    unfold QDeriv b
    field_simp [hs.ne']
    ring
  have habs : -(S - 2 / 3 + s / 2) ≤ |S - 2 / 3 + s / 2| := neg_le_abs _
  unfold C
  linarith

private lemma qSec_pointwise_lower {s : ℝ} (hs : 0 < s) (S : ℝ) {a c y : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hy : 0 ≤ y) :
    (S + 4 / 3 - (5 / 8) * s) * y ^ 2 - (2 / 3) * Real.exp 3 * (a + c) * y ≤
      qSec s S a c * y ^ 2 + (2 / 3) * TF082.ent y := by
  obtain ⟨ξ, _, hξ_max, hξ_pos, hq⟩ := qSec_mvt s S ha hc
  have hξ_sum : ξ ≤ a + c := hξ_max.trans (max_le (by linarith) (by linarith))
  have hquad : -(5 / 4 : ℝ) ≤ (Real.log ξ) ^ 2 + 3 * Real.log ξ + 1 := by
    nlinarith [sq_nonneg (Real.log ξ + 3 / 2)]
  have hQlow : S - 2 / 3 - (5 / 8) * s - (2 / 3) * Real.log ξ ≤ QDeriv s S ξ := by
    unfold QDeriv
    have hmul := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ s / 2)
    linarith
  have hlog_bound : y ^ 2 * (Real.log ξ - Real.log y) ≤ Real.exp 3 * (a + c) * y - 3 * y ^ 2 := by
    rcases hy.eq_or_lt with rfl | hypos
    · simp
    · have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.exp 3 * ξ / y by positivity)
      rw [Real.log_div (by positivity) hypos.ne',
        Real.log_mul (Real.exp_pos 3).ne' hξ_pos.ne', Real.log_exp] at h1
      have h2 : Real.log ξ - Real.log y ≤ Real.exp 3 * ξ / y - 3 := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg y)
      have hcancel : y ^ 2 * (Real.exp 3 * ξ / y - 3) = Real.exp 3 * ξ * y - 3 * y ^ 2 := by
        field_simp [hypos.ne']
      rw [hcancel] at h3
      have h4 : Real.exp 3 * ξ * y ≤ Real.exp 3 * (a + c) * y := by
        have hpos : 0 ≤ Real.exp 3 * y := by positivity
        nlinarith
      linarith
  rw [hq]
  unfold TF082.ent
  have hQmul := mul_le_mul_of_nonneg_right hQlow (sq_nonneg y)
  linarith

/-! ### Section 3: Smooth compact Euler equation for d and self-testing -/

private lemma euler_diff_smooth {κ s Z : ℝ} (hs : 0 < s) (hZ : 0 < Z)
    {f g : TF082.X → ℝ}
    (hf : TF082.valid f) (hg : TF082.valid g)
    (hfc : TF082.centered f) (hgc : TF082.centered g)
    (hfm : ∀ u, TF082.valid u →
      TF082.J κ u - s * TF082.M u / 2 ≤ TF082.J κ f - s * TF082.M f / 2)
    (hgm : ∀ u, TF082.valid u →
      TF082.J κ u - s * TF082.M u / 2 ≤ TF082.J κ g - s * TF082.M g / 2)
    {h : TF082.X → ℝ} (hd : ∀ k : ℕ, ContDiff ℝ k h) (hc : HasCompactSupport h) :
    Jbilin κ (fun x => (f x - g x) / Z) h =
      ∫ x, qSec s (TF082.J κ f - s * TF082.M f / 2) (f x) (g x) *
        ((f x - g x) / Z) * h x := by
  let S := TF082.J κ f - s * TF082.M f / 2
  have hSg : TF082.J κ g - s * TF082.M g / 2 = S :=
    le_antisymm (hfm g hg) (hgm f hf)
  have hef := ((TF086transfer.adm_iff f).mpr hf).1
  have heg := ((TF086transfer.adm_iff g).mpr hg).1
  have heh := TF082.smooth_space hd hc
  have hEf := TF082.stationary_formula hs.le hf hfm hfc hd hc
  have hEg := TF082.stationary_formula hs.le hg hgm hgc hd hc
  rw [Jbilin_eq_polar hef heh] at hEf
  rw [Jbilin_eq_polar heg heh, hSg] at hEg
  have hmf := TF082.moment_variations hs.le hf hfm hfc (hd 1).continuous hc
  have hmg := TF082.moment_variations hs.le hg hgm hgc (hd 1).continuous hc
  have hIf : Integrable (fun x => QFn s S (f x) * h x) volume := by
    have h1 := (hmf.1.const_mul S).sub (hmf.2.1.const_mul (2 / 3))
    have h2 := (hmf.2.2.1.add hmf.2.1).const_mul (s / 2)
    refine (h1.add h2).congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, QFn]
    ring
  have hIg : Integrable (fun x => QFn s S (g x) * h x) volume := by
    have h1 := (hmg.1.const_mul S).sub (hmg.2.1.const_mul (2 / 3))
    have h2 := (hmg.2.2.1.add hmg.2.1).const_mul (s / 2)
    refine (h1.add h2).congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, QFn]
    ring
  have hEf' : Jbilin κ f h = ∫ x, QFn s S (f x) * h x := by
    rw [hEf]
    refine integral_congr_ae (.of_forall fun x => ?_)
    unfold QFn S
    ring
  have hEg' : Jbilin κ g h = ∫ x, QFn s S (g x) * h x := by
    rw [hEg]
    refine integral_congr_ae (.of_forall fun x => ?_)
    unfold QFn
    ring
  rw [Jbilin_sub_div hef heg heh, hEf', hEg', ← integral_sub hIf hIg, ← integral_div]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have _ := hZ
  have hq := qSec_mul_sub s S (f x) (g x)
  change (QFn s S (f x) * h x - QFn s S (g x) * h x) / Z =
    qSec s S (f x) (g x) * ((f x - g x) / Z) * h x
  calc
    (QFn s S (f x) * h x - QFn s S (g x) * h x) / Z
        = ((QFn s S (f x) - QFn s S (g x)) / Z) * h x := by ring
    _ = (qSec s S (f x) (g x) * (f x - g x) / Z) * h x := by rw [hq]
    _ = qSec s S (f x) (g x) * ((f x - g x) / Z) * h x := by ring

private lemma pos_ae_of_centered_max {κ s : ℝ} (hs : 0 < s) {f : TF082.X → ℝ}
    (hf : TF082.valid f) (hfc : TF082.centered f)
    (hfm : ∀ u, TF082.valid u →
      TF082.J κ u - s * TF082.M u / 2 ≤ TF082.J κ f - s * TF082.M f / 2) :
    ∀ᵐ x ∂volume, 0 < f x := by
  have hball : ∀ n : ℕ, ∀ᵐ x ∂volume, ‖x‖ ≤ (n : ℝ) + 1 → 0 < f x := fun n => by
    obtain ⟨δ, hδ, hle⟩ := TF082.center_floor hs.le hf hfm hfc ((n : ℝ) + 1) (by positivity)
    filter_upwards [hle] with x hx hnx
    exact hδ.trans_le (hx hnx)
  filter_upwards [ae_all_iff.mpr hball] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact hx n (by linarith)

private def dCut (d : TF082.X → ℝ) (n : ℕ) (x : TF082.X) : ℝ :=
  TF082.Approx.θ n x * d x

private lemma dCut_diff (d : TF082.X → ℝ) (n : ℕ) (x y : TF082.X) :
    (dCut d n x - dCut d n y) ^ 2 ≤ 2 * (d x - d y) ^ 2 + 2 * d x ^ 2 * ‖x - y‖ ^ 2 := by
  have h1 : (TF082.Approx.θ n x - TF082.Approx.θ n y) ^ 2 * d x ^ 2 ≤
      ‖x - y‖ ^ 2 * d x ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (TF082.Approx.θ_diff n x y) 2
  have h2 : TF082.Approx.θ n y ^ 2 * (d x - d y) ^ 2 ≤ 1 * (d x - d y) ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hθ := TF082.Approx.θ_bounds n y
    nlinarith
  have hsplit : dCut d n x - dCut d n y =
      (TF082.Approx.θ n x - TF082.Approx.θ n y) * d x + TF082.Approx.θ n y * (d x - d y) := by
    unfold dCut
    ring
  rw [hsplit]
  nlinarith only [h1, h2, sq_nonneg ((TF082.Approx.θ n x - TF082.Approx.θ n y) * d x -
    TF082.Approx.θ n y * (d x - d y))]

private lemma envelope_int_espace {d : TF082.X → ℝ} (hd : TF086transfer.Espace d) :
    Integrable (TF082.Approx.envelope d) TF086transfer.μ := by
  have hh : Integrable (fun z : TF082.X × TF082.X =>
      d z.1 ^ 2 * TF082.Approx.invSmall (z.1 - z.2)) TF086transfer.μ := by
    have tmp := (measurePreserving_prod_sub (volume : Measure TF082.X) volume).integrable_comp_of_integrable
      (hd.1.integrable_sq.mul_prod Smooth082.inv_ball_integrable)
    refine tmp.congr (.of_forall fun z => ?_)
    simp only [Function.comp_apply, TF082.Approx.invSmall, indicator, Metric.mem_ball,
      dist_zero_right, norm_sub_rev z.2 z.1]
  exact (hd.2.1.const_mul 2).add (hh.const_mul 2)

private lemma dCut_near_le (d : TF082.X → ℝ) (n : ℕ) (z : TF082.X × TF082.X) :
    TF086transfer.near (dCut d n) (dCut d n) z ≤ TF082.Approx.envelope d z := by
  simp only [TF086transfer.near, TF082.Approx.envelope, TF082.Approx.invSmall, indicator,
    Metric.mem_ball, dist_zero_right]
  by_cases hr : ‖z.1 - z.2‖ < 1
  · simp only [hr, ite_true, ← sq]
    refine (div_le_div_of_nonneg_right (dCut_diff d n z.1 z.2)
      (pow_nonneg (norm_nonneg _) 3)).trans_eq ?_
    rcases (norm_nonneg (z.1 - z.2)).eq_or_lt with h | h
    · simp [← h]
    · field_simp [h.ne']
  · simp [hr]

private lemma dCut_espace {d : TF082.X → ℝ} (hd : TF086transfer.Espace d) (n : ℕ) :
    TF086transfer.Espace (dCut d n) := by
  have hθm : Measurable (TF082.Approx.θ n) := by unfold TF082.Approx.θ; fun_prop
  have hm : MemLp (dCut d n) 2 volume := by
    refine hd.1.mono (hθm.aestronglyMeasurable.mul hd.1.aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [dCut, norm_mul, Real.norm_eq_abs, abs_of_nonneg (TF082.Approx.θ_bounds n x).1]
    exact mul_le_of_le_one_left (norm_nonneg (d x)) (TF082.Approx.θ_bounds n x).2
  refine ⟨hm, ?_, ?_⟩
  · refine (envelope_int_espace hd).mono'
      (TF086transfer.near_meas hm.aestronglyMeasurable hm.aestronglyMeasurable)
      (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (TF086transfer.near_nn _ z)]
    exact dCut_near_le d n z
  · have hw : Measurable TF082.W := by unfold TF082.W; fun_prop
    refine hd.2.2.mono' ((hm.aestronglyMeasurable.pow 2).mul hw.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    change ‖dCut d n x ^ 2 * TF082.W x‖ ≤ d x ^ 2 * TF082.W x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (TF082.W_nonneg x))]
    refine mul_le_mul_of_nonneg_right ?_ (TF082.W_nonneg x)
    have hθ := TF082.Approx.θ_bounds n x
    rw [dCut, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)

private lemma dCut_supp (d : TF082.X → ℝ) (n : ℕ) (x : TF082.X) (hx : (n : ℝ) < ‖x‖) :
    dCut d n x = 0 := by
  simp [dCut, TF082.Approx.θ, max_eq_left (sub_nonpos.mpr hx.le)]

private lemma dCut_eventually (d : TF082.X → ℝ) (x : TF082.X) :
    ∀ᶠ n : ℕ in atTop, dCut d n x = d x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 + ‖x‖))] with n hn
  have h1 : 1 ≤ (n : ℝ) - ‖x‖ := by linarith
  simp [dCut, TF082.Approx.θ, max_eq_right (zero_le_one.trans h1), min_eq_left h1]

private lemma moll_bdd_ae {B r : ℝ} {u : TF082.X → ℝ} (hr : 0 < r)
    (hu : LocallyIntegrable u volume) (hc : ∀ᵐ z ∂volume, |u z| ≤ B) (x : TF082.X) :
    |TF082.Approx.moll (TF082.Approx.ker086 r) u x| ≤ B := by
  have hmp : MeasurePreserving (fun y : TF082.X => x - y) volume volume :=
    Measure.measurePreserving_sub_left volume x
  have hsub := hmp.quasiMeasurePreserving.ae hc
  have hker : Integrable (TF082.Approx.ker086 r) volume :=
    (TF082.Approx.ker086_diff r 1).continuous.integrable_of_hasCompactSupport
      (TF082.Approx.ker086_compact hr)
  have hmeas : AEStronglyMeasurable (fun y => TF082.Approx.ker086 r y * u (x - y)) volume :=
    (TF082.Approx.ker086_diff r 1).continuous.aestronglyMeasurable.mul
      (hu.aestronglyMeasurable.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)
  have hconv : Integrable (fun y => TF082.Approx.ker086 r y * u (x - y)) volume := by
    refine (hker.mul_const B).mono' hmeas ?_
    filter_upwards [hsub] with y hy
    change |u (x - y)| ≤ B at hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TF082.Approx.ker086_nn hr y)]
    exact mul_le_mul_of_nonneg_left hy (TF082.Approx.ker086_nn hr y)
  have hmoll : TF082.Approx.moll (TF082.Approx.ker086 r) u x =
      ∫ y, TF082.Approx.ker086 r y * u (x - y) := by
    rw [TF082.Approx.moll, MeasureTheory.convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [hmoll]
  calc
    |∫ y, TF082.Approx.ker086 r y * u (x - y)|
        ≤ ∫ y, |TF082.Approx.ker086 r y * u (x - y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y, TF082.Approx.ker086 r y * B := by
        refine integral_mono_ae hconv.abs (hker.mul_const B) ?_
        filter_upwards [hsub] with y hy
        change |u (x - y)| ≤ B at hy
        rw [abs_mul, abs_of_nonneg (TF082.Approx.ker086_nn hr y)]
        exact mul_le_mul_of_nonneg_left hy (TF082.Approx.ker086_nn hr y)
    _ = B := by rw [integral_mul_const, TF082.Approx.ker086_integral hr, one_mul]

private lemma moll_near_diff_tendsto {u : TF082.X → ℝ} {R : ℝ}
    (hu : TF086transfer.Espace u) (hsupp : ∀ x, R < ‖x‖ → u x = 0) :
    Tendsto (fun k : ℕ =>
        ∫ z, TF086transfer.near
          (fun x => TF082.Approx.moll (TF082.Approx.ker086 (1 / ((k : ℝ) + 1))) u x - u x)
          (fun x => TF082.Approx.moll (TF082.Approx.ker086 (1 / ((k : ℝ) + 1))) u x - u x)
          z ∂TF086transfer.μ)
      atTop (𝓝 0) := by
  let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hrp (k : ℕ) : 0 < r k := by unfold r; positivity
  have hr1 (k : ℕ) : r k ≤ 1 := by
    unfold r
    rw [one_div]
    exact inv_le_one_of_one_le₀ (by simp)
  have hloc : LocallyIntegrable u volume := hu.1.locallyIntegrable (by norm_num)
  let h : ℕ → TF082.X → ℝ := fun k => TF082.Approx.moll (TF082.Approx.ker086 (r k)) u
  have hdiff (k : ℕ) (m : ℕ) : ContDiff ℝ m (h k) :=
    (TF082.Approx.ker086_compact (hrp k)).contDiff_convolution_left (n := m) _
      (TF082.Approx.ker086_diff _ m) hloc
  have hcomp (k : ℕ) : HasCompactSupport (h k) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : TF082.X) (R + 1))
      fun x hx => mem_closedBall_zero_iff.mpr (le_of_not_gt fun hgt => hx ?_)
    exact TF082.Approx.smooth_out (hrp k) (hr1 k) hsupp x hgt
  have heh (k : ℕ) : TF086transfer.Espace (h k) := TF082.smooth_space (hdiff k) (hcomp k)
  have hle_moll (k : ℕ) :
      (∫ z, TF086transfer.near (h k) (h k) z ∂TF086transfer.μ) ≤
        ∫ z, TF086transfer.near u u z ∂TF086transfer.μ :=
    (TF082.Approx.moll_near (TF082.Approx.ker086_diff (r k) 1).continuous
      (TF082.Approx.ker086_compact (hrp k)) (TF082.Approx.ker086_nn (hrp k))
      (TF082.Approx.ker086_integral (hrp k)) hloc hu.2.1).2
  have hae : ∀ᵐ x ∂volume, Tendsto (fun k => h k x) atTop (𝓝 (u x)) :=
    TF082.Approx.ker086_ae hrp tendsto_one_div_add_atTop_nhds_zero_nat hloc
  have hadd_ae : ∀ᵐ z ∂TF086transfer.μ,
      Tendsto (fun k => TF086transfer.near (fun x => h k x + u x) (fun x => h k x + u x) z)
        atTop (𝓝 (4 * TF086transfer.near u u z)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,
      Measure.quasiMeasurePreserving_snd.ae hae] with z hz1 hz2
    unfold TF086transfer.near
    by_cases hlt : ‖z.1 - z.2‖ < 1
    · simp only [hlt, ite_true]
      have hsub : Tendsto (fun k => h k z.1 + u z.1 - (h k z.2 + u z.2))
          atTop (𝓝 (2 * (u z.1 - u z.2))) := by
        convert ((hz1.add_const (u z.1)).sub (hz2.add_const (u z.2))) using 2
        ring
      have hlim := (hsub.mul hsub).div_const (‖z.1 - z.2‖ ^ 3)
      convert hlim using 2
      ring
    · simp [hlt]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htarget : 4 * (∫ z, TF086transfer.near u u z ∂TF086transfer.μ) - ε <
      ∫ z, 4 * TF086transfer.near u u z ∂TF086transfer.μ := by
    rw [integral_const_mul]
    linarith
  have hlow := TF082.lower_pass
    (fun k => (espace_add (heh k) hu).2.1) (hu.2.1.const_mul 4)
    (fun k => .of_forall (TF086transfer.near_nn _)) hadd_ae htarget
  filter_upwards [hlow] with k hk
  have hpar : (∫ z, TF086transfer.near (fun x => h k x + u x) (fun x => h k x + u x) z ∂TF086transfer.μ) +
      (∫ z, TF086transfer.near (fun x => h k x - u x) (fun x => h k x - u x) z ∂TF086transfer.μ) =
      2 * (∫ z, TF086transfer.near (h k) (h k) z ∂TF086transfer.μ) +
      2 * (∫ z, TF086transfer.near u u z ∂TF086transfer.μ) := by
    rw [← integral_add (espace_add (heh k) hu).2.1 (espace_sub (heh k) hu).2.1,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((heh k).2.1.const_mul 2) (hu.2.1.const_mul 2)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    by_cases hlt : ‖z.1 - z.2‖ < 1 <;> simp only [TF086transfer.near, hlt, ite_true, ite_false] <;> ring
  have hnn : 0 ≤ ∫ z, TF086transfer.near (fun x => h k x - u x)
      (fun x => h k x - u x) z ∂TF086transfer.μ :=
    integral_nonneg (TF086transfer.near_nn _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith [hle_moll k]

private lemma moll_Jbilin_tendsto {κ B : ℝ} {d : TF082.X → ℝ} (n : ℕ)
    (hd : TF086transfer.Espace d) (hB : 0 ≤ B) (hbdd : ∀ᵐ x ∂volume, |d x| ≤ B) :
    Tendsto (fun k : ℕ =>
        Jbilin κ d (TF082.Approx.moll (TF082.Approx.ker086 (1 / ((k : ℝ) + 1))) (dCut d n)))
      atTop (𝓝 (Jbilin κ d (dCut d n))) := by
  let u := dCut d n
  have hu : TF086transfer.Espace u := dCut_espace hd n
  have hloc : LocallyIntegrable u volume := hu.1.locallyIntegrable (by norm_num)
  have hu_bdd : ∀ᵐ x ∂volume, |u x| ≤ B := by
    filter_upwards [hbdd] with x hx
    rw [show u x = TF082.Approx.θ n x * d x from rfl, abs_mul,
      abs_of_nonneg (TF082.Approx.θ_bounds n x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (TF082.Approx.θ_bounds n x).2).trans hx
  let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hrp (k : ℕ) : 0 < r k := by unfold r; positivity
  have hr1 (k : ℕ) : r k ≤ 1 := by
    unfold r; rw [one_div]; exact inv_le_one_of_one_le₀ (by simp)
  let h : ℕ → TF082.X → ℝ := fun k => TF082.Approx.moll (TF082.Approx.ker086 (r k)) u
  have hdiff (k : ℕ) (m : ℕ) : ContDiff ℝ m (h k) :=
    (TF082.Approx.ker086_compact (hrp k)).contDiff_convolution_left (n := m) _
      (TF082.Approx.ker086_diff _ m) hloc
  have hsupp_h (k : ℕ) (x : TF082.X) (hx : (n : ℝ) + 1 < ‖x‖) : h k x = 0 :=
    TF082.Approx.smooth_out (hrp k) (hr1 k) (dCut_supp d n) x hx
  have hcomp (k : ℕ) : HasCompactSupport (h k) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : TF082.X) ((n : ℝ) + 1))
      fun x hx => mem_closedBall_zero_iff.mpr (le_of_not_gt fun hgt => hx (hsupp_h k x hgt))
  have heh (k : ℕ) : TF086transfer.Espace (h k) := TF082.smooth_space (hdiff k) (hcomp k)
  have hbdd_h (k : ℕ) (x : TF082.X) : |h k x| ≤ B := moll_bdd_ae (hrp k) hloc hu_bdd x
  have hae : ∀ᵐ x ∂volume, Tendsto (fun k => h k x) atTop (𝓝 (u x)) :=
    TF082.Approx.ker086_ae hrp tendsto_one_div_add_atTop_nhds_zero_nat hloc
  have hL2 : Tendsto (fun k => ∫ x, d x * h k x) atTop (𝓝 (∫ x, d x * u x)) := by
    let bound := (Metric.closedBall (0 : TF082.X) ((n : ℝ) + 1)).indicator (fun _ => B * B)
    have hbi : Integrable bound volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    refine tendsto_integral_of_dominated_convergence bound
      (fun k => (hd.1.integrable_mul (heh k).1).1) hbi (fun k => ?_) ?_
    · filter_upwards [hbdd] with x hx
      by_cases hmem : x ∈ Metric.closedBall (0 : TF082.X) ((n : ℝ) + 1)
      · rw [show bound x = B * B from indicator_of_mem hmem _, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hx (hbdd_h k x) (abs_nonneg _) hB
      · have hgt : (n : ℝ) + 1 < ‖x‖ := by
          simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hmem
        simp [bound, hmem, hsupp_h k x hgt]
    · filter_upwards [hae] with x hx
      exact hx.const_mul (d x)
  have hnear : Tendsto (fun k => ∫ z, TF086transfer.near d (h k) z ∂TF086transfer.μ)
      atTop (𝓝 (∫ z, TF086transfer.near d u z ∂TF086transfer.μ)) := by
    have hdiff_lim := moll_near_diff_tendsto hu (dCut_supp d n)
    rw [Metric.tendsto_nhds]
    intro ε hε
    let I := ∫ z, TF086transfer.near d d z ∂TF086transfer.μ
    have hI : 0 ≤ I := integral_nonneg (TF086transfer.near_nn d)
    let δ : ℝ := (2 * (I + 1)) / ε
    have hδ : 0 < δ := by unfold δ; positivity
    have hsmall : 0 < ε / (2 * δ) := by positivity
    filter_upwards [hdiff_lim.eventually_lt_const hsmall] with k hk
    have hsub_esp := espace_sub (heh k) hu
    have hnk := TF086transfer.near_int hd.1.aestronglyMeasurable (heh k).1.aestronglyMeasurable
      hd.2.1 (heh k).2.1
    have hnu := TF086transfer.near_int hd.1.aestronglyMeasurable hu.1.aestronglyMeasurable
      hd.2.1 hu.2.1
    have hnd := TF086transfer.near_int hd.1.aestronglyMeasurable hsub_esp.1.aestronglyMeasurable
      hd.2.1 hsub_esp.2.1
    have heq : (∫ z, TF086transfer.near d (h k) z ∂TF086transfer.μ) -
        (∫ z, TF086transfer.near d u z ∂TF086transfer.μ) =
        ∫ z, TF086transfer.near d (fun x => h k x - u x) z ∂TF086transfer.μ := by
      rw [← integral_sub hnk hnu]
      refine integral_congr_ae (.of_forall fun z => ?_)
      dsimp only
      by_cases hlt : ‖z.1 - z.2‖ < 1 <;> simp only [TF086transfer.near, hlt, ite_true, ite_false] <;> ring
    rw [Real.dist_eq, heq]
    have hnorm : |∫ z, TF086transfer.near d (fun x => h k x - u x) z ∂TF086transfer.μ| ≤
        ∫ z, ‖TF086transfer.near d (fun x => h k x - u x) z‖ ∂TF086transfer.μ :=
      norm_integral_le_integral_norm _
    have hmaj : (∫ z, ‖TF086transfer.near d (fun x => h k x - u x) z‖ ∂TF086transfer.μ) ≤
        δ⁻¹ * I + δ * ∫ z, TF086transfer.near (fun x => h k x - u x)
          (fun x => h k x - u x) z ∂TF086transfer.μ := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hd.2.1.const_mul δ⁻¹) (hsub_esp.2.1.const_mul δ)]
      refine integral_mono hnd.norm ((hd.2.1.const_mul δ⁻¹).add (hsub_esp.2.1.const_mul δ))
        fun z => TF086transfer.near_bound d (fun x => h k x - u x) z hδ
    have h1 : δ⁻¹ * I < ε / 2 := by
      unfold δ
      rw [inv_div]
      have hpos : 0 < 2 * (I + 1) := by linarith
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hpos two_pos]
      nlinarith
    have h2 : δ * (∫ z, TF086transfer.near (fun x => h k x - u x)
        (fun x => h k x - u x) z ∂TF086transfer.μ) < ε / 2 := by
      have hmul := mul_lt_mul_of_pos_left hk hδ
      have hcancel : δ * (ε / (2 * δ)) = ε / 2 := by field_simp [hδ.ne']
      linarith
    linarith
  have hfar : Tendsto (fun k => ∫ z, TF086transfer.far d (h k) z ∂TF086transfer.μ)
      atTop (𝓝 (∫ z, TF086transfer.far d u z ∂TF086transfer.μ)) := by
    let φ : ContDiffBump (0 : TF082.X) := ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩
    have hφ_esp : TF086transfer.Espace (fun x => B * φ x) :=
      espace_const_mul (TF082.smooth_space (fun m => φ.contDiff (n := m)) φ.hasCompactSupport) B
    let bound := TF086transfer.far (fun x => |d x|) (fun x => B * φ x)
    have hbi : Integrable bound TF086transfer.μ := TF086transfer.far_int (espace_abs hd) hφ_esp
    refine tendsto_integral_of_dominated_convergence bound
      (fun k => (TF086transfer.far_int hd (heh k)).1) hbi (fun k => .of_forall fun z => ?_) ?_
    · unfold bound TF086transfer.far
      split
      · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        by_cases hmem : z.2 ∈ Metric.closedBall (0 : TF082.X) ((n : ℝ) + 1)
        · dsimp only
          rw [φ.one_of_mem_closedBall hmem, mul_one]
          exact hbdd_h k z.2
        · have hgt : (n : ℝ) + 1 < ‖z.2‖ := by
            simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hmem
          rw [hsupp_h k z.2 hgt, abs_zero]
          exact mul_nonneg hB φ.nonneg
      · rw [norm_zero]
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hae] with z hz
      unfold TF086transfer.far
      by_cases hge : 1 ≤ ‖z.1 - z.2‖
      · simp only [hge, ite_true]
        exact (hz.const_mul (d z.1)).div_const _
      · simp [hge]
  unfold Jbilin
  exact ((hL2.const_mul κ).sub (hnear.div_const _)).add (hfar.div_const _)

private lemma euler_diff_cut {κ s Z : ℝ} (hs : 0 < s) (hZ : 0 < Z)
    {f g : TF082.X → ℝ}
    (hf : TF082.valid f) (hg : TF082.valid g)
    (hfc : TF082.centered f) (hgc : TF082.centered g)
    (hfm : ∀ u, TF082.valid u →
      TF082.J κ u - s * TF082.M u / 2 ≤ TF082.J κ f - s * TF082.M f / 2)
    (hgm : ∀ u, TF082.valid u →
      TF082.J κ u - s * TF082.M u / 2 ≤ TF082.J κ g - s * TF082.M g / 2)
    (n : ℕ) :
    let d : TF082.X → ℝ := fun x => (f x - g x) / Z
    let S : ℝ := TF082.J κ f - s * TF082.M f / 2
    Integrable (fun x => qSec s S (f x) (g x) * (TF082.Approx.θ n x * (d x) ^ 2)) volume ∧
    Jbilin κ d (dCut d n) = ∫ x, qSec s S (f x) (g x) * (TF082.Approx.θ n x * (d x) ^ 2) := by
  intro d S
  have hef := ((TF086transfer.adm_iff f).mpr hf).1
  have heg := ((TF086transfer.adm_iff g).mpr hg).1
  have hd_esp : TF086transfer.Espace d := by
    have h := espace_const_mul (espace_sub hef heg) Z⁻¹
    have heq : (fun x => Z⁻¹ * (f x - g x)) = d := by
      funext x; simp [d, div_eq_inv_mul]
    rwa [heq] at h
  obtain ⟨Cf, hCf_pos, hCf⟩ := TF082.optimizer_bounded hs hf hfm
  obtain ⟨Cg, hCg_pos, hCg⟩ := TF082.optimizer_bounded hs hg hgm
  let M : ℝ := max Cf Cg
  have hM_pos : 0 < M := lt_max_of_lt_left hCf_pos
  let B : ℝ := M / Z
  have hB_nn : 0 ≤ B := by unfold B; positivity
  have hd_bdd : ∀ᵐ x ∂volume, |d x| ≤ B := by
    filter_upwards [hf.2.1, hg.2.1, hCf, hCg] with x hfx hgx hfc' hgc'
    rw [show d x = (f x - g x) / Z from rfl, abs_div, abs_of_pos hZ]
    refine div_le_div_of_nonneg_right ?_ hZ.le
    rw [abs_le]
    constructor <;> linarith [le_max_left Cf Cg, le_max_right Cf Cg]
  obtain ⟨δf, hδf_pos, hδf⟩ := TF082.center_floor hs.le hf hfm hfc ((n : ℝ) + 1) (by positivity)
  obtain ⟨δg, hδg_pos, hδg⟩ := TF082.center_floor hs.le hg hgm hgc ((n : ℝ) + 1) (by positivity)
  let δ : ℝ := min δf δg
  have hδ_pos : 0 < δ := lt_min hδf_pos hδg_pos
  obtain ⟨Qmax, hQmax⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (QDeriv_continuousOn s S (b := M) hδ_pos)
  have hQmax_nn : 0 ≤ max 0 Qmax := le_max_left _ _
  let Q := max 0 Qmax
  have hq_ball : ∀ᵐ x ∂volume, ‖x‖ ≤ (n : ℝ) + 1 → |qSec s S (f x) (g x)| ≤ Q := by
    filter_upwards [hδf, hδg, hCf, hCg] with x hfx hgx hfc' hgc' hnx
    have hfl : δ ≤ f x := (min_le_left _ _).trans (hfx hnx)
    have hgl : δ ≤ g x := (min_le_right _ _).trans (hgx hnx)
    have hfu : f x ≤ M := hfc'.trans (le_max_left _ _)
    have hgu : g x ≤ M := hgc'.trans (le_max_right _ _)
    obtain ⟨ξ, hξ_lo, hξ_hi, _, hq⟩ := qSec_mvt s S (hδ_pos.trans_le hfl) (hδ_pos.trans_le hgl)
    rw [hq]
    have hmem : ξ ∈ Icc δ M := ⟨(le_min hfl hgl).trans hξ_lo, hξ_hi.trans (max_le hfu hgu)⟩
    have hle : |QDeriv s S ξ| ≤ Qmax := by simpa only [Real.norm_eq_abs] using hQmax ξ hmem
    exact hle.trans (le_max_right _ _)
  let u := dCut d n
  have hu : TF086transfer.Espace u := dCut_espace hd_esp n
  have hloc : LocallyIntegrable u volume := hu.1.locallyIntegrable (by norm_num)
  have hu_bdd : ∀ᵐ x ∂volume, |u x| ≤ B := by
    filter_upwards [hd_bdd] with x hx
    rw [show u x = TF082.Approx.θ n x * d x from rfl, abs_mul,
      abs_of_nonneg (TF082.Approx.θ_bounds n x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (TF082.Approx.θ_bounds n x).2).trans hx
  let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hrp (k : ℕ) : 0 < r k := by unfold r; positivity
  have hr1 (k : ℕ) : r k ≤ 1 := by
    unfold r; rw [one_div]; exact inv_le_one_of_one_le₀ (by simp)
  let h : ℕ → TF082.X → ℝ := fun k => TF082.Approx.moll (TF082.Approx.ker086 (r k)) u
  have hdiff (k : ℕ) (m : ℕ) : ContDiff ℝ m (h k) :=
    (TF082.Approx.ker086_compact (hrp k)).contDiff_convolution_left (n := m) _
      (TF082.Approx.ker086_diff _ m) hloc
  have hsupp_h (k : ℕ) (x : TF082.X) (hx : (n : ℝ) + 1 < ‖x‖) : h k x = 0 :=
    TF082.Approx.smooth_out (hrp k) (hr1 k) (dCut_supp d n) x hx
  have hcomp (k : ℕ) : HasCompactSupport (h k) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : TF082.X) ((n : ℝ) + 1))
      fun x hx => mem_closedBall_zero_iff.mpr (le_of_not_gt fun hgt => hx (hsupp_h k x hgt))
  have hbdd_h (k : ℕ) (x : TF082.X) : |h k x| ≤ B := moll_bdd_ae (hrp k) hloc hu_bdd x
  have hae : ∀ᵐ x ∂volume, Tendsto (fun k => h k x) atTop (𝓝 (u x)) :=
    TF082.Approx.ker086_ae hrp tendsto_one_div_add_atTop_nhds_zero_nat hloc
  have hqm : AEStronglyMeasurable (fun x => qSec s S (f x) (g x)) volume :=
    ((qSec_measurable s S).comp_aemeasurable (hf.1.prodMk hg.1)).aestronglyMeasurable
  let bound := (Metric.closedBall (0 : TF082.X) ((n : ℝ) + 1)).indicator (fun _ => Q * B * B)
  have hbi : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hRHS_lim : Tendsto (fun k => ∫ x, qSec s S (f x) (g x) * d x * h k x)
      atTop (𝓝 (∫ x, qSec s S (f x) (g x) * d x * u x)) := by
    refine tendsto_integral_of_dominated_convergence bound
      (fun k => (hqm.mul hd_esp.1.aestronglyMeasurable).mul (hdiff k 1).continuous.aestronglyMeasurable)
      hbi (fun k => ?_) ?_
    · filter_upwards [hq_ball, hd_bdd] with x hqx hdx
      by_cases hmem : x ∈ Metric.closedBall (0 : TF082.X) ((n : ℝ) + 1)
      · rw [show bound x = Q * B * B from indicator_of_mem hmem _, Real.norm_eq_abs,
          abs_mul, abs_mul]
        have hnx : ‖x‖ ≤ (n : ℝ) + 1 := mem_closedBall_zero_iff.mp hmem
        exact mul_le_mul (mul_le_mul (hqx hnx) hdx (abs_nonneg _) hQmax_nn)
          (hbdd_h k x) (abs_nonneg _) (mul_nonneg hQmax_nn hB_nn)
      · have hgt : (n : ℝ) + 1 < ‖x‖ := by
          simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hmem
        simp [bound, hmem, hsupp_h k x hgt]
    · filter_upwards [hae] with x hx
      exact hx.const_mul (qSec s S (f x) (g x) * d x)
  have hLHS_lim := moll_Jbilin_tendsto (κ := κ) n hd_esp hB_nn hd_bdd
  have hEq_k (k : ℕ) : Jbilin κ d (h k) = ∫ x, qSec s S (f x) (g x) * d x * h k x :=
    euler_diff_smooth hs hZ hf hg hfc hgc hfm hgm (hdiff k) (hcomp k)
  have hEq_u : Jbilin κ d u = ∫ x, qSec s S (f x) (g x) * d x * u x :=
    tendsto_nhds_unique hLHS_lim (hRHS_lim.congr fun k => (hEq_k k).symm)
  have hInt_u : Integrable (fun x => qSec s S (f x) (g x) * (TF082.Approx.θ n x * (d x) ^ 2)) volume := by
    have hθm : Measurable (TF082.Approx.θ n) := by unfold TF082.Approx.θ; fun_prop
    refine hbi.mono' (hqm.mul (hθm.aestronglyMeasurable.mul (hd_esp.1.aestronglyMeasurable.pow 2))) ?_
    filter_upwards [hq_ball, hd_bdd] with x hqx hdx
    by_cases hmem : x ∈ Metric.closedBall (0 : TF082.X) ((n : ℝ) + 1)
    · rw [show bound x = Q * B * B from indicator_of_mem hmem _, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (TF082.Approx.θ_bounds n x).1, abs_of_nonneg (sq_nonneg (d x))]
      have hnx : ‖x‖ ≤ (n : ℝ) + 1 := mem_closedBall_zero_iff.mp hmem
      have hsq : d x ^ 2 ≤ B * B := by
        rw [← sq_abs, sq]
        exact mul_le_mul hdx hdx (abs_nonneg _) hB_nn
      have hθle : TF082.Approx.θ n x * d x ^ 2 ≤ B * B :=
        (mul_le_of_le_one_left (sq_nonneg _) (TF082.Approx.θ_bounds n x).2).trans hsq
      rw [mul_assoc]
      exact mul_le_mul (hqx hnx) hθle (mul_nonneg (TF082.Approx.θ_bounds n x).1 (sq_nonneg _)) hQmax_nn
    · have hgt : (n : ℝ) + 1 < ‖x‖ := by
        simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hmem
      have hθ0 : TF082.Approx.θ n x = 0 := by
        simp [TF082.Approx.θ, max_eq_left (sub_nonpos.mpr (by linarith : (n : ℝ) ≤ ‖x‖))]
      simp [bound, hmem, hθ0]
  refine ⟨hInt_u, hEq_u.trans ?_⟩
  refine integral_congr_ae (.of_forall fun x => ?_)
  unfold u dCut
  ring

private lemma dCut_Jbilin_tendsto {κ : ℝ} {d : TF082.X → ℝ} (hd : TF086transfer.Espace d) :
    Tendsto (fun n : ℕ => Jbilin κ d (dCut d n)) atTop (𝓝 (TF082.J κ d)) := by
  rw [← Jbilin_diag hd]
  have hL2 : Tendsto (fun n : ℕ => ∫ x, d x * dCut d n x) atTop (𝓝 (∫ x, d x * d x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => d x ^ 2)
      (fun n => (hd.1.integrable_mul (dCut_espace hd n).1).1) hd.1.integrable_sq
      (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · rw [dCut, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (TF082.Approx.θ_bounds n x).1]
      have h1 : TF082.Approx.θ n x * |d x| ≤ |d x| :=
        mul_le_of_le_one_left (abs_nonneg _) (TF082.Approx.θ_bounds n x).2
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (d x))
      simpa only [← sq, sq_abs] using h2
    · exact tendsto_const_nhds.congr' ((dCut_eventually d x).mono fun n hn => by dsimp only; rw [hn])
  have hnear : Tendsto (fun n : ℕ => ∫ z, TF086transfer.near d (dCut d n) z ∂TF086transfer.μ)
      atTop (𝓝 (∫ z, TF086transfer.near d d z ∂TF086transfer.μ)) := by
    let bound := fun z => TF086transfer.near d d z + TF082.Approx.envelope d z
    have hbi : Integrable bound TF086transfer.μ := hd.2.1.add (envelope_int_espace hd)
    refine tendsto_integral_of_dominated_convergence bound
      (fun n => (TF086transfer.near_int hd.1.aestronglyMeasurable
        (dCut_espace hd n).1.aestronglyMeasurable hd.2.1 (dCut_espace hd n).2.1).1)
      hbi (fun n => .of_forall fun z => ?_) (.of_forall fun z => ?_)
    · have hb := TF086transfer.near_bound d (dCut d n) z zero_lt_one
      rw [inv_one, one_mul, one_mul] at hb
      exact hb.trans (add_le_add le_rfl (dCut_near_le d n z))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [dCut_eventually d z.1, dCut_eventually d z.2] with n h1 h2
      simp only [TF086transfer.near, h1, h2]
  have hfar : Tendsto (fun n : ℕ => ∫ z, TF086transfer.far d (dCut d n) z ∂TF086transfer.μ)
      atTop (𝓝 (∫ z, TF086transfer.far d d z ∂TF086transfer.μ)) := by
    let bound := TF086transfer.far (fun x => |d x|) (fun x => |d x|)
    have hbi : Integrable bound TF086transfer.μ :=
      TF086transfer.far_int (espace_abs hd) (espace_abs hd)
    refine tendsto_integral_of_dominated_convergence bound
      (fun n => (TF086transfer.far_int hd (dCut_espace hd n)).1)
      hbi (fun n => .of_forall fun z => ?_) (.of_forall fun z => ?_)
    · unfold bound TF086transfer.far
      split
      · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
          dCut, abs_mul, abs_of_nonneg (TF082.Approx.θ_bounds n z.2).1]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (abs_nonneg _) (TF082.Approx.θ_bounds n z.2).2) (abs_nonneg _)
      · rw [norm_zero]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [dCut_eventually d z.2] with n h2
      simp only [TF086transfer.far, h2]
  unfold Jbilin
  exact ((hL2.const_mul κ).sub (hnear.div_const _)).add (hfar.div_const _)

private lemma secant_self_test {κ s Z : ℝ} (hs : 0 < s) (hZ : 0 < Z)
    {f g : TF082.X → ℝ}
    (hf : TF082.valid f) (hg : TF082.valid g)
    (hfc : TF082.centered f) (hgc : TF082.centered g)
    (hfm : ∀ u, TF082.valid u →
      TF082.J κ u - s * TF082.M u / 2 ≤ TF082.J κ f - s * TF082.M f / 2)
    (hgm : ∀ u, TF082.valid u →
      TF082.J κ u - s * TF082.M u / 2 ≤ TF082.J κ g - s * TF082.M g / 2) :
    let d : TF082.X → ℝ := fun x => (f x - g x) / Z
    let S : ℝ := TF082.J κ f - s * TF082.M f / 2
    Integrable (fun x => qSec s S (f x) (g x) * (d x) ^ 2) volume ∧
    TF082.J κ d = ∫ x, qSec s S (f x) (g x) * (d x) ^ 2 := by
  intro d S
  have hef := ((TF086transfer.adm_iff f).mpr hf).1
  have heg := ((TF086transfer.adm_iff g).mpr hg).1
  have hd_esp : TF086transfer.Espace d := by
    have h := espace_const_mul (espace_sub hef heg) Z⁻¹
    have heq : (fun x => Z⁻¹ * (f x - g x)) = d := by
      funext x; simp [d, div_eq_inv_mul]
    rwa [heq] at h
  obtain ⟨Cs, hCs_nn, hCs⟩ := QDeriv_lower_const hs S
  have hpos_f := pos_ae_of_centered_max hs hf hfc hfm
  have hpos_g := pos_ae_of_centered_max hs hg hgc hgm
  have hq_nn : ∀ᵐ x ∂volume, 0 ≤ qSec s S (f x) (g x) + Cs := by
    filter_upwards [hpos_f, hpos_g] with x hfx hgx
    obtain ⟨ξ, _, _, hξ_pos, hq⟩ := qSec_mvt s S hfx hgx
    rw [hq]
    exact hCs ξ hξ_pos
  let G : TF082.X → ℝ := fun x => (qSec s S (f x) (g x) + Cs) * (d x) ^ 2
  let Gn : ℕ → TF082.X → ℝ := fun n x => TF082.Approx.θ n x * G x
  have hG_nn : ∀ᵐ x ∂volume, 0 ≤ G x := by
    filter_upwards [hq_nn] with x hx
    exact mul_nonneg hx (sq_nonneg _)
  have hGn_nn (n : ℕ) : ∀ᵐ x ∂volume, 0 ≤ Gn n x := by
    filter_upwards [hG_nn] with x hx
    exact mul_nonneg (TF082.Approx.θ_bounds n x).1 hx
  have hθd_int (n : ℕ) : Integrable (fun x => TF082.Approx.θ n x * (d x) ^ 2) volume := by
    have hθm : Measurable (TF082.Approx.θ n) := by unfold TF082.Approx.θ; fun_prop
    refine hd_esp.1.integrable_sq.mono'
      (hθm.aestronglyMeasurable.mul hd_esp.1.integrable_sq.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (TF082.Approx.θ_bounds n x).1 (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (TF082.Approx.θ_bounds n x).2
  have hGn_int (n : ℕ) : Integrable (Gn n) volume := by
    have hcut := (euler_diff_cut hs hZ hf hg hfc hgc hfm hgm n).1
    refine (hcut.add ((hθd_int n).const_mul Cs)).congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply, Gn, G]
    ring
  have hGn_eq (n : ℕ) : (∫ x, Gn n x) = Jbilin κ d (dCut d n) + Cs * ∫ x, TF082.Approx.θ n x * (d x) ^ 2 := by
    have hcut := euler_diff_cut hs hZ hf hg hfc hgc hfm hgm n
    have hrew : (∫ x, Gn n x) =
        ∫ x, (qSec s S (f x) (g x) * (TF082.Approx.θ n x * (d x) ^ 2) +
          Cs * (TF082.Approx.θ n x * (d x) ^ 2)) := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [Gn, G]
      ring
    rw [hrew, integral_add hcut.1 ((hθd_int n).const_mul Cs), integral_const_mul, ← hcut.2]
  have hθd_lim : Tendsto (fun n : ℕ => ∫ x, TF082.Approx.θ n x * (d x) ^ 2)
      atTop (𝓝 (TF082.A d)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => (d x) ^ 2)
      (fun n => (hθd_int n).1) hd_esp.1.integrable_sq (fun n => .of_forall fun x => ?_)
      (.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (TF082.Approx.θ_bounds n x).1 (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (TF082.Approx.θ_bounds n x).2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 + ‖x‖))]
        with n hn
      have h1 : 1 ≤ (n : ℝ) - ‖x‖ := by linarith
      simp [TF082.Approx.θ, max_eq_right (zero_le_one.trans h1), min_eq_left h1]
  have hGn_lim : Tendsto (fun n : ℕ => ∫ x, Gn n x)
      atTop (𝓝 (TF082.J κ d + Cs * TF082.A d)) := by
    have hlim := (dCut_Jbilin_tendsto (κ := κ) hd_esp).add (hθd_lim.const_mul Cs)
    exact hlim.congr fun n => (hGn_eq n).symm
  have hGn_pt : ∀ᵐ x ∂volume, Tendsto (fun n => Gn n x) atTop (𝓝 (G x)) := by
    refine .of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 + ‖x‖))]
      with n hn
    have h1 : 1 ≤ (n : ℝ) - ‖x‖ := by linarith
    simp [Gn, TF082.Approx.θ, max_eq_right (zero_le_one.trans h1), min_eq_left h1]
  obtain ⟨Cbd, hCbd⟩ := hGn_lim.bddAbove_range
  have hG_int : Integrable G volume := by
    refine TF082.l1_closed (C := Cbd) hGn_int hGn_pt fun n => ?_
    have heq : (∫ x, ‖Gn n x‖) = ∫ x, Gn n x := by
      refine integral_congr_ae ?_
      filter_upwards [hGn_nn n] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg hx]
    rw [heq]
    exact hCbd (mem_range_self n)
  have hGn_dct : Tendsto (fun n : ℕ => ∫ x, Gn n x) atTop (𝓝 (∫ x, G x)) := by
    refine tendsto_integral_of_dominated_convergence G (fun n => (hGn_int n).1) hG_int
      (fun n => ?_) hGn_pt
    filter_upwards [hG_nn] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (TF082.Approx.θ_bounds n x).1 hx)]
    exact mul_le_of_le_one_left hx (TF082.Approx.θ_bounds n x).2
  have hG_val : (∫ x, G x) = TF082.J κ d + Cs * TF082.A d :=
    tendsto_nhds_unique hGn_dct hGn_lim
  have hq_int : Integrable (fun x => qSec s S (f x) (g x) * (d x) ^ 2) volume := by
    refine (hG_int.sub (hd_esp.1.integrable_sq.const_mul Cs)).congr (.of_forall fun x => ?_)
    simp only [Pi.sub_apply, G]
    ring
  refine ⟨hq_int, ?_⟩
  have hsub_val : (∫ x, qSec s S (f x) (g x) * (d x) ^ 2) =
      (∫ x, G x) - Cs * TF082.A d := by
    unfold TF082.A
    rw [← integral_const_mul, ← integral_sub hG_int (hd_esp.1.integrable_sq.const_mul Cs)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [G]
    ring
  linarith [hsub_val, hG_val]

/-! ### Section 4: Moment integrability, HLS gap bound, and cutoff energy comparison -/

private lemma abs_diff_mom_int {Z : ℝ} (hZ : 0 < Z) {f g : TF082.X → ℝ}
    (hf : TF082.valid f) (hg : TF082.valid g) :
    let d : TF082.X → ℝ := fun x => (f x - g x) / Z
    Integrable (fun x => TF082.mom |d x|) volume ∧
    Integrable (fun x => TF082.ent |d x|) volume := by
  intro d
  have hZinv : 0 < Z⁻¹ := inv_pos.mpr hZ
  have hmf := (TF082.mom_integral hf hZinv).1
  have hmg := (TF082.mom_integral hg hZinv).1
  have hsf := (hf.mem.const_mul Z⁻¹).integrable_sq
  have hsg := (hg.mem.const_mul Z⁻¹).integrable_sq
  have hmaj : Integrable (fun x =>
      2 * (TF082.mom (Z⁻¹ * f x) + TF082.mom (Z⁻¹ * g x)) +
      2 * ((Z⁻¹ * f x) ^ 2 + (Z⁻¹ * g x) ^ 2)) volume :=
    ((hmf.add hmg).const_mul 2).add ((hsf.add hsg).const_mul 2)
  have hd_mem : MemLp d 2 volume := by
    have h := (hf.mem.sub hg.mem).const_mul Z⁻¹
    have heq : (fun x => Z⁻¹ * (f - g) x) = d := by
      funext x
      simp [d, Pi.sub_apply, div_eq_inv_mul]
    rwa [heq] at h
  have hmom_meas : AEStronglyMeasurable (fun x => TF082.mom |d x|) volume :=
    ((Real.continuous_mul_log.pow 2).measurable.comp_aemeasurable
      hd_mem.abs.aemeasurable).aestronglyMeasurable
  have hmom : Integrable (fun x => TF082.mom |d x|) volume := by
    refine hmaj.mono' hmom_meas ?_
    filter_upwards [hf.2.1, hg.2.1] with x hfx hgx
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ TF082.mom |d x| from sq_nonneg _)]
    have habs : |d x| ≤ Z⁻¹ * max (f x) (g x) := by
      rw [show d x = (f x - g x) / Z from rfl, abs_div, abs_of_pos hZ, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ hZinv.le
      rw [abs_le]
      constructor <;> linarith [le_max_left (f x) (g x), le_max_right (f x) (g x)]
    have h1 := TF082.Approx.mom_le (abs_nonneg (d x)) habs
    have hm1 : 0 ≤ TF082.mom (Z⁻¹ * f x) := sq_nonneg _
    have hm2 : 0 ≤ TF082.mom (Z⁻¹ * g x) := sq_nonneg _
    have hs1 : 0 ≤ (Z⁻¹ * f x) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ (Z⁻¹ * g x) ^ 2 := sq_nonneg _
    rcases le_total (f x) (g x) with hfg | hgf
    · rw [max_eq_right hfg] at h1
      linarith
    · rw [max_eq_left hgf] at h1
      linarith
  have hent_meas : AEStronglyMeasurable (fun x => TF082.ent |d x|) volume :=
    (TF082.ent_cont.measurable.comp_aemeasurable hd_mem.abs.aemeasurable).aestronglyMeasurable
  have hent : Integrable (fun x => TF082.ent |d x|) volume := by
    refine (hd_mem.abs.integrable_sq.add hmom).mono' hent_meas (.of_forall fun x => ?_)
    exact TF082.Approx.ent_le |d x|
  exact ⟨hmom, hent⟩

private lemma secant_hls_gap {κ s Z : ℝ} (hs : 0 < s) (hZ : 0 < Z)
    {f g : TF082.X → ℝ}
    (hf : TF082.valid f) (hg : TF082.valid g)
    (hfc : TF082.centered f) (hgc : TF082.centered g)
    (hfm : ∀ u, TF082.valid u →
      TF082.J κ u - s * TF082.M u / 2 ≤ TF082.J κ f - s * TF082.M f / 2)
    (hgm : ∀ u, TF082.valid u →
      TF082.J κ u - s * TF082.M u / 2 ≤ TF082.J κ g - s * TF082.M g / 2)
    (hmass : TfcTf000.massL2 (fun x => (f x - g x) / Z) = 1)
    (hHLS : ∀ u : TF082.X → ℝ, TF086transfer.Espace u → (∀ᵐ x ∂volume, 0 ≤ u x) →
      TF082.A u = 1 → Integrable (fun x => TF082.mom (u x)) volume →
      TF082.J κ u + (2 / 3) * TF082.Ent u ≤ Dot042.threshold 3) :
    let d : TF082.X → ℝ := fun x => (f x - g x) / Z
    let S : ℝ := TF082.J κ f - s * TF082.M f / 2
    TF082.J κ (fun x => |d x|) - TF082.J κ d ≤
      (Dot042.threshold 3 - S + (5 / 8) * s - 4 / 3) +
        (2 / 3) * Real.exp 3 * ∫ x, (f x + g x) * |d x| := by
  intro d S
  have hef := ((TF086transfer.adm_iff f).mpr hf).1
  have heg := ((TF086transfer.adm_iff g).mpr hg).1
  have hd_esp : TF086transfer.Espace d := by
    have h := espace_const_mul (espace_sub hef heg) Z⁻¹
    have heq : (fun x => Z⁻¹ * (f x - g x)) = d := by
      funext x; simp [d, div_eq_inv_mul]
    rwa [heq] at h
  have hd_abs_esp : TF086transfer.Espace (fun x => |d x|) := espace_abs hd_esp
  have hAd : TF082.A d = 1 := by
    have heq : TF082.A d = TfcTf000.massL2 d := by
      unfold TF082.A TfcTf000.massL2 TfcTf000.lebesgue
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [sq_abs]
    rw [heq, hmass]
  have hAd_abs : TF082.A (fun x => |d x|) = 1 := by
    unfold TF082.A at hAd ⊢
    simpa only [sq_abs] using hAd
  obtain ⟨hmom, hent⟩ := abs_diff_mom_int hZ hf hg
  have hhls := hHLS (fun x => |d x|) hd_abs_esp (.of_forall fun _ => abs_nonneg _) hAd_abs hmom
  obtain ⟨hq_int, hJ_eq⟩ := secant_self_test hs hZ hf hg hfc hgc hfm hgm
  have hpos_f := pos_ae_of_centered_max hs hf hfc hfm
  have hpos_g := pos_ae_of_centered_max hs hg hgc hgm
  have hpair_int : Integrable (fun x => (f x + g x) * |d x|) volume :=
    (hf.mem.add hg.mem).integrable_mul hd_abs_esp.1
  let c1 : ℝ := S + 4 / 3 - (5 / 8) * s
  let c2 : ℝ := (2 / 3) * Real.exp 3
  have hlow_int : Integrable (fun x => c1 * (d x) ^ 2 - c2 * ((f x + g x) * |d x|)) volume :=
    (hd_esp.1.integrable_sq.const_mul c1).sub (hpair_int.const_mul c2)
  have hhigh_int : Integrable (fun x => qSec s S (f x) (g x) * (d x) ^ 2 +
      (2 / 3) * TF082.ent |d x|) volume :=
    hq_int.add (hent.const_mul (2 / 3))
  have hmono : (∫ x, (c1 * (d x) ^ 2 - c2 * ((f x + g x) * |d x|))) ≤
      ∫ x, (qSec s S (f x) (g x) * (d x) ^ 2 + (2 / 3) * TF082.ent |d x|) := by
    refine integral_mono_ae hlow_int hhigh_int ?_
    filter_upwards [hpos_f, hpos_g] with x hfx hgx
    have hp := qSec_pointwise_lower hs S hfx hgx (abs_nonneg (d x))
    rw [sq_abs] at hp
    simpa only [c1, c2, mul_assoc] using hp
  rw [integral_sub (hd_esp.1.integrable_sq.const_mul c1) (hpair_int.const_mul c2),
    integral_const_mul, integral_const_mul,
    integral_add hq_int (hent.const_mul (2 / 3)), integral_const_mul] at hmono
  change c1 * TF082.A d - c2 * (∫ x, (f x + g x) * |d x|) ≤
    (∫ x, qSec s S (f x) (g x) * (d x) ^ 2) + (2 / 3) * TF082.Ent (fun x => |d x|) at hmono
  rw [hAd, mul_one, ← hJ_eq] at hmono
  unfold c1 c2 at hmono
  linarith

private lemma cutoff_energy_le_J_gap {κ δ : ℝ} (hδ : 0 < δ) {u : TF082.X → ℝ}
    (hu : TF086transfer.Espace u) :
    TfcTf000.AlphaZero.pairEnergy (TfcTf000.AlphaZero.cutoffNearKernel 3 δ) |u| |u| -
      TfcTf000.AlphaZero.pairEnergy (TfcTf000.AlphaZero.cutoffNearKernel 3 δ) u u ≤
      TF082.σ * (TF082.J κ (fun x => |u x|) - TF082.J κ u) := by
  have ha := espace_abs hu
  let K := TfcTf000.AlphaZero.cutoffNearKernel 3 δ
  have hK_int : Integrable K (TfcTf000.lebesgue 3) :=
    TfcTf000.AlphaZero.cutoffNearKernel_integrable hδ
  have hi_abs : Integrable (TfcTf000.AlphaZero.pairIntegrand K |u| |u|) TF086transfer.μ :=
    TfcTf000.AlphaZero.pairIntegrable_L2_L1 hu.1.abs hK_int
  have hi_u : Integrable (TfcTf000.AlphaZero.pairIntegrand K u u) TF086transfer.μ :=
    TfcTf000.AlphaZero.pairIntegrable_L2_L1 hu.1 hK_int
  have hpt : ∀ z : TF082.X × TF082.X,
      TfcTf000.AlphaZero.pairIntegrand K |u| |u| z -
        TfcTf000.AlphaZero.pairIntegrand K u u z ≤
      (TF086transfer.near u u z -
        TF086transfer.near (fun x => |u x|) (fun x => |u x|) z) / 2 := by
    intro z
    have hdiff_nn : 0 ≤ |u z.1| * |u z.2| - u z.1 * u z.2 := by
      rw [← abs_mul]
      exact sub_nonneg.mpr (le_abs_self _)
    have hsq_id : (u z.1 - u z.2) * (u z.1 - u z.2) -
        (|u z.1| - |u z.2|) * (|u z.1| - |u z.2|) =
        2 * (|u z.1| * |u z.2| - u z.1 * u z.2) := by
      have h1 : |u z.1| * |u z.1| = u z.1 * u z.1 := by rw [← sq, ← sq, sq_abs]
      have h2 : |u z.2| * |u z.2| = u z.2 * u z.2 := by rw [← sq, ← sq, sq_abs]
      linarith
    by_cases hlt : ‖z.1 - z.2‖ < 1
    · by_cases hgt : δ < ‖z.1 - z.2‖
      · have hKval : K (z.1 - z.2) = (‖z.1 - z.2‖ ^ 3)⁻¹ := by
          unfold K TfcTf000.AlphaZero.cutoffNearKernel TfcTf000.AlphaZero.criticalNearKernel
          rw [indicator_of_mem (show z.1 - z.2 ∈ {w : TF082.X | δ < ‖w‖} from hgt),
            indicator_of_mem (mem_ball_zero_iff.mpr hlt), zero_sub,
            Real.rpow_neg (norm_nonneg _)]
          norm_cast
        simp only [TfcTf000.AlphaZero.pairIntegrand, Pi.abs_apply, hKval,
          TF086transfer.near, hlt, ite_true]
        rw [← sub_div, hsq_id]
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring_nf
        exact le_rfl
      · have hKval : K (z.1 - z.2) = 0 := by
          unfold K TfcTf000.AlphaZero.cutoffNearKernel
          exact indicator_of_notMem hgt _
        simp only [TfcTf000.AlphaZero.pairIntegrand, Pi.abs_apply, hKval,
          mul_zero, zero_mul, sub_self]
        exact div_nonneg (sub_nonneg.mpr (near_abs_le u z)) two_pos.le
    · have hKval : K (z.1 - z.2) = 0 := by
        unfold K TfcTf000.AlphaZero.cutoffNearKernel TfcTf000.AlphaZero.criticalNearKernel
        by_cases hgt : δ < ‖z.1 - z.2‖
        · rw [indicator_of_mem (show z.1 - z.2 ∈ {w : TF082.X | δ < ‖w‖} from hgt),
            indicator_of_notMem (by simpa [mem_ball_zero_iff] using hlt)]
        · exact indicator_of_notMem hgt _
      simp only [TfcTf000.AlphaZero.pairIntegrand, Pi.abs_apply, hKval,
        mul_zero, zero_mul, sub_self, TF086transfer.near, hlt, ite_false, zero_div, le_refl]
  have h1 : TfcTf000.AlphaZero.pairEnergy K |u| |u| - TfcTf000.AlphaZero.pairEnergy K u u ≤
      ((∫ z, TF086transfer.near u u z ∂TF086transfer.μ) -
        (∫ z, TF086transfer.near (fun x => |u x|) (fun x => |u x|) z ∂TF086transfer.μ)) / 2 := by
    unfold TfcTf000.AlphaZero.pairEnergy
    change (∫ z, TfcTf000.AlphaZero.pairIntegrand K |u| |u| z ∂TF086transfer.μ) -
      (∫ z, TfcTf000.AlphaZero.pairIntegrand K u u z ∂TF086transfer.μ) ≤ _
    rw [← integral_sub hi_abs hi_u, ← integral_sub hu.2.1 ha.2.1, ← integral_div]
    exact integral_mono (hi_abs.sub hi_u) ((hu.2.1.sub ha.2.1).div_const 2) hpt
  have hfar : (∫ z, TF086transfer.far u u z ∂TF086transfer.μ) ≤
      ∫ z, TF086transfer.far (fun x => |u x|) (fun x => |u x|) z ∂TF086transfer.μ := by
    refine integral_mono (TF086transfer.far_int hu hu) (TF086transfer.far_int ha ha) fun z => ?_
    unfold TF086transfer.far
    split
    · apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← abs_mul]
      exact le_abs_self _
    · exact le_rfl
  have hσ := sigma_pos
  have h2 : ((∫ z, TF086transfer.near u u z ∂TF086transfer.μ) -
      (∫ z, TF086transfer.near (fun x => |u x|) (fun x => |u x|) z ∂TF086transfer.μ)) / 2 ≤
      TF082.σ * (TF082.J κ (fun x => |u x|) - TF082.J κ u) := by
    rw [J_abs_sub_eq hu, mul_add]
    have hc1 : TF082.σ * (((∫ z, TF086transfer.near u u z ∂TF086transfer.μ) -
        (∫ z, TF086transfer.near (fun x => |u x|) (fun x => |u x|) z ∂TF086transfer.μ)) /
        (2 * TF082.σ)) =
        ((∫ z, TF086transfer.near u u z ∂TF086transfer.μ) -
        (∫ z, TF086transfer.near (fun x => |u x|) (fun x => |u x|) z ∂TF086transfer.μ)) / 2 := by
      field_simp [hσ.ne']
    have hc2 : 0 ≤ TF082.σ * (((∫ z, TF086transfer.far (fun x => |u x|)
        (fun x => |u x|) z ∂TF086transfer.μ) -
        (∫ z, TF086transfer.far u u z ∂TF086transfer.μ)) / TF082.σ) :=
      mul_nonneg hσ.le (div_nonneg (sub_nonneg.mpr hfar) hσ.le)
    linarith
  exact h1.trans h2

private lemma weak_abs_vanish_espace {κ B : ℝ} {d : ℕ → TF082.X → ℝ} {w : TF082.X → ℝ}
    (hd : ∀ i, TF086transfer.Espace (d i))
    (h1 : ∀ i, TfcTf000.massL2 (d i) = 1)
    (hb : ∀ᶠ i in atTop, TF082.J κ (fun x => |d i x|) - TF082.J κ (d i) ≤ B)
    (hzero : Dot042.WeakTo d 0)
    (hw_mem : MemLp w 2 volume)
    (hw : Dot042.WeakTo (fun i => |d i|) w) :
    w =ᵐ[volume] 0 := by
  have hz (S : Set TF082.X) (hs : MeasurableSet S) (hfin : volume S ≠ ⊤) :
      S.indicator w =ᵐ[volume] 0 := by
    refine Dot042.cutoff_vanish (N := 3) (by decide) (hw_mem.indicator hs.nullMeasurableSet)
      (B := TF082.σ * B) fun δ hδ => ?_
    let K := TfcTf000.AlphaZero.cutoffNearKernel 3 δ
    have ht {F : ℕ → TfcTf000.Profile 3} {g : TfcTf000.Profile 3}
        (hF : ∀ i, MemLp (F i) 2 volume) (hM : ∀ i, TfcTf000.massL2 (F i) = 1)
        (hg : MemLp g 2 volume) (h : Dot042.WeakTo F g) :
        Tendsto (fun i => TfcTf000.AlphaZero.pairEnergy K (S.indicator (F i)) (S.indicator (F i)))
          atTop (𝓝 (TfcTf000.AlphaZero.pairEnergy K (S.indicator g) (S.indicator g))) :=
      Dot042.weak_pair_limit (Dot042.cutoff_meas 3 δ)
        (TfcTf000.AlphaZero.cutoffNearKernel_integrable hδ) (Dot042.cutoff_L2 hδ) hs hfin
        (fun i => (hF i).indicator hs.nullMeasurableSet)
        (fun i => (TfcTf000.CriticalProfile.massL2_indicator_le (hF i) hs).trans_eq (hM i))
        (fun _ _ hx => indicator_of_notMem hx _)
        (hg.indicator hs.nullMeasurableSet)
        (fun _ hx => indicator_of_notMem hx _) (h.cut hs)
    have hu := ht (fun i => (hd i).1.abs) (fun i => (Dot042.mass_abs _).trans (h1 i)) hw_mem hw
    have hl := ht (fun i => (hd i).1) h1 (MemLp.zero ..) hzero
    have he : TfcTf000.AlphaZero.pairEnergy K (S.indicator (0 : TfcTf000.Profile 3))
        (S.indicator 0) = 0 := by
      simp [TfcTf000.AlphaZero.pairEnergy, TfcTf000.AlphaZero.pairIntegrand]
    have hlim := hu.sub hl
    rw [he, sub_zero] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [hb] with i hi
    exact (Dot042.cut_gap (hd i).1 hs hδ).trans
      ((cutoff_energy_le_J_gap (κ := κ) hδ (hd i)).trans
        (mul_le_mul_of_nonneg_left hi sigma_pos.le))
  have hball (n : ℕ) := hz (Metric.ball (0 : TF082.X) n) measurableSet_ball measure_ball_lt_top.ne
  filter_upwards [ae_all_iff.mpr hball] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact (indicator_of_mem (show x ∈ Metric.ball (0 : TF082.X) n by simpa using hn) w).symm.trans
    (hx n)

private lemma sum_abs_pairing_tendsto_zero {f g d : ℕ → TF082.X → ℝ}
    (hf_mem : ∀ i, MemLp (f i) 2 volume) (hg_mem : ∀ i, MemLp (g i) 2 volume)
    (hd_mem : ∀ i, MemLp (d i) 2 volume) (hd_mass : ∀ i, TfcTf000.massL2 (d i) = 1)
    (hf_l2 : Tendsto (fun i => ∫ x, (f i x - Dot042.bubble 3 x) ^ 2) atTop (𝓝 0))
    (hg_l2 : Tendsto (fun i => ∫ x, (g i x - Dot042.bubble 3 x) ^ 2) atTop (𝓝 0))
    (hw0 : Dot042.WeakTo (fun i => |d i|) 0) :
    Tendsto (fun i => ∫ x, (f i x + g i x) * |d i x|) atTop (𝓝 0) := by
  let b := Dot042.bubble 3
  have hb_mem : MemLp b 2 volume := Dot042.bubble_l2 3 (by decide)
  have herr {u : ℕ → TF082.X → ℝ} (hu_mem : ∀ i, MemLp (u i) 2 volume)
      (hu_l2 : Tendsto (fun i => ∫ x, (u i x - b x) ^ 2) atTop (𝓝 0)) :
      Tendsto (fun i => ∫ x, (u i x - b x) * |d i x|) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun i => Real.sqrt (∫ x, (u i x - b x) ^ 2)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hu_l2.sqrt
    refine squeeze_zero_norm (a := fun i => Real.sqrt (∫ x, (u i x - b x) ^ 2)) (fun i => ?_) hsqrt
    rw [Real.norm_eq_abs]
    have hsq := Dot042.square_pair_bound ((hu_mem i).sub hb_mem) (hd_mem i).abs
    have hm1 : TfcTf000.massL2 (u i - b) = ∫ x, (u i x - b x) ^ 2 := by
      unfold TfcTf000.massL2 TfcTf000.lebesgue
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [Pi.sub_apply, sq_abs]
    have hm2 : TfcTf000.massL2 |d i| = 1 := (Dot042.mass_abs (d i)).trans (hd_mass i)
    rw [hm1, hm2, mul_one] at hsq
    simp only [Pi.sub_apply, Pi.abs_apply] at hsq
    exact Real.abs_le_sqrt hsq
  have h1 := herr hf_mem hf_l2
  have h2 := herr hg_mem hg_l2
  have h3 : Tendsto (fun i => ∫ x, (2 * b x) * |d i x|) atTop (𝓝 0) := by
    have hw := hw0 (fun x => 2 * b x) (hb_mem.const_mul 2)
    simpa only [Pi.zero_apply, mul_zero, integral_zero, Pi.abs_apply] using hw
  have hsum : Tendsto (fun i =>
      ((∫ x, (f i x - b x) * |d i x|) + (∫ x, (g i x - b x) * |d i x|)) +
        (∫ x, (2 * b x) * |d i x|)) atTop (𝓝 0) := by
    simpa only [add_zero] using (h1.add h2).add h3
  refine hsum.congr fun i => ?_
  have hi1 : Integrable (fun x => (f i x - b x) * |d i x|) volume :=
    ((hf_mem i).sub hb_mem).integrable_mul (hd_mem i).abs
  have hi2 : Integrable (fun x => (g i x - b x) * |d i x|) volume :=
    ((hg_mem i).sub hb_mem).integrable_mul (hd_mem i).abs
  have hi12 : Integrable (fun x => (f i x - b x) * |d i x| + (g i x - b x) * |d i x|) volume :=
    hi1.add hi2
  have hi3 : Integrable (fun x => (2 * b x) * |d i x|) volume :=
    (hb_mem.const_mul 2).integrable_mul (hd_mem i).abs
  change ((∫ x, (f i x - b x) * |d i x|) + (∫ x, (g i x - b x) * |d i x|)) +
      (∫ x, (2 * b x) * |d i x|) = ∫ x, (f i x + g i x) * |d i x|
  rw [← integral_add hi1 hi2, ← integral_add hi12 hi3]
  refine integral_congr_ae (.of_forall fun x => ?_)
  ring

private lemma pair_sum_le_two {f g d : TF082.X → ℝ}
    (hf : TF082.valid f) (hg : TF082.valid g)
    (hd_mem : MemLp d 2 volume) (hd_mass : TfcTf000.massL2 d = 1) :
    (∫ x, (f x + g x) * |d x|) ≤ 2 := by
  have hmass_val {u : TF082.X → ℝ} (hu : TF082.valid u) : TfcTf000.massL2 u = 1 := by
    unfold TfcTf000.massL2 TfcTf000.lebesgue
    have h : (∫ x, |u x| ^ (2 : ℕ)) = TF082.A u := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [sq_abs]
    rw [h]
    exact hu.2.2.2.2.1
  have h1 : (∫ x, f x * |d x|) ≤ 1 := by
    have hsq := Dot042.square_pair_bound hf.mem hd_mem.abs
    rw [hmass_val hf, Dot042.mass_abs d, hd_mass, mul_one] at hsq
    simp only [Pi.abs_apply] at hsq
    nlinarith [sq_nonneg ((∫ x, f x * |d x|) - 1)]
  have h2 : (∫ x, g x * |d x|) ≤ 1 := by
    have hsq := Dot042.square_pair_bound hg.mem hd_mem.abs
    rw [hmass_val hg, Dot042.mass_abs d, hd_mass, mul_one] at hsq
    simp only [Pi.abs_apply] at hsq
    nlinarith [sq_nonneg ((∫ x, g x * |d x|) - 1)]
  have hrew : (∫ x, (f x + g x) * |d x|) = (∫ x, f x * |d x|) + ∫ x, g x * |d x| := by
    have hfi : Integrable (fun x => f x * |d x|) volume := hf.mem.integrable_mul hd_mem.abs
    have hgi : Integrable (fun x => g x * |d x|) volume := hg.mem.integrable_mul hd_mem.abs
    rw [← integral_add hfi hgi]
    refine integral_congr_ae (.of_forall fun x => ?_)
    ring
  linarith

/-! ### Main theorem -/

theorem diff_nonvanish {κ : ℝ}
    (hκ : κ = -((deriv Real.Gamma (3 / 2) / Real.Gamma (3 / 2)) +
      (deriv Real.Gamma 1 / Real.Gamma 1)) / 2 - Real.log 2)
    {s : ℕ → ℝ} {f g d : ℕ → TF082.X → ℝ} {Z : ℕ → ℝ} {v : TF082.X → ℝ}
    (hs_pos : ∀ j, 0 < s j)
    (hs_tend : Tendsto s atTop (𝓝 0))
    (hf_val : ∀ j, TF082.valid (f j))
    (hg_val : ∀ j, TF082.valid (g j))
    (hf_cen : ∀ j, TF082.centered (f j))
    (hg_cen : ∀ j, TF082.centered (g j))
    (hf_max : ∀ j u, TF082.valid u →
      TF082.J κ u - s j * TF082.M u / 2 ≤ TF082.J κ (f j) - s j * TF082.M (f j) / 2)
    (hg_max : ∀ j u, TF082.valid u →
      TF082.J κ u - s j * TF082.M u / 2 ≤ TF082.J κ (g j) - s j * TF082.M (g j) / 2)
    (hS_tend : Tendsto (fun j => TF082.J κ (f j) - s j * TF082.M (f j) / 2) atTop (𝓝 (Dot042.threshold 3)))
    (hf_l2 : Tendsto (fun j => ∫ x, (f j x - Dot042.bubble 3 x) ^ 2) atTop (𝓝 0))
    (hg_l2 : Tendsto (fun j => ∫ x, (g j x - Dot042.bubble 3 x) ^ 2) atTop (𝓝 0))
    (hZ_pos : ∀ j, 0 < Z j)
    (hd_def : ∀ j x, d j x = (f j x - g j x) / Z j)
    (hd_mass : ∀ j, TfcTf000.massL2 (d j) = 1)
    (hv_mem : MemLp v 2 volume)
    (hv_weak : Dot042.WeakTo d v)
    (hHLS : ∀ u : TF082.X → ℝ, TF086transfer.Espace u → (∀ᵐ x ∂volume, 0 ≤ u x) →
      TF082.A u = 1 → Integrable (fun x => TF082.mom (u x)) volume →
      TF082.J κ u + (2 / 3) * TF082.Ent u ≤ Dot042.threshold 3) :
    ¬ (v =ᵐ[volume] (fun _ => 0)) := by
  have _ := hκ
  have _ := hv_mem
  intro hv0
  have hd_eq (j : ℕ) : d j = fun x => (f j x - g j x) / Z j := funext (hd_def j)
  have hd_esp (j : ℕ) : TF086transfer.Espace (d j) := by
    rw [hd_eq j]
    have hef := ((TF086transfer.adm_iff (f j)).mpr (hf_val j)).1
    have heg := ((TF086transfer.adm_iff (g j)).mpr (hg_val j)).1
    have h := espace_const_mul (espace_sub hef heg) (Z j)⁻¹
    have heq : (fun x => (Z j)⁻¹ * (f j x - g j x)) = fun x => (f j x - g j x) / Z j := by
      funext x; simp [div_eq_inv_mul]
    rwa [heq] at h
  have hgap (j : ℕ) :
      TF082.J κ (fun x => |d j x|) - TF082.J κ (d j) ≤
        (Dot042.threshold 3 - (TF082.J κ (f j) - s j * TF082.M (f j) / 2) +
          (5 / 8) * s j - 4 / 3) +
        (2 / 3) * Real.exp 3 * ∫ x, (f j x + g j x) * |d j x| := by
    have h := secant_hls_gap (hs_pos j) (hZ_pos j) (hf_val j) (hg_val j)
      (hf_cen j) (hg_cen j) (hf_max j) (hg_max j)
      (by simpa only [← hd_eq j] using hd_mass j) hHLS
    simpa only [← hd_def j, ← hd_eq j] using h
  have herr_tend : Tendsto (fun j =>
      Dot042.threshold 3 - (TF082.J κ (f j) - s j * TF082.M (f j) / 2) + (5 / 8) * s j)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun j =>
        Dot042.threshold 3 - (TF082.J κ (f j) - s j * TF082.M (f j) / 2)) atTop (𝓝 0) := by
      simpa only [sub_self] using hS_tend.const_sub (Dot042.threshold 3)
    have h2 : Tendsto (fun j => (5 / 8 : ℝ) * s j) atTop (𝓝 0) := by
      simpa only [mul_zero] using hs_tend.const_mul (5 / 8 : ℝ)
    simpa only [add_zero] using h1.add h2
  have hsmall : ∀ᶠ j in atTop,
      Dot042.threshold 3 - (TF082.J κ (f j) - s j * TF082.M (f j) / 2) + (5 / 8) * s j < 1 / 3 :=
    herr_tend.eventually_lt_const (by norm_num)
  have hJ_bdd : ∀ᶠ j in atTop,
      TF082.J κ (fun x => |d j x|) - TF082.J κ (d j) ≤ (4 / 3) * Real.exp 3 := by
    filter_upwards [hsmall] with j hj
    have h2 := pair_sum_le_two (hf_val j) (hg_val j) (hd_esp j).1 (hd_mass j)
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (2 / 3) * Real.exp 3)
    linarith [hgap j]
  have hlow_pair : ∀ᶠ j in atTop,
      1 ≤ (2 / 3) * Real.exp 3 * ∫ x, (f j x + g j x) * |d j x| := by
    filter_upwards [hsmall] with j hj
    have hnn : 0 ≤ TF082.J κ (fun x => |d j x|) - TF082.J κ (d j) :=
      sub_nonneg.mpr (J_le_J_abs (hd_esp j))
    linarith [hgap j]
  have hd0 : Dot042.WeakTo d 0 := hv_weak.zero hv0
  obtain ⟨φ, hφ, w, hw_mem, hw_weak⟩ := Dot042.weak_extract
    (H := fun j => |d j|) (fun j => (hd_esp j).1.abs)
    (fun j => (Dot042.mass_abs (d j)).trans (hd_mass j))
  have hφ_top : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hd0_sub : Dot042.WeakTo (d ∘ φ) 0 :=
    fun u hu => (hd0 u hu).comp hφ_top
  have hw_zero : w =ᵐ[volume] 0 :=
    weak_abs_vanish_espace (κ := κ) (B := (4 / 3) * Real.exp 3)
      (fun i => hd_esp (φ i)) (fun i => hd_mass (φ i))
      (hφ_top.eventually hJ_bdd) hd0_sub hw_mem hw_weak
  have hw0 : Dot042.WeakTo (fun i => |d (φ i)|) 0 := hw_weak.zero hw_zero
  have hpair_zero : Tendsto (fun i => ∫ x, (f (φ i) x + g (φ i) x) * |d (φ i) x|)
      atTop (𝓝 0) :=
    sum_abs_pairing_tendsto_zero
      (fun i => (hf_val (φ i)).mem) (fun i => (hg_val (φ i)).mem)
      (fun i => (hd_esp (φ i)).1) (fun i => hd_mass (φ i))
      (hf_l2.comp hφ_top) (hg_l2.comp hφ_top) hw0
  have hscaled_zero : Tendsto
      (fun i => (2 / 3) * Real.exp 3 * ∫ x, (f (φ i) x + g (φ i) x) * |d (φ i) x|)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hpair_zero.const_mul ((2 / 3) * Real.exp 3)
  have hcontra : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto hscaled_zero (hφ_top.eventually hlow_pair)
  norm_num at hcontra

end TF085

end
