import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Defs

noncomputable section
open Set MeasureTheory Filter Metric Real
namespace Shift18.Sig

abbrev seg := Icc (0:ℝ) (2*Real.pi)
abbrev μ := (volume : Measure ℝ).restrict seg
abbrev disk := closedBall (0:ℂ) 40
def W (f : ℂ → ℂ) (m t : ℝ) := Real.log ‖f t‖ - Real.log m

theorem in_seg {x : ℝ} (hx : x ∈ seg) : ‖(x:ℂ)‖ ≤ 7 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact hx.2.trans (by linarith [Real.pi_lt_d2])

theorem in_disk {x : ℝ} (hx : x ∈ seg) : (x : ℂ) ∈ disk := by
  rw [disk,mem_closedBall,dist_zero_right]
  exact (in_seg hx).trans (by norm_num)

theorem mass_seg : μ.real univ ≤ 7 := by
  rw [μ, Measure.real, Measure.restrict_apply_univ, ← Measure.real,seg,Real.volume_real_Icc]
  exact max_le (by linarith [Real.pi_lt_d2]) (by norm_num)

theorem meas {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk) (m : ℝ) :
    AEMeasurable (W f m) μ := by
  have h : ContinuousOn (fun t : ℝ => ‖f t‖) seg :=
    (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun _ hx => in_disk hx)).norm
  exact (h.aemeasurable measurableSet_Icc).log.sub_const _

private def loss (x : ℝ) := |x| ^ (-(1/2) : ℝ)

private theorem loss_pos (x : ℝ) : 0 ≤ loss x :=
  Real.rpow_nonneg (abs_nonneg _) _

private theorem loss_int (a b : ℝ) : IntervalIntegrable loss volume a b := by
  refine intervalIntegrable_of_even ?_ ?_
  · intro x; simp [loss]
  · intro x hx
    refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x)
      (r := -(1/2)) (by norm_num)).congr ?_
    intro t ht
    rw [uIoc_of_le hx.le] at ht
    exact (congrArg (fun s : ℝ => s ^ (-(1/2) : ℝ)) (abs_of_nonneg ht.1.le)).symm

theorem sq_loss {x : ℝ} (hx : x ≠ 0) (hb : |x| ≤ 7) :
    (Real.log |x|)^2 ≤ 49 + 16 * loss x := by
  have hp := abs_pos.mpr hx
  by_cases h : 1 ≤ |x|
  · have h1 := Real.log_nonneg h
    have h2 := Real.log_le_sub_one_of_pos hp
    nlinarith [loss_pos x]
  · have h0 : 0 ≤ -Real.log |x| := neg_nonneg.mpr (Real.log_nonpos hp.le (le_of_not_ge h))
    have k := Real.log_le_rpow_div (inv_nonneg.mpr hp.le) (show (0:ℝ)<1/4 by norm_num)
    rw [Real.log_inv, Real.inv_rpow hp.le, ←Real.rpow_neg hp.le] at k
    have hk := pow_le_pow_left₀ h0 k 2
    rw [neg_sq,div_pow,←Real.rpow_mul_natCast hp.le] at hk
    have he : -(1/4:ℝ)*(↑(2:ℕ):ℝ) = -(1/2:ℝ) := by norm_num
    rw [he] at hk
    rw [show (1/4:ℝ)^2=1/16 by norm_num,div_div_eq_mul_div,div_one] at hk
    unfold loss
    linarith

theorem log_square_shift :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ seg, Integrable (fun x => (Real.log |x-a|)^2) μ ∧
      (∫ x, (Real.log |x-a|)^2 ∂μ) ≤ K := by
  let D := ∫ x in (-7:ℝ)..7, loss x
  have hD : 0 ≤ D := intervalIntegral.integral_nonneg (by norm_num) (fun x _ => loss_pos x)
  refine ⟨7*49+16*D,by positivity,?_⟩
  intro a ha
  have hpi : (0:ℝ) ≤ 2 * Real.pi := by positivity
  have ha' := ha.1
  have ha'' := ha.2
  have hi : Integrable (fun x => loss (x-a)) μ := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mp
    have h := (loss_int (0-a) (2*Real.pi-a)).comp_sub_right a
    simpa only [sub_add_cancel] using h
  have hb : (∫ x, loss (x-a) ∂μ) ≤ D := by
    unfold μ seg
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hpi,
      intervalIntegral.integral_comp_sub_right]
    apply intervalIntegral.integral_mono_interval _ _ _
      (Eventually.of_forall loss_pos) (loss_int (-7) 7)
    all_goals linarith [Real.pi_lt_d2]
  have hM : AEMeasurable (fun x : ℝ => (Real.log |x-a|)^2) μ := by fun_prop
  have hm : ∀ᵐ x ∂μ, (Real.log |x-a|)^2 ≤ 49 + 16 * loss (x-a) := by
    filter_upwards [Measure.ae_ne μ a,ae_restrict_mem (μ := volume)
        (show MeasurableSet seg from measurableSet_Icc)] with x hx h
    apply sq_loss (sub_ne_zero.mpr hx)
    rw [abs_le]
    constructor <;> linarith [h.1,h.2,Real.pi_lt_d2]
  have hmaj : Integrable (fun x => 49 + 16 * loss (x-a)) μ :=
    (integrable_const (49:ℝ)).add (hi.const_mul 16)
  have hsq : Integrable (fun x : ℝ => (Real.log |x-a|)^2) μ :=
    hmaj.mono' hM.aestronglyMeasurable (hm.mono fun x h => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log |x-a|))] using h)
  refine ⟨hsq,(integral_mono_ae hsq hmaj hm).trans ?_⟩
  rw [integral_add (integrable_const _) (hi.const_mul 16), integral_const, smul_eq_mul,
    integral_const_mul]
  linarith [mass_seg]

end Shift18.Sig
