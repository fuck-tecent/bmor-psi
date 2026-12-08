import Conjectures.Erdos.P1038.Part001L

section
open Set Filter Interval MeasureTheory
open scoped Topology
namespace Erdos1038
noncomputable section
def circleCorrectionIntegrand (X t : ℝ) : ℝ :=
  (1 - t) * Real.log (Real.sinc (X * t))
def circleCorrection (X : ℝ) : ℝ :=
  Real.log (2 * Real.pi) - 3 / 2 +
    2 * ∫ t in (0 : ℝ)..1, circleCorrectionIntegrand X t
lemma intervalIntegrable_mul_log_zero_one :
    IntervalIntegrable (fun t : ℝ ↦ t * Real.log t) volume 0 1 := by
  exact intervalIntegral.intervalIntegrable_log'.continuousOn_mul
    continuousOn_id
lemma integral_mul_log_zero_one :
    (∫ t : ℝ in 0..1, t * Real.log t) = -(1 / 4 : ℝ) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (f := fun t : ℝ ↦ t ^ 2 / 2 * Real.log t - t ^ 2 / 4)
    (fa := 0) (fb := -(1 / 4 : ℝ))
    (hint := intervalIntegrable_mul_log_zero_one)]
  · norm_num
  · norm_num
  · intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    convert! (((hasDerivAt_pow 2 t).div_const 2).mul
      (Real.hasDerivAt_log ht0)).sub ((hasDerivAt_pow 2 t).div_const 4) using 1
    field_simp [ht0]
    ring
  · have hlogpow := tendsto_log_mul_rpow_nhdsGT_zero
      (show (0 : ℝ) < 2 by norm_num)
    have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hpow : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using! hid.pow 2
    have hfirst : Tendsto (fun t : ℝ ↦ t ^ 2 / 2 * Real.log t)
        (𝓝[>] 0) (𝓝 0) := by
      convert! hlogpow.const_mul (1 / 2 : ℝ) using 1
      · funext t
        rw [Real.rpow_two]
        ring
      · norm_num
    have hsecond : Tendsto (fun t : ℝ ↦ t ^ 2 / 4)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using! hpow.div_const 4
    simpa using! hfirst.sub hsecond
  · have hc : ContinuousAt
        (fun t : ℝ ↦ t ^ 2 / 2 * Real.log t - t ^ 2 / 4) 1 :=
      (((continuousAt_id.pow 2).div_const 2).mul
        (Real.continuousAt_log (by norm_num))).sub
        ((continuousAt_id.pow 2).div_const 4)
    simpa using! tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
lemma integral_one_sub_mul_log_zero_one :
    (∫ t : ℝ in 0..1, (1 - t) * Real.log t) = -(3 / 4 : ℝ) := by
  rw [show (fun t : ℝ ↦ (1 - t) * Real.log t) =
      fun t ↦ Real.log t - t * Real.log t by
        funext t
        ring]
  rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_log'
    intervalIntegrable_mul_log_zero_one,
    integral_log, integral_mul_log_zero_one]
  norm_num
lemma log_sinc_mul_eventuallyEq {X : ℝ} (hX : 0 < X) :
    (fun t : ℝ ↦ Real.log (Real.sin (X * t)) - Real.log X - Real.log t) =ᶠ[
      codiscrete ℝ] (fun t ↦ Real.log (Real.sinc (X * t))) := by
  have htid : (fun t : ℝ ↦ t) ⁻¹' {0}ᶜ ∈ codiscrete ℝ := by
    apply analyticOnNhd_id.preimage_zero_mem_codiscrete
      (x := 1)
    simp
  have hsinzero : (fun t : ℝ ↦ Real.sin (X * t)) ⁻¹' {0}ᶜ ∈ codiscrete ℝ := by
    have hana : AnalyticOnNhd ℝ (fun t : ℝ ↦ Real.sin (X * t)) univ :=
      fun _ _ ↦ by fun_prop
    apply hana.preimage_zero_mem_codiscrete
      (x := (Real.pi / 2) / X)
    have harg : X * ((Real.pi / 2) / X) = Real.pi / 2 := by
      field_simp [hX.ne']
    rw [harg]
    simp
  filter_upwards [htid, hsinzero] with t ht hsin_t
  have ht0 : t ≠ 0 := by simpa using! ht
  have hXt0 : X * t ≠ 0 := mul_ne_zero hX.ne' ht0
  rw [Real.sinc_of_ne_zero hXt0, Real.log_div hsin_t hXt0,
    Real.log_mul hX.ne' ht0]
  ring
lemma codiscreteWithin_uIoc_le_codiscrete (a b : ℝ) :
    codiscreteWithin (Ι a b) ≤ codiscrete ℝ := by
  change codiscreteWithin (Ι a b) ≤ codiscreteWithin univ
  exact Filter.codiscreteWithin_mono (subset_univ _)
lemma intervalIntegrable_log_sinc_mul {X : ℝ} (hX : 0 < X) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log (Real.sinc (X * t)))
      volume 0 1 := by
  have hsin : IntervalIntegrable
      (fun t : ℝ ↦ Real.log (Real.sin (X * t))) volume 0 1 := by
    have h := (intervalIntegrable_log_sin (a := (0 : ℝ)) (b := X)).comp_mul_left
      (c := X)
    simpa [Function.comp_apply, hX.ne'] using! h
  have hrhs : IntervalIntegrable
      (fun t : ℝ ↦ Real.log (Real.sin (X * t)) - Real.log X - Real.log t)
      volume 0 1 :=
    (hsin.sub intervalIntegrable_const).sub
      intervalIntegral.intervalIntegrable_log'
  exact hrhs.congr_codiscreteWithin
    ((log_sinc_mul_eventuallyEq hX).filter_mono
      (codiscreteWithin_uIoc_le_codiscrete 0 1))
lemma intervalIntegrable_circleCorrectionIntegrand {X : ℝ} (hX : 0 < X) :
    IntervalIntegrable (circleCorrectionIntegrand X) volume 0 1 := by
  exact (intervalIntegrable_log_sinc_mul hX).continuousOn_mul
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ 1 - t) [[0, 1]])
theorem circleCorrection_antitoneOn :
    AntitoneOn circleCorrection (Ioc (0 : ℝ) Real.pi) := by
  intro X hX Y hY hXY
  have hmono :
      (∫ t in (0 : ℝ)..1, circleCorrectionIntegrand Y t) ≤
        ∫ t in (0 : ℝ)..1, circleCorrectionIntegrand X t := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo (show (0 : ℝ) ≤ 1 by norm_num)
      (intervalIntegrable_circleCorrectionIntegrand hY.1)
      (intervalIntegrable_circleCorrectionIntegrand hX.1)
    intro t ht
    have hXtpi : X * t < Real.pi := calc
      X * t ≤ Real.pi * t := mul_le_mul_of_nonneg_right hX.2 ht.1.le
      _ < Real.pi * 1 := mul_lt_mul_of_pos_left ht.2 Real.pi_pos
      _ = Real.pi := mul_one _
    have hYtpi : Y * t < Real.pi := calc
      Y * t ≤ Real.pi * t := mul_le_mul_of_nonneg_right hY.2 ht.1.le
      _ < Real.pi * 1 := mul_lt_mul_of_pos_left ht.2 Real.pi_pos
      _ = Real.pi := mul_one _
    have hXt : X * t ∈ Icc (0 : ℝ) Real.pi := by
      exact ⟨(mul_pos hX.1 ht.1).le, hXtpi.le⟩
    have hYt : Y * t ∈ Icc (0 : ℝ) Real.pi := by
      exact ⟨(mul_pos hY.1 ht.1).le, hYtpi.le⟩
    have hsinc := sinc_antitoneOn_Icc_zero_pi hXt hYt
      (mul_le_mul_of_nonneg_right hXY ht.1.le)
    have hsincX : 0 < Real.sinc (X * t) :=
      sinc_pos_of_mem_Ioo_zero_pi ⟨mul_pos hX.1 ht.1, hXtpi⟩
    have hsincY : 0 < Real.sinc (Y * t) :=
      sinc_pos_of_mem_Ioo_zero_pi ⟨mul_pos hY.1 ht.1, hYtpi⟩
    have hlog : Real.log (Real.sinc (Y * t)) ≤
        Real.log (Real.sinc (X * t)) :=
      Real.strictMonoOn_log.monotoneOn hsincY hsincX hsinc
    exact mul_le_mul_of_nonneg_left hlog (by linarith [ht.2])
  unfold circleCorrection
  linarith
lemma integral_log_sin_pi_mul :
    (∫ t : ℝ in 0..1, Real.log (Real.sin (Real.pi * t))) =
      -Real.log 2 := by
  rw [intervalIntegral.integral_comp_mul_left
    (f := fun x : ℝ ↦ Real.log (Real.sin x)) Real.pi_ne_zero]
  simp only [mul_zero, mul_one, integral_log_sin_zero_pi]
  simp only [smul_eq_mul]
  field_simp [Real.pi_ne_zero]
lemma intervalIntegrable_log_sin_pi_mul :
    IntervalIntegrable (fun t : ℝ ↦ Real.log (Real.sin (Real.pi * t)))
      volume 0 1 := by
  have h := (intervalIntegrable_log_sin
    (a := (0 : ℝ)) (b := Real.pi)).comp_mul_left (c := Real.pi)
  simpa [Function.comp_apply, Real.pi_ne_zero] using! h
lemma integral_one_sub_mul_log_sin_pi_mul :
    (∫ t : ℝ in 0..1,
      (1 - t) * Real.log (Real.sin (Real.pi * t))) =
        -Real.log 2 / 2 := by
  let L : ℝ → ℝ := fun t ↦ Real.log (Real.sin (Real.pi * t))
  have hL : IntervalIntegrable L volume 0 1 := by
    simpa [L] using! intervalIntegrable_log_sin_pi_mul
  have hleft : IntervalIntegrable (fun t ↦ (1 - t) * L t) volume 0 1 :=
    hL.continuousOn_mul (by fun_prop)
  have hright : IntervalIntegrable (fun t ↦ t * L t) volume 0 1 :=
    hL.continuousOn_mul (by fun_prop)
  have hsym :
      (∫ t : ℝ in 0..1, (1 - t) * L t) =
        ∫ t : ℝ in 0..1, t * L t := by
    calc
      (∫ t : ℝ in 0..1, (1 - t) * L t) =
          ∫ t : ℝ in 0..1, (fun u ↦ u * L u) (1 - t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp [L]
        have harg : Real.pi * (1 - t) = Real.pi - Real.pi * t := by ring
        rw [harg, Real.sin_pi_sub]
      _ = ∫ t : ℝ in (1 - 1)..(1 - 0), t * L t :=
        intervalIntegral.integral_comp_sub_left (fun u ↦ u * L u) 1
      _ = ∫ t : ℝ in 0..1, t * L t := by norm_num
  have hdecomp :
      (∫ t : ℝ in 0..1, L t) =
        (∫ t : ℝ in 0..1, (1 - t) * L t) +
          ∫ t : ℝ in 0..1, t * L t := by
    rw [← intervalIntegral.integral_add hleft hright]
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  have htotal : (∫ t : ℝ in 0..1, L t) = -Real.log 2 := by
    simpa [L] using! integral_log_sin_pi_mul
  linarith
lemma integral_one_sub_zero_one :
    (∫ t : ℝ in 0..1, 1 - t) = (1 / 2 : ℝ) := by
  calc
    (∫ t : ℝ in 0..1, 1 - t) =
        (∫ _t : ℝ in 0..1, 1) - ∫ t : ℝ in 0..1, t := by
      exact intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_id.intervalIntegrable 0 1)
    _ = (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_const, integral_id]
      norm_num
lemma integral_circleCorrectionIntegrand_pi :
    (∫ t : ℝ in 0..1, circleCorrectionIntegrand Real.pi t) =
      -Real.log 2 / 2 - Real.log Real.pi / 2 + 3 / 4 := by
  have hsin : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) * Real.log (Real.sin (Real.pi * t)))
      volume 0 1 :=
    intervalIntegrable_log_sin_pi_mul.continuousOn_mul (by fun_prop)
  have hconst : IntervalIntegrable
      (fun t : ℝ ↦ Real.log Real.pi * (1 - t)) volume 0 1 := by
    exact (by fun_prop : Continuous
      (fun t : ℝ ↦ Real.log Real.pi * (1 - t))).intervalIntegrable 0 1
  have hlog : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) * Real.log t) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.continuousOn_mul (by fun_prop)
  calc
    (∫ t : ℝ in 0..1, circleCorrectionIntegrand Real.pi t) =
        ∫ t : ℝ in 0..1,
          (1 - t) * (Real.log (Real.sin (Real.pi * t)) -
            Real.log Real.pi - Real.log t) := by
      apply intervalIntegral.integral_congr_codiscreteWithin
      filter_upwards [
        (log_sinc_mul_eventuallyEq Real.pi_pos).filter_mono
          (codiscreteWithin_uIoc_le_codiscrete 0 1)] with t ht
      dsimp [circleCorrectionIntegrand]
      rw [← ht]
    _ = (∫ t : ℝ in 0..1,
          (1 - t) * Real.log (Real.sin (Real.pi * t))) -
        Real.log Real.pi * (∫ t : ℝ in 0..1, 1 - t) -
          ∫ t : ℝ in 0..1, (1 - t) * Real.log t := by
      rw [show (fun t : ℝ ↦
          (1 - t) * (Real.log (Real.sin (Real.pi * t)) -
            Real.log Real.pi - Real.log t)) =
          fun t ↦ (1 - t) * Real.log (Real.sin (Real.pi * t)) -
            Real.log Real.pi * (1 - t) - (1 - t) * Real.log t by
          funext t
          ring]
      rw [intervalIntegral.integral_sub (hsin.sub hconst) hlog,
        intervalIntegral.integral_sub hsin hconst,
        intervalIntegral.integral_const_mul]
    _ = -Real.log 2 / 2 - Real.log Real.pi / 2 + 3 / 4 := by
      rw [integral_one_sub_mul_log_sin_pi_mul,
        integral_one_sub_zero_one, integral_one_sub_mul_log_zero_one]
      ring
theorem circleCorrection_pi :
    circleCorrection Real.pi = 0 := by
  unfold circleCorrection
  rw [integral_circleCorrectionIntegrand_pi,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero]
  ring
theorem circleCorrection_nonneg {X : ℝ} (hX : 0 < X)
    (hXpi : X ≤ Real.pi) :
    0 ≤ circleCorrection X := by
  have hmono := circleCorrection_antitoneOn
    (show X ∈ Ioc (0 : ℝ) Real.pi from ⟨hX, hXpi⟩)
    (show Real.pi ∈ Ioc (0 : ℝ) Real.pi from ⟨Real.pi_pos, le_rfl⟩)
    hXpi
  rwa [circleCorrection_pi] at hmono
lemma intervalIntegrable_one_sub_mul_log_sin_mul {X : ℝ} (hX : 0 < X) :
    IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) * Real.log (Real.sin (X * t)))
      volume 0 1 := by
  have hsin := (intervalIntegrable_log_sin
    (a := (0 : ℝ)) (b := X)).comp_mul_left (c := X)
  have hsin' : IntervalIntegrable
      (fun t : ℝ ↦ Real.log (Real.sin (X * t))) volume 0 1 := by
    simpa [Function.comp_apply, hX.ne'] using! hsin
  exact hsin'.continuousOn_mul (by fun_prop)
lemma integral_circleCorrectionIntegrand_eq {X : ℝ} (hX : 0 < X) :
    (∫ t : ℝ in 0..1, circleCorrectionIntegrand X t) =
      (∫ t : ℝ in 0..1,
        (1 - t) * Real.log (Real.sin (X * t))) -
        Real.log X / 2 + 3 / 4 := by
  have hsin := intervalIntegrable_one_sub_mul_log_sin_mul hX
  have hconst : IntervalIntegrable
      (fun t : ℝ ↦ Real.log X * (1 - t)) volume 0 1 := by
    exact (by fun_prop : Continuous
      (fun t : ℝ ↦ Real.log X * (1 - t))).intervalIntegrable 0 1
  have hlog : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) * Real.log t) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.continuousOn_mul (by fun_prop)
  calc
    (∫ t : ℝ in 0..1, circleCorrectionIntegrand X t) =
        ∫ t : ℝ in 0..1,
          (1 - t) * (Real.log (Real.sin (X * t)) -
            Real.log X - Real.log t) := by
      apply intervalIntegral.integral_congr_codiscreteWithin
      filter_upwards [
        (log_sinc_mul_eventuallyEq hX).filter_mono
          (codiscreteWithin_uIoc_le_codiscrete 0 1)] with t ht
      dsimp [circleCorrectionIntegrand]
      rw [← ht]
    _ = (∫ t : ℝ in 0..1,
          (1 - t) * Real.log (Real.sin (X * t))) -
        Real.log X * (∫ t : ℝ in 0..1, 1 - t) -
          ∫ t : ℝ in 0..1, (1 - t) * Real.log t := by
      rw [show (fun t : ℝ ↦
          (1 - t) * (Real.log (Real.sin (X * t)) -
            Real.log X - Real.log t)) =
          fun t ↦ (1 - t) * Real.log (Real.sin (X * t)) -
            Real.log X * (1 - t) - (1 - t) * Real.log t by
          funext t
          ring]
      rw [intervalIntegral.integral_sub (hsin.sub hconst) hlog,
        intervalIntegral.integral_sub hsin hconst,
        intervalIntegral.integral_const_mul]
    _ = (∫ t : ℝ in 0..1,
          (1 - t) * Real.log (Real.sin (X * t))) -
        Real.log X / 2 + 3 / 4 := by
      rw [integral_one_sub_zero_one, integral_one_sub_mul_log_zero_one]
      ring
def circleSelfEnergyIntegrand (X t : ℝ) : ℝ :=
  (1 - t) * Real.log (2 * Real.sin (X * t))
def circleSelfEnergy (X : ℝ) : ℝ :=
  2 * ∫ t : ℝ in 0..1, circleSelfEnergyIntegrand X t
lemma sin_mul_ne_zero_mem_codiscrete {X : ℝ} (hX : 0 < X) :
    (fun t : ℝ ↦ Real.sin (X * t)) ⁻¹' {0}ᶜ ∈ codiscrete ℝ := by
  have hana : AnalyticOnNhd ℝ (fun t : ℝ ↦ Real.sin (X * t)) univ :=
    fun _ _ ↦ by fun_prop
  apply hana.preimage_zero_mem_codiscrete
    (x := (Real.pi / 2) / X)
  have harg : X * ((Real.pi / 2) / X) = Real.pi / 2 := by
    field_simp [hX.ne']
  rw [harg]
  simp
lemma integral_circleSelfEnergyIntegrand_eq {X : ℝ} (hX : 0 < X) :
    (∫ t : ℝ in 0..1, circleSelfEnergyIntegrand X t) =
      Real.log 2 / 2 +
        ∫ t : ℝ in 0..1,
          (1 - t) * Real.log (Real.sin (X * t)) := by
  have hsin := intervalIntegrable_one_sub_mul_log_sin_mul hX
  have hconst : IntervalIntegrable
      (fun t : ℝ ↦ Real.log 2 * (1 - t)) volume 0 1 := by
    exact (by fun_prop : Continuous
      (fun t : ℝ ↦ Real.log 2 * (1 - t))).intervalIntegrable 0 1
  have hsinzero :
      (fun t : ℝ ↦ Real.sin (X * t)) ⁻¹' {0}ᶜ ∈
        codiscreteWithin (Ι (0 : ℝ) 1) :=
    (codiscreteWithin_uIoc_le_codiscrete 0 1)
      (sin_mul_ne_zero_mem_codiscrete hX)
  calc
    (∫ t : ℝ in 0..1, circleSelfEnergyIntegrand X t) =
        ∫ t : ℝ in 0..1,
          Real.log 2 * (1 - t) +
            (1 - t) * Real.log (Real.sin (X * t)) := by
      apply intervalIntegral.integral_congr_codiscreteWithin
      filter_upwards [hsinzero] with t ht
      dsimp [circleSelfEnergyIntegrand]
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ht]
      ring
    _ = Real.log 2 * (∫ t : ℝ in 0..1, 1 - t) +
        ∫ t : ℝ in 0..1,
          (1 - t) * Real.log (Real.sin (X * t)) := by
      rw [intervalIntegral.integral_add hconst hsin,
        intervalIntegral.integral_const_mul]
    _ = Real.log 2 / 2 +
        ∫ t : ℝ in 0..1,
          (1 - t) * Real.log (Real.sin (X * t)) := by
      rw [integral_one_sub_zero_one]
      ring
theorem circleSelfEnergy_eq_log_div_add_circleCorrection {X : ℝ}
    (hX : 0 < X) :
    circleSelfEnergy X = Real.log (X / Real.pi) + circleCorrection X := by
  unfold circleSelfEnergy circleCorrection
  rw [integral_circleSelfEnergyIntegrand_eq hX,
    integral_circleCorrectionIntegrand_eq hX,
    Real.log_div hX.ne' Real.pi_ne_zero,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero]
  ring
theorem log_div_pi_le_circleSelfEnergy {X : ℝ}
    (hX : 0 < X) (hXpi : X ≤ Real.pi) :
    Real.log (X / Real.pi) ≤ circleSelfEnergy X := by
  rw [circleSelfEnergy_eq_log_div_add_circleCorrection hX]
  exact le_add_of_nonneg_right (circleCorrection_nonneg hX hXpi)
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
def circleSincTerm (Q R : ℝ) (n : ℕ) : ℝ :=
  Real.sinc (((n + 1 : ℕ) : ℝ) * Q) *
      Real.sinc (((n + 1 : ℕ) : ℝ) * R) /
    ((n + 1 : ℕ) : ℝ)
def circleArcEnergy (Q R : ℝ) : ℝ :=
  -∑' n : ℕ, circleSincTerm Q R n
def circleSincSquareGapTerm (Q R : ℝ) (n : ℕ) : ℝ :=
  (Real.sinc (((n + 1 : ℕ) : ℝ) * Q) -
      Real.sinc (((n + 1 : ℕ) : ℝ) * R)) ^ 2 /
    ((n + 1 : ℕ) : ℝ)
def circleSincSquareGap (Q R : ℝ) : ℝ :=
  ∑' n : ℕ, circleSincSquareGapTerm Q R n
lemma abs_sinc_le_inv_of_pos {x : ℝ} (hx : 0 < x) :
    |Real.sinc x| ≤ x⁻¹ := by
  rw [Real.sinc_of_ne_zero hx.ne', abs_div, abs_of_pos hx]
  simpa only [one_div] using!
    (div_le_div_iff_of_pos_right hx).2 (Real.abs_sin_le_one x)
lemma summable_one_div_positiveFrequency_cube :
    Summable (fun n : ℕ ↦
      1 / (((n + 1 : ℕ) : ℝ) ^ 3)) := by
  simpa only [Nat.cast_add, Nat.cast_one] using!
    (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))
lemma summable_circleSincTerm {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) :
    Summable (circleSincTerm Q R) := by
  have hmajor : Summable (fun n : ℕ ↦
      (1 / (Q * R)) * (1 / (((n + 1 : ℕ) : ℝ) ^ 3))) :=
    summable_one_div_positiveFrequency_cube.mul_left (1 / (Q * R))
  refine Summable.of_norm_bounded hmajor ?_
  intro n
  have hm : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hmQ : 0 < ((n + 1 : ℕ) : ℝ) * Q := mul_pos hm hQ
  have hmR : 0 < ((n + 1 : ℕ) : ℝ) * R := mul_pos hm hR
  have hQbound := abs_sinc_le_inv_of_pos hmQ
  have hRbound := abs_sinc_le_inv_of_pos hmR
  rw [Real.norm_eq_abs]
  unfold circleSincTerm
  rw [abs_div, abs_mul, abs_of_pos hm]
  calc
    |Real.sinc (((n + 1 : ℕ) : ℝ) * Q)| *
          |Real.sinc (((n + 1 : ℕ) : ℝ) * R)| /
        ((n + 1 : ℕ) : ℝ) ≤
        ((((n + 1 : ℕ) : ℝ) * Q)⁻¹ *
          (((n + 1 : ℕ) : ℝ) * R)⁻¹) /
          ((n + 1 : ℕ) : ℝ) := by
      apply div_le_div_of_nonneg_right _ hm.le
      exact mul_le_mul hQbound hRbound (abs_nonneg _)
        (inv_nonneg.mpr hmQ.le)
    _ = (1 / (Q * R)) *
        (1 / (((n + 1 : ℕ) : ℝ) ^ 3)) := by
      field_simp [hm.ne', hQ.ne', hR.ne']
lemma circleSincSquareGapTerm_eq (Q R : ℝ) (n : ℕ) :
    circleSincSquareGapTerm Q R n =
      circleSincTerm Q Q n + circleSincTerm R R n -
        2 * circleSincTerm Q R n := by
  unfold circleSincSquareGapTerm circleSincTerm
  ring
lemma summable_circleSincSquareGapTerm {Q R : ℝ}
    (hQ : 0 < Q) (hR : 0 < R) :
    Summable (circleSincSquareGapTerm Q R) := by
  have hQQ := summable_circleSincTerm hQ hQ
  have hRR := summable_circleSincTerm hR hR
  have hQR := summable_circleSincTerm hQ hR
  exact ((hQQ.add hRR).sub (hQR.mul_left 2)).congr fun n ↦
    (circleSincSquareGapTerm_eq Q R n).symm
theorem circleArcEnergy_square_completion {Q R : ℝ}
    (hQ : 0 < Q) (hR : 0 < R) :
    2 * circleArcEnergy Q R - circleArcEnergy Q Q -
        circleArcEnergy R R = circleSincSquareGap Q R := by
  have hQQ := summable_circleSincTerm hQ hQ
  have hRR := summable_circleSincTerm hR hR
  have hQR := summable_circleSincTerm hQ hR
  rw [circleSincSquareGap]
  calc
    2 * circleArcEnergy Q R - circleArcEnergy Q Q -
        circleArcEnergy R R =
        (∑' n, circleSincTerm Q Q n) +
          (∑' n, circleSincTerm R R n) -
            2 * (∑' n, circleSincTerm Q R n) := by
      simp only [circleArcEnergy]
      ring
    _ = ∑' n : ℕ, (circleSincTerm Q Q n + circleSincTerm R R n -
          2 * circleSincTerm Q R n) := by
      rw [(hQQ.add hRR).tsum_sub (hQR.mul_left 2),
        hQQ.tsum_add hRR, tsum_mul_left]
    _ = ∑' n, circleSincSquareGapTerm Q R n := by
      apply tsum_congr
      intro n
      rw [circleSincSquareGapTerm_eq]
theorem circleSincSquareGap_nonneg (Q R : ℝ) :
    0 ≤ circleSincSquareGap Q R := by
  unfold circleSincSquareGap circleSincSquareGapTerm
  exact tsum_nonneg fun n ↦ div_nonneg (sq_nonneg _) (by positivity)
theorem two_mul_circleArcEnergy_ge_self_sum {Q R : ℝ}
    (hQ : 0 < Q) (hR : 0 < R) :
    circleArcEnergy Q Q + circleArcEnergy R R ≤
      2 * circleArcEnergy Q R := by
  have hsquare := circleArcEnergy_square_completion hQ hR
  have hnonneg := circleSincSquareGap_nonneg Q R
  linarith
end
end Erdos1038
end
section
open scoped BigOperators
namespace Erdos1038
noncomputable section
def blockRadiusExpression (q r C E R : ℝ) : ℝ :=
  r * (-q * Real.log R - C - q) + E + 2 * R
theorem block_radius_minimum {q r C E R : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hR : 0 < R) :
    E - q * r * Real.log (q * r / 2) - C * r ≤
      blockRadiusExpression q r C E R := by
  have hqr : 0 < q * r := mul_pos hq hr
  have hx : 0 < 2 * R / (q * r) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hx
  have hlogIdentity :
      Real.log (2 * R / (q * r)) =
        Real.log R - Real.log (q * r / 2) := by
    have hqr2 : 0 < q * r / 2 := by positivity
    have heq : 2 * R / (q * r) = R / (q * r / 2) := by
      field_simp [hqr.ne']
    rw [heq, Real.log_div hR.ne' hqr2.ne']
  rw [hlogIdentity] at hlog
  unfold blockRadiusExpression
  have hscaled := mul_le_mul_of_nonneg_left hlog hqr.le
  field_simp [hqr.ne'] at hscaled
  nlinarith
theorem block_expression_nonneg_of_energy_bound
    {q r C Ceff E R : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hR : 0 < R)
    (henergy : q * r * Real.log (q * r / 2) + Ceff * r ≤ E) :
    (Ceff - C) * r ≤ blockRadiusExpression q r C E R := by
  have hmin := block_radius_minimum (C := C) (E := E) hq hr hR
  linarith
theorem finite_block_reduction
    {ι : Type*} [Fintype ι]
    (q r E R : ι → ℝ) {C Ceff M0 L R0 : ℝ}
    (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 < r i)
    (hR : ∀ i, 0 < R i)
    (hrsum : ∑ i, r i = R0)
    (henergy : ∀ i,
      q i * r i * Real.log (q i * r i / 2) + Ceff * r i ≤ E i)
    (hcalibration : M0 + (Ceff - C) * R0 = L) :
    L ≤ M0 + ∑ i, blockRadiusExpression (q i) (r i) C (E i) (R i) := by
  have hsum :
      ∑ i, (Ceff - C) * r i ≤
        ∑ i, blockRadiusExpression (q i) (r i) C (E i) (R i) := by
    exact Finset.sum_le_sum fun i hi ↦
      block_expression_nonneg_of_energy_bound
        (hq i) (hr i) (hR i) (henergy i)
  rw [← Finset.mul_sum, hrsum] at hsum
  linarith
theorem finite_block_reduction_of_effective_constant
    {ι : Type*} [Fintype ι]
    (q r E R : ι → ℝ) {C M0 L R0 : ℝ}
    (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 < r i)
    (hR : ∀ i, 0 < R i) (hR0 : R0 ≠ 0)
    (hrsum : ∑ i, r i = R0)
    (henergy : ∀ i,
      q i * r i * Real.log (q i * r i / 2) +
          (C + (L - M0) / R0) * r i ≤ E i) :
    L ≤ M0 + ∑ i, blockRadiusExpression (q i) (r i) C (E i) (R i) := by
  apply finite_block_reduction q r E R hq hr hR hrsum henergy
  field_simp [hR0]
  ring
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
def circleBlockMargin (H aPi bPi Ceff Q R : ℝ) : ℝ :=
  Real.log (2 * H / (aPi * bPi)) +
    circleCorrection Q + circleCorrection R + circleSincSquareGap Q R -
      Real.pi * Ceff / (aPi * Q)
theorem circleBlockMargin_le_normalizedEnergyGap
    {H aPi bPi Ceff Q R q r E : ℝ}
    (hH : 0 < H) (haPi : 0 < aPi) (hbPi : 0 < bPi)
    (hQ : 0 < Q) (hR : 0 < R)
    (hq : q = aPi * Q / Real.pi)
    (hr : r = bPi * R / Real.pi)
    (henergy :
      Real.log H + circleSelfEnergy Q + circleSelfEnergy R +
          circleSincSquareGap Q R ≤ E / (q * r)) :
    circleBlockMargin H aPi bPi Ceff Q R ≤
      E / (q * r) - Real.log (q * r / 2) - Ceff / q := by
  have hqpos : 0 < q := by rw [hq]; positivity
  have hrpos : 0 < r := by rw [hr]; positivity
  have hlogmass :
      Real.log (q * r / 2) =
        Real.log aPi + Real.log Q - Real.log Real.pi +
          (Real.log bPi + Real.log R - Real.log Real.pi) - Real.log 2 := by
    rw [Real.log_div (mul_ne_zero hqpos.ne' hrpos.ne') (by norm_num),
      Real.log_mul hqpos.ne' hrpos.ne', hq, hr,
      Real.log_div (mul_ne_zero haPi.ne' hQ.ne') Real.pi_ne_zero,
      Real.log_div (mul_ne_zero hbPi.ne' hR.ne') Real.pi_ne_zero,
      Real.log_mul haPi.ne' hQ.ne', Real.log_mul hbPi.ne' hR.ne']
  have hlogprefactor :
      Real.log (2 * H / (aPi * bPi)) =
        Real.log 2 + Real.log H - (Real.log aPi + Real.log bPi) := by
    rw [Real.log_div (mul_ne_zero (by norm_num) hH.ne')
      (mul_ne_zero haPi.ne' hbPi.ne'),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hH.ne',
      Real.log_mul haPi.ne' hbPi.ne']
  have hC : Ceff / q = Real.pi * Ceff / (aPi * Q) := by
    rw [hq]
    field_simp [haPi.ne', hQ.ne', Real.pi_ne_zero]
  have hidentity :
      circleBlockMargin H aPi bPi Ceff Q R =
        Real.log H + circleSelfEnergy Q + circleSelfEnergy R +
          circleSincSquareGap Q R - Real.log (q * r / 2) - Ceff / q := by
    unfold circleBlockMargin
    rw [circleSelfEnergy_eq_log_div_add_circleCorrection hQ,
      circleSelfEnergy_eq_log_div_add_circleCorrection hR,
      Real.log_div hQ.ne' Real.pi_ne_zero,
      Real.log_div hR.ne' Real.pi_ne_zero,
      hlogmass, hlogprefactor, hC]
    ring
  rw [hidentity]
  linarith
theorem circleBlock_energy_bound_of_margin_nonneg
    {H aPi bPi Ceff Q R q r E : ℝ}
    (hH : 0 < H) (haPi : 0 < aPi) (hbPi : 0 < bPi)
    (hQ : 0 < Q) (hR : 0 < R)
    (hq : q = aPi * Q / Real.pi)
    (hr : r = bPi * R / Real.pi)
    (henergy :
      Real.log H + circleSelfEnergy Q + circleSelfEnergy R +
          circleSincSquareGap Q R ≤ E / (q * r))
    (hmargin : 0 ≤ circleBlockMargin H aPi bPi Ceff Q R) :
    q * r * Real.log (q * r / 2) + Ceff * r ≤ E := by
  have hqpos : 0 < q := by rw [hq]; positivity
  have hrpos : 0 < r := by rw [hr]; positivity
  have hgap := hmargin.trans
    (circleBlockMargin_le_normalizedEnergyGap hH haPi hbPi hQ hR
      hq hr henergy)
  have hnormalized : Real.log (q * r / 2) + Ceff / q ≤
      E / (q * r) := by
    linarith
  rw [le_div_iff₀ (mul_pos hqpos hrpos)] at hnormalized
  have hid :
      (Real.log (q * r / 2) + Ceff / q) * (q * r) =
        q * r * Real.log (q * r / 2) + Ceff * r := by
    field_simp [hqpos.ne']
  rwa [hid] at hnormalized
theorem circleBlock_strict_energy_bound_of_margin_pos
    {H aPi bPi Ceff Q R q r E : ℝ}
    (hH : 0 < H) (haPi : 0 < aPi) (hbPi : 0 < bPi)
    (hQ : 0 < Q) (hR : 0 < R)
    (hq : q = aPi * Q / Real.pi)
    (hr : r = bPi * R / Real.pi)
    (henergy :
      Real.log H + circleSelfEnergy Q + circleSelfEnergy R +
          circleSincSquareGap Q R ≤ E / (q * r))
    (hmargin : 0 < circleBlockMargin H aPi bPi Ceff Q R) :
    q * r * Real.log (q * r / 2) + Ceff * r < E := by
  have hqpos : 0 < q := by rw [hq]; positivity
  have hrpos : 0 < r := by rw [hr]; positivity
  have hgap := hmargin.trans_le
    (circleBlockMargin_le_normalizedEnergyGap hH haPi hbPi hQ hR
      hq hr henergy)
  have hnormalized : Real.log (q * r / 2) + Ceff / q <
      E / (q * r) := by
    linarith
  rw [lt_div_iff₀ (mul_pos hqpos hrpos)] at hnormalized
  have hid :
      (Real.log (q * r / 2) + Ceff / q) * (q * r) =
        q * r * Real.log (q * r / 2) + Ceff * r := by
    field_simp [hqpos.ne']
  rwa [hid] at hnormalized
end
end Erdos1038
end
section
open Set MeasureTheory
namespace Erdos1038
noncomputable section
def lineArcOverlap (r s d : ℝ) : ℝ :=
  max 0 (min (2 * r) (min (2 * s) (r + s - d)))
lemma lineArcOverlap_nonneg (r s d : ℝ) :
    0 ≤ lineArcOverlap r s d := by
  exact le_max_left _ _
lemma lineArcOverlap_comm (r s d : ℝ) :
    lineArcOverlap r s d = lineArcOverlap s r d := by
  unfold lineArcOverlap
  rw [add_comm r s, min_left_comm]
theorem lineArcOverlap_antitone (r s : ℝ) :
    Antitone (lineArcOverlap r s) := by
  intro d e hde
  unfold lineArcOverlap
  apply max_le_max_left
  apply min_le_min_left
  apply min_le_min_left
  linarith
theorem lineArcOverlap_mono_distance {r s d e : ℝ} (hde : d ≤ e) :
    lineArcOverlap r s e ≤ lineArcOverlap r s d :=
  lineArcOverlap_antitone r s hde
theorem volume_inter_centeredIntervals {r s d : ℝ}
    (hd : 0 ≤ d) :
    volume (Icc (-r) r ∩ Icc (d - s) (d + s)) =
      ENNReal.ofReal (lineArcOverlap r s d) := by
  rw [Icc_inter_Icc, Real.volume_Icc]
  calc
    ENNReal.ofReal (min r (d + s) - max (-r) (d - s)) =
        ENNReal.ofReal
          (max 0 (min r (d + s) - max (-r) (d - s))) := by
      simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right, zero_le]
    _ = ENNReal.ofReal (lineArcOverlap r s d) := by
      congr 1
      unfold lineArcOverlap
      rcases le_total r s with hrs | hsr
      · rcases le_total d (s - r) with hdsmall | hdlarge
        · have hleft : max (-r) (d - s) = -r := by
            apply max_eq_left
            linarith
          have hright : min r (d + s) = r := by
            apply min_eq_left
            linarith
          have hmin : min (2 * r) (min (2 * s) (r + s - d)) = 2 * r := by
            apply min_eq_left
            exact le_min (by linarith) (by linarith)
          rw [hleft, hright, hmin]
          congr 1
          ring
        · have hleft : max (-r) (d - s) = d - s := by
            apply max_eq_right
            linarith
          have hright : min r (d + s) = r := by
            apply min_eq_left
            linarith
          have hmin : min (2 * r) (min (2 * s) (r + s - d)) = r + s - d := by
            rw [min_eq_right (by linarith : r + s - d ≤ 2 * s)]
            exact min_eq_right (by linarith : r + s - d ≤ 2 * r)
          rw [hleft, hright, hmin]
          congr 1
          ring
      · rcases le_total d (r - s) with hdsmall | hdlarge
        · have hleft : max (-r) (d - s) = d - s := by
            apply max_eq_right
            linarith
          have hright : min r (d + s) = d + s := by
            apply min_eq_right
            linarith
          have hmin : min (2 * r) (min (2 * s) (r + s - d)) = 2 * s := by
            rw [min_eq_left (by linarith : 2 * s ≤ r + s - d)]
            exact min_eq_right (by linarith)
          rw [hleft, hright, hmin]
          congr 1
          ring
        · have hleft : max (-r) (d - s) = d - s := by
            apply max_eq_right
            linarith
          have hright : min r (d + s) = r := by
            apply min_eq_left
            linarith
          have hmin : min (2 * r) (min (2 * s) (r + s - d)) = r + s - d := by
            rw [min_eq_right (by linarith : r + s - d ≤ 2 * s)]
            exact min_eq_right (by linarith : r + s - d ≤ 2 * r)
          rw [hleft, hright, hmin]
          congr 1
          ring
def circleArcOverlap (r s d : ℝ) : ℝ :=
  max (2 * (r + s - Real.pi)) (lineArcOverlap r s d)
lemma circleArcOverlap_nonneg (r s d : ℝ) :
    0 ≤ circleArcOverlap r s d := by
  exact lineArcOverlap_nonneg r s d |>.trans (le_max_right _ _)
lemma circleArcOverlap_comm (r s d : ℝ) :
    circleArcOverlap r s d = circleArcOverlap s r d := by
  simp [circleArcOverlap, lineArcOverlap_comm, add_comm]
theorem circleArcOverlap_antitone (r s : ℝ) :
    Antitone (circleArcOverlap r s) := by
  intro d e hde
  unfold circleArcOverlap
  exact max_le_max_left _ (lineArcOverlap_antitone r s hde)
theorem circleArcOverlap_mono_distance {r s d e : ℝ} (hde : d ≤ e) :
    circleArcOverlap r s e ≤ circleArcOverlap r s d :=
  circleArcOverlap_antitone r s hde
theorem circleArcOverlap_eq_line_add_wrap {r s d : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi)
    (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi)
    (_hd0 : 0 ≤ d) (hdpi : d ≤ Real.pi) :
    circleArcOverlap r s d =
      lineArcOverlap r s d + lineArcOverlap r s (2 * Real.pi - d) := by
  rcases le_total (r + s) Real.pi with hrs | hpi
  · have hbase : 2 * (r + s - Real.pi) ≤ 0 := by linarith
    have hwrapTail : r + s - (2 * Real.pi - d) ≤ 0 := by linarith
    have hwrap : lineArcOverlap r s (2 * Real.pi - d) = 0 := by
      unfold lineArcOverlap
      rw [min_eq_right (by linarith : r + s - (2 * Real.pi - d) ≤ 2 * s)]
      rw [min_eq_right (by linarith : r + s - (2 * Real.pi - d) ≤ 2 * r)]
      exact max_eq_left hwrapTail
    rw [hwrap, add_zero]
    unfold circleArcOverlap
    exact max_eq_right (hbase.trans (lineArcOverlap_nonneg r s d))
  · have hbase0 : 0 ≤ 2 * (r + s - Real.pi) := by linarith
    rcases le_total d (2 * Real.pi - (r + s)) with hd | hd
    · have hwrapTail : r + s - (2 * Real.pi - d) ≤ 0 := by linarith
      have hwrap : lineArcOverlap r s (2 * Real.pi - d) = 0 := by
        unfold lineArcOverlap
        rw [min_eq_right (by linarith : r + s - (2 * Real.pi - d) ≤ 2 * s)]
        rw [min_eq_right (by linarith : r + s - (2 * Real.pi - d) ≤ 2 * r)]
        exact max_eq_left hwrapTail
      have hbase_le_line :
          2 * (r + s - Real.pi) ≤ lineArcOverlap r s d := by
        unfold lineArcOverlap
        apply le_max_of_le_right
        apply le_min
        · linarith
        · apply le_min <;> linarith
      rw [hwrap, add_zero]
      unfold circleArcOverlap
      exact max_eq_right hbase_le_line
    · have hdirect0 : 0 ≤ r + s - d := by linarith
      have hwrap0 : 0 ≤ r + s - (2 * Real.pi - d) := by linarith
      have hdirect : lineArcOverlap r s d = r + s - d := by
        unfold lineArcOverlap
        rw [min_eq_right (by linarith : r + s - d ≤ 2 * s)]
        rw [min_eq_right (by linarith : r + s - d ≤ 2 * r)]
        exact max_eq_right hdirect0
      have hwrap :
          lineArcOverlap r s (2 * Real.pi - d) =
            r + s - (2 * Real.pi - d) := by
        unfold lineArcOverlap
        rw [min_eq_right
          (by linarith : r + s - (2 * Real.pi - d) ≤ 2 * s)]
        rw [min_eq_right
          (by linarith : r + s - (2 * Real.pi - d) ≤ 2 * r)]
        exact max_eq_right hwrap0
      rw [hdirect, hwrap]
      have hsum :
          (r + s - d) + (r + s - (2 * Real.pi - d)) =
            2 * (r + s - Real.pi) := by ring
      rw [hsum]
      unfold circleArcOverlap
      rw [hdirect]
      exact max_eq_left (by linarith)
theorem compressedShell_crossDistance_le {a b c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hbpi : b ≤ Real.pi) :
    b - (a + c) / 2 ≤
      min (b + (a + c) / 2) (2 * Real.pi - (b + (a + c) / 2)) := by
  apply le_min
  · linarith
  · linarith
theorem circleArcOverlap_compressedShell_ge {a b c r s : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hbpi : b ≤ Real.pi) :
    circleArcOverlap r s
        (min (b + (a + c) / 2) (2 * Real.pi - (b + (a + c) / 2))) ≤
      circleArcOverlap r s (b - (a + c) / 2) := by
  exact circleArcOverlap_antitone r s
    (compressedShell_crossDistance_le ha hc hbpi)
end
end Erdos1038
end
section
open Metric Set MeasureTheory
open scoped ENNReal
namespace Erdos1038
noncomputable section
private lemma preimage_closedBall_zero_inter_Icc {r : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    QuotientAddGroup.mk ⁻¹'
          closedBall (0 : AddCircle (2 * Real.pi)) r ∩
        Icc (-Real.pi) Real.pi =
      Icc (-r) r := by
  change QuotientAddGroup.mk ⁻¹'
        closedBall ((0 : ℝ) : AddCircle (2 * Real.pi)) r ∩
      Icc (-Real.pi) Real.pi = Icc (-r) r
  rw [AddCircle.coe_real_preimage_closedBall_inter_eq]
  · rw [abs_of_pos Real.two_pi_pos]
    have hhalf : 2 * Real.pi / 2 = Real.pi := by ring
    rw [hhalf]
    split_ifs with hr
    · rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
      exact inter_eq_left.mpr (Icc_subset_Icc (neg_le_neg hrpi) hrpi)
    · have : r = Real.pi := le_antisymm hrpi (not_lt.mp hr)
      subst r
      rfl
  · rw [abs_of_pos Real.two_pi_pos]
    have hhalf : 2 * Real.pi / 2 = Real.pi := by ring
    rw [hhalf, Real.closedBall_eq_Icc, zero_sub, zero_add]
private lemma preimage_closedBall_inter_centered_Icc {r s d : ℝ}
    (hrpi : r ≤ Real.pi) (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi)
    (hd0 : 0 ≤ d) (hdpi : d ≤ Real.pi) :
    QuotientAddGroup.mk ⁻¹'
          closedBall (d : AddCircle (2 * Real.pi)) s ∩ Icc (-r) r =
      (Icc (-r) r ∩ Icc (d - s) (d + s)) ∪
        (Icc (-r) r ∩
          Icc (d - 2 * Real.pi - s) (d - 2 * Real.pi + s)) := by
  rw [AddCircle.coe_real_preimage_closedBall_eq_iUnion]
  ext y
  simp only [mem_inter_iff, mem_iUnion, Real.closedBall_eq_Icc,
    mem_Icc, mem_union, zsmul_eq_mul]
  constructor
  · rintro ⟨⟨z, hzlo, hzhi⟩, hyr⟩
    have hylo : -Real.pi ≤ y := (neg_le_neg hrpi).trans hyr.1
    have hyhi : y ≤ Real.pi := hyr.2.trans hrpi
    have hzlo' : (-2 : ℝ) < (z : ℝ) := by
      nlinarith [Real.pi_pos]
    have hzhi' : (z : ℝ) ≤ 1 := by
      nlinarith [Real.pi_pos]
    have hzlo_int : (-2 : ℤ) < z := by exact_mod_cast hzlo'
    have hzhi_int : z ≤ (1 : ℤ) := by exact_mod_cast hzhi'
    have hz_cases : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rcases hz_cases with (rfl | rfl | rfl)
    · right
      exact ⟨hyr, by simpa [mul_comm, sub_eq_add_neg] using! And.intro hzlo hzhi⟩
    · left
      exact ⟨hyr, by simpa using! And.intro hzlo hzhi⟩
    · left
      norm_num at hzlo hzhi
      exact ⟨hyr, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  · rintro (h | h)
    · exact ⟨⟨0, by simpa using! h.2.1, by simpa using! h.2.2⟩, h.1⟩
    · exact ⟨⟨-1, by simpa [mul_comm, sub_eq_add_neg] using! h.2.1,
          by simpa [mul_comm, sub_eq_add_neg] using! h.2.2⟩, h.1⟩
private lemma volume_inter_centeredIntervals_neg {r s d : ℝ}
    (hd : 0 ≤ d) :
    volume (Icc (-r) r ∩ Icc (-d - s) (-d + s)) =
      ENNReal.ofReal (lineArcOverlap r s d) := by
  let S : Set ℝ := Icc (-r) r ∩ Icc (d - s) (d + s)
  have hS : MeasurableSet S := measurableSet_Icc.inter measurableSet_Icc
  have hpreimage :
      (fun x : ℝ => -x) ⁻¹' S =
        Icc (-r) r ∩ Icc (-d - s) (-d + s) := by
    ext x
    simp only [S, mem_preimage, mem_inter_iff, mem_Icc]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    · exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hneg :
      volume ((fun x : ℝ => -x) ⁻¹' S) = volume S :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
      hS.nullMeasurableSet
  rw [← hpreimage, hneg]
  exact volume_inter_centeredIntervals hd
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
theorem volume_inter_addCircle_closedBall {r s d : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi)
    (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi)
    (hd0 : 0 ≤ d) (hdpi : d ≤ Real.pi) :
    volume
        (closedBall (0 : AddCircle (2 * Real.pi)) r ∩
          closedBall (d : AddCircle (2 * Real.pi)) s) =
      ENNReal.ofReal (circleArcOverlap r s d) := by
  let A : Set ℝ := Icc (-r) r ∩ Icc (d - s) (d + s)
  let B : Set ℝ :=
    Icc (-r) r ∩
      Icc (d - 2 * Real.pi - s) (d - 2 * Real.pi + s)
  have hfund : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hpreimage :
      QuotientAddGroup.mk ⁻¹'
            (closedBall (0 : AddCircle (2 * Real.pi)) r ∩
              closedBall (d : AddCircle (2 * Real.pi)) s) ∩
          Icc (-Real.pi) Real.pi = A ∪ B := by
    rw [preimage_inter]
    calc
      (QuotientAddGroup.mk ⁻¹'
              closedBall (0 : AddCircle (2 * Real.pi)) r ∩
            QuotientAddGroup.mk ⁻¹'
              closedBall (d : AddCircle (2 * Real.pi)) s) ∩
          Icc (-Real.pi) Real.pi =
          QuotientAddGroup.mk ⁻¹'
              closedBall (d : AddCircle (2 * Real.pi)) s ∩
            (QuotientAddGroup.mk ⁻¹'
                closedBall (0 : AddCircle (2 * Real.pi)) r ∩
              Icc (-Real.pi) Real.pi) := by
          ext x
          simp only [mem_inter_iff]
          tauto
      _ = QuotientAddGroup.mk ⁻¹'
              closedBall (d : AddCircle (2 * Real.pi)) s ∩
            Icc (-r) r := by
          rw [preimage_closedBall_zero_inter_Icc hr0 hrpi]
      _ = A ∪ B := by
          simpa only [A, B] using!
            preimage_closedBall_inter_centered_Icc hrpi hs0 hspi hd0 hdpi
  have hdisjoint : AEDisjoint (volume : Measure ℝ) A B := by
    rw [AEDisjoint]
    apply measure_mono_null (t := {d - Real.pi})
    · intro x hx
      simp only [A, B, mem_inter_iff, mem_Icc] at hx
      simp only [mem_singleton_iff]
      apply le_antisymm
      · linarith
      · linarith
    · exact measure_singleton _
  have hvolA :
      volume A = ENNReal.ofReal (lineArcOverlap r s d) := by
    exact volume_inter_centeredIntervals hd0
  have hwrap0 : 0 ≤ 2 * Real.pi - d := by
    linarith [Real.pi_pos]
  have hvolB :
      volume B =
        ENNReal.ofReal (lineArcOverlap r s (2 * Real.pi - d)) := by
    unfold B
    have hlo :
        d - 2 * Real.pi - s = -(2 * Real.pi - d) - s := by ring
    have hhi :
        d - 2 * Real.pi + s = -(2 * Real.pi - d) + s := by ring
    rw [hlo, hhi]
    exact volume_inter_centeredIntervals_neg hwrap0
  calc
    volume
        (closedBall (0 : AddCircle (2 * Real.pi)) r ∩
          closedBall (d : AddCircle (2 * Real.pi)) s) =
        volume
          (QuotientAddGroup.mk ⁻¹'
                (closedBall (0 : AddCircle (2 * Real.pi)) r ∩
                  closedBall (d : AddCircle (2 * Real.pi)) s) ∩
            Ioc (-Real.pi) Real.pi) := by
      simpa only [hfund] using!
        AddCircle.add_projection_respects_measure
          (2 * Real.pi) (-Real.pi)
          (measurableSet_closedBall.inter measurableSet_closedBall)
    _ = volume
          (QuotientAddGroup.mk ⁻¹'
                (closedBall (0 : AddCircle (2 * Real.pi)) r ∩
                  closedBall (d : AddCircle (2 * Real.pi)) s) ∩
            Icc (-Real.pi) Real.pi) := by
      exact measure_congr
        (ae_eq_set_inter .rfl
          (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ))))
    _ = volume (A ∪ B) := congr_arg volume hpreimage
    _ = volume A + volume B := by
      exact measure_union₀
        (measurableSet_Icc.inter measurableSet_Icc).nullMeasurableSet
        hdisjoint
    _ = ENNReal.ofReal (lineArcOverlap r s d) +
          ENNReal.ofReal (lineArcOverlap r s (2 * Real.pi - d)) := by
      rw [hvolA, hvolB]
    _ = ENNReal.ofReal
          (lineArcOverlap r s d +
            lineArcOverlap r s (2 * Real.pi - d)) := by
      rw [ENNReal.ofReal_add
        (lineArcOverlap_nonneg r s d)
        (lineArcOverlap_nonneg r s (2 * Real.pi - d))]
    _ = ENNReal.ofReal (circleArcOverlap r s d) := by
      rw [circleArcOverlap_eq_line_add_wrap hr0 hrpi hs0 hspi hd0 hdpi]
private theorem volume_inter_addCircle_closedBall_zero_coe_abs
    {r s q : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi)
    (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi)
    (hqlo : -Real.pi ≤ q) (hqhi : q ≤ Real.pi) :
    volume
        (closedBall (0 : AddCircle (2 * Real.pi)) r ∩
          closedBall (q : AddCircle (2 * Real.pi)) s) =
      ENNReal.ofReal (circleArcOverlap r s |q|) := by
  rcases le_total 0 q with hq0 | hq0
  · simpa [abs_of_nonneg hq0] using!
      volume_inter_addCircle_closedBall
        hr0 hrpi hs0 hspi hq0 hqhi
  · let U : Set (AddCircle (2 * Real.pi)) :=
      closedBall (0 : AddCircle (2 * Real.pi)) r ∩
        closedBall (q : AddCircle (2 * Real.pi)) s
    have hpreimage : Neg.neg ⁻¹' U =
        closedBall (0 : AddCircle (2 * Real.pi)) r ∩
          closedBall ((-q : ℝ) : AddCircle (2 * Real.pi)) s := by
      ext z
      simp [U, mem_closedBall]
    calc
      volume U = volume (Neg.neg ⁻¹' U) :=
        (Measure.measure_preimage_neg volume U).symm
      _ = volume
          (closedBall (0 : AddCircle (2 * Real.pi)) r ∩
            closedBall ((-q : ℝ) : AddCircle (2 * Real.pi)) s) := by
        rw [hpreimage]
      _ = ENNReal.ofReal (circleArcOverlap r s (-q)) := by
        exact volume_inter_addCircle_closedBall
          hr0 hrpi hs0 hspi (by linarith) (by linarith)
      _ = ENNReal.ofReal (circleArcOverlap r s |q|) := by
        rw [abs_of_nonpos hq0]
theorem volume_inter_addCircle_closedBalls
    {x y : AddCircle (2 * Real.pi)} {r s : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi)
    (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi) :
    volume (closedBall x r ∩ closedBall y s) =
      ENNReal.ofReal (circleArcOverlap r s (dist x y)) := by
  let qsub : Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (y - x)
  let q : ℝ := qsub.1
  have hqmem : q ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := qsub.2
  have hqlo : -Real.pi ≤ q := hqmem.1.le
  have hqhi : q ≤ Real.pi := by linarith [hqmem.2]
  have hqcoe : (q : AddCircle (2 * Real.pi)) = y - x := by
    change (AddCircle.equivIoc (2 * Real.pi) (-Real.pi)).symm qsub = y - x
    exact Equiv.symm_apply_apply _ _
  have hqnorm : ‖(q : AddCircle (2 * Real.pi))‖ = |q| := by
    apply (AddCircle.norm_coe_eq_abs_iff
      (2 * Real.pi) (by positivity)).2
    rw [abs_of_pos Real.two_pi_pos]
    apply abs_le.2
    constructor <;> linarith
  have hdist : dist x y = |q| := by
    calc
      dist x y = ‖y - x‖ := by rw [dist_comm, dist_eq_norm]
      _ = ‖(q : AddCircle (2 * Real.pi))‖ := by rw [hqcoe]
      _ = |q| := hqnorm
  let U : Set (AddCircle (2 * Real.pi)) :=
    closedBall x r ∩ closedBall y s
  have htranslate : (fun z : AddCircle (2 * Real.pi) => x + z) ⁻¹' U =
      closedBall (0 : AddCircle (2 * Real.pi)) r ∩
        closedBall (y - x) s := by
    simp [U, sub_eq_add_neg]
  calc
    volume U = volume
        ((fun z : AddCircle (2 * Real.pi) => x + z) ⁻¹' U) :=
      (measure_preimage_add volume x U).symm
    _ = volume
        (closedBall (0 : AddCircle (2 * Real.pi)) r ∩
          closedBall (y - x) s) := by
      rw [htranslate]
    _ = volume
        (closedBall (0 : AddCircle (2 * Real.pi)) r ∩
          closedBall (q : AddCircle (2 * Real.pi)) s) := by
      rw [hqcoe]
    _ = ENNReal.ofReal (circleArcOverlap r s |q|) :=
      volume_inter_addCircle_closedBall_zero_coe_abs
        hr0 hrpi hs0 hspi hqlo hqhi
    _ = ENNReal.ofReal (circleArcOverlap r s (dist x y)) := by
      rw [hdist]
theorem volume_inter_addCircle_closedBalls_mono_distance
    {w x y z : AddCircle (2 * Real.pi)} {r s : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi)
    (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi)
    (hdist : dist w x ≤ dist y z) :
    volume (closedBall y r ∩ closedBall z s) ≤
      volume (closedBall w r ∩ closedBall x s) := by
  rw [volume_inter_addCircle_closedBalls hr0 hrpi hs0 hspi,
    volume_inter_addCircle_closedBalls hr0 hrpi hs0 hspi]
  exact ENNReal.ofReal_le_ofReal
    (circleArcOverlap_mono_distance hdist)
theorem volume_inter_addCircle_closedBall_mono_distance
    {r s d e : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi)
    (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi)
    (hd0 : 0 ≤ d) (hdpi : d ≤ Real.pi)
    (he0 : 0 ≤ e) (hepi : e ≤ Real.pi) (hde : d ≤ e) :
    volume
        (closedBall (0 : AddCircle (2 * Real.pi)) r ∩
          closedBall (e : AddCircle (2 * Real.pi)) s) ≤
      volume
        (closedBall (0 : AddCircle (2 * Real.pi)) r ∩
          closedBall (d : AddCircle (2 * Real.pi)) s) := by
  rw [volume_inter_addCircle_closedBall hr0 hrpi hs0 hspi he0 hepi,
    volume_inter_addCircle_closedBall hr0 hrpi hs0 hspi hd0 hdpi]
  exact ENNReal.ofReal_le_ofReal (circleArcOverlap_mono_distance hde)
theorem layerCake_ballCrossEnergy_mono_distance
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (R : α → ℝ) (S : β → ℝ)
    (hR0 : ∀ a, 0 ≤ R a) (hRpi : ∀ a, R a ≤ Real.pi)
    (hS0 : ∀ b, 0 ≤ S b) (hSpi : ∀ b, S b ≤ Real.pi)
    {d e : ℝ} (hd0 : 0 ≤ d) (hdpi : d ≤ Real.pi)
    (he0 : 0 ≤ e) (hepi : e ≤ Real.pi) (hde : d ≤ e) :
    (∫⁻ a, ∫⁻ b,
        volume
          (closedBall (0 : AddCircle (2 * Real.pi)) (R a) ∩
            closedBall (e : AddCircle (2 * Real.pi)) (S b)) ∂ν ∂μ) ≤
      ∫⁻ a, ∫⁻ b,
        volume
          (closedBall (0 : AddCircle (2 * Real.pi)) (R a) ∩
            closedBall (d : AddCircle (2 * Real.pi)) (S b)) ∂ν ∂μ := by
  apply lintegral_mono
  intro a
  apply lintegral_mono
  intro b
  exact volume_inter_addCircle_closedBall_mono_distance
    (hR0 a) (hRpi a) (hS0 b) (hSpi b)
    hd0 hdpi he0 hepi hde
theorem antitoneOn_of_layerCake_ballOverlap
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (R : α → ℝ) (S : β → ℝ)
    (hR0 : ∀ a, 0 ≤ R a) (hRpi : ∀ a, R a ≤ Real.pi)
    (hS0 : ∀ b, 0 ≤ S b) (hSpi : ∀ b, S b ≤ Real.pi)
    (E : ℝ → ℝ≥0∞)
    (hE : ∀ d ∈ Icc (0 : ℝ) Real.pi,
      E d = ∫⁻ a, ∫⁻ b,
        volume
          (closedBall (0 : AddCircle (2 * Real.pi)) (R a) ∩
            closedBall (d : AddCircle (2 * Real.pi)) (S b)) ∂ν ∂μ) :
    AntitoneOn E (Icc (0 : ℝ) Real.pi) := by
  intro d hd e he hde
  rw [hE e he, hE d hd]
  exact layerCake_ballCrossEnergy_mono_distance
    μ ν R S hR0 hRpi hS0 hSpi
    hd.1 hd.2 he.1 he.2 hde
end
end Erdos1038
end
section
open Metric Set MeasureTheory
open scoped ENNReal
namespace Erdos1038
noncomputable section
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
def circleLogDeficitAt (c z : (AddCircle (2 * Real.pi))) : ℝ :=
  -Real.log (Real.sin (dist z c / 2))
def circleLogDeficit (z : (AddCircle (2 * Real.pi))) : ℝ :=
  circleLogDeficitAt 0 z
@[simp]
lemma circleLogDeficitAt_zero (z : (AddCircle (2 * Real.pi))) :
    circleLogDeficitAt 0 z = circleLogDeficit z := rfl
def circleLogLayerRadius (t : ℝ) : ℝ :=
  2 * Real.arcsin (Real.exp (-t))
lemma addCircle_dist_le_pi (c z : (AddCircle (2 * Real.pi))) :
    dist z c ≤ Real.pi := by
  rw [dist_eq_norm]
  have h := AddCircle.norm_le_half_period
    (2 * Real.pi) (x := z - c) (by positivity)
  rw [abs_of_pos Real.two_pi_pos] at h
  nlinarith
lemma circleLogDeficitAt_nonneg (c z : (AddCircle (2 * Real.pi))) :
    0 ≤ circleLogDeficitAt c z := by
  unfold circleLogDeficitAt
  apply neg_nonneg.mpr
  apply Real.log_nonpos
  · apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · have h := addCircle_dist_le_pi c z
      nlinarith [Real.pi_pos]
  · exact Real.sin_le_one _
lemma circleLogDeficit_nonneg (z : (AddCircle (2 * Real.pi))) :
    0 ≤ circleLogDeficit z :=
  circleLogDeficitAt_nonneg 0 z
lemma measurable_circleLogDeficitAt (c : (AddCircle (2 * Real.pi))) :
    Measurable (circleLogDeficitAt c) := by
  unfold circleLogDeficitAt
  fun_prop
lemma measurable_circleLogDeficit :
    Measurable circleLogDeficit :=
  measurable_circleLogDeficitAt 0
lemma circleLogLayerRadius_pos {t : ℝ} (_ht : 0 < t) :
    0 < circleLogLayerRadius t := by
  unfold circleLogLayerRadius
  have he : 0 < Real.exp (-t) := Real.exp_pos _
  have ha : 0 < Real.arcsin (Real.exp (-t)) :=
    Real.arcsin_pos.mpr he
  linarith
lemma circleLogLayerRadius_lt_pi {t : ℝ} (ht : 0 < t) :
    circleLogLayerRadius t < Real.pi := by
  unfold circleLogLayerRadius
  have he : Real.exp (-t) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have ha : Real.arcsin (Real.exp (-t)) < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr he
  linarith
lemma circleLogLayerRadius_nonneg (t : ℝ) :
    0 ≤ circleLogLayerRadius t := by
  unfold circleLogLayerRadius
  exact mul_nonneg zero_le_two
    (Real.arcsin_nonneg.mpr (Real.exp_pos _).le)
lemma circleLogLayerRadius_le_pi (t : ℝ) :
    circleLogLayerRadius t ≤ Real.pi := by
  unfold circleLogLayerRadius
  nlinarith [Real.arcsin_le_pi_div_two (Real.exp (-t))]
private lemma log_sin_lt_iff {a t : ℝ}
    (ha0 : 0 < a) (hapi : a ≤ Real.pi / 2) (ht : 0 < t) :
    t < -Real.log (Real.sin a) ↔
      a < Real.arcsin (Real.exp (-t)) := by
  have ha_pi : a < Real.pi := by linarith [Real.pi_pos]
  have hsin0 : 0 < Real.sin a :=
    Real.sin_pos_of_pos_of_lt_pi ha0 ha_pi
  have hexp0 : 0 < Real.exp (-t) := Real.exp_pos _
  have hexp1 : Real.exp (-t) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have ha_mem : a ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hapi⟩
  have harcsin_mem : Real.arcsin (Real.exp (-t)) ∈
      Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_le_arcsin _,
      Real.arcsin_le_pi_div_two _⟩
  constructor
  · intro h
    have hlog : Real.log (Real.sin a) < -t := by linarith
    have hsinexp : Real.sin a < Real.exp (-t) := by
      rw [← Real.exp_log hsin0]
      exact Real.exp_lt_exp.mpr hlog
    have hsin : Real.sin a <
        Real.sin (Real.arcsin (Real.exp (-t))) := by
      rwa [Real.sin_arcsin (by linarith) hexp1.le]
    exact Real.strictMonoOn_sin.lt_iff_lt ha_mem harcsin_mem |>.mp hsin
  · intro h
    have hsin : Real.sin a <
        Real.sin (Real.arcsin (Real.exp (-t))) :=
      Real.strictMonoOn_sin ha_mem harcsin_mem h
    rw [Real.sin_arcsin (by linarith) hexp1.le] at hsin
    have hlog : Real.log (Real.sin a) < -t := by
      have hmono : Real.log (Real.sin a) < Real.log (Real.exp (-t)) :=
        Real.log_lt_log hsin0 hsin
      simpa only [Real.log_exp] using hmono
    linarith
theorem circleLogDeficitAt_superlevel {c z : (AddCircle (2 * Real.pi))} {t : ℝ}
    (ht : 0 < t) :
    t < circleLogDeficitAt c z ↔
      0 < dist z c ∧ dist z c < circleLogLayerRadius t := by
  have hd0 : 0 ≤ dist z c := dist_nonneg
  have hdpi := addCircle_dist_le_pi c z
  rcases hd0.eq_or_lt with hd | hd
  · have hz : z = c := dist_eq_zero.mp hd.symm
    subst z
    constructor
    · intro h
      have hneg : t < 0 := by
        simpa [circleLogDeficitAt] using! h
      linarith
    · rintro ⟨h, _⟩
      exfalso
      have hzero : (0 : ℝ) < 0 := by
        simpa only [dist_self] using! h
      exact lt_irrefl 0 hzero
  · unfold circleLogDeficitAt circleLogLayerRadius
    have hhalf0 : 0 < dist z c / 2 := by positivity
    have hhalfpi : dist z c / 2 ≤ Real.pi / 2 := by linarith
    rw [log_sin_lt_iff hhalf0 hhalfpi ht]
    constructor
    · intro h
      exact ⟨hd, by linarith⟩
    · intro h
      linarith
theorem circleLogDeficitAt_superlevel_set (c : (AddCircle (2 * Real.pi)))
    (t : ℝ) (ht : 0 < t) :
    {z : (AddCircle (2 * Real.pi)) | t ≤ circleLogDeficitAt c z} =
      closedBall c (circleLogLayerRadius t) \ {c} := by
  ext z
  simp only [mem_ofPred_eq, mem_sdiff, mem_closedBall,
    mem_singleton_iff]
  have hd0 : 0 ≤ dist z c := dist_nonneg
  have hdpi : dist z c ≤ Real.pi := addCircle_dist_le_pi c z
  have hx : dist z c / 2 ∈
      Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have hy : Real.exp (-t) ∈ Icc (-1 : ℝ) 1 := by
    constructor
    · linarith [Real.exp_pos (-t)]
    · exact Real.exp_le_one_iff.mpr (by linarith)
  constructor
  · intro h
    have hzc : z ≠ c := by
      intro hzc
      subst z
      simp [circleLogDeficitAt] at h
      linarith
    have hdpos : 0 < dist z c := dist_pos.mpr hzc
    have hspos : 0 < Real.sin (dist z c / 2) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · linarith
      · linarith [Real.pi_pos]
    have hlog :
        Real.log (Real.sin (dist z c / 2)) ≤ -t := by
      unfold circleLogDeficitAt at h
      linarith
    have hsin :
        Real.sin (dist z c / 2) ≤ Real.exp (-t) :=
      (Real.log_le_iff_le_exp hspos).mp hlog
    have hhalf :
        dist z c / 2 ≤ Real.arcsin (Real.exp (-t)) :=
      (Real.le_arcsin_iff_sin_le hx hy).2 hsin
    exact ⟨by
      change dist z c ≤ 2 * Real.arcsin (Real.exp (-t))
      linarith, hzc⟩
  · rintro ⟨hball, hzc⟩
    have hdpos : 0 < dist z c := dist_pos.mpr hzc
    have hspos : 0 < Real.sin (dist z c / 2) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · linarith
      · linarith [Real.pi_pos]
    have hhalf :
        dist z c / 2 ≤ Real.arcsin (Real.exp (-t)) := by
      unfold circleLogLayerRadius at hball
      linarith
    have hsin :
        Real.sin (dist z c / 2) ≤ Real.exp (-t) :=
      (Real.le_arcsin_iff_sin_le hx hy).1 hhalf
    have hlog :
        Real.log (Real.sin (dist z c / 2)) ≤ -t :=
      (Real.log_le_iff_le_exp hspos).2 hsin
    unfold circleLogDeficitAt
    linarith
lemma volume_angleCircle_singleton_zero (c : (AddCircle (2 * Real.pi))) :
    volume ({c} : Set (AddCircle (2 * Real.pi))) = 0 := by
  calc
    volume ({c} : Set (AddCircle (2 * Real.pi))) = volume (closedBall c 0) := by
      rw [closedBall_zero]
    _ = ENNReal.ofReal (min (2 * Real.pi) (2 * 0)) :=
      AddCircle.volume_closedBall (2 * Real.pi) 0
    _ = 0 := by simp
theorem lintegral_circleLogDeficitAt_closedBall
    {c x : (AddCircle (2 * Real.pi))} {s : ℝ} :
    (∫⁻ z in closedBall x s,
        ENNReal.ofReal (circleLogDeficitAt c z)) =
      ∫⁻ t in Ioi (0 : ℝ),
        volume
          (closedBall c (circleLogLayerRadius t) ∩ closedBall x s) := by
  have hlayer := lintegral_eq_lintegral_meas_lt
    ((volume : Measure (AddCircle (2 * Real.pi))).restrict (closedBall x s))
    (Filter.Eventually.of_forall fun z =>
      circleLogDeficitAt_nonneg c z)
    (measurable_circleLogDeficitAt c).aemeasurable
  rw [hlayer]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hlevel :
      {z : (AddCircle (2 * Real.pi)) | t < circleLogDeficitAt c z} =
        ball c (circleLogLayerRadius t) \ {c} := by
    ext z
    rw [mem_ofPred_eq, circleLogDeficitAt_superlevel ht]
    simp only [mem_sdiff, mem_ball, mem_singleton_iff]
    constructor
    · rintro ⟨hd0, hdr⟩
      exact ⟨hdr, dist_ne_zero.mp hd0.ne'⟩
    · rintro ⟨hdr, hne⟩
      exact ⟨dist_pos.mpr hne, hdr⟩
  change
    (volume.restrict (closedBall x s))
        {z : (AddCircle (2 * Real.pi)) | t < circleLogDeficitAt c z} = _
  rw [Measure.restrict_apply
    (measurableSet_lt measurable_const
      (measurable_circleLogDeficitAt c)), hlevel]
  have hcnull := volume_angleCircle_singleton_zero c
  apply measure_congr
  exact ae_eq_set_inter
    ((sdiff_null_ae_eq_self hcnull).trans
      AddCircle.closedBall_ae_eq_ball.symm)
    .rfl
def circleArcOverlapLayerRadius (r s level : ℝ) : ℝ :=
  if level < 2 * (r + s - Real.pi) then Real.pi
  else if level < 2 * r ∧ level < 2 * s then
    max 0 (min Real.pi (r + s - level))
  else 0
lemma circleArcOverlapLayerRadius_nonneg (r s level : ℝ) :
    0 ≤ circleArcOverlapLayerRadius r s level := by
  unfold circleArcOverlapLayerRadius
  split_ifs <;> simp [Real.pi_pos.le]
lemma circleArcOverlapLayerRadius_le_pi (r s level : ℝ) :
    circleArcOverlapLayerRadius r s level ≤ Real.pi := by
  unfold circleArcOverlapLayerRadius
  split_ifs <;> simp [Real.pi_pos.le]
private lemma level_lt_circleArcOverlap_iff {r s d level : ℝ}
    (hlevel : 0 < level) :
    level < circleArcOverlap r s d ↔
      level < 2 * (r + s - Real.pi) ∨
        (level < 2 * r ∧ level < 2 * s ∧
          d < r + s - level) := by
  unfold circleArcOverlap lineArcOverlap
  rw [lt_max_iff, lt_max_iff, lt_min_iff, lt_min_iff]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · linarith
    · exact Or.inr ⟨h.1, h.2.1, by linarith [h.2.2]⟩
  · rintro (h | ⟨hr, hs, hd⟩)
    · exact Or.inl h
    · exact Or.inr <| Or.inr ⟨hr, hs, by linarith⟩
lemma measurable_circleArcOverlap_dist (r s : ℝ) (c : (AddCircle (2 * Real.pi))) :
    Measurable fun z : (AddCircle (2 * Real.pi)) => circleArcOverlap r s (dist z c) := by
  unfold circleArcOverlap lineArcOverlap
  fun_prop
private theorem circleArcOverlap_superlevel_ae_closedBall
    {r s level : ℝ} (c : (AddCircle (2 * Real.pi))) (hlevel : 0 < level) :
    {z : (AddCircle (2 * Real.pi)) |
        level < circleArcOverlap r s (dist z c)} =ᵐ[volume]
      closedBall c (circleArcOverlapLayerRadius r s level) := by
  by_cases hfloor : level < 2 * (r + s - Real.pi)
  · have hleft :
        {z : (AddCircle (2 * Real.pi)) |
            level < circleArcOverlap r s (dist z c)} = univ := by
      apply eq_univ_iff_forall.mpr
      intro z
      exact (level_lt_circleArcOverlap_iff hlevel).2 (Or.inl hfloor)
    have hradius :
        circleArcOverlapLayerRadius r s level = Real.pi := by
      simp [circleArcOverlapLayerRadius, hfloor]
    have hball : closedBall c Real.pi = univ := by
      apply AddCircle.closedBall_eq_univ_of_half_period_le
        (2 * Real.pi) (by positivity) c
      rw [abs_of_pos Real.two_pi_pos]
      linarith
    rw [hleft, hradius, hball]
  · by_cases hcaps : level < 2 * r ∧ level < 2 * s
    · have hrad0 : 0 < r + s - level := by
        nlinarith
      have hradpi : r + s - level ≤ Real.pi := by
        have hfloor' : 2 * (r + s - Real.pi) ≤ level :=
          not_lt.mp hfloor
        linarith
      have hradius :
          circleArcOverlapLayerRadius r s level = r + s - level := by
        simp [circleArcOverlapLayerRadius, hfloor, hcaps,
          max_eq_right hrad0.le, min_eq_right hradpi]
      have hleft :
          {z : (AddCircle (2 * Real.pi)) |
              level < circleArcOverlap r s (dist z c)} =
            ball c (r + s - level) := by
        ext z
        rw [mem_ofPred_eq, level_lt_circleArcOverlap_iff hlevel,
          mem_ball]
        simp [hfloor, hcaps]
      rw [hleft, hradius]
      exact AddCircle.closedBall_ae_eq_ball.symm
    · have hradius :
          circleArcOverlapLayerRadius r s level = 0 := by
        simp [circleArcOverlapLayerRadius, hfloor, hcaps]
      have hleft :
          {z : (AddCircle (2 * Real.pi)) |
              level < circleArcOverlap r s (dist z c)} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        rw [mem_ofPred_eq, level_lt_circleArcOverlap_iff hlevel] at hz
        rcases hz with hfloor' | hactive
        · exact hfloor hfloor'
        · exact hcaps ⟨hactive.1, hactive.2.1⟩
      rw [hleft, hradius]
      simpa using!
        (AddCircle.closedBall_ae_eq_ball
          (x := c) (ε := (0 : ℝ))).symm
def circleArcOverlapPotential (r s q d : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in closedBall (0 : (AddCircle (2 * Real.pi))) q,
    ENNReal.ofReal
      (circleArcOverlap r s (dist z (d : (AddCircle (2 * Real.pi)))))
theorem circleArcOverlapPotential_eq_layerCake
    (r s q d : ℝ) :
    circleArcOverlapPotential r s q d =
      ∫⁻ level in Ioi (0 : ℝ),
        volume
          (closedBall (0 : (AddCircle (2 * Real.pi))) q ∩
            closedBall (d : (AddCircle (2 * Real.pi)))
              (circleArcOverlapLayerRadius r s level)) := by
  unfold circleArcOverlapPotential
  have hlayer := lintegral_eq_lintegral_meas_lt
    ((volume : Measure (AddCircle (2 * Real.pi))).restrict
      (closedBall (0 : (AddCircle (2 * Real.pi))) q))
    (Filter.Eventually.of_forall fun z =>
      circleArcOverlap_nonneg r s (dist z (d : (AddCircle (2 * Real.pi)))))
    (measurable_circleArcOverlap_dist
      r s (d : (AddCircle (2 * Real.pi)))).aemeasurable
  rw [hlayer]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro level hlevel
  change
    (volume.restrict (closedBall (0 : (AddCircle (2 * Real.pi))) q))
        {z : (AddCircle (2 * Real.pi)) |
          level < circleArcOverlap r s (dist z (d : (AddCircle (2 * Real.pi))))} = _
  rw [Measure.restrict_apply
    (measurableSet_lt measurable_const
      (measurable_circleArcOverlap_dist r s (d : (AddCircle (2 * Real.pi)))))]
  calc
    volume
        ({z : (AddCircle (2 * Real.pi)) |
            level < circleArcOverlap r s (dist z (d : (AddCircle (2 * Real.pi))))} ∩
          closedBall (0 : (AddCircle (2 * Real.pi))) q) =
        volume
          (closedBall (d : (AddCircle (2 * Real.pi)))
              (circleArcOverlapLayerRadius r s level) ∩
            closedBall (0 : (AddCircle (2 * Real.pi))) q) := by
      apply measure_congr
      exact ae_eq_set_inter
        (circleArcOverlap_superlevel_ae_closedBall
          (d : (AddCircle (2 * Real.pi))) hlevel)
        .rfl
    _ = volume
        (closedBall (0 : (AddCircle (2 * Real.pi))) q ∩
          closedBall (d : (AddCircle (2 * Real.pi)))
            (circleArcOverlapLayerRadius r s level)) := by
      rw [inter_comm]
theorem circleArcOverlapPotential_antitoneOn
    {r s q : ℝ} (hq0 : 0 ≤ q) (hqpi : q ≤ Real.pi) :
    AntitoneOn (circleArcOverlapPotential r s q)
      (Icc (0 : ℝ) Real.pi) := by
  apply antitoneOn_of_layerCake_ballOverlap
    (Measure.dirac ())
    ((volume : Measure ℝ).restrict (Ioi 0))
    (fun _ : Unit => q)
    (circleArcOverlapLayerRadius r s)
    (fun _ => hq0) (fun _ => hqpi)
    (circleArcOverlapLayerRadius_nonneg r s)
    (circleArcOverlapLayerRadius_le_pi r s)
  intro d _hd
  rw [circleArcOverlapPotential_eq_layerCake]
  simp only [lintegral_dirac]
def circleLogArcPotential (s d : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in closedBall (d : (AddCircle (2 * Real.pi))) s,
    ENNReal.ofReal (circleLogDeficit z)
theorem circleLogArcPotential_eq_layerCake (s d : ℝ) :
    circleLogArcPotential s d =
      ∫⁻ t in Ioi (0 : ℝ),
        volume
          (closedBall (0 : (AddCircle (2 * Real.pi))) (circleLogLayerRadius t) ∩
            closedBall (d : (AddCircle (2 * Real.pi))) s) := by
  exact lintegral_circleLogDeficitAt_closedBall
theorem circleLogArcPotential_antitoneOn {s : ℝ}
    (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi) :
    AntitoneOn (circleLogArcPotential s) (Icc (0 : ℝ) Real.pi) := by
  apply antitoneOn_of_layerCake_ballOverlap
    ((volume : Measure ℝ).restrict (Ioi 0)) (Measure.dirac ())
    circleLogLayerRadius (fun _ : Unit => s)
    circleLogLayerRadius_nonneg circleLogLayerRadius_le_pi
    (fun _ => hs0) (fun _ => hspi)
  intro d _hd
  unfold circleLogArcPotential circleLogDeficit
  rw [lintegral_circleLogDeficitAt_closedBall]
  simp only [lintegral_dirac]
def circleLogTwoArcEnergy (r s d : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in closedBall (0 : (AddCircle (2 * Real.pi))) r,
    ∫⁻ y in closedBall (d : (AddCircle (2 * Real.pi))) s,
      ENNReal.ofReal (circleLogDeficitAt x y)
theorem circleLogTwoArcEnergy_eq_iteratedLayerCake (r s d : ℝ) :
    circleLogTwoArcEnergy r s d =
      ∫⁻ x in closedBall (0 : (AddCircle (2 * Real.pi))) r,
        ∫⁻ t in Ioi (0 : ℝ),
          volume
            (closedBall x (circleLogLayerRadius t) ∩
              closedBall (d : (AddCircle (2 * Real.pi))) s) := by
  unfold circleLogTwoArcEnergy
  apply lintegral_congr
  intro x
  exact lintegral_circleLogDeficitAt_closedBall
lemma measurable_circleLogOverlapLayer (s : ℝ) (d : (AddCircle (2 * Real.pi)))
    (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi) :
    Measurable fun p : (AddCircle (2 * Real.pi)) × ℝ =>
      volume
        (closedBall p.1 (circleLogLayerRadius p.2) ∩
          closedBall d s) := by
  have hfun : (fun p : (AddCircle (2 * Real.pi)) × ℝ =>
      volume
        (closedBall p.1 (circleLogLayerRadius p.2) ∩
          closedBall d s)) =
      fun p => ENNReal.ofReal
        (circleArcOverlap (circleLogLayerRadius p.2) s
          (dist p.1 d)) := by
    funext p
    exact volume_inter_addCircle_closedBalls
      (circleLogLayerRadius_nonneg p.2)
      (circleLogLayerRadius_le_pi p.2) hs0 hspi
  rw [hfun]
  apply ENNReal.measurable_ofReal.comp
  unfold circleArcOverlap lineArcOverlap circleLogLayerRadius
  fun_prop
theorem circleLogTwoArcEnergy_eq_swappedLayerCake
    (r s d : ℝ) (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi) :
    circleLogTwoArcEnergy r s d =
      ∫⁻ t in Ioi (0 : ℝ),
        ∫⁻ x in closedBall (0 : (AddCircle (2 * Real.pi))) r,
          volume
            (closedBall x (circleLogLayerRadius t) ∩
              closedBall (d : (AddCircle (2 * Real.pi))) s) := by
  rw [circleLogTwoArcEnergy_eq_iteratedLayerCake]
  apply lintegral_lintegral_swap
  exact (measurable_circleLogOverlapLayer
    s (d : (AddCircle (2 * Real.pi))) hs0 hspi).aemeasurable
theorem circleLogTwoArcEnergy_eq_overlapPotentials
    (r s d : ℝ) (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi) :
    circleLogTwoArcEnergy r s d =
      ∫⁻ t in Ioi (0 : ℝ),
        circleArcOverlapPotential
          (circleLogLayerRadius t) s r d := by
  rw [circleLogTwoArcEnergy_eq_swappedLayerCake r s d hs0 hspi]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t _ht
  unfold circleArcOverlapPotential
  apply setLIntegral_congr_fun measurableSet_closedBall
  intro x _hx
  exact volume_inter_addCircle_closedBalls
    (circleLogLayerRadius_nonneg t)
    (circleLogLayerRadius_le_pi t) hs0 hspi
theorem circleLogTwoArcEnergy_antitoneOn {r s : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi)
    (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi) :
    AntitoneOn (circleLogTwoArcEnergy r s)
      (Icc (0 : ℝ) Real.pi) := by
  intro d hd e he hde
  rw [circleLogTwoArcEnergy_eq_overlapPotentials r s e hs0 hspi,
    circleLogTwoArcEnergy_eq_overlapPotentials r s d hs0 hspi]
  apply setLIntegral_mono' measurableSet_Ioi
  intro t _ht
  exact
    (circleArcOverlapPotential_antitoneOn
      (r := circleLogLayerRadius t) (s := s) (q := r)
      hr0 hrpi) hd he hde
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
def terminalShellComponentRadius (lower upper : ℝ) : ℝ :=
  (upper - lower) / 2
def terminalShellOppositeSeparation (lower₁ upper lower₂ : ℝ) : ℝ :=
  min (upper + (lower₁ + lower₂) / 2)
    (2 * Real.pi - (upper + (lower₁ + lower₂) / 2))
def centeredCompressionOppositeSeparation
    (lower₁ upper lower₂ : ℝ) : ℝ :=
  upper - (lower₁ + lower₂) / 2
lemma terminalShellComponentRadius_mem_Icc
    {lower upper : ℝ} (hlower : 0 ≤ lower)
    (hlowerUpper : lower ≤ upper) (hupper : upper ≤ Real.pi) :
    terminalShellComponentRadius lower upper ∈ Icc 0 Real.pi := by
  unfold terminalShellComponentRadius
  constructor <;> linarith [Real.pi_pos]
lemma centeredCompressionOppositeSeparation_mem_Icc
    {lower₁ upper lower₂ : ℝ}
    (hlower₁ : 0 ≤ lower₁) (hlower₂ : 0 ≤ lower₂)
    (hlower₁Upper : lower₁ ≤ upper) (hlower₂Upper : lower₂ ≤ upper)
    (hupper : upper ≤ Real.pi) :
    centeredCompressionOppositeSeparation lower₁ upper lower₂ ∈
      Icc 0 Real.pi := by
  unfold centeredCompressionOppositeSeparation
  constructor <;> linarith
lemma terminalShellOppositeSeparation_mem_Icc
    {lower₁ upper lower₂ : ℝ}
    (hlower₁ : 0 ≤ lower₁) (hlower₂ : 0 ≤ lower₂)
    (hlower₁Upper : lower₁ ≤ upper) (hlower₂Upper : lower₂ ≤ upper)
    (hupper : upper ≤ Real.pi) :
    terminalShellOppositeSeparation lower₁ upper lower₂ ∈
      Icc 0 Real.pi := by
  let x := upper + (lower₁ + lower₂) / 2
  have hx0 : 0 ≤ x := by dsimp only [x]; linarith
  have hx2pi : x ≤ 2 * Real.pi := by
    dsimp only [x]
    linarith
  have hminpi : min x (2 * Real.pi - x) ≤ Real.pi := by
    rcases le_total x Real.pi with hx | hx
    · exact (min_le_left _ _).trans hx
    · exact (min_le_right _ _).trans (by linarith)
  unfold terminalShellOppositeSeparation
  change min x (2 * Real.pi - x) ∈ Icc 0 Real.pi
  exact ⟨le_min hx0 (by linarith), hminpi⟩
theorem circleLogTerminalShell_oppositeEnergy_le_compressed
    {lower₁ upper lower₂ : ℝ}
    (hlower₁ : 0 ≤ lower₁) (hlower₂ : 0 ≤ lower₂)
    (hlower₁Upper : lower₁ ≤ upper) (hlower₂Upper : lower₂ ≤ upper)
    (hupper : upper ≤ Real.pi) :
    circleLogTwoArcEnergy
        (terminalShellComponentRadius lower₁ upper)
        (terminalShellComponentRadius lower₂ upper)
        (terminalShellOppositeSeparation lower₁ upper lower₂) ≤
      circleLogTwoArcEnergy
        (terminalShellComponentRadius lower₁ upper)
        (terminalShellComponentRadius lower₂ upper)
        (centeredCompressionOppositeSeparation lower₁ upper lower₂) := by
  have hr := terminalShellComponentRadius_mem_Icc
    hlower₁ hlower₁Upper hupper
  have hs := terminalShellComponentRadius_mem_Icc
    hlower₂ hlower₂Upper hupper
  have hcompressed := centeredCompressionOppositeSeparation_mem_Icc
    hlower₁ hlower₂ hlower₁Upper hlower₂Upper hupper
  have hopposite := terminalShellOppositeSeparation_mem_Icc
    hlower₁ hlower₂ hlower₁Upper hlower₂Upper hupper
  apply circleLogTwoArcEnergy_antitoneOn
    hr.1 hr.2 hs.1 hs.2 hcompressed hopposite
  exact compressedShell_crossDistance_le hlower₁ hlower₂ hupper
theorem circleLogTerminalShell_crossDeficit_le_compressed
    {lower₁ upper lower₂ same : ℝ}
    (hlower₁ : 0 ≤ lower₁) (hlower₂ : 0 ≤ lower₂)
    (hlower₁Upper : lower₁ ≤ upper) (hlower₂Upper : lower₂ ≤ upper)
    (hupper : upper ≤ Real.pi) :
    2 * circleLogTwoArcEnergy
          (terminalShellComponentRadius lower₁ upper)
          (terminalShellComponentRadius lower₂ upper) same +
        2 * circleLogTwoArcEnergy
          (terminalShellComponentRadius lower₁ upper)
          (terminalShellComponentRadius lower₂ upper)
          (terminalShellOppositeSeparation lower₁ upper lower₂) ≤
      2 * circleLogTwoArcEnergy
          (terminalShellComponentRadius lower₁ upper)
          (terminalShellComponentRadius lower₂ upper) same +
        2 * circleLogTwoArcEnergy
          (terminalShellComponentRadius lower₁ upper)
          (terminalShellComponentRadius lower₂ upper)
          (centeredCompressionOppositeSeparation lower₁ upper lower₂) := by
  gcongr
  exact circleLogTerminalShell_oppositeEnergy_le_compressed
    hlower₁ hlower₂ hlower₁Upper hlower₂Upper hupper
end
end Erdos1038
end
section
open Set MeasureTheory
open scoped ENNReal
namespace Erdos1038
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
def densityKernelEnergy
    (mu : Measure X) (nu : Measure Y)
    (f : X → ℝ) (g : Y → ℝ) (kernel : X → Y → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y,
    ENNReal.ofReal (f x) * ENNReal.ofReal (g y) * kernel x y ∂nu ∂mu
def superlevelKernelEnergy
    (mu : Measure X) (nu : Measure Y)
    (f : X → ℝ) (g : Y → ℝ) (kernel : X → Y → ℝ≥0∞)
    (t s : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in ({x | t < f x} ×ˢ {y | s < g y}), kernel p.1 p.2 ∂(mu.prod nu)
theorem densityKernelEnergy_eq_lintegral_superlevels
    (mu : Measure X) (nu : Measure Y) [SFinite mu] [SFinite nu]
    {f : X → ℝ} {g : Y → ℝ} {kernel : X → Y → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y)
    (hkernel : Measurable (Function.uncurry kernel)) :
    densityKernelEnergy mu nu f g kernel =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        superlevelKernelEnergy mu nu f g kernel t s := by
  let base : Measure (X × Y) := mu.prod nu
  let kappa : X × Y → ℝ≥0∞ := Function.uncurry kernel
  let F : X × Y → ℝ := fun p ↦ f p.1
  let G : X × Y → ℝ := fun p ↦ g p.2
  let weighted : Measure (X × Y) := base.withDensity kappa
  let weightedG : Measure (X × Y) :=
    weighted.withDensity (fun p ↦ ENNReal.ofReal (G p))
  have hkappa : Measurable kappa := by
    simpa only [kappa] using! hkernel
  have hF : Measurable F := hf.comp measurable_fst
  have hG : Measurable G := hg.comp measurable_snd
  have hOfRealF : Measurable (fun p ↦ ENNReal.ofReal (F p)) :=
    hF.ennreal_ofReal
  have hOfRealG : Measurable (fun p ↦ ENNReal.ofReal (G p)) :=
    hG.ennreal_ofReal
  have hprodIntegrand : Measurable (fun p : X × Y ↦
      kappa p * (ENNReal.ofReal (G p) * ENNReal.ofReal (F p))) :=
    hkappa.mul (hOfRealG.mul hOfRealF)
  have hweighted :
      densityKernelEnergy mu nu f g kernel =
        ∫⁻ p, ENNReal.ofReal (F p) ∂weightedG := by
    calc
      densityKernelEnergy mu nu f g kernel =
          ∫⁻ p : X × Y,
            kappa p *
              (ENNReal.ofReal (G p) * ENNReal.ofReal (F p)) ∂base := by
        unfold densityKernelEnergy base kappa F G
        rw [lintegral_prod _ hprodIntegrand.aemeasurable]
        apply lintegral_congr
        intro x
        apply lintegral_congr
        intro y
        dsimp only [kappa, F, G, Function.uncurry_apply_pair]
        ac_rfl
      _ = ∫⁻ p, ENNReal.ofReal (G p) * ENNReal.ofReal (F p)
          ∂weighted := by
        dsimp only [weighted]
        simpa only [Pi.mul_apply] using!
          (lintegral_withDensity_eq_lintegral_mul
            base hkappa (hOfRealG.mul hOfRealF)).symm
      _ = ∫⁻ p, ENNReal.ofReal (F p) ∂weightedG := by
        dsimp only [weightedG]
        simpa only [Pi.mul_apply] using!
          (lintegral_withDensity_eq_lintegral_mul
            weighted hOfRealG hOfRealF).symm
  have houter := lintegral_eq_lintegral_meas_lt weightedG
    (Filter.Eventually.of_forall fun p ↦ hf0 p.1)
    hF.aemeasurable
  rw [hweighted, houter]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  let Ft : Set (X × Y) := {p | t < F p}
  have hFt : MeasurableSet Ft :=
    measurableSet_lt measurable_const hF
  dsimp only [weightedG]
  rw [withDensity_apply _ hFt]
  have hinner := lintegral_eq_lintegral_meas_lt
    (weighted.restrict Ft)
    (Filter.Eventually.of_forall fun p ↦ hg0 p.2)
    hG.aemeasurable
  rw [hinner]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro s hs
  let Gs : Set (X × Y) := {p | s < G p}
  have hGs : MeasurableSet Gs :=
    measurableSet_lt measurable_const hG
  change (weighted.restrict Ft) Gs = _
  rw [Measure.restrict_apply hGs]
  have hproduct : Gs ∩ Ft = {x | t < f x} ×ˢ {y | s < g y} := by
    ext p
    simp only [Gs, Ft, G, F, mem_inter_iff, mem_ofPred_eq,
      mem_prod, and_comm]
  rw [hproduct]
  unfold superlevelKernelEnergy
  dsimp only [weighted, base, kappa]
  have hlevels : MeasurableSet
      ({x | t < f x} ×ˢ {y | s < g y}) :=
    (measurableSet_lt measurable_const hf).prod
      (measurableSet_lt measurable_const hg)
  rw [withDensity_apply _ hlevels]
  rfl
theorem densityKernelEnergy_le_of_superlevelEnergy_le
    (mu : Measure X) (nu : Measure Y) [SFinite mu] [SFinite nu]
    {f : X → ℝ} {g : Y → ℝ} {kernel : X → Y → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y)
    (hkernel : Measurable (Function.uncurry kernel))
    (comparison : ℝ → ℝ → ℝ≥0∞)
    (hcomparison : ∀ t ∈ Ioi (0 : ℝ), ∀ s ∈ Ioi (0 : ℝ),
      superlevelKernelEnergy mu nu f g kernel t s ≤ comparison t s) :
    densityKernelEnergy mu nu f g kernel ≤
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), comparison t s := by
  rw [densityKernelEnergy_eq_lintegral_superlevels
    mu nu hf hg hf0 hg0 hkernel]
  apply setLIntegral_mono' measurableSet_Ioi
  intro t ht
  apply setLIntegral_mono' measurableSet_Ioi
  intro s hs
  exact hcomparison t ht s hs
def circleDensityLogDeficit
    (f g : (AddCircle (2 * Real.pi)) → ℝ) : ℝ≥0∞ :=
  densityKernelEnergy volume volume f g
    (fun x y ↦ ENNReal.ofReal (circleLogDeficitAt x y))
def circleSuperlevelLogDeficit
    (f g : (AddCircle (2 * Real.pi)) → ℝ) (t s : ℝ) : ℝ≥0∞ :=
  superlevelKernelEnergy volume volume f g
    (fun x y ↦ ENNReal.ofReal (circleLogDeficitAt x y)) t s
lemma measurable_uncurry_circleLogDeficitAt_ofReal :
    Measurable (Function.uncurry
      (fun x y : (AddCircle (2 * Real.pi)) ↦
        ENNReal.ofReal (circleLogDeficitAt x y))) := by
  unfold circleLogDeficitAt
  fun_prop
theorem circleDensityLogDeficit_eq_lintegral_superlevels
    {f g : (AddCircle (2 * Real.pi)) → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y) :
    circleDensityLogDeficit f g =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        circleSuperlevelLogDeficit f g t s := by
  exact densityKernelEnergy_eq_lintegral_superlevels
    volume volume hf hg hf0 hg0
      measurable_uncurry_circleLogDeficitAt_ofReal
def terminalShellSameSignSeparation (lower₁ lower₂ : ℝ) : ℝ :=
  |lower₁ - lower₂| / 2
def terminalShellCrossDeficit (lower₁ upper lower₂ : ℝ) : ℝ≥0∞ :=
  2 * circleLogTwoArcEnergy
      (terminalShellComponentRadius lower₁ upper)
      (terminalShellComponentRadius lower₂ upper)
      (terminalShellSameSignSeparation lower₁ lower₂) +
    2 * circleLogTwoArcEnergy
      (terminalShellComponentRadius lower₁ upper)
      (terminalShellComponentRadius lower₂ upper)
      (terminalShellOppositeSeparation lower₁ upper lower₂)
def centeredTerminalShellCrossDeficit
    (lower₁ upper lower₂ : ℝ) : ℝ≥0∞ :=
  2 * circleLogTwoArcEnergy
      (terminalShellComponentRadius lower₁ upper)
      (terminalShellComponentRadius lower₂ upper)
      (terminalShellSameSignSeparation lower₁ lower₂) +
    2 * circleLogTwoArcEnergy
      (terminalShellComponentRadius lower₁ upper)
      (terminalShellComponentRadius lower₂ upper)
      (centeredCompressionOppositeSeparation lower₁ upper lower₂)
theorem terminalShellCrossDeficit_le_centered
    {lower₁ upper lower₂ : ℝ}
    (hlower₁ : 0 ≤ lower₁) (hlower₂ : 0 ≤ lower₂)
    (hlower₁Upper : lower₁ ≤ upper)
    (hlower₂Upper : lower₂ ≤ upper)
    (hupper : upper ≤ Real.pi) :
    terminalShellCrossDeficit lower₁ upper lower₂ ≤
      centeredTerminalShellCrossDeficit lower₁ upper lower₂ := by
  exact circleLogTerminalShell_crossDeficit_le_compressed
    hlower₁ hlower₂ hlower₁Upper hlower₂Upper hupper
def terminalShellLayerCakeDeficit
    (lowerF lowerG : ℝ → ℝ) (upper : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
    terminalShellCrossDeficit (lowerF t) upper (lowerG s)
def centeredTerminalShellLayerCakeDeficit
    (lowerF lowerG : ℝ → ℝ) (upper : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
    centeredTerminalShellCrossDeficit (lowerF t) upper (lowerG s)
theorem terminalShellLayerCakeDeficit_le_centered
    (lowerF lowerG : ℝ → ℝ) (upper : ℝ)
    (hlowerF0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ lowerF t)
    (hlowerG0 : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ lowerG s)
    (hlowerFUpper : ∀ t ∈ Ioi (0 : ℝ), lowerF t ≤ upper)
    (hlowerGUpper : ∀ s ∈ Ioi (0 : ℝ), lowerG s ≤ upper)
    (hupper : upper ≤ Real.pi) :
    terminalShellLayerCakeDeficit lowerF lowerG upper ≤
      centeredTerminalShellLayerCakeDeficit lowerF lowerG upper := by
  unfold terminalShellLayerCakeDeficit
    centeredTerminalShellLayerCakeDeficit
  apply setLIntegral_mono' measurableSet_Ioi
  intro t ht
  apply setLIntegral_mono' measurableSet_Ioi
  intro s hs
  exact terminalShellCrossDeficit_le_centered
    (hlowerF0 t ht) (hlowerG0 s hs)
    (hlowerFUpper t ht) (hlowerGUpper s hs) hupper
theorem densityKernelEnergy_le_centeredTerminalShellLayerCake
    (mu : Measure X) (nu : Measure Y) [SFinite mu] [SFinite nu]
    {f : X → ℝ} {g : Y → ℝ} {kernel : X → Y → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y)
    (hkernel : Measurable (Function.uncurry kernel))
    (lowerF lowerG : ℝ → ℝ) (upper : ℝ)
    (hlowerF0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ lowerF t)
    (hlowerG0 : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ lowerG s)
    (hlowerFUpper : ∀ t ∈ Ioi (0 : ℝ), lowerF t ≤ upper)
    (hlowerGUpper : ∀ s ∈ Ioi (0 : ℝ), lowerG s ≤ upper)
    (hupper : upper ≤ Real.pi)
    (hsuperlevel : ∀ t ∈ Ioi (0 : ℝ), ∀ s ∈ Ioi (0 : ℝ),
      superlevelKernelEnergy mu nu f g kernel t s ≤
        terminalShellCrossDeficit (lowerF t) upper (lowerG s)) :
    densityKernelEnergy mu nu f g kernel ≤
      centeredTerminalShellLayerCakeDeficit lowerF lowerG upper := by
  calc
    densityKernelEnergy mu nu f g kernel ≤
        terminalShellLayerCakeDeficit lowerF lowerG upper :=
      densityKernelEnergy_le_of_superlevelEnergy_le
        mu nu hf hg hf0 hg0 hkernel
        (fun t s ↦ terminalShellCrossDeficit (lowerF t) upper (lowerG s))
        hsuperlevel
    _ ≤ centeredTerminalShellLayerCakeDeficit lowerF lowerG upper :=
      terminalShellLayerCakeDeficit_le_centered
        lowerF lowerG upper hlowerF0 hlowerG0
        hlowerFUpper hlowerGUpper hupper
theorem circleDensityLogDeficit_le_centeredTerminalShellLayerCake
    {f g : (AddCircle (2 * Real.pi)) → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y)
    (lowerF lowerG : ℝ → ℝ) (upper : ℝ)
    (hlowerF0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ lowerF t)
    (hlowerG0 : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ lowerG s)
    (hlowerFUpper : ∀ t ∈ Ioi (0 : ℝ), lowerF t ≤ upper)
    (hlowerGUpper : ∀ s ∈ Ioi (0 : ℝ), lowerG s ≤ upper)
    (hupper : upper ≤ Real.pi)
    (hsuperlevel : ∀ t ∈ Ioi (0 : ℝ), ∀ s ∈ Ioi (0 : ℝ),
      circleSuperlevelLogDeficit f g t s ≤
        terminalShellCrossDeficit (lowerF t) upper (lowerG s)) :
    circleDensityLogDeficit f g ≤
      centeredTerminalShellLayerCakeDeficit lowerF lowerG upper := by
  exact densityKernelEnergy_le_centeredTerminalShellLayerCake
    volume volume hf hg hf0 hg0
    measurable_uncurry_circleLogDeficitAt_ofReal
    lowerF lowerG upper hlowerF0 hlowerG0
    hlowerFUpper hlowerGUpper hupper hsuperlevel
theorem deficit_toReal_le_of_deficit_le
    {deficit centeredDeficit : ℝ≥0∞}
    (hdeficit : deficit ≤ centeredDeficit)
    (hcenteredFinite : centeredDeficit ≠ ∞) :
    deficit.toReal ≤ centeredDeficit.toReal := by
  exact ENNReal.toReal_mono hcenteredFinite hdeficit
theorem fixedMass_sub_deficit_ge_of_deficit_le
    {mass : ℝ} {deficit centeredDeficit : ℝ≥0∞}
    (hdeficit : deficit ≤ centeredDeficit)
    (hcenteredFinite : centeredDeficit ≠ ∞) :
    mass - centeredDeficit.toReal ≤ mass - deficit.toReal := by
  have hreal := ENNReal.toReal_mono hcenteredFinite hdeficit
  linarith
theorem normalized_log_energy_ge_of_deficit_le
    {H Q R : ℝ} {deficit centeredDeficit : ℝ≥0∞}
    (hQ : 0 < Q) (hR : 0 < R)
    (hdeficit : deficit ≤ centeredDeficit)
    (hcenteredFinite : centeredDeficit ≠ ∞) :
    Real.log H + 2 * Real.log 2 -
          centeredDeficit.toReal / (2 * Q * R) ≤
      Real.log H + 2 * Real.log 2 -
          deficit.toReal / (2 * Q * R) := by
  have hreal : deficit.toReal ≤ centeredDeficit.toReal :=
    ENNReal.toReal_mono hcenteredFinite hdeficit
  have hden : 0 ≤ 2 * Q * R := (by positivity)
  have hquotient := div_le_div_of_nonneg_right hreal hden
  linarith
end
end Erdos1038
end
section
open Metric Set MeasureTheory
open scoped ENNReal
namespace Erdos1038
noncomputable section
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
def circleSetLogDeficit (A B : Set (AddCircle (2 * Real.pi))) : ℝ≥0∞ :=
  ∫⁻ p in A ×ˢ B,
    ENNReal.ofReal (circleLogDeficitAt p.1 p.2) ∂(volume.prod volume)
lemma circleLogDeficitAt_add_add
    (a x y : (AddCircle (2 * Real.pi))) :
    circleLogDeficitAt (a + x) (a + y) = circleLogDeficitAt x y := by
  unfold circleLogDeficitAt
  rw [dist_add_left]
lemma circleSetLogDeficit_closedBalls_zero
    (r s d : ℝ) :
    circleSetLogDeficit
        (closedBall (0 : (AddCircle (2 * Real.pi))) r)
        (closedBall (d : (AddCircle (2 * Real.pi))) s) =
      circleLogTwoArcEnergy r s d := by
  unfold circleSetLogDeficit circleLogTwoArcEnergy
  change (∫⁻ p in closedBall (0 : (AddCircle (2 * Real.pi))) r ×ˢ
      closedBall (d : (AddCircle (2 * Real.pi))) s,
        Function.uncurry
          (fun x y ↦ ENNReal.ofReal (circleLogDeficitAt x y)) p
        ∂(volume.prod volume)) = _
  rw [setLIntegral_prod _
    measurable_uncurry_circleLogDeficitAt_ofReal.aemeasurable]
  rfl
lemma circleSetLogDeficit_preimage_add
    (A B : Set (AddCircle (2 * Real.pi))) (a : (AddCircle (2 * Real.pi)))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    circleSetLogDeficit
        ((fun z ↦ a + z) ⁻¹' A)
        ((fun z ↦ a + z) ⁻¹' B) =
      circleSetLogDeficit A B := by
  let T : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) → (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) :=
    Prod.map (fun z ↦ a + z) (fun z ↦ a + z)
  have hpreserving : MeasurePreserving T
      (volume.prod volume) (volume.prod volume) :=
    (measurePreserving_add_left volume a).prod
      (measurePreserving_add_left volume a)
  have hsets : T ⁻¹' (A ×ˢ B) =
      ((fun z ↦ a + z) ⁻¹' A) ×ˢ
        ((fun z ↦ a + z) ⁻¹' B) := by
    ext p
    rfl
  have htrans : Measurable (fun z : (AddCircle (2 * Real.pi)) ↦ a + z) := by
    fun_prop
  unfold circleSetLogDeficit
  change (∫⁻ p in ((fun z ↦ a + z) ⁻¹' A) ×ˢ
        ((fun z ↦ a + z) ⁻¹' B),
      Function.uncurry
        (fun x y ↦ ENNReal.ofReal (circleLogDeficitAt x y)) p
        ∂(volume.prod volume)) = _
  calc
    _ = ∫⁻ p in ((fun z ↦ a + z) ⁻¹' A) ×ˢ
          ((fun z ↦ a + z) ⁻¹' B),
        Function.uncurry
          (fun x y ↦ ENNReal.ofReal (circleLogDeficitAt x y)) (T p)
          ∂(volume.prod volume) := by
      apply setLIntegral_congr_fun
        ((htrans hA).prod (htrans hB))
      intro p _hp
      exact congr_arg ENNReal.ofReal
        (circleLogDeficitAt_add_add a p.1 p.2).symm
    _ = ∫⁻ p in A ×ˢ B,
        Function.uncurry
          (fun x y ↦ ENNReal.ofReal (circleLogDeficitAt x y)) p
          ∂(volume.prod volume) := by
      rw [← hpreserving.setLIntegral_comp_preimage
        (hA.prod hB) measurable_uncurry_circleLogDeficitAt_ofReal]
      rw [hsets]
lemma circleSetLogDeficit_closedBalls_realCenters
    (r s c d : ℝ) :
    circleSetLogDeficit
        (closedBall (c : (AddCircle (2 * Real.pi))) r)
        (closedBall (d : (AddCircle (2 * Real.pi))) s) =
      circleLogTwoArcEnergy r s (d - c) := by
  have hpreC : (fun z : (AddCircle (2 * Real.pi)) ↦ (c : (AddCircle (2 * Real.pi))) + z) ⁻¹'
      closedBall (c : (AddCircle (2 * Real.pi))) r = closedBall 0 r := by
    ext z
    simp [mem_closedBall]
  have hpreD : (fun z : (AddCircle (2 * Real.pi)) ↦ (c : (AddCircle (2 * Real.pi))) + z) ⁻¹'
      closedBall (d : (AddCircle (2 * Real.pi))) s =
        closedBall ((d - c : ℝ) : (AddCircle (2 * Real.pi))) s := by
    ext z
    simp only [mem_preimage, mem_closedBall]
    have hcenter : (c : (AddCircle (2 * Real.pi))) + ((d - c : ℝ) : (AddCircle (2 * Real.pi))) =
        (d : (AddCircle (2 * Real.pi))) := by
      norm_num
    rw [← hcenter, dist_add_left]
  have htranslate := circleSetLogDeficit_preimage_add
    (closedBall (c : (AddCircle (2 * Real.pi))) r)
    (closedBall (d : (AddCircle (2 * Real.pi))) s) (c : (AddCircle (2 * Real.pi)))
    measurableSet_closedBall measurableSet_closedBall
  rw [hpreC, hpreD] at htranslate
  rw [← htranslate]
  exact circleSetLogDeficit_closedBalls_zero r s (d - c)
lemma circleLogDeficitAt_neg_neg (x y : (AddCircle (2 * Real.pi))) :
    circleLogDeficitAt (-x) (-y) = circleLogDeficitAt x y := by
  unfold circleLogDeficitAt
  rw [dist_neg_neg]
lemma circleSetLogDeficit_preimage_neg
    (A B : Set (AddCircle (2 * Real.pi))) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    circleSetLogDeficit ((fun z ↦ -z) ⁻¹' A) ((fun z ↦ -z) ⁻¹' B) =
      circleSetLogDeficit A B := by
  let T : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) → (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) :=
    Prod.map Neg.neg Neg.neg
  have hpreserving : MeasurePreserving T
      (volume.prod volume) (volume.prod volume) :=
    (Measure.measurePreserving_neg volume).prod
      (Measure.measurePreserving_neg volume)
  have hsets : T ⁻¹' (A ×ˢ B) =
      ((fun z ↦ -z) ⁻¹' A) ×ˢ ((fun z ↦ -z) ⁻¹' B) := by
    ext p
    rfl
  have hneg : Measurable (fun z : (AddCircle (2 * Real.pi)) ↦ -z) := by fun_prop
  unfold circleSetLogDeficit
  change (∫⁻ p in ((fun z ↦ -z) ⁻¹' A) ×ˢ ((fun z ↦ -z) ⁻¹' B),
      Function.uncurry
        (fun x y ↦ ENNReal.ofReal (circleLogDeficitAt x y)) p
        ∂(volume.prod volume)) = _
  calc
    _ = ∫⁻ p in ((fun z ↦ -z) ⁻¹' A) ×ˢ ((fun z ↦ -z) ⁻¹' B),
        Function.uncurry
          (fun x y ↦ ENNReal.ofReal (circleLogDeficitAt x y)) (T p)
          ∂(volume.prod volume) := by
      apply setLIntegral_congr_fun ((hneg hA).prod (hneg hB))
      intro p _hp
      exact congr_arg ENNReal.ofReal
        (circleLogDeficitAt_neg_neg p.1 p.2).symm
    _ = ∫⁻ p in A ×ˢ B,
        Function.uncurry
          (fun x y ↦ ENNReal.ofReal (circleLogDeficitAt x y)) p
          ∂(volume.prod volume) := by
      rw [← hpreserving.setLIntegral_comp_preimage
        (hA.prod hB) measurable_uncurry_circleLogDeficitAt_ofReal]
      rw [hsets]
lemma circleLogTwoArcEnergy_neg_center (r s d : ℝ) :
    circleLogTwoArcEnergy r s (-d) = circleLogTwoArcEnergy r s d := by
  have hpreZero : (fun z : (AddCircle (2 * Real.pi)) ↦ -z) ⁻¹'
      closedBall (0 : (AddCircle (2 * Real.pi))) r = closedBall 0 r := by
    ext z
    simp only [mem_preimage, mem_closedBall]
    have hd : dist (-z) (0 : (AddCircle (2 * Real.pi))) = dist z 0 := by
      simpa only [neg_zero] using! (dist_neg_neg z (0 : (AddCircle (2 * Real.pi))))
    rw [hd]
  have hpreD : (fun z : (AddCircle (2 * Real.pi)) ↦ -z) ⁻¹'
      closedBall (d : (AddCircle (2 * Real.pi))) s = closedBall ((-d : ℝ) : (AddCircle (2 * Real.pi))) s := by
    ext z
    simp only [mem_preimage, mem_closedBall]
    have hd : dist (-z) (d : (AddCircle (2 * Real.pi))) =
        dist z ((-d : ℝ) : (AddCircle (2 * Real.pi))) := by
      convert! dist_neg_neg z ((-d : ℝ) : (AddCircle (2 * Real.pi))) using 1
      norm_num
    rw [hd]
  have hreflect := circleSetLogDeficit_preimage_neg
    (closedBall (0 : (AddCircle (2 * Real.pi))) r) (closedBall (d : (AddCircle (2 * Real.pi))) s)
    measurableSet_closedBall measurableSet_closedBall
  rw [hpreZero, hpreD, circleSetLogDeficit_closedBalls_zero,
    circleSetLogDeficit_closedBalls_zero] at hreflect
  exact hreflect
lemma circleLogTwoArcEnergy_abs_center (r s d : ℝ) :
    circleLogTwoArcEnergy r s |d| = circleLogTwoArcEnergy r s d := by
  rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg hd]
  · rw [abs_of_nonpos hd, circleLogTwoArcEnergy_neg_center]
lemma circleLogTwoArcEnergy_center_congr
    (r s d e : ℝ) (hcenter : (d : (AddCircle (2 * Real.pi))) = (e : (AddCircle (2 * Real.pi)))) :
    circleLogTwoArcEnergy r s d = circleLogTwoArcEnergy r s e := by
  unfold circleLogTwoArcEnergy
  rw [hcenter]
private lemma aedisjoint_prod_left
    {A₁ A₂ B : Set (AddCircle (2 * Real.pi))}
    (hA : AEDisjoint volume A₁ A₂) :
    AEDisjoint (volume.prod volume) (A₁ ×ˢ B) (A₂ ×ˢ B) := by
  unfold AEDisjoint
  rw [prod_inter_prod, Measure.prod_prod, hA.eq, zero_mul]
private lemma aedisjoint_prod_right
    {A B₁ B₂ : Set (AddCircle (2 * Real.pi))}
    (hB : AEDisjoint volume B₁ B₂) :
    AEDisjoint (volume.prod volume) (A ×ˢ B₁) (A ×ˢ B₂) := by
  unfold AEDisjoint
  rw [prod_inter_prod, Measure.prod_prod, hB.eq, mul_zero]
lemma circleSetLogDeficit_union_left
    {A₁ A₂ B : Set (AddCircle (2 * Real.pi))}
    (hA : AEDisjoint volume A₁ A₂)
    (hA₂ : NullMeasurableSet A₂ volume)
    (hB : NullMeasurableSet B volume) :
    circleSetLogDeficit (A₁ ∪ A₂) B =
      circleSetLogDeficit A₁ B + circleSetLogDeficit A₂ B := by
  have hsets : (A₁ ∪ A₂) ×ˢ B = (A₁ ×ˢ B) ∪ (A₂ ×ˢ B) := by
    ext p
    simp only [mem_prod, mem_union]
    tauto
  unfold circleSetLogDeficit
  rw [hsets, Measure.restrict_union₀ (aedisjoint_prod_left hA)
    (hA₂.prod hB), lintegral_add_measure]
lemma circleSetLogDeficit_union_right
    {A B₁ B₂ : Set (AddCircle (2 * Real.pi))}
    (hB : AEDisjoint volume B₁ B₂)
    (hA : NullMeasurableSet A volume)
    (hB₂ : NullMeasurableSet B₂ volume) :
    circleSetLogDeficit A (B₁ ∪ B₂) =
      circleSetLogDeficit A B₁ + circleSetLogDeficit A B₂ := by
  have hsets : A ×ˢ (B₁ ∪ B₂) = (A ×ˢ B₁) ∪ (A ×ˢ B₂) := by
    ext p
    simp only [mem_prod, mem_union]
    tauto
  unfold circleSetLogDeficit
  rw [hsets, Measure.restrict_union₀ (aedisjoint_prod_right hB)
    (hA.prod hB₂), lintegral_add_measure]
lemma circleSetLogDeficit_union_union
    {A₁ A₂ B₁ B₂ : Set (AddCircle (2 * Real.pi))}
    (hA : AEDisjoint volume A₁ A₂)
    (hB : AEDisjoint volume B₁ B₂)
    (hA₁m : MeasurableSet A₁) (hA₂m : MeasurableSet A₂)
    (hB₁m : MeasurableSet B₁) (hB₂m : MeasurableSet B₂) :
    circleSetLogDeficit (A₁ ∪ A₂) (B₁ ∪ B₂) =
      (circleSetLogDeficit A₁ B₁ + circleSetLogDeficit A₁ B₂) +
        (circleSetLogDeficit A₂ B₁ + circleSetLogDeficit A₂ B₂) := by
  rw [circleSetLogDeficit_union_left hA hA₂m.nullMeasurableSet
    (hB₁m.union hB₂m).nullMeasurableSet]
  rw [circleSetLogDeficit_union_right hB hA₁m.nullMeasurableSet
    hB₂m.nullMeasurableSet]
  rw [circleSetLogDeficit_union_right hB hA₂m.nullMeasurableSet
    hB₂m.nullMeasurableSet]
lemma circleLogTwoArcEnergy_eq_min_wrap
    (r s x : ℝ) :
    circleLogTwoArcEnergy r s x =
      circleLogTwoArcEnergy r s (min x (2 * Real.pi - x)) := by
  rcases le_total x Real.pi with hxpi | hpix
  · rw [min_eq_left (by linarith)]
  · rw [min_eq_right (by linarith)]
    have hcoe : (x : (AddCircle (2 * Real.pi))) =
        ((-(2 * Real.pi - x) : ℝ) : (AddCircle (2 * Real.pi))) := by
      calc
        (x : (AddCircle (2 * Real.pi))) =
            ((-(2 * Real.pi - x) + 2 * Real.pi : ℝ) : (AddCircle (2 * Real.pi))) := by
          congr 1
          ring
        _ = ((-(2 * Real.pi - x) : ℝ) : (AddCircle (2 * Real.pi))) :=
          AddCircle.coe_add_period (2 * Real.pi) _
    calc
      circleLogTwoArcEnergy r s x =
          circleLogTwoArcEnergy r s (-(2 * Real.pi - x)) :=
        circleLogTwoArcEnergy_center_congr r s _ _ hcoe
      _ = circleLogTwoArcEnergy r s (2 * Real.pi - x) :=
        circleLogTwoArcEnergy_neg_center r s _
lemma addCircle_norm_coe_eq_min_wrap
    (x : ℝ) (hx0 : 0 ≤ x) (hx2pi : x ≤ 2 * Real.pi) :
    ‖(x : (AddCircle (2 * Real.pi)))‖ = min x (2 * Real.pi - x) := by
  rcases le_total x Real.pi with hxpi | hpix
  · rw [min_eq_left (by linarith)]
    have hnorm := (AddCircle.norm_coe_eq_abs_iff
      (2 * Real.pi) (by positivity)).2 (by
        rw [abs_of_nonneg hx0, abs_of_pos Real.two_pi_pos]
        linarith)
    rwa [abs_of_nonneg hx0] at hnorm
  · rw [min_eq_right (by linarith)]
    have hcoe : (x : (AddCircle (2 * Real.pi))) =
        ((x - 2 * Real.pi : ℝ) : (AddCircle (2 * Real.pi))) := by
      calc
        (x : (AddCircle (2 * Real.pi))) =
            (((x - 2 * Real.pi) + 2 * Real.pi : ℝ) : (AddCircle (2 * Real.pi))) := by
          congr 1
          ring
        _ = ((x - 2 * Real.pi : ℝ) : (AddCircle (2 * Real.pi))) :=
          AddCircle.coe_add_period (2 * Real.pi) _
    rw [hcoe]
    have hshift0 : x - 2 * Real.pi ≤ 0 := by linarith
    have hnorm := (AddCircle.norm_coe_eq_abs_iff
      (2 * Real.pi) (by positivity)).2 (by
        rw [abs_of_nonpos hshift0, abs_of_pos Real.two_pi_pos]
        linarith)
    rw [hnorm, abs_of_nonpos hshift0]
    ring
lemma circleArcOverlap_self_eq_zero_of_separated
    {r d : ℝ} (hdiameter : 2 * r ≤ Real.pi)
    (hseparated : 2 * r ≤ d) :
    circleArcOverlap r r d = 0 := by
  have htail : r + r - d ≤ 0 := by linarith
  have hline : lineArcOverlap r r d = 0 := by
    unfold lineArcOverlap
    apply max_eq_left
    exact (min_le_right _ _).trans ((min_le_right _ _).trans htail)
  unfold circleArcOverlap
  rw [hline]
  exact max_eq_right (by linarith)
def terminalShellPositiveArc (lower upper : ℝ) : Set (AddCircle (2 * Real.pi)) :=
  closedBall (((upper + lower) / 2 : ℝ) : (AddCircle (2 * Real.pi)))
    (terminalShellComponentRadius lower upper)
def terminalShellNegativeArc (lower upper : ℝ) : Set (AddCircle (2 * Real.pi)) :=
  closedBall ((-((upper + lower) / 2) : ℝ) : (AddCircle (2 * Real.pi)))
    (terminalShellComponentRadius lower upper)
def terminalShellSet (lower upper : ℝ) : Set (AddCircle (2 * Real.pi)) :=
  terminalShellPositiveArc lower upper ∪ terminalShellNegativeArc lower upper
lemma measurableSet_terminalShellPositiveArc (lower upper : ℝ) :
    MeasurableSet (terminalShellPositiveArc lower upper) :=
  measurableSet_closedBall
lemma measurableSet_terminalShellNegativeArc (lower upper : ℝ) :
    MeasurableSet (terminalShellNegativeArc lower upper) :=
  measurableSet_closedBall
lemma terminalShell_components_aedisjoint
    {lower upper : ℝ} (hlower : 0 ≤ lower)
    (hlowerUpper : lower ≤ upper) (hupper : upper ≤ Real.pi) :
    AEDisjoint volume
      (terminalShellPositiveArc lower upper)
      (terminalShellNegativeArc lower upper) := by
  have hr0 : 0 ≤ terminalShellComponentRadius lower upper := by
    unfold terminalShellComponentRadius
    linarith
  have hrpi : terminalShellComponentRadius lower upper ≤ Real.pi := by
    unfold terminalShellComponentRadius
    linarith [Real.pi_pos]
  let center : ℝ := (upper + lower) / 2
  have hcenter0 : 0 ≤ 2 * center := by
    dsimp only [center]
    linarith
  have hcenter2pi : 2 * center ≤ 2 * Real.pi := by
    dsimp only [center]
    linarith
  have hdist : dist (center : (AddCircle (2 * Real.pi))) (-center : (AddCircle (2 * Real.pi))) =
      min (2 * center) (2 * Real.pi - 2 * center) := by
    have hgroup : (center : (AddCircle (2 * Real.pi))) - (-(center : (AddCircle (2 * Real.pi)))) =
        ((2 * center : ℝ) : (AddCircle (2 * Real.pi))) := by
      calc
        (center : (AddCircle (2 * Real.pi))) - (-(center : (AddCircle (2 * Real.pi)))) =
            (center : (AddCircle (2 * Real.pi))) + (center : (AddCircle (2 * Real.pi))) := by abel
        _ = ((center + center : ℝ) : (AddCircle (2 * Real.pi))) := by
          rw [AddCircle.coe_add]
        _ = ((2 * center : ℝ) : (AddCircle (2 * Real.pi))) := by
          congr 1
          ring
    calc
      dist (center : (AddCircle (2 * Real.pi))) (-center : (AddCircle (2 * Real.pi))) =
          ‖((2 * center : ℝ) : (AddCircle (2 * Real.pi)))‖ := by
        rw [dist_eq_norm, hgroup]
      _ = min (2 * center) (2 * Real.pi - 2 * center) :=
        addCircle_norm_coe_eq_min_wrap _ hcenter0 hcenter2pi
  have hdiameter : 2 * terminalShellComponentRadius lower upper ≤ Real.pi := by
    unfold terminalShellComponentRadius
    linarith
  have hseparated :
      2 * terminalShellComponentRadius lower upper ≤
        min (2 * center) (2 * Real.pi - 2 * center) := by
    apply le_min
    · dsimp only [center]
      unfold terminalShellComponentRadius
      linarith
    · dsimp only [center]
      unfold terminalShellComponentRadius
      linarith
  unfold AEDisjoint terminalShellPositiveArc terminalShellNegativeArc
  rw [volume_inter_addCircle_closedBalls hr0 hrpi hr0 hrpi]
  change ENNReal.ofReal
      (circleArcOverlap
        (terminalShellComponentRadius lower upper)
        (terminalShellComponentRadius lower upper)
        (dist (center : (AddCircle (2 * Real.pi))) (-center : (AddCircle (2 * Real.pi))))) = 0
  rw [hdist,
    circleArcOverlap_self_eq_zero_of_separated hdiameter hseparated,
    ENNReal.ofReal_zero]
lemma circleSetLogDeficit_terminalPositive_positive
    (lower₁ upper lower₂ : ℝ) :
    circleSetLogDeficit
        (terminalShellPositiveArc lower₁ upper)
        (terminalShellPositiveArc lower₂ upper) =
      circleLogTwoArcEnergy
        (terminalShellComponentRadius lower₁ upper)
        (terminalShellComponentRadius lower₂ upper)
        (terminalShellSameSignSeparation lower₁ lower₂) := by
  unfold terminalShellPositiveArc
  rw [circleSetLogDeficit_closedBalls_realCenters]
  rw [← circleLogTwoArcEnergy_abs_center]
  congr 1
  unfold terminalShellSameSignSeparation
  have hdiff :
      (upper + lower₂) / 2 - (upper + lower₁) / 2 =
        (lower₂ - lower₁) / 2 := by ring
  rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_sub_comm]
lemma circleSetLogDeficit_terminalNegative_negative
    (lower₁ upper lower₂ : ℝ) :
    circleSetLogDeficit
        (terminalShellNegativeArc lower₁ upper)
        (terminalShellNegativeArc lower₂ upper) =
      circleLogTwoArcEnergy
        (terminalShellComponentRadius lower₁ upper)
        (terminalShellComponentRadius lower₂ upper)
        (terminalShellSameSignSeparation lower₁ lower₂) := by
  unfold terminalShellNegativeArc
  rw [circleSetLogDeficit_closedBalls_realCenters]
  rw [← circleLogTwoArcEnergy_abs_center]
  congr 1
  unfold terminalShellSameSignSeparation
  have hdiff :
      -((upper + lower₂) / 2) - -((upper + lower₁) / 2) =
        (lower₁ - lower₂) / 2 := by ring
  rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
lemma circleSetLogDeficit_terminalPositive_negative
    (lower₁ upper lower₂ : ℝ) :
    circleSetLogDeficit
        (terminalShellPositiveArc lower₁ upper)
        (terminalShellNegativeArc lower₂ upper) =
      circleLogTwoArcEnergy
        (terminalShellComponentRadius lower₁ upper)
        (terminalShellComponentRadius lower₂ upper)
        (terminalShellOppositeSeparation lower₁ upper lower₂) := by
  unfold terminalShellPositiveArc terminalShellNegativeArc
  rw [circleSetLogDeficit_closedBalls_realCenters]
  let x : ℝ := upper + (lower₁ + lower₂) / 2
  have hcenter :
      -((upper + lower₂) / 2) - (upper + lower₁) / 2 = -x := by
    dsimp only [x]
    ring
  rw [hcenter, circleLogTwoArcEnergy_neg_center,
    circleLogTwoArcEnergy_eq_min_wrap]
  rfl
lemma circleSetLogDeficit_terminalNegative_positive
    (lower₁ upper lower₂ : ℝ) :
    circleSetLogDeficit
        (terminalShellNegativeArc lower₁ upper)
        (terminalShellPositiveArc lower₂ upper) =
      circleLogTwoArcEnergy
        (terminalShellComponentRadius lower₁ upper)
        (terminalShellComponentRadius lower₂ upper)
        (terminalShellOppositeSeparation lower₁ upper lower₂) := by
  unfold terminalShellPositiveArc terminalShellNegativeArc
  rw [circleSetLogDeficit_closedBalls_realCenters]
  let x : ℝ := upper + (lower₁ + lower₂) / 2
  have hcenter :
      (upper + lower₂) / 2 - -((upper + lower₁) / 2) = x := by
    dsimp only [x]
    ring
  rw [hcenter, circleLogTwoArcEnergy_eq_min_wrap]
  rfl
theorem circleSetLogDeficit_terminalShellSet
    {lower₁ upper lower₂ : ℝ}
    (hlower₁ : 0 ≤ lower₁) (hlower₂ : 0 ≤ lower₂)
    (hlower₁Upper : lower₁ ≤ upper)
    (hlower₂Upper : lower₂ ≤ upper)
    (hupper : upper ≤ Real.pi) :
    circleSetLogDeficit
        (terminalShellSet lower₁ upper)
        (terminalShellSet lower₂ upper) =
      terminalShellCrossDeficit lower₁ upper lower₂ := by
  unfold terminalShellSet
  rw [circleSetLogDeficit_union_union
    (terminalShell_components_aedisjoint
      hlower₁ hlower₁Upper hupper)
    (terminalShell_components_aedisjoint
      hlower₂ hlower₂Upper hupper)
    (measurableSet_terminalShellPositiveArc lower₁ upper)
    (measurableSet_terminalShellNegativeArc lower₁ upper)
    (measurableSet_terminalShellPositiveArc lower₂ upper)
    (measurableSet_terminalShellNegativeArc lower₂ upper)]
  rw [circleSetLogDeficit_terminalPositive_positive,
    circleSetLogDeficit_terminalPositive_negative,
    circleSetLogDeficit_terminalNegative_positive,
    circleSetLogDeficit_terminalNegative_negative]
  unfold terminalShellCrossDeficit
  simp only [two_mul]
  abel
lemma circleSetLogDeficit_congr
    {A A' B B' : Set (AddCircle (2 * Real.pi))}
    (hA : A =ᵐ[volume] A') (hB : B =ᵐ[volume] B') :
    circleSetLogDeficit A B = circleSetLogDeficit A' B' := by
  unfold circleSetLogDeficit
  rw [← Measure.prod_restrict, Measure.restrict_congr_set hA,
    Measure.restrict_congr_set hB, Measure.prod_restrict]
theorem circleSuperlevelLogDeficit_eq_terminalShellCrossDeficit
    {f g : (AddCircle (2 * Real.pi)) → ℝ} {t s lower₁ upper lower₂ : ℝ}
    (hF : {z | t < f z} =ᵐ[volume] terminalShellSet lower₁ upper)
    (hG : {z | s < g z} =ᵐ[volume] terminalShellSet lower₂ upper)
    (hlower₁ : 0 ≤ lower₁) (hlower₂ : 0 ≤ lower₂)
    (hlower₁Upper : lower₁ ≤ upper)
    (hlower₂Upper : lower₂ ≤ upper)
    (hupper : upper ≤ Real.pi) :
    circleSuperlevelLogDeficit f g t s =
      terminalShellCrossDeficit lower₁ upper lower₂ := by
  change circleSetLogDeficit {z | t < f z} {z | s < g z} = _
  rw [circleSetLogDeficit_congr hF hG]
  exact circleSetLogDeficit_terminalShellSet
    hlower₁ hlower₂ hlower₁Upper hlower₂Upper hupper
lemma coe_mem_terminalShellPositiveArc_iff
    {lower upper q : ℝ} (hlower : 0 ≤ lower)
    (hupper : upper ≤ Real.pi)
    (hq : q ∈ Ioo (-Real.pi) Real.pi) :
    (q : (AddCircle (2 * Real.pi))) ∈ terminalShellPositiveArc lower upper ↔
      q ∈ Icc lower upper := by
  let center : ℝ := (upper + lower) / 2
  let radius : ℝ := (upper - lower) / 2
  change q ∈ ((↑) : ℝ → (AddCircle (2 * Real.pi))) ⁻¹' closedBall (center : (AddCircle (2 * Real.pi))) radius ↔ _
  rw [AddCircle.coe_real_preimage_closedBall_eq_iUnion]
  simp only [mem_iUnion, mem_closedBall, Real.dist_eq]
  rcases hq with ⟨hqlo, hqhi⟩
  constructor
  · rintro ⟨z, hz⟩
    simp only [zsmul_eq_mul] at hz
    have hzBounds : center + (z : ℝ) * (2 * Real.pi) - radius ≤ q ∧
        q ≤ center + (z : ℝ) * (2 * Real.pi) + radius := by
      rw [abs_le] at hz
      constructor <;> linarith
    rcases lt_trichotomy z 0 with hzneg | rfl | hzpos
    · have hzle : (z : ℝ) ≤ -1 := by
        exact_mod_cast (Int.le_sub_one_of_lt hzneg)
      have hzmul : (z : ℝ) * (2 * Real.pi) ≤ -1 * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hzle (by positivity)
      exfalso
      dsimp only [center, radius] at hzBounds
      linarith [Real.pi_pos]
    · dsimp only [center, radius] at hzBounds
      constructor <;> linarith
    · have hzone : (1 : ℝ) ≤ z := by
        exact_mod_cast hzpos
      have hzmul : 1 * (2 * Real.pi) ≤ (z : ℝ) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hzone (by positivity)
      exfalso
      dsimp only [center, radius] at hzBounds
      linarith [Real.pi_pos]
  · intro hqInterval
    rcases hqInterval with ⟨hqLower, hqUpper⟩
    refine ⟨0, ?_⟩
    norm_num
    dsimp only [center, radius]
    rw [abs_le]
    constructor <;> linarith
lemma coe_mem_terminalShellNegativeArc_iff
    {lower upper q : ℝ} (hlower : 0 ≤ lower)
    (hupper : upper ≤ Real.pi) (hq : q ∈ Ioo (-Real.pi) Real.pi) :
    (q : (AddCircle (2 * Real.pi))) ∈ terminalShellNegativeArc lower upper ↔
      q ∈ Icc (-upper) (-lower) := by
  have hqneg : -q ∈ Ioo (-Real.pi) Real.pi := by
    constructor <;> linarith [hq.1, hq.2]
  have hmem :
      ((q : (AddCircle (2 * Real.pi))) ∈ terminalShellNegativeArc lower upper) ↔
        (((-q : ℝ) : (AddCircle (2 * Real.pi))) ∈ terminalShellPositiveArc lower upper) := by
    unfold terminalShellNegativeArc terminalShellPositiveArc
    simp only [mem_closedBall]
    have hd : dist ((-q : ℝ) : (AddCircle (2 * Real.pi)))
        (((upper + lower) / 2 : ℝ) : (AddCircle (2 * Real.pi))) =
      dist (q : (AddCircle (2 * Real.pi)))
        ((-((upper + lower) / 2) : ℝ) : (AddCircle (2 * Real.pi))) := by
      convert! dist_neg_neg (q : (AddCircle (2 * Real.pi)))
        ((-((upper + lower) / 2) : ℝ) : (AddCircle (2 * Real.pi))) using 1
      norm_num
    rw [hd]
  rw [hmem, coe_mem_terminalShellPositiveArc_iff hlower hupper hqneg]
  constructor <;> intro h
  · constructor <;> linarith [h.1, h.2]
  · constructor <;> linarith [h.1, h.2]
lemma coe_mem_terminalShellSet_iff
    {lower upper q : ℝ} (hlower : 0 ≤ lower)
    (hupper : upper ≤ Real.pi) (hq : q ∈ Ioo (-Real.pi) Real.pi) :
    (q : (AddCircle (2 * Real.pi))) ∈ terminalShellSet lower upper ↔
      |q| ∈ Icc lower upper := by
  unfold terminalShellSet
  rw [mem_union, coe_mem_terminalShellPositiveArc_iff hlower hupper hq,
    coe_mem_terminalShellNegativeArc_iff hlower hupper hq]
  rcases le_total 0 q with hq0 | hq0
  · rw [abs_of_nonneg hq0]
    constructor
    · rintro (h | h)
      · exact h
      · constructor <;> linarith [h.1, h.2]
    · exact Or.inl
  · rw [abs_of_nonpos hq0]
    constructor
    · rintro (h | h)
      · constructor <;> linarith [h.1, h.2]
      · constructor <;> linarith [h.1, h.2]
    · intro h
      exact Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩
lemma addCircle_dist_coe_zero_eq_abs
    {q : ℝ} (hq : q ∈ Ioo (-Real.pi) Real.pi) :
    dist (q : (AddCircle (2 * Real.pi))) 0 = |q| := by
  rcases hq with ⟨hqlo, hqhi⟩
  rw [dist_eq_norm, sub_zero]
  exact (AddCircle.norm_coe_eq_abs_iff
    (2 * Real.pi) (by positivity)).2 (by
      rw [abs_of_pos Real.two_pi_pos]
      exact abs_le.2 ⟨by linarith, by linarith⟩)
lemma mem_terminalShellSet_iff_dist_mem_Icc_of_ne_antipode
    {lower upper : ℝ} (hlower : 0 ≤ lower)
    (hupper : upper ≤ Real.pi) {z : (AddCircle (2 * Real.pi))}
    (hz : z ≠ (Real.pi : (AddCircle (2 * Real.pi)))) :
    z ∈ terminalShellSet lower upper ↔
      dist z 0 ∈ Icc lower upper := by
  let qsub : Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    AddCircle.equivIoc (2 * Real.pi) (-Real.pi) z
  let q : ℝ := qsub.1
  have hqmem : q ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := qsub.2
  have hqcoe : (q : (AddCircle (2 * Real.pi))) = z := by
    change (AddCircle.equivIoc (2 * Real.pi) (-Real.pi)).symm qsub = z
    exact Equiv.symm_apply_apply _ _
  have hqne : q ≠ Real.pi := by
    intro hq
    apply hz
    rw [← hqcoe, hq]
  have hqoo : q ∈ Ioo (-Real.pi) Real.pi := by
    constructor
    · exact hqmem.1
    · have hqle : q ≤ Real.pi := by linarith [hqmem.2]
      exact lt_of_le_of_ne hqle hqne
  rw [← hqcoe, coe_mem_terminalShellSet_iff hlower hupper hqoo,
    addCircle_dist_coe_zero_eq_abs hqoo]
theorem terminalShellSet_ae_eq_radial
    {lower upper : ℝ} (hlower : 0 ≤ lower)
    (hupper : upper ≤ Real.pi) :
    terminalShellSet lower upper =ᵐ[volume]
      {z : (AddCircle (2 * Real.pi)) | dist z 0 ∈ Icc lower upper} := by
  have hae : ∀ᵐ z ∂(volume : Measure (AddCircle (2 * Real.pi))),
      z ∉ ({(Real.pi : (AddCircle (2 * Real.pi)))} : Set (AddCircle (2 * Real.pi))) := by
    rw [ae_iff]
    simpa only [Classical.not_not] using!
      volume_angleCircle_singleton_zero (Real.pi : (AddCircle (2 * Real.pi)))
  filter_upwards [hae] with z hz
  try apply propext
  exact mem_terminalShellSet_iff_dist_mem_Icc_of_ne_antipode
    hlower hupper (by simpa only [mem_singleton_iff] using! hz)
lemma volume_radial_level_zero
    {radius : ℝ} (hradius0 : 0 ≤ radius)
    (hradiusPi : radius ≤ Real.pi) :
    volume {z : (AddCircle (2 * Real.pi)) | dist z 0 ∈ Icc radius radius} = 0 := by
  have hae := terminalShellSet_ae_eq_radial hradius0 hradiusPi
  calc
    volume {z : (AddCircle (2 * Real.pi)) | dist z 0 ∈ Icc radius radius} =
        volume (terminalShellSet radius radius) := measure_congr hae.symm
    _ = 0 := by
      unfold terminalShellSet terminalShellPositiveArc
        terminalShellNegativeArc terminalShellComponentRadius
      simp only [sub_self, zero_div, closedBall_zero]
      rw [measure_union_null
        (volume_angleCircle_singleton_zero _)
        (volume_angleCircle_singleton_zero _)]
def centeredCompressionShellSet (lower upper : ℝ) : Set (AddCircle (2 * Real.pi)) :=
  terminalShellSet 0 (upper - lower)
lemma centeredCompressionShellSet_ae_eq_closedBall
    {lower upper : ℝ} (hlower : 0 ≤ lower)
    (hlowerUpper : lower ≤ upper) (hupper : upper ≤ Real.pi) :
    centeredCompressionShellSet lower upper =ᵐ[volume]
      closedBall (0 : (AddCircle (2 * Real.pi))) (upper - lower) := by
  have hradius0 : 0 ≤ upper - lower := sub_nonneg.mpr hlowerUpper
  have hradiusPi : upper - lower ≤ Real.pi := by linarith
  have hradial := terminalShellSet_ae_eq_radial
    (lower := 0) (upper := upper - lower) (le_refl 0) hradiusPi
  have hset : {z : (AddCircle (2 * Real.pi)) | dist z 0 ∈ Icc 0 (upper - lower)} =
      closedBall (0 : (AddCircle (2 * Real.pi))) (upper - lower) := by
    ext z
    simp only [mem_ofPred_eq, mem_Icc, mem_closedBall]
    exact and_iff_right dist_nonneg
  unfold centeredCompressionShellSet
  rw [hset] at hradial
  exact hradial
theorem centeredTerminalShellCrossDeficit_eq_twoArcEnergy
    {lower₁ upper lower₂ : ℝ}
    (hlower₁ : 0 ≤ lower₁) (hlower₂ : 0 ≤ lower₂)
    (hlower₁Upper : lower₁ ≤ upper)
    (hlower₂Upper : lower₂ ≤ upper)
    (hupper : upper ≤ Real.pi) :
    centeredTerminalShellCrossDeficit lower₁ upper lower₂ =
      circleLogTwoArcEnergy (upper - lower₁) (upper - lower₂) 0 := by
  let Q : ℝ := upper - lower₁
  let R : ℝ := upper - lower₂
  have hQ0 : 0 ≤ Q := by dsimp only [Q]; linarith
  have hR0 : 0 ≤ R := by dsimp only [R]; linarith
  have hQpi : Q ≤ Real.pi := by dsimp only [Q]; linarith
  have hRpi : R ≤ Real.pi := by dsimp only [R]; linarith
  let Qpos := terminalShellPositiveArc 0 Q
  let Qneg := terminalShellNegativeArc 0 Q
  let Rpos := terminalShellPositiveArc 0 R
  let Rneg := terminalShellNegativeArc 0 R
  have hPP : circleSetLogDeficit Qpos Rpos =
      circleLogTwoArcEnergy
        (terminalShellComponentRadius lower₁ upper)
        (terminalShellComponentRadius lower₂ upper)
        (terminalShellSameSignSeparation lower₁ lower₂) := by
    dsimp only [Qpos, Rpos, terminalShellPositiveArc]
    rw [circleSetLogDeficit_closedBalls_realCenters]
    rw [← circleLogTwoArcEnergy_abs_center]
    congr 1
    · unfold terminalShellComponentRadius
      dsimp only [Q]
      ring
    · unfold terminalShellComponentRadius
      dsimp only [R]
      ring
    · unfold terminalShellSameSignSeparation
      dsimp only [Q, R]
      have hdiff :
          (upper - lower₂ + 0) / 2 - (upper - lower₁ + 0) / 2 =
            (lower₁ - lower₂) / 2 := by ring
      rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hNN : circleSetLogDeficit Qneg Rneg =
      circleLogTwoArcEnergy
        (terminalShellComponentRadius lower₁ upper)
        (terminalShellComponentRadius lower₂ upper)
        (terminalShellSameSignSeparation lower₁ lower₂) := by
    dsimp only [Qneg, Rneg, terminalShellNegativeArc]
    rw [circleSetLogDeficit_closedBalls_realCenters]
    rw [← circleLogTwoArcEnergy_abs_center]
    congr 1
    · unfold terminalShellComponentRadius
      dsimp only [Q]
      ring
    · unfold terminalShellComponentRadius
      dsimp only [R]
      ring
    · unfold terminalShellSameSignSeparation
      dsimp only [Q, R]
      have hdiff :
          -((upper - lower₂ + 0) / 2) - -((upper - lower₁ + 0) / 2) =
            (lower₂ - lower₁) / 2 := by ring
      rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_sub_comm]
  have hPN : circleSetLogDeficit Qpos Rneg =
      circleLogTwoArcEnergy
        (terminalShellComponentRadius lower₁ upper)
        (terminalShellComponentRadius lower₂ upper)
        (centeredCompressionOppositeSeparation lower₁ upper lower₂) := by
    dsimp only [Qpos, Rneg, terminalShellPositiveArc, terminalShellNegativeArc]
    rw [circleSetLogDeficit_closedBalls_realCenters]
    have hcenter :
        -((R + 0) / 2) - (Q + 0) / 2 =
          -(centeredCompressionOppositeSeparation lower₁ upper lower₂) := by
      unfold centeredCompressionOppositeSeparation
      dsimp only [Q, R]
      ring
    rw [hcenter, circleLogTwoArcEnergy_neg_center]
    congr 1
    · unfold terminalShellComponentRadius
      dsimp only [Q]
      ring
    · unfold terminalShellComponentRadius
      dsimp only [R]
      ring
  have hNP : circleSetLogDeficit Qneg Rpos =
      circleLogTwoArcEnergy
        (terminalShellComponentRadius lower₁ upper)
        (terminalShellComponentRadius lower₂ upper)
        (centeredCompressionOppositeSeparation lower₁ upper lower₂) := by
    dsimp only [Qneg, Rpos, terminalShellNegativeArc, terminalShellPositiveArc]
    rw [circleSetLogDeficit_closedBalls_realCenters]
    congr 1
    · unfold terminalShellComponentRadius
      dsimp only [Q]
      ring
    · unfold terminalShellComponentRadius
      dsimp only [R]
      ring
    · unfold centeredCompressionOppositeSeparation
      dsimp only [Q, R]
      ring
  have hsum : circleSetLogDeficit
      (centeredCompressionShellSet lower₁ upper)
      (centeredCompressionShellSet lower₂ upper) =
        centeredTerminalShellCrossDeficit lower₁ upper lower₂ := by
    unfold centeredCompressionShellSet terminalShellSet
    change circleSetLogDeficit (Qpos ∪ Qneg) (Rpos ∪ Rneg) = _
    rw [circleSetLogDeficit_union_union
      (terminalShell_components_aedisjoint
        (lower := 0) (upper := Q) (le_refl 0) hQ0 hQpi)
      (terminalShell_components_aedisjoint
        (lower := 0) (upper := R) (le_refl 0) hR0 hRpi)
      measurableSet_closedBall measurableSet_closedBall
      measurableSet_closedBall measurableSet_closedBall]
    rw [hPP, hPN, hNP, hNN]
    unfold centeredTerminalShellCrossDeficit
    simp only [two_mul]
    abel
  have hsets : circleSetLogDeficit
      (centeredCompressionShellSet lower₁ upper)
      (centeredCompressionShellSet lower₂ upper) =
        circleSetLogDeficit
          (closedBall (0 : (AddCircle (2 * Real.pi))) Q)
          (closedBall (0 : (AddCircle (2 * Real.pi))) R) := circleSetLogDeficit_congr
    (centeredCompressionShellSet_ae_eq_closedBall
      hlower₁ hlower₁Upper hupper)
    (centeredCompressionShellSet_ae_eq_closedBall
      hlower₂ hlower₂Upper hupper)
  calc
    centeredTerminalShellCrossDeficit lower₁ upper lower₂ =
        circleSetLogDeficit
          (centeredCompressionShellSet lower₁ upper)
          (centeredCompressionShellSet lower₂ upper) := hsum.symm
    _ = circleSetLogDeficit
          (closedBall (0 : (AddCircle (2 * Real.pi))) Q)
          (closedBall (0 : (AddCircle (2 * Real.pi))) R) := hsets
    _ = circleLogTwoArcEnergy Q R 0 := by
      simpa using! circleSetLogDeficit_closedBalls_zero Q R 0
    _ = circleLogTwoArcEnergy (upper - lower₁) (upper - lower₂) 0 := by
      rfl
theorem centeredTerminalShellLayerCakeDeficit_eq_twoArcEnergy
    (lowerF lowerG : ℝ → ℝ) (upper : ℝ)
    (hlowerF0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ lowerF t)
    (hlowerG0 : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ lowerG s)
    (hlowerFUpper : ∀ t ∈ Ioi (0 : ℝ), lowerF t ≤ upper)
    (hlowerGUpper : ∀ s ∈ Ioi (0 : ℝ), lowerG s ≤ upper)
    (hupper : upper ≤ Real.pi) :
    centeredTerminalShellLayerCakeDeficit lowerF lowerG upper =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        circleLogTwoArcEnergy
          (upper - lowerF t) (upper - lowerG s) 0 := by
  unfold centeredTerminalShellLayerCakeDeficit
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro s hs
  exact centeredTerminalShellCrossDeficit_eq_twoArcEnergy
    (hlowerF0 t ht) (hlowerG0 s hs)
    (hlowerFUpper t ht) (hlowerGUpper s hs) hupper
end
end Erdos1038
end
