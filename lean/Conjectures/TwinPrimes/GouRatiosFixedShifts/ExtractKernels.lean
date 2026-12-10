import Mathlib
import Conjectures.TwinPrimes.GouRatiosFixedShifts.ZetaBounds
import Conjectures.TwinPrimes.GouRatiosFixedShifts.ExtractKernelsAux1
import Conjectures.TwinPrimes.GouRatiosFixedShifts.ExtractKernelsAux2

/- Adapted from Conjectures.Goldbach.GouRatiosLegendreChebyshev.ExtractKernels in Goldbach-Proofs, revision a072e191a. -/

namespace GouLegendre

open Complex MeasureTheory Metric

noncomputable section

/-- Iterated Cauchy extraction of the mixed second derivative at the origin. -/
def extr (ρ : ℝ) (F : ℂ → ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ v in C(0, ρ), (v ^ 2)⁻¹ *
    ((2 * (Real.pi : ℂ) * I)⁻¹ * ∮ u in C(0, ρ), (u ^ 2)⁻¹ * F u v)

/-- Enough regularity on the torus for the extraction to be additive. -/
def ExtrNice (ρ : ℝ) (F : ℂ → ℂ → ℂ) : Prop :=
  (∀ v ∈ sphere (0 : ℂ) ρ, ContinuousOn (fun u => F u v) (sphere (0 : ℂ) ρ)) ∧
  ContinuousOn (fun v => ∮ u in C(0, ρ), (u ^ 2)⁻¹ * F u v) (sphere (0 : ℂ) ρ)

theorem ek_norm_two_pi_I_inv : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
  simp [abs_of_pos Real.pi_pos]

theorem ek_two_pi_I_ne_zero' : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
  have := Real.pi_ne_zero
  simp [this]

theorem ek_circleIntegrable_inv_sq_mul {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ}
    (hf : ContinuousOn f (sphere (0 : ℂ) ρ)) :
    CircleIntegrable (fun u => (u ^ 2)⁻¹ * f u) 0 ρ := by
  refine ContinuousOn.circleIntegrable hρ.le ?_
  refine ContinuousOn.mul ?_ hf
  refine ContinuousOn.inv₀ (continuous_pow 2).continuousOn ?_
  intro u hu
  have h1 : ‖u‖ = ρ := mem_sphere_zero_iff_norm.mp hu
  have h2 : u ≠ 0 := by
    rintro rfl
    simp at h1
    linarith
  exact pow_ne_zero 2 h2

theorem extr_norm_le {ρ B : ℝ} (hρ : 0 < ρ) {F : ℂ → ℂ → ℂ}
    (hB : ∀ u ∈ sphere (0 : ℂ) ρ, ∀ v ∈ sphere (0 : ℂ) ρ, ‖F u v‖ ≤ B) :
    ‖extr ρ F‖ ≤ B / ρ ^ 2 := by
  have hinner : ∀ v ∈ sphere (0 : ℂ) ρ,
      ‖∮ u in C(0, ρ), (u ^ 2)⁻¹ * F u v‖ ≤ 2 * Real.pi * ρ * (B / ρ ^ 2) := by
    intro v hv
    refine circleIntegral.norm_integral_le_of_norm_le_const hρ.le ?_
    intro u hu
    have hu' : ‖u‖ = ρ := mem_sphere_zero_iff_norm.mp hu
    rw [norm_mul, norm_inv, norm_pow, hu', div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hB u hu v hv) (by positivity)
  have houter : ‖∮ v in C(0, ρ), (v ^ 2)⁻¹ *
      ((2 * (Real.pi : ℂ) * I)⁻¹ * ∮ u in C(0, ρ), (u ^ 2)⁻¹ * F u v)‖ ≤
      2 * Real.pi * ρ * (B / ρ ^ 3) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hρ.le ?_
    intro v hv
    have hv' : ‖v‖ = ρ := mem_sphere_zero_iff_norm.mp hv
    rw [norm_mul, norm_mul, norm_inv, norm_pow, hv', ek_norm_two_pi_I_inv]
    calc (ρ ^ 2)⁻¹ * ((2 * Real.pi)⁻¹ * ‖∮ u in C(0, ρ), (u ^ 2)⁻¹ * F u v‖)
        ≤ (ρ ^ 2)⁻¹ * ((2 * Real.pi)⁻¹ * (2 * Real.pi * ρ * (B / ρ ^ 2))) := by
          gcongr
          exact hinner v hv
      _ = B / ρ ^ 3 := by
          have := Real.pi_pos
          field_simp
  unfold extr
  rw [norm_mul, ek_norm_two_pi_I_inv]
  calc (2 * Real.pi)⁻¹ * ‖∮ v in C(0, ρ), (v ^ 2)⁻¹ *
      ((2 * (Real.pi : ℂ) * I)⁻¹ * ∮ u in C(0, ρ), (u ^ 2)⁻¹ * F u v)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * ρ * (B / ρ ^ 3)) := by
        gcongr
    _ = B / ρ ^ 2 := by
        have := Real.pi_pos
        field_simp

theorem extr_sub {ρ : ℝ} (hρ : 0 < ρ) {F G : ℂ → ℂ → ℂ} (hF : ExtrNice ρ F) (hG : ExtrNice ρ G) :
    ExtrNice ρ (fun u v => F u v - G u v) ∧
    extr ρ (fun u v => F u v - G u v) = extr ρ F - extr ρ G := by
  have hin : ∀ v ∈ sphere (0 : ℂ) ρ, (∮ u in C(0, ρ), (u ^ 2)⁻¹ * (F u v - G u v)) =
      (∮ u in C(0, ρ), (u ^ 2)⁻¹ * F u v) - ∮ u in C(0, ρ), (u ^ 2)⁻¹ * G u v := by
    intro v hv
    rw [← circleIntegral.integral_sub (ek_circleIntegrable_inv_sq_mul hρ (hF.1 v hv))
      (ek_circleIntegrable_inv_sq_mul hρ (hG.1 v hv))]
    simp only [mul_sub]
  refine ⟨⟨fun v hv => (hF.1 v hv).sub (hG.1 v hv), ?_⟩, ?_⟩
  · exact (hF.2.sub hG.2).congr (fun v hv => hin v hv)
  · have hcF : ContinuousOn (fun v => (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∮ u in C(0, ρ), (u ^ 2)⁻¹ * F u v) (sphere (0 : ℂ) ρ) := continuousOn_const.mul hF.2
    have hcG : ContinuousOn (fun v => (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∮ u in C(0, ρ), (u ^ 2)⁻¹ * G u v) (sphere (0 : ℂ) ρ) := continuousOn_const.mul hG.2
    have key : (∮ v in C(0, ρ), (v ^ 2)⁻¹ * ((2 * (Real.pi : ℂ) * I)⁻¹ *
          ∮ u in C(0, ρ), (u ^ 2)⁻¹ * (F u v - G u v))) =
        (∮ v in C(0, ρ), (v ^ 2)⁻¹ * ((2 * (Real.pi : ℂ) * I)⁻¹ *
          ∮ u in C(0, ρ), (u ^ 2)⁻¹ * F u v)) -
        ∮ v in C(0, ρ), (v ^ 2)⁻¹ * ((2 * (Real.pi : ℂ) * I)⁻¹ *
          ∮ u in C(0, ρ), (u ^ 2)⁻¹ * G u v) := by
      rw [← circleIntegral.integral_sub (ek_circleIntegrable_inv_sq_mul hρ hcF)
        (ek_circleIntegrable_inv_sq_mul hρ hcG)]
      refine circleIntegral.integral_congr hρ.le (fun v hv => ?_)
      rw [hin v hv]
      ring
    unfold extr
    beta_reduce
    rw [key, mul_sub]

theorem extr_const_mul {ρ : ℝ} (hρ : 0 < ρ) (c : ℂ) {F : ℂ → ℂ → ℂ} (hF : ExtrNice ρ F) :
    ExtrNice ρ (fun u v => c * F u v) ∧ extr ρ (fun u v => c * F u v) = c * extr ρ F := by
  have hin : ∀ v : ℂ, (∮ u in C(0, ρ), (u ^ 2)⁻¹ * (c * F u v)) =
      c * ∮ u in C(0, ρ), (u ^ 2)⁻¹ * F u v := by
    intro v
    have h : (fun u : ℂ => (u ^ 2)⁻¹ * (c * F u v)) = fun u => c * ((u ^ 2)⁻¹ * F u v) := by
      funext u
      ring
    rw [h, circleIntegral.integral_const_mul]
  have _ := hρ
  refine ⟨⟨fun v hv => continuousOn_const.mul (hF.1 v hv), ?_⟩, ?_⟩
  · exact (continuousOn_const.mul hF.2).congr (fun v _ => hin v)
  · unfold extr
    beta_reduce
    have h : (fun v : ℂ => (v ^ 2)⁻¹ * ((2 * (Real.pi : ℂ) * I)⁻¹ *
          ∮ u in C(0, ρ), (u ^ 2)⁻¹ * (c * F u v))) =
        fun v => c * ((v ^ 2)⁻¹ * ((2 * (Real.pi : ℂ) * I)⁻¹ *
          ∮ u in C(0, ρ), (u ^ 2)⁻¹ * F u v)) := by
      funext v
      rw [hin v]
      ring
    rw [h, circleIntegral.integral_const_mul]
    ring

/-- The extraction only depends on the values on the torus. -/
theorem ek_extr_congr {ρ : ℝ} (hρ : 0 < ρ) {F G : ℂ → ℂ → ℂ}
    (h : ∀ u ∈ sphere (0 : ℂ) ρ, ∀ v ∈ sphere (0 : ℂ) ρ, F u v = G u v) :
    (ExtrNice ρ F → ExtrNice ρ G) ∧ extr ρ F = extr ρ G := by
  have hin : ∀ v ∈ sphere (0 : ℂ) ρ, (∮ u in C(0, ρ), (u ^ 2)⁻¹ * F u v) =
      ∮ u in C(0, ρ), (u ^ 2)⁻¹ * G u v := by
    intro v hv
    refine circleIntegral.integral_congr hρ.le (fun u hu => ?_)
    simp only [h u hu v hv]
  refine ⟨fun hF => ⟨fun v hv => (hF.1 v hv).congr (fun u hu => (h u hu v hv).symm),
    hF.2.congr (fun v hv => (hin v hv).symm)⟩, ?_⟩
  have key : (∮ v in C(0, ρ), (v ^ 2)⁻¹ * ((2 * (Real.pi : ℂ) * I)⁻¹ *
        ∮ u in C(0, ρ), (u ^ 2)⁻¹ * F u v)) =
      ∮ v in C(0, ρ), (v ^ 2)⁻¹ * ((2 * (Real.pi : ℂ) * I)⁻¹ *
        ∮ u in C(0, ρ), (u ^ 2)⁻¹ * G u v) := by
    refine circleIntegral.integral_congr hρ.le (fun v hv => ?_)
    rw [hin v hv]
  unfold extr
  rw [key]

/-- Evaluation of the extraction through two one-variable derivatives. -/
theorem extr_eq_of_deriv {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : ρ < ρ') {F : ℂ → ℂ → ℂ} {F₁ : ℂ → ℂ}
    {D : ℂ}
    (h1 : ∀ v ∈ sphere (0 : ℂ) ρ, DifferentiableOn ℂ (fun u => F u v) (ball (0 : ℂ) ρ'))
    (h2 : ∀ v ∈ sphere (0 : ℂ) ρ, deriv (fun u => F u v) 0 = F₁ v)
    (h3 : DifferentiableOn ℂ F₁ (ball (0 : ℂ) ρ')) (h4 : deriv F₁ 0 = D) :
    ExtrNice ρ F ∧ extr ρ F = D := by
  have hsub : sphere (0 : ℂ) ρ ⊆ ball (0 : ℂ) ρ' :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hρ')
  have hcauchy : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball (0 : ℂ) ρ') →
      (2 * (Real.pi : ℂ) * I)⁻¹ * (∮ u in C(0, ρ), (u ^ 2)⁻¹ * f u) = deriv f 0 := by
    intro f hf
    have := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      (E := ℂ) isOpen_ball (closedBall_subset_ball hρ') hf (mem_ball_self hρ)
    simpa only [sub_zero, smul_eq_mul] using this
  have hin : ∀ v ∈ sphere (0 : ℂ) ρ, (∮ u in C(0, ρ), (u ^ 2)⁻¹ * F u v) =
      (2 * (Real.pi : ℂ) * I) * F₁ v := by
    intro v hv
    have := hcauchy (fun u => F u v) (h1 v hv)
    rw [h2 v hv] at this
    rw [← this, ← mul_assoc, mul_inv_cancel₀ ek_two_pi_I_ne_zero', one_mul]
  refine ⟨⟨fun v hv => (h1 v hv).continuousOn.mono hsub, ?_⟩, ?_⟩
  · exact (continuousOn_const.mul (h3.continuousOn.mono hsub)).congr (fun v hv => hin v hv)
  · have key : (∮ v in C(0, ρ), (v ^ 2)⁻¹ * ((2 * (Real.pi : ℂ) * I)⁻¹ *
          ∮ u in C(0, ρ), (u ^ 2)⁻¹ * F u v)) = ∮ v in C(0, ρ), (v ^ 2)⁻¹ * F₁ v := by
      refine circleIntegral.integral_congr hρ.le (fun v hv => ?_)
      rw [hin v hv, ← mul_assoc (2 * (Real.pi : ℂ) * I)⁻¹, inv_mul_cancel₀ ek_two_pi_I_ne_zero',
        one_mul]
    unfold extr
    rw [key, hcauchy F₁ h3, h4]

/-- The mixed derivative of `a u * b v * K u v` when `a` and `b` vanish at the origin. -/
theorem ek_extr_abK {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : ρ < ρ') {a b : ℂ → ℂ} {K : ℂ → ℂ → ℂ}
    (ha : DifferentiableOn ℂ a (ball (0 : ℂ) ρ')) (hb : DifferentiableOn ℂ b (ball (0 : ℂ) ρ'))
    (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (hK1 : ∀ v ∈ sphere (0 : ℂ) ρ, DifferentiableOn ℂ (fun u => K u v) (ball (0 : ℂ) ρ'))
    (hK2 : DifferentiableOn ℂ (fun v => K 0 v) (ball (0 : ℂ) ρ')) :
    ExtrNice ρ (fun u v => a u * b v * K u v) ∧
    extr ρ (fun u v => a u * b v * K u v) = deriv a 0 * deriv b 0 * K 0 0 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ' := mem_ball_self (hρ.trans hρ')
  have hnhds : ball (0 : ℂ) ρ' ∈ nhds (0 : ℂ) := isOpen_ball.mem_nhds h0
  have hda : HasDerivAt a (deriv a 0) 0 := (ha.differentiableAt hnhds).hasDerivAt
  have hdb : HasDerivAt b (deriv b 0) 0 := (hb.differentiableAt hnhds).hasDerivAt
  refine extr_eq_of_deriv hρ hρ' (F₁ := fun v => deriv a 0 * b v * K 0 v) ?_ ?_ ?_ ?_
  · intro v hv
    exact (ha.mul_const (b v)).mul (hK1 v hv)
  · intro v hv
    have hdK : HasDerivAt (fun u => K u v) (deriv (fun u => K u v) 0) 0 :=
      ((hK1 v hv).differentiableAt hnhds).hasDerivAt
    have hd : HasDerivAt (fun u => a u * b v * K u v)
        (deriv a 0 * b v * K 0 v + a 0 * b v * deriv (fun u => K u v) 0) 0 :=
      (hda.mul_const (b v)).mul hdK
    rw [hd.deriv, ha0]
    ring
  · exact (hb.const_mul (deriv a 0)).mul hK2
  · have hdK : HasDerivAt (fun v => K 0 v) (deriv (fun v => K 0 v) 0) 0 :=
      (hK2.differentiableAt hnhds).hasDerivAt
    have hd : HasDerivAt (fun v => deriv a 0 * b v * K 0 v)
        (deriv a 0 * deriv b 0 * K 0 0 + deriv a 0 * b 0 * deriv (fun v => K 0 v) 0) 0 :=
      (hdb.const_mul (deriv a 0)).mul hdK
    rw [hd.deriv, hb0]
    ring

/-- Passage to the limit in the extraction under uniform convergence on the torus. -/
theorem ek_extr_limit {ρ : ℝ} (hρ : 0 < ρ) {F : ℕ → ℂ → ℂ → ℂ} {F' : ℂ → ℂ → ℂ} {c : ℕ → ℂ}
    {c' : ℂ} (hnice : ∀ n, ExtrNice ρ (F n)) (hval : ∀ n, extr ρ (F n) = c n)
    (hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, ∀ u ∈ sphere (0 : ℂ) ρ,
      ∀ v ∈ sphere (0 : ℂ) ρ, ‖F n u v - F' u v‖ ≤ ε)
    (hc : Filter.Tendsto c Filter.atTop (nhds c')) :
    ExtrNice ρ F' ∧ extr ρ F' = c' := by
  have hcont1 : ∀ v ∈ sphere (0 : ℂ) ρ, ContinuousOn (fun u => F' u v) (sphere (0 : ℂ) ρ) := by
    intro v hv
    have hunif' : TendstoUniformlyOn (fun n u => F n u v) (fun u => F' u v) Filter.atTop
        (sphere (0 : ℂ) ρ) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hunif (ε / 2) (half_pos hε)] with n hn u hu
      rw [dist_comm, dist_eq_norm]
      exact lt_of_le_of_lt (hn u hu v hv) (half_lt_self hε)
    exact hunif'.continuousOn (Filter.Eventually.frequently
      (Filter.Eventually.of_forall (fun n => (hnice n).1 v hv)))
  have hdiff : ∀ n, ∀ v ∈ sphere (0 : ℂ) ρ,
      (∮ u in C(0, ρ), (u ^ 2)⁻¹ * F n u v) - (∮ u in C(0, ρ), (u ^ 2)⁻¹ * F' u v) =
      ∮ u in C(0, ρ), (u ^ 2)⁻¹ * (F n u v - F' u v) := by
    intro n v hv
    rw [← circleIntegral.integral_sub (ek_circleIntegrable_inv_sq_mul hρ ((hnice n).1 v hv))
      (ek_circleIntegrable_inv_sq_mul hρ (hcont1 v hv))]
    simp only [mul_sub]
  have hcont2 : ContinuousOn (fun v => ∮ u in C(0, ρ), (u ^ 2)⁻¹ * F' u v)
      (sphere (0 : ℂ) ρ) := by
    have hunif' : TendstoUniformlyOn (fun n v => ∮ u in C(0, ρ), (u ^ 2)⁻¹ * F n u v)
        (fun v => ∮ u in C(0, ρ), (u ^ 2)⁻¹ * F' u v) Filter.atTop (sphere (0 : ℂ) ρ) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hε' : 0 < ε * ρ / (4 * Real.pi) := by positivity
      filter_upwards [hunif _ hε'] with n hn v hv
      rw [dist_comm, dist_eq_norm, hdiff n v hv]
      have hle : ‖∮ u in C(0, ρ), (u ^ 2)⁻¹ * (F n u v - F' u v)‖ ≤
          2 * Real.pi * ρ * ((ε * ρ / (4 * Real.pi)) / ρ ^ 2) := by
        refine circleIntegral.norm_integral_le_of_norm_le_const hρ.le ?_
        intro u hu
        have hu' : ‖u‖ = ρ := mem_sphere_zero_iff_norm.mp hu
        rw [norm_mul, norm_inv, norm_pow, hu', div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hn u hu v hv) (by positivity)
      have heq : 2 * Real.pi * ρ * ((ε * ρ / (4 * Real.pi)) / ρ ^ 2) = ε / 2 := by
        have := Real.pi_pos
        field_simp
        ring
      rw [heq] at hle
      exact lt_of_le_of_lt hle (half_lt_self hε)
    exact hunif'.continuousOn (Filter.Eventually.frequently
      (Filter.Eventually.of_forall (fun n => (hnice n).2)))
  have hnice' : ExtrNice ρ F' := ⟨hcont1, hcont2⟩
  refine ⟨hnice', ?_⟩
  have hlim : Filter.Tendsto (fun n => extr ρ (F n)) Filter.atTop (nhds (extr ρ F')) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε' : 0 < ε * ρ ^ 2 / 2 := by positivity
    filter_upwards [hunif _ hε'] with n hn
    rw [dist_eq_norm, ← (extr_sub hρ (hnice n) hnice').2]
    have hle := extr_norm_le hρ (F := fun u v => F n u v - F' u v) hn
    have heq : ε * ρ ^ 2 / 2 / ρ ^ 2 = ε / 2 := by
      field_simp
    rw [heq] at hle
    exact lt_of_le_of_lt hle (half_lt_self hε)
  have hc2 : Filter.Tendsto (fun n => extr ρ (F n)) Filter.atTop (nhds c') := by
    have : (fun n => extr ρ (F n)) = c := funext hval
    rw [this]
    exact hc
  exact tendsto_nhds_unique hlim hc2

theorem ek_re_bounds_of_mem_sphere {ρ : ℝ} {u : ℂ} (hu : u ∈ sphere (0 : ℂ) ρ) :
    -ρ ≤ u.re ∧ u.re ≤ ρ := by
  have h1 : ‖u‖ = ρ := mem_sphere_zero_iff_norm.mp hu
  have h2 := abs_le.mp (Complex.abs_re_le_norm u)
  rw [h1] at h2
  exact h2

/-- Finite stages of the diagonal kernel, by induction on the number of Euler factors. -/
theorem ek_extr_PN {ρ ρ' : ℝ} {z : ℂ} (hρ : 0 < ρ) (hρ' : ρ < ρ') (hz : 2 * ρ' ≤ z.re) (n : ℕ) :
    ExtrNice ρ (fun u v =>
        ek_Nf z u v * ∏ p ∈ Finset.range n, (1 + ek_efac p z (z + v) (z + u))) ∧
    extr ρ (fun u v =>
        ek_Nf z u v * ∏ p ∈ Finset.range n, (1 + ek_efac p z (z + v) (z + u))) =
      deriv Zl (1 + z) - ∑ p ∈ Finset.range n, ek_pterm p z := by
  have hsub : sphere (0 : ℂ) ρ ⊆ ball (0 : ℂ) ρ' :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hρ')
  have hz0 : 0 < z.re := by linarith
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) ρ' := mem_ball_self (hρ.trans hρ')
  induction n with
  | zero =>
    have e : (fun u v : ℂ =>
        ek_Nf z u v * ∏ p ∈ Finset.range 0, (1 + ek_efac p z (z + v) (z + u))) =
        fun u v => ek_Nf z u v := by
      funext u v
      rw [Finset.range_zero, Finset.prod_empty, mul_one]
    rw [e, Finset.range_zero, Finset.sum_empty, sub_zero]
    exact extr_eq_of_deriv hρ hρ' (F₁ := fun v => Zl (1 + z + v) - Zl (1 + z))
      (fun v hv => ek_Nf_differentiableOn_left hz (hsub hv))
      (fun v hv => (ek_Nf_hasDerivAt hz (hsub hv)).deriv)
      (ek_Zl_shift_differentiableOn hz) (ek_Zl_shift_deriv hz0)
  | succ n ih =>
    by_cases hn : n.Prime
    · have e : (fun u v : ℂ =>
          ek_Nf z u v * ∏ p ∈ Finset.range (n + 1), (1 + ek_efac p z (z + v) (z + u))) =
          fun u v => ek_Nf z u v * ∏ p ∈ Finset.range n, (1 + ek_efac p z (z + v) (z + u)) -
            ek_gam n z (z + u) * ek_gam n z (z + v) *
              (ek_Nf z u v * ∏ p ∈ Finset.range n, (1 + ek_efac p z (z + v) (z + u))) := by
        funext u v
        rw [Finset.prod_range_succ, ek_efac_of_prime hn]
        ring
      have ha : DifferentiableOn ℂ (fun t => ek_gam n z (z + t)) (ball (0 : ℂ) ρ') := by
        intro t ht
        have hmem := ek_shift_mem_Om hz ht
        exact (ek_diffAt_comp (fun s => ek_gam n z s) (fun t => z + t)
          (ek_gam_differentiableAt hn.two_le z (le_of_lt hmem)) (by fun_prop)).differentiableWithinAt
      have ha0 : ek_gam n z (z + 0) = 0 := by
        rw [add_zero, ek_gam_self]
      have habK := ek_extr_abK hρ hρ' (a := fun t => ek_gam n z (z + t))
        (b := fun t => ek_gam n z (z + t))
        (K := fun u v => ek_Nf z u v * ∏ p ∈ Finset.range n, (1 + ek_efac p z (z + v) (z + u)))
        ha ha ha0 ha0 (fun v hv => ek_PN_differentiableOn_left hz (hsub hv) n)
        (ek_PN_differentiableOn_right hz h0mem n)
      have hsubtr := extr_sub hρ ih.1 habK.1
      rw [e]
      refine ⟨hsubtr.1, ?_⟩
      rw [hsubtr.2, ih.2, habK.2, Finset.sum_range_succ, ek_pterm_of_prime hn,
        (ek_gam_shift_hasDerivAt hn.two_le hz0.le).deriv, ek_PN_zero hz0 n]
      ring
    · have e : (fun u v : ℂ =>
          ek_Nf z u v * ∏ p ∈ Finset.range (n + 1), (1 + ek_efac p z (z + v) (z + u))) =
          fun u v => ek_Nf z u v * ∏ p ∈ Finset.range n, (1 + ek_efac p z (z + v) (z + u)) := by
        funext u v
        rw [Finset.prod_range_succ, ek_efac_of_not_prime hn, add_zero, mul_one]
      rw [e, Finset.sum_range_succ, ek_pterm_of_not_prime hn, add_zero]
      exact ih

theorem ek_extr_Y1_aux {η r : ℝ} {z : ℂ} (hη : 0 < η)
    (hz : z = ((2 * η : ℝ) : ℂ) + (r : ℂ) * I) :
    ExtrNice (η / 2) (fun u v =>
        Yker ((η : ℂ) + u) ((η : ℂ) + (r : ℂ) * I + v) (η : ℂ) ((η : ℂ) + (r : ℂ) * I)) ∧
    extr (η / 2) (fun u v =>
        Yker ((η : ℂ) + u) ((η : ℂ) + (r : ℂ) * I + v) (η : ℂ) ((η : ℂ) + (r : ℂ) * I)) =
      Pfun z := by
  have hρ : 0 < η / 2 := by positivity
  have hρ' : η / 2 < 3 * η / 4 := by linarith
  have hzre : z.re = 2 * η := by
    rw [hz]
    simp
  have hz2 : 2 * (3 * η / 4) ≤ z.re := by
    rw [hzre]
    linarith
  have hz0 : 0 ≤ z.re := by
    rw [hzre]
    linarith
  have hc : Filter.Tendsto (fun n => deriv Zl (1 + z) - ∑ p ∈ Finset.range n, ek_pterm p z)
      Filter.atTop (nhds (Pfun z)) := by
    rw [ek_Pfun_eq]
    exact ((ek_summable_pterm hz0).hasSum.tendsto_sum_nat).const_sub _
  have hlim := ek_extr_limit hρ
    (F := fun n u v => ek_Nf z u v * ∏ p ∈ Finset.range n, (1 + ek_efac p z (z + v) (z + u)))
    (F' := fun u v => ek_Nf z u v * ek_Eprod z (z + v) (z + u))
    (fun n => (ek_extr_PN hρ hρ' hz2 n).1) (fun n => (ek_extr_PN hρ hρ' hz2 n).2)
    (ek_PN_uniform hρ hρ' hz2) hc
  have hre : ∀ u ∈ sphere (0 : ℂ) (η / 2), -(2 * η) < u.re := by
    intro u hu
    have h := (ek_re_bounds_of_mem_sphere hu).1
    linarith
  have hcongr := ek_extr_congr hρ (F := fun u v => ek_Nf z u v * ek_Eprod z (z + v) (z + u))
    (G := fun u v =>
      Yker ((η : ℂ) + u) ((η : ℂ) + (r : ℂ) * I + v) (η : ℂ) ((η : ℂ) + (r : ℂ) * I))
    (fun u hu v hv => (ek_Yker_diag_eq hz (hre u hu) (hre v hv)).symm)
  exact ⟨hcongr.1 hlim.1, hcongr.2.symm.trans hlim.2⟩

/-- The diagonal kernel: its mixed derivative is `Pfun`. -/
theorem extr_Y1 {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 50) (r : ℝ) :
    ExtrNice (η / 2) (fun u v =>
        Yker ((η : ℂ) + u) ((η : ℂ) + (r : ℂ) * I + v) (η : ℂ) ((η : ℂ) + (r : ℂ) * I)) ∧
    extr (η / 2) (fun u v =>
        Yker ((η : ℂ) + u) ((η : ℂ) + (r : ℂ) * I + v) (η : ℂ) ((η : ℂ) + (r : ℂ) * I)) =
      Pfun (((2 * η : ℝ) : ℂ) + (r : ℂ) * I) := by
  have _ := hη'
  exact ek_extr_Y1_aux hη rfl

theorem ek_extr_Y2_aux (hRH : RiemannHypothesis) {η r : ℝ} {z : ℂ} (hη : 0 < η)
    (hη' : η ≤ 1 / 50) (hz : z = ((2 * η : ℝ) : ℂ) + (r : ℂ) * I) (G : ℂ → ℂ → ℂ)
    (hG1 : ∀ v ∈ ball (0 : ℂ) (3 * η / 4),
      DifferentiableOn ℂ (fun u => G u v) (ball (0 : ℂ) (3 * η / 4)))
    (hG2 : DifferentiableOn ℂ (fun v => G 0 v) (ball (0 : ℂ) (3 * η / 4))) :
    ExtrNice (η / 2) (fun u v =>
        Yker (-((η : ℂ) + (r : ℂ) * I) - v) (-(η : ℂ) - u) (η : ℂ) ((η : ℂ) + (r : ℂ) * I) *
          G u v) ∧
    extr (η / 2) (fun u v =>
        Yker (-((η : ℂ) + (r : ℂ) * I) - v) (-(η : ℂ) - u) (η : ℂ) ((η : ℂ) + (r : ℂ) * I) *
          G u v) =
      Cfun z * G 0 0 := by
  have hρ : 0 < η / 2 := by positivity
  have hρ' : η / 2 < 3 * η / 4 := by linarith
  have hzre : z.re = 2 * η := by
    rw [hz]
    simp
  have hz2 : 2 * (3 * η / 4) ≤ z.re := by
    rw [hzre]
    linarith
  have hρ4 : 3 * η / 4 ≤ 1 / 4 := by linarith
  have hsub : sphere (0 : ℂ) (η / 2) ⊆ ball (0 : ℂ) (3 * η / 4) :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hρ')
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) (3 * η / 4) := mem_ball_self (hρ.trans hρ')
  have ha : DifferentiableOn ℂ (fun t => izf (1 - t)) (ball (0 : ℂ) (3 * η / 4)) :=
    ek_izf_one_sub_differentiableOn hRH (by linarith)
  have hK1 : ∀ v ∈ sphere (0 : ℂ) (η / 2), DifferentiableOn ℂ
      (fun u => riemannZeta (1 - z - u - v) * riemannZeta (1 + z) * ek_Eprod z (-u) (-v) * G u v)
      (ball (0 : ℂ) (3 * η / 4)) :=
    fun v hv => (ek_swapK_differentiableOn_left hz2 hρ4 (hsub hv)).mul (hG1 v (hsub hv))
  have hK2 : DifferentiableOn ℂ
      (fun v => riemannZeta (1 - z - 0 - v) * riemannZeta (1 + z) * ek_Eprod z (-0) (-v) * G 0 v)
      (ball (0 : ℂ) (3 * η / 4)) :=
    (ek_swapK_differentiableOn_right hz2 hρ4 h0mem).mul hG2
  have habK := ek_extr_abK hρ hρ' (a := fun t => izf (1 - t)) (b := fun t => izf (1 - t))
    (K := fun u v =>
      riemannZeta (1 - z - u - v) * riemannZeta (1 + z) * ek_Eprod z (-u) (-v) * G u v)
    ha ha ek_izf_one_sub_zero ek_izf_one_sub_zero hK1 hK2
  have hre : ∀ u ∈ sphere (0 : ℂ) (η / 2), u.re ≤ 1 / 4 := by
    intro u hu
    have h := (ek_re_bounds_of_mem_sphere hu).2
    linarith
  have hcongr := ek_extr_congr hρ
    (F := fun u v => izf (1 - u) * izf (1 - v) *
      (riemannZeta (1 - z - u - v) * riemannZeta (1 + z) * ek_Eprod z (-u) (-v) * G u v))
    (G := fun u v =>
      Yker (-((η : ℂ) + (r : ℂ) * I) - v) (-(η : ℂ) - u) (η : ℂ) ((η : ℂ) + (r : ℂ) * I) *
        G u v)
    (fun u hu v hv => by
      rw [ek_Yker_swap_eq hz (hre u hu) (hre v hv)]
      ring)
  refine ⟨hcongr.1 habK.1, ?_⟩
  rw [← hcongr.2, habK.2, ek_izf_one_sub_deriv, ek_Cfun_eq]
  simp only [sub_zero, neg_zero]
  ring

/-- The swapped kernel times a separately holomorphic factor: its mixed derivative is
`Cfun` times the value of the factor at the origin. -/
theorem extr_Y2 (hRH : RiemannHypothesis) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 50) (r : ℝ)
    (G : ℂ → ℂ → ℂ)
    (hG1 : ∀ v ∈ ball (0 : ℂ) (3 * η / 4),
      DifferentiableOn ℂ (fun u => G u v) (ball (0 : ℂ) (3 * η / 4)))
    (hG2 : DifferentiableOn ℂ (fun v => G 0 v) (ball (0 : ℂ) (3 * η / 4))) :
    ExtrNice (η / 2) (fun u v =>
        Yker (-((η : ℂ) + (r : ℂ) * I) - v) (-(η : ℂ) - u) (η : ℂ) ((η : ℂ) + (r : ℂ) * I) *
          G u v) ∧
    extr (η / 2) (fun u v =>
        Yker (-((η : ℂ) + (r : ℂ) * I) - v) (-(η : ℂ) - u) (η : ℂ) ((η : ℂ) + (r : ℂ) * I) *
          G u v) =
      Cfun (((2 * η : ℝ) : ℂ) + (r : ℂ) * I) * G 0 0 :=
  ek_extr_Y2_aux hRH hη hη' rfl G hG1 hG2

end

end GouLegendre
