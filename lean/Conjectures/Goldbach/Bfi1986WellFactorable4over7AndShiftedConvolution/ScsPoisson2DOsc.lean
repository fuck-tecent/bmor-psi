import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsPoisson2DPrep
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsBesselAnalytic

/-!
# Oscillatory `t`-Stationary Phase & 1-Step `v'`-IBP for SCS 2D Poisson (`ScsPoisson2DOsc`)

Provides:
1. `scsG0` & `scsTOp`: exact `u`-derivative identity `d/du scsG0 W_t sgn (lam₀ * exp u) = scsG0 (scsTOp W_t) ...`
   via the smooth cancellation `(t - 1)^2 / t / (1 - 1/t^2) = t (t - 1) / (t + 1)`.
2. `scsG0_norm_le`: `vdc_second_deriv` in `t` saving `lam ^ (-1/2)`.
3. `scsTOp_iter_standard_bounds`: iterated `scsTOp^[k]` bounds for standard `W_t`.
4. `integral_abs_deriv_scsCutP_le_one`, `scs_v_ibp_identity`, and `scs_v_ibp_L1_bounds`:
   1-step `v'`-IBP saving `1 / F₀` completely independent of `P` via `TV(scsCutP P) ≤ 1`.
-/

noncomputable section

namespace Bfi47Scs

open Finset Filter MeasureTheory Set Real Complex
open scoped Topology ContDiff BigOperators

/-! ### 1. `t`-Stationary Phase Operator `scsG0` & Exact `u`-Derivative Identity `scsTOp` -/

/-- The 1D stationary-phase `t`-integral at phase `(√t - 1/√t)^2 = (t - 1)^2 / t`. -/
def scsG0 (W_t : ℝ → ℂ) (sgn lam : ℝ) : ℂ :=
  ∫ t in (1 / 100 : ℝ)..(100 : ℝ),
    W_t t * Complex.exp (Complex.I * ((sgn * lam * (t - 1) ^ 2 / t : ℝ) : ℂ))

/-- Smooth 1-step differential operator arising from `(t - 1)^2 / t / (1 - 1/t^2) = t (t - 1) / (t + 1)`. -/
def scsTOp (W_t : ℝ → ℂ) (t : ℝ) : ℂ :=
  - deriv (fun τ : ℝ => W_t τ * ((τ * (τ - 1) / (τ + 1) : ℝ) : ℂ)) t

/-- `scsTOp` preserves `ContDiff ℝ ∞` and support inside `[1/96, 96]`. -/
theorem scsTOp_smooth_and_supp {W_t : ℝ → ℂ} (hW : ContDiff ℝ ∞ W_t)
    (hsupp : ∀ t ∉ Set.Icc (1 / 96 : ℝ) 96, W_t t = 0) :
    ContDiff ℝ ∞ (scsTOp W_t) ∧ ∀ t ∉ Set.Icc (1 / 96 : ℝ) 96, scsTOp W_t t = 0 := by
  have hprod : ContDiff ℝ ∞ (fun τ : ℝ => W_t τ * ((τ * (τ - 1) / (τ + 1) : ℝ) : ℂ)) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : (1 / 200 : ℝ) < t
    · have hrat : ContDiffAt ℝ ∞ (fun τ : ℝ => τ * (τ - 1) / (τ + 1)) t :=
        ((contDiffAt_id.mul (contDiffAt_id.sub contDiffAt_const)).div
          (contDiffAt_id.add contDiffAt_const) (by linarith))
      exact hW.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp t hrat)
    · have hev : (fun τ : ℝ => W_t τ * ((τ * (τ - 1) / (τ + 1) : ℝ) : ℂ)) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (by linarith : t < 1 / 96)] with τ hτ
        rw [hsupp τ (fun h => not_lt.mpr h.1 hτ), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  constructor
  · exact (contDiff_infty_iff_deriv.mp hprod).2.neg
  · intro t ht
    unfold scsTOp
    simp only [Set.mem_Icc, not_and_or, not_le] at ht
    have hev : (fun τ : ℝ => W_t τ * ((τ * (τ - 1) / (τ + 1) : ℝ) : ℂ)) =ᶠ[𝓝 t] fun _ => 0 := by
      rcases ht with hlo | hhi
      · filter_upwards [Iio_mem_nhds hlo] with τ hτ
        rw [hsupp τ (fun h => not_lt.mpr h.1 hτ), zero_mul]
      · filter_upwards [Ioi_mem_nhds hhi] with τ hτ
        rw [hsupp τ (fun h => not_lt.mpr h.2 hτ), zero_mul]
    rw [hev.deriv_eq, deriv_const, neg_zero]

set_option maxHeartbeats 600000 in
/-- Exact `u`-derivative identity: `d/du [scsG0 W_t sgn (lam₀ * exp u)] = scsG0 (scsTOp W_t) sgn (lam₀ * exp u)`. -/
theorem scsG0_hasDerivAt_u {W_t : ℝ → ℂ} (hW : ContDiff ℝ ∞ W_t)
    (hsupp : ∀ t ∉ Set.Icc (1 / 96 : ℝ) 96, W_t t = 0) (sgn lam₀ u : ℝ) :
    HasDerivAt (fun w : ℝ => scsG0 W_t sgn (lam₀ * Real.exp w))
      (scsG0 (scsTOp W_t) sgn (lam₀ * Real.exp u)) u := by
  let a : ℝ := 1 / 100
  let b : ℝ := 100
  have ha_pos : 0 < a := by norm_num [a]
  have hab : a ≤ b := by norm_num [a, b]
  have huIoc_sub : Set.uIoc a b ⊆ Set.Icc a b := by
    rw [Set.uIoc_of_le hab]; exact Set.Ioc_subset_Icc_self
  let F : ℝ → ℝ → ℂ := fun w t =>
    W_t t * Complex.exp (Complex.I * ((sgn * (lam₀ * Real.exp w) * (t - 1) ^ 2 / t : ℝ) : ℂ))
  let F' : ℝ → ℝ → ℂ := fun w t =>
    W_t t * (Complex.I * ((sgn * (lam₀ * Real.exp w) * (t - 1) ^ 2 / t : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((sgn * (lam₀ * Real.exp w) * (t - 1) ^ 2 / t : ℝ) : ℂ))
  have hcont_phase : ∀ w : ℝ, ContinuousOn (fun t : ℝ => sgn * (lam₀ * Real.exp w) * (t - 1) ^ 2 / t) (Set.Icc a b) := fun w =>
    (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)).div continuousOn_id
      fun t ht => (lt_of_lt_of_le ha_pos ht.1).ne'
  have hdiff_int : HasDerivAt (fun w : ℝ => ∫ t in a..b, F w t) (∫ t in a..b, F' u t) u := by
    let ε : ℝ := 1
    have hε : 0 < ε := zero_lt_one
    have hcont_W : Continuous W_t := hW.continuous
    obtain ⟨MW, hMW⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hcont_W.norm.continuousOn
    let B_bd : ℝ := max MW 1 * (|sgn| * |lam₀| * Real.exp (u + 1) * (100 ^ 2 / a))
    have hF_cont : ∀ w : ℝ, ContinuousOn (F w) (Set.Icc a b) := fun w =>
      hcont_W.continuousOn.mul (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hcont_phase w))))
    have hF_meas : ∀ᶠ w in 𝓝 u, AEStronglyMeasurable (F w) (volume.restrict (Set.uIoc a b)) :=
      Eventually.of_forall fun w => ((hF_cont w).mono huIoc_sub).aestronglyMeasurable measurableSet_uIoc
    have hF_int : IntervalIntegrable (F u) volume a b := (hF_cont u).intervalIntegrable_of_Icc hab
    have hF'_meas : AEStronglyMeasurable (F' u) (volume.restrict (Set.uIoc a b)) := by
      have hc : ContinuousOn (F' u) (Set.Icc a b) :=
        (hcont_W.continuousOn.mul (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hcont_phase u)))).mul
          (Complex.continuous_exp.comp_continuousOn
            (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hcont_phase u))))
      exact (hc.mono huIoc_sub).aestronglyMeasurable measurableSet_uIoc
    have hbound : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → ∀ w ∈ Metric.ball u ε, ‖F' w t‖ ≤ B_bd := by
      filter_upwards with t ht w hw
      have ht_icc : t ∈ Set.Icc a b := huIoc_sub ht
      have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht_icc.1
      have hw_le : w ≤ u + 1 := by
        have := Metric.mem_ball.mp hw; rw [Real.dist_eq] at this; linarith [(abs_le.mp this.le).2]
      have hW_le : ‖W_t t‖ ≤ max MW 1 := by
        have h1 := hMW t ht_icc
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)
      have hexp1 : ‖Complex.exp (Complex.I * ((sgn * (lam₀ * Real.exp w) * (t - 1) ^ 2 / t : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _
      dsimp only [F']
      rw [norm_mul, norm_mul, hexp1, mul_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hphase : |sgn * (lam₀ * Real.exp w) * (t - 1) ^ 2 / t| ≤
          |sgn| * |lam₀| * Real.exp (u + 1) * (100 ^ 2 / a) := by
        rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos w), abs_of_pos ht_pos,
          abs_of_nonneg (sq_nonneg (t - 1))]
        have hsq : (t - 1) ^ 2 ≤ (100 : ℝ) ^ 2 := by
          have : |t - 1| ≤ 100 := by
            rw [abs_le]; constructor <;> linarith [ht_icc.1, ht_icc.2, show (a : ℝ) = 1 / 100 from rfl, show (b : ℝ) = 100 from rfl]
          nlinarith [sq_abs (t - 1), abs_nonneg (t - 1)]
        have hdiv : (t - 1) ^ 2 / t ≤ 100 ^ 2 / a :=
          div_le_div₀ (by positivity) hsq ha_pos ht_icc.1
        have hexp_le : Real.exp w ≤ Real.exp (u + 1) := Real.exp_le_exp.mpr hw_le
        calc |sgn| * (|lam₀| * Real.exp w) * (t - 1) ^ 2 / t
            = (|sgn| * |lam₀| * Real.exp w) * ((t - 1) ^ 2 / t) := by ring
          _ ≤ (|sgn| * |lam₀| * Real.exp (u + 1)) * (100 ^ 2 / a) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hdiv (by positivity) (by positivity)
      exact mul_le_mul hW_le hphase (abs_nonneg _) (by positivity)
    have hdiff_pt : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → ∀ w ∈ Metric.ball u ε, HasDerivAt (fun w' => F w' t) (F' w t) w := by
      filter_upwards with t _ w _
      dsimp only [F, F']
      have h1 : HasDerivAt (fun w' : ℝ => sgn * (lam₀ * Real.exp w') * (t - 1) ^ 2 / t)
          (sgn * (lam₀ * Real.exp w) * (t - 1) ^ 2 / t) w := by
        have h := (((Real.hasDerivAt_exp w).const_mul lam₀).const_mul sgn).mul_const ((t - 1) ^ 2) |>.div_const t
        exact h
      have h2 := (Complex.hasDerivAt_exp _).comp w (h1.ofReal_comp.const_mul Complex.I)
      have h3 := h2.const_mul (W_t t)
      have heq : W_t t * (Complex.exp (Complex.I * ((sgn * (lam₀ * Real.exp w) * (t - 1) ^ 2 / t : ℝ) : ℂ)) *
          (Complex.I * ((sgn * (lam₀ * Real.exp w) * (t - 1) ^ 2 / t : ℝ) : ℂ))) =
          W_t t * (Complex.I * ((sgn * (lam₀ * Real.exp w) * (t - 1) ^ 2 / t : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((sgn * (lam₀ * Real.exp w) * (t - 1) ^ 2 / t : ℝ) : ℂ)) := by ring
      rwa [heq] at h3
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds u hε)
      hF_meas hF_int hF'_meas hbound intervalIntegrable_const hdiff_pt).2
  have hibp : (∫ t in a..b, F' u t) = scsG0 (scsTOp W_t) sgn (lam₀ * Real.exp u) := by
    let g : ℝ → ℂ := fun t => W_t t * ((t * (t - 1) / (t + 1) : ℝ) : ℂ)
    let E : ℝ → ℂ := fun t => Complex.exp (Complex.I * ((sgn * (lam₀ * Real.exp u) * (t - 1) ^ 2 / t : ℝ) : ℂ))
    have hg_smooth : ContDiff ℝ ∞ g := by
      rw [contDiff_iff_contDiffAt]
      intro t
      by_cases ht : (1 / 200 : ℝ) < t
      · exact hW.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp t
          ((contDiffAt_id.mul (contDiffAt_id.sub contDiffAt_const)).div
            (contDiffAt_id.add contDiffAt_const) (by linarith)))
      · have hev : g =ᶠ[𝓝 t] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds (by linarith : t < 1 / 96)] with τ hτ
          dsimp only [g]; rw [hsupp τ (fun h => not_lt.mpr h.1 hτ), zero_mul]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hE_deriv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt E (Complex.I * ((sgn * (lam₀ * Real.exp u) * (t ^ 2 - 1) / t ^ 2 : ℝ) : ℂ) * E t) t := fun t ht => by
      have ht_icc : t ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at ht
      have ht_ne : t ≠ 0 := (lt_of_lt_of_le ha_pos ht_icc.1).ne'
      have hrat : HasDerivAt (fun τ : ℝ => (τ - 1) ^ 2 / τ) ((t ^ 2 - 1) / t ^ 2) t := by
        have h1 : HasDerivAt (fun τ : ℝ => (τ - 1) ^ 2) (2 * (t - 1) * 1) t := by
          have h := ((hasDerivAt_id' t).sub_const 1).mul ((hasDerivAt_id' t).sub_const 1)
          convert h using 1
          · funext τ; dsimp only [Pi.mul_apply]; ring
          · ring
        have h2 := h1.div (hasDerivAt_id' t) ht_ne
        have heq : (2 * (t - 1) * 1 * t - (t - 1) ^ 2 * 1) / t ^ 2 = (t ^ 2 - 1) / t ^ 2 := by
          field_simp [ht_ne]; ring
        convert h2 using 1
        exact heq.symm
      have hphase : HasDerivAt (fun τ : ℝ => sgn * (lam₀ * Real.exp u) * (τ - 1) ^ 2 / τ)
          (sgn * (lam₀ * Real.exp u) * (t ^ 2 - 1) / t ^ 2) t := by
        have heq : (fun τ : ℝ => sgn * (lam₀ * Real.exp u) * (τ - 1) ^ 2 / τ) =
            fun τ => (sgn * (lam₀ * Real.exp u)) * ((τ - 1) ^ 2 / τ) := by funext τ; ring
        rw [heq]
        have h := hrat.const_mul (sgn * (lam₀ * Real.exp u))
        have hv : sgn * (lam₀ * Real.exp u) * ((t ^ 2 - 1) / t ^ 2) = sgn * (lam₀ * Real.exp u) * (t ^ 2 - 1) / t ^ 2 := by ring
        rwa [hv] at h
      have hcomp := (Complex.hasDerivAt_exp _).comp t (hphase.ofReal_comp.const_mul Complex.I)
      have hv : Complex.exp (Complex.I * ((sgn * (lam₀ * Real.exp u) * (t - 1) ^ 2 / t : ℝ) : ℂ)) *
          (Complex.I * ((sgn * (lam₀ * Real.exp u) * (t ^ 2 - 1) / t ^ 2 : ℝ) : ℂ)) =
          Complex.I * ((sgn * (lam₀ * Real.exp u) * (t ^ 2 - 1) / t ^ 2 : ℝ) : ℂ) * E t := by
        dsimp only [E]; ring
      rwa [hv] at hcomp
    have hg_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt g (deriv g t) t :=
      fun t _ => (hg_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
    have hE'_cont : ContinuousOn (fun t => Complex.I * ((sgn * (lam₀ * Real.exp u) * (t ^ 2 - 1) / t ^ 2 : ℝ) : ℂ) * E t)
        (Set.Icc a b) := by
      have h1 : ContinuousOn (fun t : ℝ => sgn * (lam₀ * Real.exp u) * (t ^ 2 - 1) / t ^ 2) (Set.Icc a b) :=
        ((continuousOn_const.mul ((continuousOn_id.pow 2).sub continuousOn_const)).div (continuousOn_id.pow 2)
          fun t ht => pow_ne_zero 2 (lt_of_lt_of_le ha_pos ht.1).ne')
      have h2 : ContinuousOn E (Set.Icc a b) := Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hcont_phase u)))
      exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn h1)).mul h2
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      hg_deriv hE_deriv
      ((hg_smooth.continuous_deriv (by simp)).continuousOn.intervalIntegrable_of_Icc hab)
      (hE'_cont.intervalIntegrable_of_Icc hab)
    have hga : g a = 0 := by dsimp only [g]; rw [hsupp a (by norm_num [a]), zero_mul]
    have hgb : g b = 0 := by dsimp only [g]; rw [hsupp b (by norm_num [b]), zero_mul]
    rw [hgb, hga, zero_mul, zero_mul, sub_zero, zero_sub] at hparts
    have hmatch : (∫ t in a..b, F' u t) =
        ∫ t in a..b, g t * (Complex.I * ((sgn * (lam₀ * Real.exp u) * (t ^ 2 - 1) / t ^ 2 : ℝ) : ℂ) * E t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht_icc : t ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at ht
      have ht_ne : t ≠ 0 := (lt_of_lt_of_le ha_pos ht_icc.1).ne'
      have ht1_ne : t + 1 ≠ 0 := by linarith [lt_of_lt_of_le ha_pos ht_icc.1]
      dsimp only [F', g, E]
      have halg : (t * (t - 1) / (t + 1)) * (sgn * (lam₀ * Real.exp u) * (t ^ 2 - 1) / t ^ 2) =
          sgn * (lam₀ * Real.exp u) * (t - 1) ^ 2 / t := by
        field_simp [ht_ne, ht1_ne]; ring
      calc W_t t * (Complex.I * ((sgn * (lam₀ * Real.exp u) * (t - 1) ^ 2 / t : ℝ) : ℂ)) * E t
          = W_t t * (Complex.I * ((((t * (t - 1) / (t + 1)) *
              (sgn * (lam₀ * Real.exp u) * (t ^ 2 - 1) / t ^ 2) : ℝ) : ℂ))) * E t := by rw [halg]
        _ = W_t t * ((t * (t - 1) / (t + 1) : ℝ) : ℂ) *
              (Complex.I * ((sgn * (lam₀ * Real.exp u) * (t ^ 2 - 1) / t ^ 2 : ℝ) : ℂ) * E t) := by
            push_cast; ring
    rw [hmatch, hparts, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [scsTOp, g, E]; ring
  rw [← hibp]; exact hdiff_int

/-- Exact `k`-th `u`-derivative of `scsG0 W_t sgn (lam₀ * exp u)` by induction on `k`. -/
theorem scsG0_iteratedDeriv_u (k : ℕ) {W_t : ℝ → ℂ} (hW : ContDiff ℝ ∞ W_t)
    (hsupp : ∀ t ∉ Set.Icc (1 / 96 : ℝ) 96, W_t t = 0) (sgn lam₀ u : ℝ) :
    iteratedDeriv k (fun w : ℝ => scsG0 W_t sgn (lam₀ * Real.exp w)) u =
      scsG0 (scsTOp^[k] W_t) sgn (lam₀ * Real.exp u) := by
  induction k generalizing W_t u with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hd : deriv (fun w : ℝ => scsG0 W_t sgn (lam₀ * Real.exp w)) =
        fun w : ℝ => scsG0 (scsTOp W_t) sgn (lam₀ * Real.exp w) :=
      funext fun w => (scsG0_hasDerivAt_u hW hsupp sgn lam₀ w).deriv
    rw [hd]
    have ⟨hW', hs'⟩ := scsTOp_smooth_and_supp hW hsupp
    exact ih hW' hs' u

/-- `ContDiff ℝ ∞` in `u` for `scsG0 W_t sgn (lam₀ * exp u)`. -/
theorem scsG0_contDiff_u {W_t : ℝ → ℂ} (hW : ContDiff ℝ ∞ W_t)
    (hsupp : ∀ t ∉ Set.Icc (1 / 96 : ℝ) 96, W_t t = 0) (sgn lam₀ : ℝ) :
    ContDiff ℝ ∞ (fun w : ℝ => scsG0 W_t sgn (lam₀ * Real.exp w)) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing W_t with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun u =>
      (scsG0_hasDerivAt_u hW hsupp sgn lam₀ u).continuousAt
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun u => (scsG0_hasDerivAt_u hW hsupp sgn lam₀ u).differentiableAt, by simp, ?_⟩
    have hd : deriv (fun w : ℝ => scsG0 W_t sgn (lam₀ * Real.exp w)) =
        fun w : ℝ => scsG0 (scsTOp W_t) sgn (lam₀ * Real.exp w) :=
      funext fun w => (scsG0_hasDerivAt_u hW hsupp sgn lam₀ w).deriv
    rw [hd]
    have ⟨hW', hs'⟩ := scsTOp_smooth_and_supp hW hsupp
    exact ih hW' hs'

/-- `vdc_second_deriv` in `t` for `scsG0`: saves `lam ^ (-1/2)`! -/
theorem scsG0_norm_le {W_t : ℝ → ℂ} {sgn lam M₀ M₁ : ℝ}
    (hsgn : |sgn| = 1) (hlam : 0 < lam) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hW : ContDiff ℝ 1 W_t)
    (h0 : ∀ t ∈ Set.Icc (1 / 100 : ℝ) 100, ‖W_t t‖ ≤ M₀)
    (h1 : ∀ t ∈ Set.Icc (1 / 100 : ℝ) 100, ‖deriv W_t t‖ ≤ M₁) :
    ‖scsG0 W_t sgn lam‖ ≤ (8000 / Real.sqrt lam) * (M₀ + 100 * M₁) := by
  unfold scsG0
  let φ : ℝ → ℝ := fun t => sgn * lam * (t - 1) ^ 2 / t
  let φ_ext : ℝ → ℝ := fun t => scsBumpPos (1 / 200) 200 t * (sgn * lam * (t - 1) ^ 2 / t)
  have hφ_ext_sm : ContDiff ℝ ∞ φ_ext := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : (1 / 500 : ℝ) < t
    · have h1 : ContDiffAt ℝ ∞ (fun u : ℝ => sgn * lam * (u - 1) ^ 2 / u) t :=
        (contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).pow 2)).div contDiffAt_id (by linarith)
      exact (scsBumpPos_contDiff (1 / 200) 200).contDiffAt.mul h1
    · have hev : φ_ext =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (by linarith : t < 1 / 400)] with u hu
        dsimp only [φ_ext]
        rw [scsBumpPos_eq_zero_of_not_mem (by norm_num) (by norm_num)
          (fun h => not_lt.mpr h.1 (show u < (1 / 200 : ℝ) / 2 by linarith [Set.mem_Iio.mp hu])), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hφ_eq_nhds : ∀ t ∈ Set.Icc (1 / 100 : ℝ) 100, φ_ext =ᶠ[𝓝 t] φ := fun t ht => by
    filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : (1 / 200 : ℝ) < t)
      (by linarith [ht.2] : t < 200)] with u hu
    dsimp only [φ_ext, φ]
    rw [scsBumpPos_eq_one (by norm_num) (by norm_num) hu.1.le hu.2.le, one_mul]
  have hint_eq : (∫ t in (1 / 100 : ℝ)..(100 : ℝ), W_t t * Complex.exp (Complex.I * ((φ t : ℝ) : ℂ))) =
      ∫ t in (1 / 100 : ℝ)..(100 : ℝ), W_t t * Complex.exp (Complex.I * ((φ_ext t : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht_icc : t ∈ Set.Icc (1 / 100 : ℝ) 100 := by rwa [Set.uIcc_of_le (by norm_num)] at ht
    rw [(hφ_eq_nhds t ht_icc).eq_of_nhds]
  rw [hint_eq]
  have hφ''_val : ∀ t ∈ Set.Icc (1 / 100 : ℝ) 100, deriv (deriv φ_ext) t = 2 * sgn * lam / t ^ 3 := fun t ht => by
    have ht_ne : t ≠ 0 := by linarith [ht.1]
    have h1 : deriv φ_ext =ᶠ[𝓝 t] fun u => sgn * lam * (u ^ 2 - 1) / u ^ 2 := by
      have hopen : Set.Ioo (1 / 200 : ℝ) 200 ∈ 𝓝 t :=
        Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
      filter_upwards [hopen] with u hu
      have hev_u : φ_ext =ᶠ[𝓝 u] φ := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
        dsimp only [φ_ext, φ]
        rw [scsBumpPos_eq_one (by norm_num) (by norm_num) hv.1.le hv.2.le, one_mul]
      rw [hev_u.deriv_eq]
      have hu_ne : u ≠ 0 := by linarith [hu.1]
      have hnum : HasDerivAt (fun v : ℝ => sgn * lam * (v - 1) ^ 2) (sgn * lam * (2 * (u - 1) * 1)) u := by
        have h := (((hasDerivAt_id' u).sub_const 1).mul ((hasDerivAt_id' u).sub_const 1)).const_mul (sgn * lam)
        convert h using 1
        · funext v; dsimp only [Pi.mul_apply]; ring
        · ring
      have hd : HasDerivAt φ ((sgn * lam * (2 * (u - 1) * 1) * u - sgn * lam * (u - 1) ^ 2 * 1) / u ^ 2) u :=
        hnum.div (hasDerivAt_id' u) hu_ne
      rw [hd.deriv]; field_simp [hu_ne]; ring
    rw [h1.deriv_eq]
    have hnum : HasDerivAt (fun u : ℝ => sgn * lam * (u ^ 2 - 1)) (sgn * lam * (2 * t * 1)) t := by
      have h := ((hasDerivAt_pow 2 t).sub_const 1).const_mul (sgn * lam)
      convert h using 1; simp [pow_one]
    have hden : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t * 1) t := by
      convert hasDerivAt_pow 2 t using 1; simp [pow_one]
    have hd2 : HasDerivAt (fun u : ℝ => sgn * lam * (u ^ 2 - 1) / u ^ 2)
        ((sgn * lam * (2 * t * 1) * t ^ 2 - sgn * lam * (t ^ 2 - 1) * (2 * t * 1)) / (t ^ 2) ^ 2) t :=
      hnum.div hden (pow_ne_zero 2 ht_ne)
    rw [hd2.deriv]; field_simp [ht_ne]; ring
  have hc_pos : 0 < 2 * lam / (100 : ℝ) ^ 3 := by positivity
  have hφ''_sign : (∀ t ∈ Set.Icc (1 / 100 : ℝ) 100, 2 * lam / 100 ^ 3 ≤ deriv (deriv φ_ext) t) ∨
      (∀ t ∈ Set.Icc (1 / 100 : ℝ) 100, 2 * lam / 100 ^ 3 ≤ -(deriv (deriv φ_ext) t)) := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hsgn with rfl | rfl
    · left; intro t ht
      rw [hφ''_val t ht, mul_one]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith [ht.1]) 3)
        (pow_le_pow_left₀ (by linarith [ht.1]) ht.2 3)
    · right; intro t ht
      rw [hφ''_val t ht, show -(2 * (-1) * lam / t ^ 3) = 2 * lam / t ^ 3 by ring]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith [ht.1]) 3)
        (pow_le_pow_left₀ (by linarith [ht.1]) ht.2 3)
  have hvdc := vdc_second_deriv (by norm_num : (1 / 100 : ℝ) ≤ 100) hc_pos hM₀ hM₁
    hW (hφ_ext_sm.of_le (WithTop.coe_le_coe.mpr le_top)) h0 h1 hφ''_sign
  refine hvdc.trans ?_
  have hsqrt : 8 / Real.sqrt (2 * lam / 100 ^ 3) ≤ 8000 / Real.sqrt lam := by
    have h1 : Real.sqrt (2 * lam / 100 ^ 3) = Real.sqrt (2 / 100 ^ 3) * Real.sqrt lam := by
      rw [show 2 * lam / 100 ^ 3 = (2 / 100 ^ 3) * lam by ring, Real.sqrt_mul (by norm_num)]
    rw [h1, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hlam)]
    have hsq : (1 / 1000 : ℝ) ≤ Real.sqrt (2 / 100 ^ 3) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 1000)]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [Real.sqrt_pos.mpr hlam]
  have hdiff : (100 - 1 / 100 : ℝ) * M₁ ≤ 100 * M₁ := by nlinarith
  exact mul_le_mul hsqrt (by linarith) (by positivity) (by positivity)

set_option maxHeartbeats 800000 in
/-- Derivative bounds for `scsTOp^[k] W_t` when `W_t(t) = scsBumpPos (T₀/8) (8 T₀) t * exp(I γ log(t/T₀)) * t⁻¹`
and `T₀ ∈ [1/6, 6]`. -/
theorem scsTOp_iter_standard_bounds (k : ℕ) :
    ∃ C_k : ℝ, 0 < C_k ∧ ∀ {T₀ : ℝ}, (1 / 6 : ℝ) ≤ T₀ → T₀ ≤ 6 → ∀ γ : ℝ,
      let W_t : ℝ → ℂ := fun t =>
        ((scsBumpPos (T₀ / 8) (8 * T₀) t : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((γ * Real.log (t / T₀) : ℝ) : ℂ)) * ((t : ℂ)⁻¹)
      ContDiff ℝ ∞ W_t ∧
      (∀ t ∉ Set.Icc (1 / 96 : ℝ) 96, W_t t = 0) ∧
      (∀ t ∈ Set.Icc (1 / 100 : ℝ) 100, ‖scsTOp^[k] W_t t‖ ≤ C_k * (1 + |γ|) ^ k) ∧
      (∀ t ∈ Set.Icc (1 / 100 : ℝ) 100, ‖deriv (scsTOp^[k] W_t) t‖ ≤ C_k * (1 + |γ|) ^ (k + 1)) := by
  have hgen : ∀ k r : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {T₀ : ℝ}, (1 / 6 : ℝ) ≤ T₀ → T₀ ≤ 6 → ∀ γ : ℝ,
      let W_t : ℝ → ℂ := fun t =>
        ((scsBumpPos (T₀ / 8) (8 * T₀) t : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((γ * Real.log (t / T₀) : ℝ) : ℂ)) * ((t : ℂ)⁻¹)
      ContDiff ℝ ∞ (scsTOp^[k] W_t) ∧
      (∀ t ∉ Set.Icc (1 / 96 : ℝ) 96, (scsTOp^[k] W_t) t = 0) ∧
      (∀ t ∈ Set.Icc (1 / 100 : ℝ) 100, ‖iteratedDeriv r (scsTOp^[k] W_t) t‖ ≤ C * (1 + |γ|) ^ (k + r)) := by
    intro k
    induction k with
    | zero =>
      intro r
      choose Cb hCb_pos hCb using scsBumpPos_iteratedDeriv_bound
      let Cmax : ℝ := ∑ j ∈ Finset.range (r + 1), (Cb j * 48 ^ j + 1)
      have hCmax_pos : 0 < Cmax := Finset.sum_pos (fun j _ => by have := hCb_pos j; positivity) ⟨0, Finset.mem_range.mpr (by omega)⟩
      have hinv_deriv : ∀ j : ℕ, ∀ t : ℝ, (1 / 100 : ℝ) ≤ t →
          ‖iteratedDeriv j (fun u : ℝ => ((u : ℂ)⁻¹)) t‖ ≤ (j.factorial : ℝ) * 100 ^ (j + 1) := fun j t ht => by
        have hform : ∀ m : ℕ, ∀ u : ℝ, 0 < u →
            iteratedDeriv m (fun x : ℝ => ((x : ℂ)⁻¹)) u = (-1 : ℂ) ^ m * (m.factorial : ℂ) * ((u : ℂ) ^ (m + 1))⁻¹ := by
          intro m
          induction m with
          | zero => intro u _; simp
          | succ m ihm =>
            intro u hu
            rw [iteratedDeriv_succ]
            have hev : iteratedDeriv m (fun x : ℝ => ((x : ℂ)⁻¹)) =ᶠ[𝓝 u]
                fun x : ℝ => (-1 : ℂ) ^ m * (m.factorial : ℂ) * ((x : ℂ) ^ (m + 1))⁻¹ := by
              filter_upwards [Ioi_mem_nhds hu] with x hx; exact ihm x hx
            rw [hev.deriv_eq]
            have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
            have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (m + 1)) (((m + 1 : ℕ) : ℂ) * (u : ℂ) ^ m) u := by
              simpa only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast, Nat.add_sub_cancel] using
                (hasDerivAt_pow (m + 1) u).ofReal_comp
            have hp : HasDerivAt (fun x : ℝ => ((x : ℂ) ^ (m + 1))⁻¹)
                (-(((m + 1 : ℕ) : ℂ) * ((u : ℂ) ^ (m + 2))⁻¹)) u := by
              have h2 := h1.inv (pow_ne_zero (m + 1) hu_ne)
              have hv : -(((m + 1 : ℕ) : ℂ) * (u : ℂ) ^ m) / ((u : ℂ) ^ (m + 1)) ^ 2 =
                  -(((m + 1 : ℕ) : ℂ) * ((u : ℂ) ^ (m + 2))⁻¹) := by field_simp [hu_ne]; ring
              rwa [hv] at h2
            rw [(hp.const_mul ((-1 : ℂ) ^ m * (m.factorial : ℂ))).deriv]
            rw [Nat.factorial_succ, pow_succ]; push_cast; ring
        rw [hform j t (by linarith), norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_natCast, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have h1 : (t ^ (j + 1))⁻¹ ≤ (100 : ℝ) ^ (j + 1) := by
          rw [inv_le_iff_one_le_mul₀ (pow_pos (by linarith) _), ← mul_pow]
          exact one_le_pow₀ (by linarith)
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      let C₀ : ℝ := (4 : ℝ) ^ r * Cmax * ((r.factorial : ℝ) * 100 ^ (r + 1) + 1) * (100 * ((r : ℝ) + 1)) ^ r
      refine ⟨C₀, by positivity, fun {T₀} hT0_lo hT0_hi γ => ?_⟩
      dsimp only [Function.iterate_zero, id_eq]
      have hT0_pos : 0 < T₀ := by linarith
      have hsupp_b : ∀ t ∉ Set.Icc (1 / 96 : ℝ) 96, scsBumpPos (T₀ / 8) (8 * T₀) t = 0 := fun t ht => by
        refine scsBumpPos_eq_zero_of_not_mem (by linarith) (by linarith) fun hmem => ht ?_
        exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hW_sm : ContDiff ℝ ∞ (fun t : ℝ =>
          ((scsBumpPos (T₀ / 8) (8 * T₀) t : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((γ * Real.log (t / T₀) : ℝ) : ℂ)) * ((t : ℂ)⁻¹)) := by
        have h12 := contDiff_mul_exp_I_log (a := 1 / 96) (b := 96) (by norm_num) hT0_pos
          (Complex.ofRealCLM.contDiff.comp (scsBumpPos_contDiff (T₀ / 8) (8 * T₀)))
          (fun t ht => by show ((scsBumpPos (T₀ / 8) (8 * T₀) t : ℝ) : ℂ) = 0; rw [hsupp_b t ht, Complex.ofReal_zero]) γ
        rw [contDiff_iff_contDiffAt]
        intro t
        by_cases ht : (1 / 200 : ℝ) < t
        · exact h12.contDiffAt.mul ((Complex.ofRealCLM.contDiff.contDiffAt (x := t)).inv
            (show (Complex.ofRealCLM t) ≠ 0 from by
              simp only [Complex.ofRealCLM_apply]; exact Complex.ofReal_ne_zero.mpr (by linarith)))
        · have hev : (fun u : ℝ => ((scsBumpPos (T₀ / 8) (8 * T₀) u : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((γ * Real.log (u / T₀) : ℝ) : ℂ)) * ((u : ℂ)⁻¹)) =ᶠ[𝓝 t] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds (by linarith : t < 1 / 96)] with u hu
            rw [hsupp_b u (fun h => not_lt.mpr h.1 hu), Complex.ofReal_zero, zero_mul, zero_mul]
          exact contDiffAt_const.congr_of_eventuallyEq hev
      refine ⟨hW_sm, fun t ht => by rw [hsupp_b t ht, Complex.ofReal_zero, zero_mul, zero_mul], fun t ht => ?_⟩
      let f1 : ℝ → ℂ := fun u => ((scsBumpPos (T₀ / 8) (8 * T₀) u : ℝ) : ℂ)
      let f2 : ℝ → ℂ := fun u => Complex.exp (Complex.I * ((γ * Real.log (u / T₀) : ℝ) : ℂ))
      let f3 : ℝ → ℂ := fun u => ((u : ℂ)⁻¹)
      have ht_pos : 0 < t := by linarith [ht.1]
      have hf1 : ContDiffAt ℝ r f1 t := (Complex.ofRealCLM.contDiff.comp (scsBumpPos_contDiff _ _)).contDiffAt.of_le
        (WithTop.coe_le_coe.mpr le_top)
      have hf2 : ContDiffAt ℝ r f2 t := ((contDiffOn_exp_I_log γ hT0_pos).contDiffAt (Ioi_mem_nhds ht_pos)).of_le
        (WithTop.coe_le_coe.mpr le_top)
      have hf3 : ContDiffAt ℝ r f3 t := ((Complex.ofRealCLM.contDiff.contDiffAt (x := t)).inv
        (Complex.ofReal_ne_zero.mpr ht_pos.ne')).of_le (WithTop.coe_le_coe.mpr le_top)
      have hleib1 := iteratedDeriv_mul (n := r) (x := t) (hf1.mul hf2) hf3
      rw [show (fun u => f1 u * f2 u * f3 u) = (fun x => f1 x * f2 x) * f3 from rfl, hleib1]
      have h12_bd : ∀ m ≤ r, ‖iteratedDeriv m (fun x => f1 x * f2 x) t‖ ≤
          (2 : ℝ) ^ m * Cmax * (100 * ((r : ℝ) + 1)) ^ m * (1 + |γ|) ^ m := fun m hm => by
        rw [show iteratedDeriv m (fun x => f1 x * f2 x) t = iteratedDeriv m (f1 * f2) t from rfl,
          iteratedDeriv_mul (n := m) (x := t) (hf1.of_le (by exact_mod_cast hm)) (hf2.of_le (by exact_mod_cast hm))]
        calc ‖∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * iteratedDeriv j f1 t * iteratedDeriv (m - j) f2 t‖
            ≤ ∑ j ∈ Finset.range (m + 1), ‖(m.choose j : ℂ) * iteratedDeriv j f1 t * iteratedDeriv (m - j) f2 t‖ :=
              norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (Cmax * (100 * ((r : ℝ) + 1)) ^ m * (1 + |γ|) ^ m) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hjr : j ≤ r := hjm.trans hm
              rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              have hb1 : ‖iteratedDeriv j f1 t‖ ≤ Cmax := by
                dsimp only [f1]
                rw [iteratedDeriv_ofReal_smooth j (scsBumpPos_contDiff _ _), Complex.norm_real, Real.norm_eq_abs]
                have h1 := hCb j (by linarith : 0 < T₀ / 8) (by linarith : T₀ / 8 ≤ 8 * T₀) t
                have hinv : (1 / (T₀ / 8)) ^ j ≤ (48 : ℝ) ^ j :=
                  pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ (by linarith)]; linarith) j
                have hmem : j ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
                have hsum := Finset.single_le_sum (f := fun i => Cb i * 48 ^ i + 1)
                  (fun i _ => by have := hCb_pos i; positivity) hmem
                exact h1.trans ((mul_le_mul_of_nonneg_left hinv (hCb_pos j).le).trans (by linarith))
              have hb2 : ‖iteratedDeriv (m - j) f2 t‖ ≤ (100 * ((r : ℝ) + 1)) ^ m * (1 + |γ|) ^ m := by
                have h1 := norm_iteratedDeriv_exp_I_log_le (m - j) γ hT0_pos ht_pos
                have h1t : (1 / t) ^ (m - j) ≤ (100 : ℝ) ^ (m - j) :=
                  pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ ht_pos]; linarith [ht.1]) _
                have hbase : |γ| + ((m - j : ℕ) : ℝ) ≤ ((r : ℝ) + 1) * (1 + |γ|) := by
                  have hle : ((m - j : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.sub_le m j).trans hm
                  nlinarith [abs_nonneg γ]
                have hpow1 : (|γ| + ((m - j : ℕ) : ℝ)) ^ (m - j) ≤ (((r : ℝ) + 1) * (1 + |γ|)) ^ (m - j) :=
                  pow_le_pow_left₀ (by positivity) hbase _
                have hpow_mono : (100 * (((r : ℝ) + 1) * (1 + |γ|))) ^ (m - j) ≤ (100 * (((r : ℝ) + 1) * (1 + |γ|))) ^ m :=
                  pow_le_pow_right₀ (by nlinarith [abs_nonneg γ]) (Nat.sub_le m j)
                calc ‖iteratedDeriv (m - j) f2 t‖
                    ≤ (|γ| + ((m - j : ℕ) : ℝ)) ^ (m - j) * (1 / t) ^ (m - j) := h1
                  _ ≤ (((r : ℝ) + 1) * (1 + |γ|)) ^ (m - j) * (100 : ℝ) ^ (m - j) :=
                      mul_le_mul hpow1 h1t (by positivity) (by positivity)
                  _ = (100 * (((r : ℝ) + 1) * (1 + |γ|))) ^ (m - j) := by rw [← mul_pow]; congr 1; ring
                  _ ≤ (100 * (((r : ℝ) + 1) * (1 + |γ|))) ^ m := hpow_mono
                  _ = (100 * ((r : ℝ) + 1)) ^ m * (1 + |γ|) ^ m := by rw [← mul_assoc, mul_pow]
              exact (mul_le_mul hb1 hb2 (norm_nonneg _) hCmax_pos.le).trans_eq (by ring)
          _ = (2 : ℝ) ^ m * (Cmax * (100 * ((r : ℝ) + 1)) ^ m * (1 + |γ|) ^ m) := by
              rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose m
          _ = (2 : ℝ) ^ m * Cmax * (100 * ((r : ℝ) + 1)) ^ m * (1 + |γ|) ^ m := by ring
      calc ‖∑ m ∈ Finset.range (r + 1), (r.choose m : ℂ) * iteratedDeriv m (fun x => f1 x * f2 x) t * iteratedDeriv (r - m) f3 t‖
          ≤ ∑ m ∈ Finset.range (r + 1), ‖(r.choose m : ℂ) * iteratedDeriv m (fun x => f1 x * f2 x) t * iteratedDeriv (r - m) f3 t‖ :=
            norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range (r + 1), (r.choose m : ℝ) *
              ((2 : ℝ) ^ r * Cmax * ((r.factorial : ℝ) * 100 ^ (r + 1) + 1) * (100 * ((r : ℝ) + 1)) ^ r * (1 + |γ|) ^ r) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hb12 : ‖iteratedDeriv m (f1 * f2) t‖ ≤ (2 : ℝ) ^ r * Cmax * (100 * ((r : ℝ) + 1)) ^ r * (1 + |γ|) ^ r :=
              (h12_bd m hmr).trans (by
                have h2m : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hmr
                have h100 : (100 * ((r : ℝ) + 1)) ^ m ≤ (100 * ((r : ℝ) + 1)) ^ r := pow_le_pow_right₀ (by linarith) hmr
                have hg : (1 + |γ|) ^ m ≤ (1 + |γ|) ^ r := pow_le_pow_right₀ (by linarith [abs_nonneg γ]) hmr
                gcongr)
            have hb3 : ‖iteratedDeriv (r - m) f3 t‖ ≤ (r.factorial : ℝ) * 100 ^ (r + 1) + 1 := by
              have h1 := hinv_deriv (r - m) t ht.1
              have hfac : ((r - m).factorial : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_le (Nat.sub_le r m)
              have h100 : (100 : ℝ) ^ (r - m + 1) ≤ (100 : ℝ) ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
              have hmul := mul_le_mul hfac h100 (by positivity) (Nat.cast_nonneg _)
              linarith
            exact (mul_le_mul hb12 hb3 (norm_nonneg _) (by positivity)).trans_eq (by ring)
        _ = (2 : ℝ) ^ r * ((2 : ℝ) ^ r * Cmax * ((r.factorial : ℝ) * 100 ^ (r + 1) + 1) *
              (100 * ((r : ℝ) + 1)) ^ r * (1 + |γ|) ^ r) := by
            rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose r
        _ = C₀ * (1 + |γ|) ^ (0 + r) := by
            dsimp only [C₀]; rw [zero_add]
            have h4 : (4 : ℝ) ^ r = (2 : ℝ) ^ r * (2 : ℝ) ^ r := by rw [← mul_pow]; norm_num
            rw [h4]; ring
    | succ k ih =>
      intro r
      choose Ck hCk_pos hCk using ih
      let q_rat : ℝ → ℂ := fun t => ((t * (t - 1) / (t + 1) : ℝ) : ℂ)
      -- Smooth global extension `q_ext` agreeing with `q_rat` on `[1/100, 100]`:
      let q_ext : ℝ → ℂ := fun t => ((scsBumpPos (1 / 200) 200 t : ℝ) : ℂ) * q_rat t
      have hq_ext_sm : ContDiff ℝ ∞ q_ext := by
        rw [contDiff_iff_contDiffAt]; intro t
        by_cases ht : (1 / 500 : ℝ) < t
        · have hrat : ContDiffAt ℝ ∞ q_rat t := Complex.ofRealCLM.contDiff.contDiffAt.comp t
            ((contDiffAt_id.mul (contDiffAt_id.sub contDiffAt_const)).div
              (contDiffAt_id.add contDiffAt_const) (by linarith))
          exact (Complex.ofRealCLM.contDiff.comp (scsBumpPos_contDiff _ _)).contDiffAt.mul hrat
        · have hev : q_ext =ᶠ[𝓝 t] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds (by linarith : t < 1 / 400)] with u hu
            dsimp only [q_ext]
            rw [scsBumpPos_eq_zero_of_not_mem (by norm_num) (by norm_num)
              (fun h => not_lt.mpr h.1 (show u < (1 / 200 : ℝ) / 2 by linarith [Set.mem_Iio.mp hu])),
              Complex.ofReal_zero, zero_mul]
          exact contDiffAt_const.congr_of_eventuallyEq hev
      have hq_eq_nhds : ∀ t ∈ Set.Icc (1 / 100 : ℝ) 100, q_ext =ᶠ[𝓝 t] q_rat := fun t ht => by
        filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : (1 / 200 : ℝ) < t) (by linarith [ht.2] : t < 200)] with u hu
        dsimp only [q_ext]; rw [scsBumpPos_eq_one (by norm_num) (by norm_num) hu.1.le hu.2.le, Complex.ofReal_one, one_mul]
      have hq_bd : ∀ j : ℕ, ∃ Mq : ℝ, 0 < Mq ∧ ∀ t ∈ Set.Icc (1 / 100 : ℝ) 100, ‖iteratedDeriv j q_ext t‖ ≤ Mq := fun j => by
        have hc : Continuous (fun t => ‖iteratedDeriv j q_ext t‖) :=
          (hq_ext_sm.continuous_iteratedDeriv j (WithTop.coe_le_coe.mpr le_top)).norm
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 / 100 : ℝ)) (b := 100)).exists_bound_of_continuousOn hc.continuousOn
        refine ⟨max M 1 + 1, by positivity, fun t ht => ?_⟩
        have h1 := hM t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (by linarith [le_max_left M 1])
      choose Mq hMq_pos hMq using hq_bd
      let Mq_max : ℝ := ∑ j ∈ Finset.range (r + 2), (Mq j + 1)
      let Ck_max : ℝ := ∑ j ∈ Finset.range (r + 2), (Ck j + 1)
      have hMq_max_pos : 0 < Mq_max := Finset.sum_pos (fun j _ => by have := hMq_pos j; positivity) ⟨0, Finset.mem_range.mpr (by omega)⟩
      have hCk_max_pos : 0 < Ck_max := Finset.sum_pos (fun j _ => by have := hCk_pos j; positivity) ⟨0, Finset.mem_range.mpr (by omega)⟩
      refine ⟨(2 : ℝ) ^ (r + 1) * Ck_max * Mq_max, by positivity, fun {T₀} hT0_lo hT0_hi γ => ?_⟩
      intro W_t
      have h0 := hCk 0 hT0_lo hT0_hi γ
      have ⟨hsm_next, hsupp_next⟩ := scsTOp_smooth_and_supp h0.1 h0.2.1
      rw [Function.iterate_succ_apply']
      refine ⟨hsm_next, hsupp_next, fun t ht => ?_⟩
      have hneg_eq : iteratedDeriv r (scsTOp (scsTOp^[k] W_t)) t =
          - iteratedDeriv (r + 1) ((scsTOp^[k] W_t) * q_ext) t := by
        have hev : (fun τ => (scsTOp^[k] W_t) τ * q_rat τ) = (scsTOp^[k] W_t) * q_ext := by
          funext τ; dsimp only [Pi.mul_apply, q_ext]
          by_cases hτ : τ ∈ Set.Icc (1 / 96 : ℝ) 96
          · rw [scsBumpPos_eq_one (by norm_num) (by norm_num) (by linarith [hτ.1]) (by linarith [hτ.2]),
              Complex.ofReal_one, one_mul]
          · rw [h0.2.1 τ hτ, zero_mul, zero_mul]
        have hfn : scsTOp (scsTOp^[k] W_t) = -(deriv ((scsTOp^[k] W_t) * q_ext)) := by
          funext x; change -deriv (fun τ => (scsTOp^[k] W_t) τ * q_rat τ) x = -deriv ((scsTOp^[k] W_t) * q_ext) x
          rw [hev]
        rw [hfn, iteratedDeriv_neg, ← iteratedDeriv_succ']
      rw [hneg_eq, norm_neg]
      have hg_at : ContDiffAt ℝ (r + 1) (scsTOp^[k] W_t) t := h0.1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      have hq_at : ContDiffAt ℝ (r + 1) q_ext t := hq_ext_sm.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      rw [iteratedDeriv_mul (n := r + 1) (x := t) hg_at hq_at]
      calc ‖∑ j ∈ Finset.range (r + 1 + 1), ((r + 1).choose j : ℂ) *
              iteratedDeriv j (scsTOp^[k] W_t) t * iteratedDeriv (r + 1 - j) q_ext t‖
          ≤ ∑ j ∈ Finset.range (r + 1 + 1), ‖((r + 1).choose j : ℂ) *
              iteratedDeriv j (scsTOp^[k] W_t) t * iteratedDeriv (r + 1 - j) q_ext t‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (r + 1 + 1), ((r + 1).choose j : ℝ) * (Ck_max * Mq_max * (1 + |γ|) ^ (k + 1 + r)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjr : j ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hb1 : ‖iteratedDeriv j (scsTOp^[k] W_t) t‖ ≤ Ck_max * (1 + |γ|) ^ (k + 1 + r) := by
              have h1 := (hCk j hT0_lo hT0_hi γ).2.2 t ht
              have hcle : Ck j ≤ Ck_max := by
                have := Finset.single_le_sum (f := fun i => Ck i + 1) (fun i _ => by have := hCk_pos i; positivity) hj
                linarith
              have hpow : (1 + |γ|) ^ (k + j) ≤ (1 + |γ|) ^ (k + 1 + r) :=
                pow_le_pow_right₀ (by linarith [abs_nonneg γ]) (by omega)
              exact h1.trans (mul_le_mul hcle hpow (by positivity) hCk_max_pos.le)
            have hb2 : ‖iteratedDeriv (r + 1 - j) q_ext t‖ ≤ Mq_max := by
              have hmem : r + 1 - j ∈ Finset.range (r + 2) := Finset.mem_range.mpr (by omega)
              have hle := Finset.single_le_sum (f := fun i => Mq i + 1) (fun i _ => by have := hMq_pos i; positivity) hmem
              exact (hMq (r + 1 - j) t ht).trans (by linarith)
            exact (mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
        _ = (2 : ℝ) ^ (r + 1) * (Ck_max * Mq_max * (1 + |γ|) ^ (k + 1 + r)) := by
            rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose (r + 1)
        _ = (2 : ℝ) ^ (r + 1) * Ck_max * Mq_max * (1 + |γ|) ^ (k + 1 + r) := by ring
  obtain ⟨C0, hC0_pos, hC0⟩ := hgen k 0
  obtain ⟨C1, hC1_pos, hC1⟩ := hgen k 1
  obtain ⟨_, _, hW0⟩ := hgen 0 0
  refine ⟨max C0 C1, by positivity, fun {T₀} hlo hhi γ => ?_⟩
  have h0 := hC0 hlo hhi γ
  have h1 := hC1 hlo hhi γ
  have hbase := hW0 hlo hhi γ
  refine ⟨hbase.1, hbase.2.1, fun t ht => ?_, fun t ht => ?_⟩
  · have h := h0.2.2 t ht
    rw [iteratedDeriv_zero, add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left C0 C1) (by positivity))
  · have h := h1.2.2 t ht
    rw [iteratedDeriv_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right C0 C1) (by positivity))

/-! ### 2. 1-Step `v'`-IBP Identity with Uniform `TV(scsCutP P) ≤ 1` Bound -/

/-- Total variation bound for the monotone decreasing smooth cutoff `v ↦ scsCutP P (A * v / Z₀)`. -/
theorem integral_abs_deriv_scsCutP_le_one {A Z₀ P a b : ℝ} (hA : 0 < A) (hZ₀ : 0 < Z₀) (hP : 0 < P)
    (_hab : a ≤ b) :
    (∫ v in a..b, |deriv (fun w : ℝ => scsCutP P (A * w / Z₀)) v|) ≤ 1 := by
  let g : ℝ → ℝ := fun w => scsCutP P (A * w / Z₀)
  have hg_sm : ContDiff ℝ ∞ g := (scsCutP_contDiff P).comp (by fun_prop)
  have hg_anti : Antitone g := fun x y hxy => by
    dsimp only [g]; unfold scsCutP
    have h1 : P * (A * x / Z₀ - 1) + 1 ≤ P * (A * y / Z₀ - 1) + 1 := by
      have : A * x / Z₀ ≤ A * y / Z₀ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hA.le) hZ₀.le
      nlinarith
    linarith [Real.smoothTransition.monotone h1]
  have hderiv_nonpos : ∀ v : ℝ, deriv g v ≤ 0 := fun v => by
    have hd := ((hg_sm.differentiable (by simp)).differentiableAt (x := v)).hasDerivAt
    have hlim : Tendsto (fun t : ℝ => (g (v + t) - g v) / t) (𝓝[>] 0) (𝓝 (deriv g v)) := by
      have h1 := hd.tendsto_slope_zero_right
      simpa [smul_eq_mul, div_eq_inv_mul] using h1
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hle : g (v + t) ≤ g v := hg_anti (by linarith [Set.mem_Ioi.mp ht])
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (Set.mem_Ioi.mp ht).le
  have habs_eq : (∫ v in a..b, |deriv g v|) = ∫ v in a..b, -(deriv g v) :=
    intervalIntegral.integral_congr fun v _ => abs_of_nonpos (hderiv_nonpos v)
  have hhd : ∀ v ∈ Set.uIcc a b, DifferentiableAt ℝ g v := fun v _ =>
    (hg_sm.differentiable (by simp)).differentiableAt
  have hci : IntervalIntegrable (deriv g) volume a b :=
    (hg_sm.continuous_deriv (by simp)).intervalIntegrable a b
  rw [habs_eq, intervalIntegral.integral_neg, intervalIntegral.integral_deriv_eq_sub hhd hci]
  dsimp only [g]
  linarith [scsCutP_nonneg P (A * b / Z₀), scsCutP_le_one P (A * a / Z₀)]

/-- The two `v'`-IBP amplitude weights `scsIBPDv` and `scsIBPEv` (independent of `u`!). -/
def scsIBPFv (A B C Z₀ P γ v : ℝ) : ℂ :=
  ((scsBumpPos (B * C / 16) (16 * B * C) v * scsCutP P (A * v / Z₀) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((Real.pi * γ * Real.log (v / (B * C)) : ℝ) : ℂ))

def scsIBPDv (A B C Z₀ P γ sgn c_lam v : ℝ) : ℂ :=
  Complex.I * deriv (fun w : ℝ => scsIBPFv A B C Z₀ P γ w * ((Real.sqrt w / (sgn * c_lam) : ℝ) : ℂ)) v

def scsIBPEv (A B C Z₀ P γ sgn c_lam v : ℝ) : ℂ :=
  Complex.I * scsIBPFv A B C Z₀ P γ v * ((1 / (2 * sgn * c_lam * Real.sqrt v) : ℝ) : ℂ)

set_option maxHeartbeats 800000 in
/-- **1-Step `v'`-IBP Identity**: pulls out `e^(-u)` and splits into `scsIBPDv * scsG0 W_t + scsIBPEv * scsG0 (scsTOp W_t)`. -/
theorem scs_v_ibp_identity {A B C Z₀ P γ sgn c_lam : ℝ} {W_t : ℝ → ℂ}
    (_hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (_hZ₀ : 0 < Z₀) (_hP : 0 < P)
    (hsgn : |sgn| = 1) (hc_lam : 0 < c_lam)
    (hW : ContDiff ℝ ∞ W_t) (hW_supp : ∀ t ∉ Set.Icc (1 / 96 : ℝ) 96, W_t t = 0) (u : ℝ) :
    let a := B * C / 32
    let b := 32 * B * C
    (∫ v in a..b, scsIBPFv A B C Z₀ P γ v * scsG0 W_t sgn (c_lam * Real.sqrt v * Real.exp u) *
        Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v) * Real.exp u : ℝ) : ℂ))) =
      (Real.exp (-u) : ℂ) *
        ∫ v in a..b,
          (scsIBPDv A B C Z₀ P γ sgn c_lam v * scsG0 W_t sgn (c_lam * Real.sqrt v * Real.exp u) +
           scsIBPEv A B C Z₀ P γ sgn c_lam v * scsG0 (scsTOp W_t) sgn (c_lam * Real.sqrt v * Real.exp u)) *
            Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v) * Real.exp u : ℝ) : ℂ)) := by
  intro a b
  have hBC : 0 < B * C := mul_pos hB hC
  have ha_pos : 0 < a := by positivity
  have hab : a ≤ b := by dsimp only [a, b]; nlinarith
  have hsgn_ne : sgn ≠ 0 := by intro h; rw [h, abs_zero] at hsgn; norm_num at hsgn
  have hF_supp : ∀ v ∉ Set.Icc (B * C / 32) (32 * B * C), scsIBPFv A B C Z₀ P γ v = 0 := fun v hv => by
    unfold scsIBPFv
    have h0 : scsBumpPos (B * C / 16) (16 * B * C) v = 0 :=
      scsBumpPos_eq_zero_of_not_mem (by positivity) (by positivity) (by
        intro hmem; apply hv; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
    rw [h0, zero_mul, Complex.ofReal_zero, zero_mul]
  have hF_sm : ContDiff ℝ ∞ (scsIBPFv A B C Z₀ P γ) := by
    have h1 : ContDiff ℝ ∞ (fun v : ℝ => ((scsBumpPos (B * C / 16) (16 * B * C) v * scsCutP P (A * v / Z₀) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((scsBumpPos_contDiff _ _).mul ((scsCutP_contDiff P).comp (by fun_prop)))
    exact contDiff_mul_exp_I_log (a := B * C / 32) (b := 32 * B * C) ha_pos hBC h1
      (fun v hv => by
        show ((scsBumpPos (B * C / 16) (16 * B * C) v * scsCutP P (A * v / Z₀) : ℝ) : ℂ) = 0
        have h0 : scsBumpPos (B * C / 16) (16 * B * C) v = 0 :=
          scsBumpPos_eq_zero_of_not_mem (by positivity) (by positivity) (by
            intro hmem; apply hv; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
        rw [h0, zero_mul, Complex.ofReal_zero]) (Real.pi * γ)
  have hG_sm : ContDiffOn ℝ ∞ (fun v : ℝ => scsG0 W_t sgn (c_lam * Real.sqrt v * Real.exp u)) (Set.Ioi 0) := by
    have heq : Set.EqOn (fun v : ℝ => scsG0 W_t sgn (c_lam * Real.sqrt v * Real.exp u))
        (fun v : ℝ => scsG0 W_t sgn (c_lam * Real.exp (u + (1 / 2) * Real.log v))) (Set.Ioi 0) := fun v hv => by
      refine congrArg (scsG0 W_t sgn) ?_
      rw [Real.exp_add, show Real.exp ((1 / 2) * Real.log v) = Real.sqrt v by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hv]; ring_nf]
      ring
    exact ((scsG0_contDiff_u hW hW_supp sgn c_lam).comp_contDiffOn
      (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.log fun v hv => (Set.mem_Ioi.mp hv).ne')))).congr heq
  have hG_deriv : ∀ v : ℝ, 0 < v →
      HasDerivAt (fun w : ℝ => scsG0 W_t sgn (c_lam * Real.sqrt w * Real.exp u))
        (scsG0 (scsTOp W_t) sgn (c_lam * Real.sqrt v * Real.exp u) * ((1 / (2 * v) : ℝ) : ℂ)) v := fun v hv => by
    have hev : (fun w : ℝ => scsG0 W_t sgn (c_lam * Real.sqrt w * Real.exp u)) =ᶠ[𝓝 v]
        fun w : ℝ => scsG0 W_t sgn (c_lam * Real.exp (u + (1 / 2) * Real.log w)) := by
      filter_upwards [Ioi_mem_nhds hv] with w hw
      refine congrArg (scsG0 W_t sgn) ?_
      rw [Real.exp_add, show Real.exp ((1 / 2) * Real.log w) = Real.sqrt w by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hw]; ring_nf]
      ring
    have h1 := scsG0_hasDerivAt_u hW hW_supp sgn c_lam (u + (1 / 2) * Real.log v)
    have h2 : HasDerivAt (fun w : ℝ => u + (1 / 2) * Real.log w) (1 / (2 * v)) v := by
      have h := ((Real.hasDerivAt_log hv.ne').const_mul (1 / 2 : ℝ)).const_add u
      have hv' : (1 / 2 : ℝ) * v⁻¹ = 1 / (2 * v) := by field_simp [hv.ne']
      rwa [hv'] at h
    have h3 : HasDerivAt (fun w : ℝ => scsG0 W_t sgn (c_lam * Real.sqrt w * Real.exp u))
        ((1 / (2 * v)) • scsG0 (scsTOp W_t) sgn (c_lam * Real.exp (u + (1 / 2) * Real.log v))) v := by
      have hc : HasDerivAt (fun w : ℝ => scsG0 W_t sgn (c_lam * Real.exp (u + (1 / 2) * Real.log w)))
          ((1 / (2 * v)) • scsG0 (scsTOp W_t) sgn (c_lam * Real.exp (u + (1 / 2) * Real.log v))) v := by
        simpa only [Function.comp_def] using h1.scomp v h2
      exact hc.congr_of_eventuallyEq hev
    have heq_val : c_lam * Real.exp (u + (1 / 2) * Real.log v) = c_lam * Real.sqrt v * Real.exp u := by
      rw [Real.exp_add, show Real.exp ((1 / 2) * Real.log v) = Real.sqrt v by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hv]; ring_nf]
      ring
    rw [heq_val] at h3
    simpa [Complex.real_smul, mul_comm] using h3
  let ψ_v : ℝ → ℂ := fun v => scsIBPFv A B C Z₀ P γ v * scsG0 W_t sgn (c_lam * Real.sqrt v * Real.exp u)
  let φ_v : ℝ → ℝ := fun v => scsBumpPos (a / 2) (2 * b) v * (sgn * 2 * (c_lam * Real.sqrt v) * Real.exp u)
  have hψ_sm : ContDiff ℝ ∞ ψ_v := by
    rw [contDiff_iff_contDiffAt]; intro v
    by_cases hv : a / 2 < v
    · exact hF_sm.contDiffAt.mul (hG_sm.contDiffAt (Ioi_mem_nhds (by linarith)))
    · have hev : ψ_v =ᶠ[𝓝 v] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (by linarith : v < a)] with w hw
        dsimp only [ψ_v]; rw [hF_supp w (fun h => not_lt.mpr h.1 hw), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hψ_supp : Function.support ψ_v ⊆ Set.Icc a b := fun v hv => by
    by_contra hnot; exact hv (by dsimp only [ψ_v]; rw [hF_supp v hnot, zero_mul])
  have hφ_sm : ContDiff ℝ ∞ φ_v := by
    rw [contDiff_iff_contDiffAt]; intro v
    by_cases hv : a / 8 < v
    · have hsqrt : ContDiffAt ℝ ∞ Real.sqrt v := contDiffAt_id.sqrt (by dsimp only [id_eq]; linarith)
      exact (scsBumpPos_contDiff _ _).contDiffAt.mul ((contDiffAt_const.mul (contDiffAt_const.mul hsqrt)).mul contDiffAt_const)
    · have hev : φ_v =ᶠ[𝓝 v] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (by linarith : v < a / 4)] with w hw
        dsimp only [φ_v]
        rw [scsBumpPos_eq_zero_of_not_mem (by positivity) (by positivity)
          (fun h => not_lt.mpr h.1 (show w < (a / 2) / 2 by linarith [Set.mem_Iio.mp hw])), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hφ_eq : ∀ v ∈ Set.Icc a b, φ_v =ᶠ[𝓝 v] fun w => sgn * 2 * (c_lam * Real.sqrt w) * Real.exp u := fun v hv => by
    filter_upwards [Ioo_mem_nhds (by linarith [hv.1] : a / 2 < v) (by linarith [hv.2] : v < 2 * b)] with w hw
    dsimp only [φ_v]
    rw [scsBumpPos_eq_one (by positivity) (by positivity) hw.1.le hw.2.le, one_mul]
  have hφ_deriv : ∀ v ∈ Set.Icc a b, deriv φ_v v = sgn * c_lam * Real.exp u / Real.sqrt v := fun v hv => by
    have hv_pos : 0 < v := lt_of_lt_of_le ha_pos hv.1
    rw [(hφ_eq v hv).deriv_eq]
    have h := (((Real.hasDerivAt_sqrt hv_pos.ne').const_mul c_lam).const_mul (sgn * 2)).mul_const (Real.exp u)
    rw [h.deriv]; field_simp [(Real.sqrt_pos.mpr hv_pos).ne']
  have hφ'_ne : ∀ v ∈ Set.Icc a b, deriv φ_v v ≠ 0 := fun v hv => by
    rw [hφ_deriv v hv]
    have hv_pos : 0 < v := lt_of_lt_of_le ha_pos hv.1
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hsgn_ne hc_lam.ne') (Real.exp_pos u).ne') (Real.sqrt_pos.mpr hv_pos).ne'
  have hibp := ibp_compact_1d hab (hψ_sm.of_le (WithTop.coe_le_coe.mpr le_top)) hψ_supp
    (hφ_sm.of_le (WithTop.coe_le_coe.mpr le_top)) hφ'_ne
  have hmatch_l : (∫ v in a..b, scsIBPFv A B C Z₀ P γ v * scsG0 W_t sgn (c_lam * Real.sqrt v * Real.exp u) *
      Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v) * Real.exp u : ℝ) : ℂ))) =
      ∫ v in a..b, ψ_v v * Complex.exp (Complex.I * ((φ_v v : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    have hv_icc : v ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at hv
    rw [(hφ_eq v hv_icc).eq_of_nhds]
  rw [hmatch_l, hibp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v hv => ?_
  have hv_icc : v ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at hv
  have hv_pos : 0 < v := lt_of_lt_of_le ha_pos hv_icc.1
  rw [(hφ_eq v hv_icc).eq_of_nhds]
  have hev_q : (fun w => ψ_v w / ((deriv φ_v w : ℝ) : ℂ)) =ᶠ[𝓝 v]
      fun w => (Real.exp (-u) : ℂ) *
        ((scsIBPFv A B C Z₀ P γ w * ((Real.sqrt w / (sgn * c_lam) : ℝ) : ℂ)) *
         scsG0 W_t sgn (c_lam * Real.sqrt w * Real.exp u)) := by
    have hopen : Set.Ioo (a / 2) (2 * b) ∈ 𝓝 v := Ioo_mem_nhds (by linarith [hv_icc.1]) (by linarith [hv_icc.2])
    filter_upwards [hopen] with w hw
    have hw_pos : 0 < w := by linarith [hw.1]
    have hφ_w : φ_v =ᶠ[𝓝 w] fun y => sgn * 2 * (c_lam * Real.sqrt y) * Real.exp u := by
      filter_upwards [Ioo_mem_nhds hw.1 hw.2] with y hy
      dsimp only [φ_v]; rw [scsBumpPos_eq_one (by positivity) (by positivity) hy.1.le hy.2.le, one_mul]
    have hd_w : deriv φ_v w = sgn * c_lam * Real.exp u / Real.sqrt w := by
      rw [hφ_w.deriv_eq]
      have h := (((Real.hasDerivAt_sqrt hw_pos.ne').const_mul c_lam).const_mul (sgn * 2)).mul_const (Real.exp u)
      rw [h.deriv]; field_simp [(Real.sqrt_pos.mpr hw_pos).ne']
    rw [hd_w]
    dsimp only [ψ_v]
    have hsc : ((sgn * c_lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hsgn_ne hc_lam.ne')
    have heu : ((Real.exp u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
    have hsqw : ((Real.sqrt w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw_pos).ne'
    have hexp_inv : ((Real.exp (-u) : ℝ) : ℂ) = ((Real.exp u : ℝ) : ℂ)⁻¹ := by
      rw [Real.exp_neg, Complex.ofReal_inv]
    rw [hexp_inv]; push_cast; field_simp [hsc, heu, hsqw]
  rw [hev_q.deriv_eq, deriv_const_mul_field]
  have hd1 : DifferentiableAt ℝ (fun w => scsIBPFv A B C Z₀ P γ w * ((Real.sqrt w / (sgn * c_lam) : ℝ) : ℂ)) v :=
    (hF_sm.differentiable (by simp)).differentiableAt.mul
      (Complex.ofRealCLM.differentiableAt.comp v ((Real.hasDerivAt_sqrt hv_pos.ne').differentiableAt.div_const _))
  have hd2 := hG_deriv v hv_pos
  have hdm := deriv_mul hd1 hd2.differentiableAt
  change Complex.I * ((Real.exp (-u) : ℂ) *
      deriv ((fun w => scsIBPFv A B C Z₀ P γ w * ((Real.sqrt w / (sgn * c_lam) : ℝ) : ℂ)) *
        (fun w => scsG0 W_t sgn (c_lam * Real.sqrt w * Real.exp u))) v) * _ = _
  rw [hdm, hd2.deriv]
  dsimp only [scsIBPDv, scsIBPEv]
  have hsq_eq : (Real.sqrt v / (sgn * c_lam)) * (1 / (2 * v)) = 1 / (2 * sgn * c_lam * Real.sqrt v) := by
    have hsq : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv_pos.le
    field_simp [hsgn_ne, hc_lam.ne', hv_pos.ne', (Real.sqrt_pos.mpr hv_pos).ne']; nlinarith
  have hsq_c : ((Real.sqrt v / (sgn * c_lam) : ℝ) : ℂ) * ((1 / (2 * v) : ℝ) : ℂ) =
      ((1 / (2 * sgn * c_lam * Real.sqrt v) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hsq_eq]
  calc Complex.I * ((Real.exp (-u) : ℂ) *
          (deriv (fun w => scsIBPFv A B C Z₀ P γ w * ((Real.sqrt w / (sgn * c_lam) : ℝ) : ℂ)) v *
             scsG0 W_t sgn (c_lam * Real.sqrt v * Real.exp u) +
           scsIBPFv A B C Z₀ P γ v * ((Real.sqrt v / (sgn * c_lam) : ℝ) : ℂ) *
             (scsG0 (scsTOp W_t) sgn (c_lam * Real.sqrt v * Real.exp u) * ((1 / (2 * v) : ℝ) : ℂ)))) *
        Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v) * Real.exp u : ℝ) : ℂ))
      = (Real.exp (-u) : ℂ) *
          ((Complex.I * deriv (fun w => scsIBPFv A B C Z₀ P γ w * ((Real.sqrt w / (sgn * c_lam) : ℝ) : ℂ)) v *
             scsG0 W_t sgn (c_lam * Real.sqrt v * Real.exp u) +
            Complex.I * scsIBPFv A B C Z₀ P γ v *
              (((Real.sqrt v / (sgn * c_lam) : ℝ) : ℂ) * ((1 / (2 * v) : ℝ) : ℂ)) *
              scsG0 (scsTOp W_t) sgn (c_lam * Real.sqrt v * Real.exp u)) *
           Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v) * Real.exp u : ℝ) : ℂ))) := by ring
    _ = _ := by rw [hsq_c]

set_option maxHeartbeats 800000 in
/-- **Universal `L¹(dv)` bounds for `scsIBPDv` and `scsIBPEv`** (completely independent of `P`!). -/
theorem scs_v_ibp_L1_bounds :
    ∃ C_v : ℝ, 0 < C_v ∧
      ∀ {A B C Z₀ P γ sgn c_lam : ℝ},
        0 < A → 0 < B → 0 < C → 0 < Z₀ → 0 < P → |sgn| = 1 → 0 < c_lam →
        let a := B * C / 32
        let b := 32 * B * C
        ContinuousOn (scsIBPDv A B C Z₀ P γ sgn c_lam) (Set.Icc a b) ∧
        ContinuousOn (scsIBPEv A B C Z₀ P γ sgn c_lam) (Set.Icc a b) ∧
        (∫ v in a..b, ‖scsIBPDv A B C Z₀ P γ sgn c_lam v‖) ≤
          C_v * (1 + |γ|) * (B * C) / (c_lam * Real.sqrt (B * C)) ∧
        (∫ v in a..b, ‖scsIBPEv A B C Z₀ P γ sgn c_lam v‖) ≤
          C_v * (B * C) / (c_lam * Real.sqrt (B * C)) := by
  obtain ⟨C_b1, hCb1_pos, hCb1⟩ := scsBumpPos_iteratedDeriv_bound 1
  refine ⟨40000 * (C_b1 + 10), by positivity, fun {A B C Z₀ P γ sgn c_lam} hA hB hC hZ₀ hP hsgn hc_lam => ?_⟩
  intro a b
  have hBC : 0 < B * C := mul_pos hB hC
  have ha_pos : 0 < a := by positivity
  have hab : a ≤ b := by dsimp only [a, b]; nlinarith
  have hsgn_ne : sgn ≠ 0 := by intro h; rw [h, abs_zero] at hsgn; norm_num at hsgn
  have hF_sm : ContDiff ℝ ∞ (scsIBPFv A B C Z₀ P γ) := by
    have h1 : ContDiff ℝ ∞ (fun v : ℝ => ((scsBumpPos (B * C / 16) (16 * B * C) v * scsCutP P (A * v / Z₀) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((scsBumpPos_contDiff _ _).mul ((scsCutP_contDiff P).comp (by fun_prop)))
    exact contDiff_mul_exp_I_log (a := B * C / 32) (b := 32 * B * C) ha_pos hBC h1
      (fun v hv => by
        show ((scsBumpPos (B * C / 16) (16 * B * C) v * scsCutP P (A * v / Z₀) : ℝ) : ℂ) = 0
        have h0 : scsBumpPos (B * C / 16) (16 * B * C) v = 0 :=
          scsBumpPos_eq_zero_of_not_mem (by positivity) (by positivity) (by
            intro hmem; apply hv; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
        rw [h0, zero_mul, Complex.ofReal_zero]) (Real.pi * γ)
  have hD_cont : ContinuousOn (scsIBPDv A B C Z₀ P γ sgn c_lam) (Set.Icc a b) := by
    have hprod_sm : ContDiffOn ℝ ∞ (fun w : ℝ => scsIBPFv A B C Z₀ P γ w * ((Real.sqrt w / (sgn * c_lam) : ℝ) : ℂ))
        (Set.Ioi 0) :=
      hF_sm.contDiffOn.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((contDiffOn_id.sqrt fun w hw => (Set.mem_Ioi.mp hw).ne').div_const (sgn * c_lam)))
    have hderiv_cont : ContinuousOn (deriv (fun w : ℝ => scsIBPFv A B C Z₀ P γ w * ((Real.sqrt w / (sgn * c_lam) : ℝ) : ℂ)))
        (Set.Ioi 0) := (hprod_sm.deriv_of_isOpen isOpen_Ioi (m := (0 : WithTop ℕ∞)) (by simp)).continuousOn
    exact (continuousOn_const.mul hderiv_cont).mono fun v hv => lt_of_lt_of_le ha_pos hv.1
  have hE_cont : ContinuousOn (scsIBPEv A B C Z₀ P γ sgn c_lam) (Set.Icc a b) := by
    refine (continuousOn_const.mul hF_sm.continuous.continuousOn).mul ?_
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact continuousOn_const.div (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
      fun v hv => mul_ne_zero (mul_ne_zero (mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) hsgn_ne) hc_lam.ne')
        (Real.sqrt_pos.mpr (lt_of_lt_of_le ha_pos hv.1)).ne'
  refine ⟨hD_cont, hE_cont, ?_, ?_⟩
  · let χ : ℝ → ℝ := scsBumpPos (B * C / 16) (16 * B * C)
    let κ : ℝ → ℝ := fun w => scsCutP P (A * w / Z₀)
    let e : ℝ → ℂ := fun w => Complex.exp (Complex.I * ((Real.pi * γ * Real.log (w / (B * C)) : ℝ) : ℂ))
    let s : ℝ → ℝ := fun w => Real.sqrt w / (sgn * c_lam)
    have hpt : ∀ v ∈ Set.Icc a b,
        ‖scsIBPDv A B C Z₀ P γ sgn c_lam v‖ ≤
          ((96 * C_b1 + 192 * Real.pi * |γ| + 16) / (c_lam * Real.sqrt (B * C)) +
           (6 * Real.sqrt (B * C) / c_lam) * |deriv κ v|) := fun v hv => by
      have hv_pos : 0 < v := lt_of_lt_of_le ha_pos hv.1
      have hsq_le : Real.sqrt v ≤ 6 * Real.sqrt (B * C) := by
        calc Real.sqrt v ≤ Real.sqrt (32 * (B * C)) := Real.sqrt_le_sqrt (by dsimp only [b] at hv; linarith [hv.2])
          _ = Real.sqrt 32 * Real.sqrt (B * C) := Real.sqrt_mul (by norm_num) _
          _ ≤ 6 * Real.sqrt (B * C) := mul_le_mul_of_nonneg_right
              (by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]; exact Real.sqrt_le_sqrt (by norm_num))
              (Real.sqrt_nonneg _)
      have hsq_ge : Real.sqrt (B * C) / 6 ≤ Real.sqrt v := by
        calc Real.sqrt (B * C) / 6 = Real.sqrt (1 / 36) * Real.sqrt (B * C) := by
              rw [Real.sqrt_div (by norm_num), Real.sqrt_one, show (36 : ℝ) = 6 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]; ring
          _ = Real.sqrt ((1 / 36) * (B * C)) := (Real.sqrt_mul (by norm_num) _).symm
          _ ≤ Real.sqrt v := Real.sqrt_le_sqrt (by dsimp only [a] at hv; nlinarith [hv.1, hBC])
      have hχ_sm : DifferentiableAt ℝ (fun w => (χ w : ℂ)) v :=
        Complex.ofRealCLM.differentiableAt.comp v ((scsBumpPos_contDiff _ _).differentiable (by simp)).differentiableAt
      have hκ_sm : DifferentiableAt ℝ (fun w => (κ w : ℂ)) v :=
        Complex.ofRealCLM.differentiableAt.comp v (((scsCutP_contDiff P).comp (by fun_prop)).differentiable (by simp)).differentiableAt
      have he_sm : DifferentiableAt ℝ e v :=
        ((contDiffOn_exp_I_log (Real.pi * γ) hBC).contDiffAt (Ioi_mem_nhds hv_pos)).differentiableAt (by simp)
      have hs_sm : DifferentiableAt ℝ (fun w => (s w : ℂ)) v :=
        Complex.ofRealCLM.differentiableAt.comp v ((Real.hasDerivAt_sqrt hv_pos.ne').differentiableAt.div_const _)
      have hprod_eq : (fun w => scsIBPFv A B C Z₀ P γ w * ((Real.sqrt w / (sgn * c_lam) : ℝ) : ℂ)) =
          ((fun w => (χ w : ℂ)) * (fun w => (κ w : ℂ))) * (e * (fun w => (s w : ℂ))) := by
        funext w; unfold scsIBPFv; dsimp only [χ, κ, e, s, Pi.mul_apply]; push_cast; ring
      unfold scsIBPDv
      rw [hprod_eq, norm_mul, Complex.norm_I, one_mul,
        deriv_mul (hχ_sm.mul hκ_sm) (he_sm.mul hs_sm), deriv_mul hχ_sm hκ_sm, deriv_mul he_sm hs_sm]
      dsimp only [Pi.mul_apply]
      have hχ0 : ‖(χ v : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (scsBumpPos_nonneg _ _ _)]; exact scsBumpPos_le_one _ _ _
      have hκ0 : ‖(κ v : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (scsCutP_nonneg _ _)]; exact scsCutP_le_one _ _
      have he0 : ‖e v‖ = 1 := by dsimp only [e]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _
      have hs0 : ‖(s v : ℂ)‖ ≤ 6 * Real.sqrt (B * C) / c_lam := by
        dsimp only [s]; rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, hsgn, one_mul,
          abs_of_pos (Real.sqrt_pos.mpr hv_pos), abs_of_pos hc_lam]
        exact div_le_div_of_nonneg_right hsq_le hc_lam.le
      have hχ1 : ‖deriv (fun w => (χ w : ℂ)) v‖ ≤ 16 * C_b1 / (B * C) := by
        rw [← iteratedDeriv_one, iteratedDeriv_ofReal_smooth 1 (scsBumpPos_contDiff _ _), Complex.norm_real, Real.norm_eq_abs]
        have h := hCb1 (by positivity : 0 < B * C / 16) (by nlinarith : B * C / 16 ≤ 16 * B * C) v
        simpa [pow_one, div_div, mul_comm] using h.trans_eq (by field_simp [hBC.ne'])
      have hκ1 : ‖deriv (fun w => (κ w : ℂ)) v‖ = |deriv κ v| := by
        have hκ_cd : ContDiff ℝ ∞ κ := (scsCutP_contDiff P).comp ((contDiff_const.mul contDiff_id).div_const Z₀)
        rw [← iteratedDeriv_one, iteratedDeriv_ofReal_smooth 1 hκ_cd,
          iteratedDeriv_one, Complex.norm_real, Real.norm_eq_abs]
      have he1 : ‖deriv e v‖ ≤ 32 * Real.pi * |γ| / (B * C) := by
        dsimp only [e]
        have h1 : HasDerivAt (fun w : ℝ => Complex.exp (Complex.I * ((Real.pi * γ * Real.log (w / (B * C)) : ℝ) : ℂ)))
            (Complex.exp (Complex.I * ((Real.pi * γ * Real.log (v / (B * C)) : ℝ) : ℂ)) *
              (Complex.I * ((Real.pi * γ / v : ℝ) : ℂ))) v := by
          have hlog : HasDerivAt (fun w : ℝ => Real.log (w / (B * C))) (1 / v) v := by
            have h := (Real.hasDerivAt_log (div_pos hv_pos hBC).ne').comp v ((hasDerivAt_id v).div_const (B * C))
            have hv' : (v / (B * C))⁻¹ * (1 / (B * C)) = 1 / v := by field_simp [hv_pos.ne', hBC.ne']
            rwa [hv'] at h
          have h2 := ((hlog.const_mul (Real.pi * γ)).ofReal_comp.const_mul Complex.I)
          have hv' : Complex.I * ((Real.pi * γ * (1 / v) : ℝ) : ℂ) = Complex.I * ((Real.pi * γ / v : ℝ) : ℂ) := by
            congr 2; ring
          have h3 := (Complex.hasDerivAt_exp _).comp v h2
          rwa [hv'] at h3
        rw [h1.deriv, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
          abs_of_pos Real.pi_pos, abs_of_pos hv_pos]
        calc Real.pi * |γ| / v ≤ Real.pi * |γ| / (B * C / 32) :=
              div_le_div_of_nonneg_left (by positivity) ha_pos hv.1
          _ = 32 * Real.pi * |γ| / (B * C) := by ring
      have hs1 : ‖deriv (fun w => (s w : ℂ)) v‖ ≤ 3 / (c_lam * Real.sqrt (B * C)) := by
        have hd : HasDerivAt (fun w : ℝ => (s w : ℂ)) (((1 / (2 * sgn * c_lam * Real.sqrt v) : ℝ) : ℂ)) v := by
          dsimp only [s]
          have h := ((Real.hasDerivAt_sqrt hv_pos.ne').div_const (sgn * c_lam)).ofReal_comp
          have hv' : 1 / (2 * Real.sqrt v) / (sgn * c_lam) = 1 / (2 * sgn * c_lam * Real.sqrt v) := by
            field_simp [hsgn_ne, hc_lam.ne', (Real.sqrt_pos.mpr hv_pos).ne']
          rwa [hv'] at h
        rw [hd.deriv, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), hsgn, mul_one, abs_of_pos hc_lam,
          abs_of_pos (Real.sqrt_pos.mpr hv_pos)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hsq_ge, hc_lam]
      have htri : ‖(deriv (fun w => (χ w : ℂ)) v * (κ v : ℂ) + (χ v : ℂ) * deriv (fun w => (κ w : ℂ)) v) *
            (e v * (s v : ℂ)) +
          (χ v : ℂ) * (κ v : ℂ) * (deriv e v * (s v : ℂ) + e v * deriv (fun w => (s w : ℂ)) v)‖ ≤
          ‖deriv (fun w => (χ w : ℂ)) v‖ * ‖(κ v : ℂ)‖ * ‖e v‖ * ‖(s v : ℂ)‖ +
          ‖(χ v : ℂ)‖ * ‖deriv (fun w => (κ w : ℂ)) v‖ * ‖e v‖ * ‖(s v : ℂ)‖ +
          ‖(χ v : ℂ)‖ * ‖(κ v : ℂ)‖ * ‖deriv e v‖ * ‖(s v : ℂ)‖ +
          ‖(χ v : ℂ)‖ * ‖(κ v : ℂ)‖ * ‖e v‖ * ‖deriv (fun w => (s w : ℂ)) v‖ := by
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖(deriv (fun w => (χ w : ℂ)) v * (κ v : ℂ) + (χ v : ℂ) * deriv (fun w => (κ w : ℂ)) v) *
            (e v * (s v : ℂ))‖ ≤
            ‖deriv (fun w => (χ w : ℂ)) v‖ * ‖(κ v : ℂ)‖ * ‖e v‖ * ‖(s v : ℂ)‖ +
            ‖(χ v : ℂ)‖ * ‖deriv (fun w => (κ w : ℂ)) v‖ * ‖e v‖ * ‖(s v : ℂ)‖ := by
          rw [norm_mul, norm_mul]
          calc ‖deriv (fun w => (χ w : ℂ)) v * (κ v : ℂ) + (χ v : ℂ) * deriv (fun w => (κ w : ℂ)) v‖ * (‖e v‖ * ‖(s v : ℂ)‖)
              ≤ (‖deriv (fun w => (χ w : ℂ)) v * (κ v : ℂ)‖ + ‖(χ v : ℂ) * deriv (fun w => (κ w : ℂ)) v‖) * (‖e v‖ * ‖(s v : ℂ)‖) :=
                mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
            _ = _ := by simp only [norm_mul]; ring
        have h2 : ‖(χ v : ℂ) * (κ v : ℂ) * (deriv e v * (s v : ℂ) + e v * deriv (fun w => (s w : ℂ)) v)‖ ≤
            ‖(χ v : ℂ)‖ * ‖(κ v : ℂ)‖ * ‖deriv e v‖ * ‖(s v : ℂ)‖ +
            ‖(χ v : ℂ)‖ * ‖(κ v : ℂ)‖ * ‖e v‖ * ‖deriv (fun w => (s w : ℂ)) v‖ := by
          rw [norm_mul, norm_mul]
          calc ‖(χ v : ℂ)‖ * ‖(κ v : ℂ)‖ * ‖deriv e v * (s v : ℂ) + e v * deriv (fun w => (s w : ℂ)) v‖
              ≤ ‖(χ v : ℂ)‖ * ‖(κ v : ℂ)‖ * (‖deriv e v * (s v : ℂ)‖ + ‖e v * deriv (fun w => (s w : ℂ)) v‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
            _ = _ := by simp only [norm_mul]; ring
        linarith
      refine htri.trans ?_
      have hsq_eq : Real.sqrt (B * C) / (B * C) = 1 / Real.sqrt (B * C) := by
        have hsq : Real.sqrt (B * C) * Real.sqrt (B * C) = B * C := Real.mul_self_sqrt hBC.le
        field_simp [hBC.ne', (Real.sqrt_pos.mpr hBC).ne']; linarith
      have ht1 : ‖deriv (fun w => (χ w : ℂ)) v‖ * ‖(κ v : ℂ)‖ * ‖e v‖ * ‖(s v : ℂ)‖ ≤
          96 * C_b1 / (c_lam * Real.sqrt (B * C)) := by
        rw [he0, mul_one]
        calc ‖deriv (fun w => (χ w : ℂ)) v‖ * ‖(κ v : ℂ)‖ * ‖(s v : ℂ)‖
            ≤ (16 * C_b1 / (B * C)) * 1 * (6 * Real.sqrt (B * C) / c_lam) := by gcongr
          _ = (96 * C_b1 / c_lam) * (Real.sqrt (B * C) / (B * C)) := by ring
          _ = 96 * C_b1 / (c_lam * Real.sqrt (B * C)) := by rw [hsq_eq]; ring
      have ht2 : ‖(χ v : ℂ)‖ * ‖deriv (fun w => (κ w : ℂ)) v‖ * ‖e v‖ * ‖(s v : ℂ)‖ ≤
          (6 * Real.sqrt (B * C) / c_lam) * |deriv κ v| := by
        rw [he0, mul_one, hκ1]
        calc ‖(χ v : ℂ)‖ * |deriv κ v| * ‖(s v : ℂ)‖
            ≤ 1 * |deriv κ v| * (6 * Real.sqrt (B * C) / c_lam) := by gcongr
          _ = (6 * Real.sqrt (B * C) / c_lam) * |deriv κ v| := by ring
      have ht3 : ‖(χ v : ℂ)‖ * ‖(κ v : ℂ)‖ * ‖deriv e v‖ * ‖(s v : ℂ)‖ ≤
          192 * Real.pi * |γ| / (c_lam * Real.sqrt (B * C)) := by
        calc ‖(χ v : ℂ)‖ * ‖(κ v : ℂ)‖ * ‖deriv e v‖ * ‖(s v : ℂ)‖
            ≤ 1 * 1 * (32 * Real.pi * |γ| / (B * C)) * (6 * Real.sqrt (B * C) / c_lam) := by gcongr
          _ = (192 * Real.pi * |γ| / c_lam) * (Real.sqrt (B * C) / (B * C)) := by ring
          _ = 192 * Real.pi * |γ| / (c_lam * Real.sqrt (B * C)) := by rw [hsq_eq]; ring
      have ht4 : ‖(χ v : ℂ)‖ * ‖(κ v : ℂ)‖ * ‖e v‖ * ‖deriv (fun w => (s w : ℂ)) v‖ ≤
          3 / (c_lam * Real.sqrt (B * C)) := by
        rw [he0, mul_one]
        calc ‖(χ v : ℂ)‖ * ‖(κ v : ℂ)‖ * ‖deriv (fun w => (s w : ℂ)) v‖
            ≤ 1 * 1 * (3 / (c_lam * Real.sqrt (B * C))) := by gcongr
          _ = 3 / (c_lam * Real.sqrt (B * C)) := by ring
      have hsum_num : (96 * C_b1 / (c_lam * Real.sqrt (B * C))) +
          (192 * Real.pi * |γ| / (c_lam * Real.sqrt (B * C))) +
          (3 / (c_lam * Real.sqrt (B * C))) ≤
          (96 * C_b1 + 192 * Real.pi * |γ| + 16) / (c_lam * Real.sqrt (B * C)) := by
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hκ_int : IntervalIntegrable (fun v => |deriv κ v|) volume a b :=
      ((((scsCutP_contDiff P).comp (by fun_prop)).continuous_deriv (by simp)).abs).intervalIntegrable a b
    have htv := integral_abs_deriv_scsCutP_le_one hA hZ₀ hP hab
    have hmono := intervalIntegral.integral_mono_on hab
      (hD_cont.norm.intervalIntegrable_of_Icc hab)
      (intervalIntegrable_const.add (hκ_int.const_mul _)) hpt
    rw [intervalIntegral.integral_add intervalIntegrable_const (hκ_int.const_mul _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hmono
    have hsq_bc : Real.sqrt (B * C) = (B * C) / Real.sqrt (B * C) := by
      have hsq := Real.mul_self_sqrt hBC.le
      field_simp [(Real.sqrt_pos.mpr hBC).ne']; linarith
    have hpart2 : (6 * Real.sqrt (B * C) / c_lam) * ∫ v in a..b, |deriv κ v| ≤
        6 * (B * C) / (c_lam * Real.sqrt (B * C)) := by
      calc (6 * Real.sqrt (B * C) / c_lam) * ∫ v in a..b, |deriv κ v|
          ≤ (6 * Real.sqrt (B * C) / c_lam) * 1 := mul_le_mul_of_nonneg_left htv (by positivity)
        _ = 6 * ((B * C) / Real.sqrt (B * C)) / c_lam := by rw [mul_one]; conv_lhs => rw [hsq_bc]
        _ = 6 * (B * C) / (c_lam * Real.sqrt (B * C)) := by ring
    have hba : b - a ≤ 32 * (B * C) := by dsimp only [a, b]; linarith
    have hpart1 : (b - a) * ((96 * C_b1 + 192 * Real.pi * |γ| + 16) / (c_lam * Real.sqrt (B * C))) ≤
        (32 * (96 * C_b1 + 192 * 4 * |γ| + 16)) * (B * C) / (c_lam * Real.sqrt (B * C)) := by
      have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
      have hnum : 96 * C_b1 + 192 * Real.pi * |γ| + 16 ≤ 96 * C_b1 + 192 * 4 * |γ| + 16 := by
        nlinarith [abs_nonneg γ]
      calc (b - a) * ((96 * C_b1 + 192 * Real.pi * |γ| + 16) / (c_lam * Real.sqrt (B * C)))
          ≤ (32 * (B * C)) * ((96 * C_b1 + 192 * 4 * |γ| + 16) / (c_lam * Real.sqrt (B * C))) :=
            mul_le_mul hba (div_le_div_of_nonneg_right hnum (by positivity)) (by positivity) (by positivity)
        _ = (32 * (96 * C_b1 + 192 * 4 * |γ| + 16)) * (B * C) / (c_lam * Real.sqrt (B * C)) := by ring
    refine hmono.trans ?_
    calc (b - a) * ((96 * C_b1 + 192 * Real.pi * |γ| + 16) / (c_lam * Real.sqrt (B * C))) +
          (6 * Real.sqrt (B * C) / c_lam) * ∫ v in a..b, |deriv κ v|
        ≤ (32 * (96 * C_b1 + 192 * 4 * |γ| + 16)) * (B * C) / (c_lam * Real.sqrt (B * C)) +
          6 * (B * C) / (c_lam * Real.sqrt (B * C)) := add_le_add hpart1 hpart2
      _ = (32 * (96 * C_b1 + 192 * 4 * |γ| + 16) + 6) * ((B * C) / (c_lam * Real.sqrt (B * C))) := by ring
      _ ≤ (40000 * (C_b1 + 10) * (1 + |γ|)) * ((B * C) / (c_lam * Real.sqrt (B * C))) :=
          mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg γ, hCb1_pos]) (by positivity)
      _ = 40000 * (C_b1 + 10) * (1 + |γ|) * (B * C) / (c_lam * Real.sqrt (B * C)) := by ring
  · have hpt : ∀ v ∈ Set.Icc a b, ‖scsIBPEv A B C Z₀ P γ sgn c_lam v‖ ≤ 3 / (c_lam * Real.sqrt (B * C)) := fun v hv => by
      have hv_pos : 0 < v := lt_of_lt_of_le ha_pos hv.1
      have hsq_ge : Real.sqrt (B * C) / 6 ≤ Real.sqrt v := by
        calc Real.sqrt (B * C) / 6 = Real.sqrt (1 / 36) * Real.sqrt (B * C) := by
              rw [Real.sqrt_div (by norm_num), Real.sqrt_one, show (36 : ℝ) = 6 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]; ring
          _ = Real.sqrt ((1 / 36) * (B * C)) := (Real.sqrt_mul (by norm_num) _).symm
          _ ≤ Real.sqrt v := Real.sqrt_le_sqrt (by dsimp only [a] at hv; nlinarith [hv.1, hBC])
      have hF1 : ‖scsIBPFv A B C Z₀ P γ v‖ ≤ 1 := by
        unfold scsIBPFv
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (scsBumpPos_nonneg _ _ _) (scsCutP_nonneg _ _))]
        calc scsBumpPos (B * C / 16) (16 * B * C) v * scsCutP P (A * v / Z₀)
            ≤ 1 * 1 := mul_le_mul (scsBumpPos_le_one _ _ _) (scsCutP_le_one _ _) (scsCutP_nonneg _ _) zero_le_one
          _ = 1 := one_mul 1
      unfold scsIBPEv
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_one, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        hsgn, mul_one, abs_of_pos hc_lam, abs_of_pos (Real.sqrt_pos.mpr hv_pos)]
      have h2 : 1 / (2 * c_lam * Real.sqrt v) ≤ 3 / (c_lam * Real.sqrt (B * C)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hsq_ge, hc_lam]
      exact (mul_le_mul_of_nonneg_right hF1 (by positivity)).trans (by linarith)
    have hmono := intervalIntegral.integral_mono_on hab (hE_cont.norm.intervalIntegrable_of_Icc hab)
      (intervalIntegrable_const (μ := volume)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    refine hmono.trans ?_
    have hba : b - a ≤ 32 * (B * C) := by dsimp only [a, b]; linarith
    calc (b - a) * (3 / (c_lam * Real.sqrt (B * C)))
        ≤ (32 * (B * C)) * (3 / (c_lam * Real.sqrt (B * C))) := mul_le_mul_of_nonneg_right hba (by positivity)
      _ = 96 * ((B * C) / (c_lam * Real.sqrt (B * C))) := by ring
      _ ≤ (40000 * (C_b1 + 10)) * ((B * C) / (c_lam * Real.sqrt (B * C))) :=
          mul_le_mul_of_nonneg_right (by linarith [hCb1_pos]) (by positivity)
      _ = 40000 * (C_b1 + 10) * (B * C) / (c_lam * Real.sqrt (B * C)) := by ring

end Bfi47Scs
