import Conjectures.Tfc.Tf028.CriticalLogLogSupport
import Conjectures.Tfc.Tf028.CriticalLogStrictPotential
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# The true positive-ball boundary of the original log representative

F045 / TF028, original Section 4, (4.3)-(4.4). Actual Haar covariance
and the paid origin reflection give pointwise potential radiality. The
unit mass and actual norm order force a positive center. Continuous
strict potential decay then crosses its own Euler threshold at a finite
positive radius. The true positive-part law pays positivity, exact zero
exterior and strict density decrease, without assuming a support ball.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace TfcTf000.CriticalLog
open HalfspacePolarization

/-- Actual Haar covariance of the total real potential; this equality
does not make a finiteness assertion about an undefined integral. -/
theorem logPotential_reflection_symmetry {N : ℕ} {rho : Profile N}
    (n : Space N) (t : ℝ)
    (hsym : rho =ᵐ[lebesgue N] rho ∘ reflection n t) (x : Space N) :
    logPotential rho (reflection n t x) = logPotential rho x := by
  have hcomp := (reflection_measurePreserving n t).integral_comp
    (reflection_measurableEmbedding n t)
    (fun y : Space N => (-Real.log ‖reflection n t x - y‖) * rho y)
  calc
    logPotential rho (reflection n t x) =
        ∫ y, (-Real.log ‖reflection n t x - reflection n t y‖) *
          rho (reflection n t y) ∂lebesgue N := hcomp.symm
    _ = logPotential rho x := by
      apply integral_congr_ae
      filter_upwards [hsym] with y hy
      change rho y = rho (reflection n t y) at hy
      rw [reflection_sub_norm n t x y, ← hy]

/-- The actual plane through the origin that swaps equal radii, together
with the paid density symmetry, proves true pointwise potential radiality. -/
theorem CenteredRadial.logPotential_eq_of_norm_eq {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrad : CenteredRadial rho) (hcont : Continuous rho)
    {x y : Space N} (hxy : ‖x‖ = ‖y‖) : logPotential rho x = logPotential rho y := by
  by_cases heq : x = y
  · rw [heq]
  · have hcentered : ‖x - (0 : Space N)‖ = ‖y - (0 : Space N)‖ := by
      simpa only [sub_zero] using hxy
    obtain ⟨n, hn, hswap⟩ := BallRadial.exists_reflection_of_same_center_norm heq hcentered
    simp only [inner_zero_right] at hswap
    have hsym : rho =ᵐ[lebesgue N] rho ∘ reflection n 0 :=
      Eventually.of_forall fun z =>
        congrFun (CenteredRadial.origin_reflection_of_continuous hN hrad hcont hn) z
    have h := logPotential_reflection_symmetry n 0 hsym x
    rw [hswap] at h
    exact h.symm

/-- The canonical representative uses its OWN potential and multiplier,
so positivity is exactly the strict Euler threshold, with beta>1 retained. -/
theorem IsGlobalMaximizer.logContinuousRepresentative_pos_iff_potential
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta) {rho : Profile N}
    (hmax : IsGlobalMaximizer N beta rho) (x : Space N) :
    0 < logContinuousRepresentative N beta rho x ↔
      logEulerLambda N beta (logContinuousRepresentative N beta rho) / 2 <
        logPotential (logContinuousRepresentative N beta rho) x := by
  let eta : Profile N := logContinuousRepresentative N beta rho
  have hdata := hmax.logContinuousRepresentative_data hN hb
  have hformula : eta x =
      (max 0 ((2 * logPotential eta x - logEulerLambda N beta eta) /
        (logMu N beta * beta))) ^ (1 / (beta - 1)) := hdata.2.2.2.2.2 x
  have hc : 0 < logMu N beta * beta :=
    mul_pos (logMu_pos hN hb) (zero_lt_one.trans hb)
  have hk : 0 < 1 / (beta - 1) := one_div_pos.mpr (sub_pos.mpr hb)
  constructor
  · intro hpositive
    by_contra hnot
    have hle : logPotential eta x ≤ logEulerLambda N beta eta / 2 := le_of_not_gt hnot
    have hnum : 2 * logPotential eta x - logEulerLambda N beta eta ≤ 0 := by
      linarith only [hle]
    have hquotient : (2 * logPotential eta x - logEulerLambda N beta eta) /
        (logMu N beta * beta) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum hc.le
    have hzero : eta x = 0 := by
      rw [hformula, max_eq_left hquotient, Real.zero_rpow hk.ne']
    exact hpositive.ne' hzero
  · intro hthreshold
    have hnum : 0 < 2 * logPotential eta x - logEulerLambda N beta eta := by
      linarith only [hthreshold]
    have hquotient : 0 < (2 * logPotential eta x - logEulerLambda N beta eta) /
        (logMu N beta * beta) := div_pos hnum hc
    change 0 < eta x
    rw [hformula, max_eq_right hquotient.le]
    exact Real.rpow_pos_of_pos hquotient _

/-- The actual strict axis comparison and equal-radius potential law
give the full spatial strict potential order with no added symmetry scope. -/
theorem IsGlobalMaximizer.logContinuousRepresentative_potential_norm_strict
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta) {rho : Profile N}
    (hmax : IsGlobalMaximizer N beta rho) (hrad : CenteredRadial rho)
    {x y : Space N} (hxy : ‖x‖ < ‖y‖) :
    logPotential (logContinuousRepresentative N beta rho) y <
      logPotential (logContinuousRepresentative N beta rho) x := by
  let eta : Profile N := logContinuousRepresentative N beta rho
  let i : Fin N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩
  let e : Space N := ReflectionCenter.axis i
  have he : ‖e‖ = 1 := ReflectionCenter.axis_norm i
  have hradEta : CenteredRadial eta :=
    CenteredRadial.logContinuousRepresentative hN hb hrad hmax
  have hcont : Continuous eta := hmax.logContinuousRepresentative_continuous hN hb
  have hnorm (r : ℝ) (hr : 0 ≤ r) : ‖r • e‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, he, mul_one]
  have hx : logPotential eta x = logPotential eta (‖x‖ • e) :=
    CenteredRadial.logPotential_eq_of_norm_eq hN hradEta hcont
      (hnorm ‖x‖ (norm_nonneg x)).symm
  have hy : logPotential eta y = logPotential eta (‖y‖ • e) :=
    CenteredRadial.logPotential_eq_of_norm_eq hN hradEta hcont
      (hnorm ‖y‖ (norm_nonneg y)).symm
  calc
    logPotential eta y = logPotential eta (‖y‖ • e) := hy
    _ < logPotential eta (‖x‖ • e) :=
      hmax.logContinuousRepresentative_potential_axis_strict hN hb hrad he (norm_nonneg x) hxy
    _ = logPotential eta x := hx.symm

/-- The original source radius is a conclusion: its positive ball,
zero sphere/exterior and strict interior density order are all paid. -/
theorem IsGlobalMaximizer.logContinuousRepresentative_true_boundary
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta) {rho : Profile N}
    (hmax : IsGlobalMaximizer N beta rho) (hrad : CenteredRadial rho) :
    let eta := logContinuousRepresentative N beta rho
    ∃ R : ℝ, 0 < R ∧
      (∀ x : Space N, ‖x‖ < R → 0 < eta x) ∧
      (∀ x : Space N, R ≤ ‖x‖ → eta x = 0) ∧
      (∀ x y : Space N, ‖x‖ < ‖y‖ → ‖y‖ < R → eta y < eta x) ∧
      (∀ x : Space N, ‖x‖ = R → logPotential eta x = logEulerLambda N beta eta / 2) := by
  let eta : Profile N := logContinuousRepresentative N beta rho
  let i : Fin N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩
  let e : Space N := ReflectionCenter.axis i
  have he : ‖e‖ = 1 := ReflectionCenter.axis_norm i
  have hdata := hmax.logContinuousRepresentative_data hN hb
  have hmeta : IsGlobalMaximizer N beta eta := hdata.2.1
  have hcont : Continuous eta := hmax.logContinuousRepresentative_continuous hN hb
  have hradEta : CenteredRadial eta :=
    CenteredRadial.logContinuousRepresentative hN hb hrad hmax
  have hnonnegative (x : Space N) : 0 ≤ eta x :=
    logContinuousRepresentative_nonnegative N beta rho x
  have hformula (x : Space N) : eta x =
      (max 0 ((2 * logPotential eta x - logEulerLambda N beta eta) /
        (logMu N beta * beta))) ^ (1 / (beta - 1)) := hdata.2.2.2.2.2 x
  have hc : 0 < logMu N beta * beta :=
    mul_pos (logMu_pos hN hb) (zero_lt_one.trans hb)
  have hk : 0 < 1 / (beta - 1) := one_div_pos.mpr (sub_pos.mpr hb)
  have hcenter : 0 < eta (0 : Space N) := by
    by_contra hnot
    have hle : eta (0 : Space N) ≤ 0 := le_of_not_gt hnot
    have hvanish (x : Space N) : eta x = 0 := by
      have horder : eta x ≤ eta (0 : Space N) :=
        hmax.logContinuousRepresentative_norm_order hN hb hrad
          (by simpa only [norm_zero] using norm_nonneg x)
      exact le_antisymm (horder.trans hle) (hnonnegative x)
    have hz : eta = (fun _ : Space N => (0 : ℝ)) := funext hvanish
    have hmass : (∫ x, eta x ∂lebesgue N) = 1 := hmeta.1.mass
    rw [hz, integral_zero] at hmass
    norm_num at hmass
  have hcenterThreshold : logEulerLambda N beta eta / 2 < logPotential eta (0 : Space N) :=
    (hmax.logContinuousRepresentative_pos_iff_potential hN hb (0 : Space N)).mp hcenter
  have hnorm (r : ℝ) (hr : 0 ≤ r) : ‖r • e‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, he, mul_one]
  let f : ℝ → ℝ := fun r => logPotential eta (r • e)
  have hT : Continuous (logPotential eta) :=
    (hmeta.1.logPotential_data hN hb hmeta.2.1).2.2.1
  have hf : Continuous f := hT.comp (continuous_id.smul continuous_const)
  have hcenterAxis : logEulerLambda N beta eta / 2 < f 0 := by
    simpa only [f, zero_smul] using hcenterThreshold
  obtain ⟨S, hS, hdecay⟩ := hmax.logContinuousRepresentative_potential_uniform_decay hN hb hrad
    (logEulerLambda N beta eta / 2 - 1)
  have houter : f S ≤ logEulerLambda N beta eta / 2 - 1 :=
    hdecay (S • e) (by rw [hnorm S hS.le])
  have hthreshold : logEulerLambda N beta eta / 2 ∈ Icc (f S) (f 0) :=
    ⟨by linarith only [houter], hcenterAxis.le⟩
  obtain ⟨R, hRinterval, hRvalue⟩ :=
    (intermediate_value_Icc' hS.le hf.continuousOn) hthreshold
  have hRne : R ≠ 0 := by
    intro hz
    rw [hz] at hRvalue
    exact hcenterAxis.ne' hRvalue
  have hR : 0 < R := lt_of_le_of_ne hRinterval.1 hRne.symm
  have hTnorm (x : Space N) : logPotential eta x = f ‖x‖ :=
    CenteredRadial.logPotential_eq_of_norm_eq hN hradEta hcont
      (hnorm ‖x‖ (norm_nonneg x)).symm
  have haxisStrict {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) : f t < f s :=
    hmax.logContinuousRepresentative_potential_axis_strict hN hb hrad he hs hst
  have hinside (x : Space N) (hx : ‖x‖ < R) : 0 < eta x := by
    apply (hmax.logContinuousRepresentative_pos_iff_potential hN hb x).mpr
    have hs := haxisStrict (norm_nonneg x) hx
    have hn := hTnorm x
    linarith only [hs, hn, hRvalue]
  have houtside (x : Space N) (hx : R ≤ ‖x‖) : eta x = 0 := by
    have hle : logPotential eta x ≤ logEulerLambda N beta eta / 2 := by
      by_cases heq : ‖x‖ = R
      · rw [hTnorm x, heq, hRvalue]
      · have hlt : R < ‖x‖ := lt_of_le_of_ne hx (Ne.symm heq)
        rw [hTnorm x]
        exact (haxisStrict hR.le hlt).le.trans_eq hRvalue
    have hnum : 2 * logPotential eta x - logEulerLambda N beta eta ≤ 0 := by
      linarith only [hle]
    have hquotient : (2 * logPotential eta x - logEulerLambda N beta eta) /
        (logMu N beta * beta) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum hc.le
    rw [hformula x, max_eq_left hquotient, Real.zero_rpow hk.ne']
  have hstrictDensity (x y : Space N) (hxy : ‖x‖ < ‖y‖) (hy : ‖y‖ < R) : eta y < eta x := by
    have hTy : logEulerLambda N beta eta / 2 < logPotential eta y :=
      (hmax.logContinuousRepresentative_pos_iff_potential hN hb y).mp (hinside y hy)
    have hTxy : logPotential eta y < logPotential eta x :=
      hmax.logContinuousRepresentative_potential_norm_strict hN hb hrad hxy
    have hqy : 0 < (2 * logPotential eta y - logEulerLambda N beta eta) /
        (logMu N beta * beta) := div_pos (by linarith only [hTy]) hc
    have hqxy : (2 * logPotential eta y - logEulerLambda N beta eta) /
        (logMu N beta * beta) <
        (2 * logPotential eta x - logEulerLambda N beta eta) /
          (logMu N beta * beta) := by
      apply (div_lt_div_iff_of_pos_right hc).mpr
      linarith only [hTxy]
    have hqx := hqy.trans hqxy
    rw [hformula y, hformula x, max_eq_right hqy.le, max_eq_right hqx.le]
    exact Real.rpow_lt_rpow hqy.le hqxy hk
  refine ⟨R, hR, hinside, houtside, hstrictDensity, ?_⟩
  intro x hx
  rw [hTnorm x, hx, hRvalue]

end TfcTf000.CriticalLog
