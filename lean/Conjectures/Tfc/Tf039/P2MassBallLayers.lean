import Conjectures.Tfc.Tf039.P2MassDensity
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# Actual probability ball layers and legal density curves

DYY's interpolated density is a literal integral of centered balls with
radius (c_N k(s))^(-1/N).  The exact ball volume pays its mass one identity;
a positive lower slope bound pays compact support and every finite Lp
membership.  These are auxiliary slope hypotheses, to be derived from the
actual original heights, not assumptions of an original uniqueness result.
No ball-interaction Hessian or convexity conclusion is assumed or claimed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace TfcTf000.P2Mass

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

def unitBallMass (N : ℕ) : ℝ := (lebesgue N).real (Metric.ball (0 : Space N) 1)

def ballRadius (N : ℕ) (a : ℝ) : ℝ :=
  (unitBallMass N * a) ^ (-((N : ℝ)⁻¹))

def ballLayer (N : ℕ) (k : ℝ → ℝ) (s : ℝ) (x : Space N) : ℝ :=
  if ‖x‖ < ballRadius N (k s) then k s else 0

def layerCurve (N : ℕ) (k : ℝ → ℝ) : Profile N :=
  fun x => ∫ s in Ioo (0 : ℝ) 1, ballLayer N k s x

theorem unitBallMass_pos (N : ℕ) : 0 < unitBallMass N :=
  ENNReal.toReal_pos (Metric.measure_ball_pos (lebesgue N) 0 zero_lt_one).ne'
    measure_ball_lt_top.ne

theorem ballRadius_pos {N : ℕ} {a : ℝ} (ha : 0 < a) : 0 < ballRadius N a :=
  Real.rpow_pos_of_pos (mul_pos (unitBallMass_pos N) ha) _

theorem ballRadius_ball_mass {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    (lebesgue N).real (Metric.ball (0 : Space N) (ballRadius N a)) = a⁻¹ := by
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)).ne'
  have hb : 0 < unitBallMass N * a := mul_pos (unitBallMass_pos N) ha
  have hp : ballRadius N a ^ N = (unitBallMass N * a)⁻¹ := by
    unfold ballRadius
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    have he : -(N : ℝ)⁻¹ * (N : ℝ) = -1 := by field_simp
    rw [he, Real.rpow_neg_one]
  have hv0 := Measure.addHaar_ball_of_pos (lebesgue N) (0 : Space N) (ballRadius_pos (N := N) ha)
  have hv : (lebesgue N).real (Metric.ball (0 : Space N) (ballRadius N a)) =
      ballRadius N a ^ N * unitBallMass N := by
    change (lebesgue N (Metric.ball 0 (ballRadius N a))).toReal =
      ballRadius N a ^ N * (lebesgue N (Metric.ball 0 1)).toReal
    simpa only [finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (ballRadius_pos ha).le _)] using
        congrArg ENNReal.toReal hv0
  rw [hv, hp]
  change (unitBallMass N * a)⁻¹ * unitBallMass N = a⁻¹
  field_simp [(unitBallMass_pos N).ne', ha.ne']

theorem ballRadius_antitone {N : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ballRadius N b ≤ ballRadius N a := by
  unfold ballRadius
  exact Real.rpow_le_rpow_of_nonpos (mul_pos (unitBallMass_pos N) ha)
    (mul_le_mul_of_nonneg_left hab (unitBallMass_pos N).le) (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg N)))

theorem ballLayer_row_mass {N : ℕ} (hN : 1 ≤ N) (k : ℝ → ℝ) {s : ℝ} (hs : 0 < k s) :
    (∫ x, ballLayer N k s x ∂lebesgue N) = 1 := by
  have heq : ballLayer N k s =
      (Metric.ball (0 : Space N) (ballRadius N (k s))).indicator (fun _ => k s) := by
    funext x
    simp only [ballLayer, indicator, Metric.mem_ball, dist_zero_right]
  rw [heq, integral_indicator_const _ measurableSet_ball, smul_eq_mul,
    ballRadius_ball_mass hN hs, inv_mul_cancel₀ hs.ne']

theorem ballLayer_measurable {N : ℕ} {k : ℝ → ℝ} (hk : Measurable k) :
    Measurable (fun z : ℝ × Space N => ballLayer N k z.1 z.2) := by
  have hr : Measurable (fun s => ballRadius N (k s)) := by
    unfold ballRadius
    fun_prop
  have hset : MeasurableSet {z : ℝ × Space N | ‖z.2‖ < ballRadius N (k z.1)} :=
    measurableSet_lt (measurable_norm.comp measurable_snd) (hr.comp measurable_fst)
  convert (hk.comp measurable_fst).indicator hset using 1
  funext z
  by_cases hz : ‖z.2‖ < ballRadius N (k z.1) <;>
    simp [ballLayer, indicator, hset, hz, Function.comp_def]

/-- The full product integral is finite, before Fubini is invoked. -/
theorem ballLayer_integrable_prod {N : ℕ} {k : ℝ → ℝ} (hk : Measurable k)
    (hki : IntegrableOn k (Ioo (0 : ℝ) 1)) {L : ℝ} (hL : 0 < L)
    (hlower : ∀ s ∈ Ioo (0 : ℝ) 1, L ≤ k s) :
    Integrable (fun z : ℝ × Space N => ballLayer N k z.1 z.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (lebesgue N)) := by
  let S := Metric.ball (0 : Space N) (ballRadius N L)
  have hi : Integrable (S.indicator (fun _ => (1 : ℝ))) (lebesgue N) :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  have hmajor := hki.mul_prod hi
  apply hmajor.mono' (ballLayer_measurable hk).aestronglyMeasurable
  have hs : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), s ∈ Ioo (0 : ℝ) 1 :=
    self_mem_ae_restrict measurableSet_Ioo
  have hsprod := Measure.quasiMeasurePreserving_fst
    (μ := volume.restrict (Ioo (0 : ℝ) 1)) (ν := lebesgue N) |>.ae hs
  filter_upwards [hsprod] with z hz
  have hkpos : 0 < k z.1 := hL.trans_le (hlower z.1 hz)
  by_cases hb : ‖z.2‖ < ballRadius N (k z.1)
  · have hS : z.2 ∈ S := by
      simpa only [S, Metric.mem_ball, dist_zero_right] using
        hb.trans_le (ballRadius_antitone hL (hlower z.1 hz))
    simp only [ballLayer, if_pos hb, Real.norm_eq_abs, abs_of_pos hkpos,
      indicator_of_mem hS, mul_one, le_refl]
  · simp only [ballLayer, if_neg hb, norm_zero]
    exact mul_nonneg hkpos.le (indicator_nonneg (fun _ _ => zero_le_one) _)

theorem layerCurve_bounds_and_support {N : ℕ} {k : ℝ → ℝ} (hk : Measurable k)
    (hki : IntegrableOn k (Ioo (0 : ℝ) 1)) {L : ℝ} (hL : 0 < L)
    (hlower : ∀ s ∈ Ioo (0 : ℝ) 1, L ≤ k s) (x : Space N) :
    0 ≤ layerCurve N k x ∧ layerCurve N k x ≤ ∫ s in Ioo (0 : ℝ) 1, k s ∧
      (x ∉ Metric.ball (0 : Space N) (ballRadius N L) → layerCurve N k x = 0) := by
  have hmeas : AEStronglyMeasurable (fun s => ballLayer N k s x)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((ballLayer_measurable hk).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hs : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), s ∈ Ioo (0 : ℝ) 1 :=
    self_mem_ae_restrict measurableSet_Ioo
  have hpoint : ∀ s ∈ Ioo (0 : ℝ) 1,
      0 ≤ ballLayer N k s x ∧ ballLayer N k s x ≤ k s := by
    intro s hss
    have hkp : 0 < k s := hL.trans_le (hlower s hss)
    unfold ballLayer
    split_ifs
    · exact ⟨hkp.le, le_rfl⟩
    · exact ⟨le_rfl, hkp.le⟩
  have hrow : Integrable (fun s => ballLayer N k s x) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hki.mono' hmeas (hs.mono fun s hss => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpoint s hss).1]
      exact (hpoint s hss).2)
  refine ⟨integral_nonneg_of_ae (hs.mono fun s hss => (hpoint s hss).1),
    integral_mono_ae hrow hki (hs.mono fun s hss => (hpoint s hss).2), ?_⟩
  intro hx
  apply integral_eq_zero_of_ae
  filter_upwards [hs] with s hss
  have hnot : ¬ ‖x‖ < ballRadius N (k s) := by
    intro hb
    apply hx
    simpa only [Metric.mem_ball, dist_zero_right] using
      hb.trans_le (ballRadius_antitone hL (hlower s hss))
  exact if_neg hnot

theorem layerCurve_mass_one {N : ℕ} (hN : 1 ≤ N) {k : ℝ → ℝ} (hk : Measurable k)
    (hki : IntegrableOn k (Ioo (0 : ℝ) 1)) {L : ℝ} (hL : 0 < L)
    (hlower : ∀ s ∈ Ioo (0 : ℝ) 1, L ≤ k s) :
    (∫ x, layerCurve N k x ∂lebesgue N) = 1 := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hprod := ballLayer_integrable_prod (N := N) hk hki hL hlower
  have hswap := integral_integral_swap
    (f := fun (s : ℝ) (x : Space N) => ballLayer N k s x) hprod
  unfold layerCurve
  rw [← hswap]
  calc
    _ = ∫ s in Ioo (0 : ℝ) 1, (1 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      exact ballLayer_row_mass hN k (hL.trans_le (hlower s hs))
    _ = 1 := by norm_num [setIntegral_const, measureReal_def]

/-- The actual curve lies in the full probability L1/L^(q/2) domain.
Its original square-root competitor is therefore legal by the proved
Density module, rather than being assumed legal for a comparison. -/
theorem layerCurve_densityDomain {params : Parameters} (hN : 1 ≤ params.N)
    {k : ℝ → ℝ} (hk : Measurable k) (hki : IntegrableOn k (Ioo (0 : ℝ) 1))
    {L : ℝ} (hL : 0 < L) (hlower : ∀ s ∈ Ioo (0 : ℝ) 1, L ≤ k s) :
    DensityDomain params (layerCurve params.N k) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hprod := ballLayer_integrable_prod (N := params.N) hk hki hL hlower
  have hcurve := hprod.integral_prod_right
  let H := ∫ s in Ioo (0 : ℝ) 1, k s
  have hb := layerCurve_bounds_and_support (N := params.N) hk hki hL hlower
  have hall (p : ℝ≥0∞) : MemLp (layerCurve params.N k) p (lebesgue params.N) := by
    let S := Metric.ball (0 : Space params.N) (ballRadius params.N L)
    have hc := memLp_indicator_const (μ := lebesgue params.N) p (s := S) measurableSet_ball.nullMeasurableSet H
      (Or.inr measure_ball_lt_top.ne)
    apply hc.mono' hcurve.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    change ‖layerCurve params.N k x‖ ≤ S.indicator (fun _ => H) x
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact (hb x).2.1
    · rw [indicator_of_notMem hx, (hb x).2.2 hx]
  exact ⟨Eventually.of_forall fun x => (hb x).1,
    hcurve, layerCurve_mass_one hN hk hki hL hlower, hall _⟩

end TfcTf000.P2Mass
