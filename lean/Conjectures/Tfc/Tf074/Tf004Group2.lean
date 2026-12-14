import Conjectures.Tfc.Tf074.Tf001Group2
import Conjectures.Tfc.Tf074.Tf004Group1
import Mathlib
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/

/- Adapted from Tf004 by kamyururi (501876edb), Apache-2.0, with local module paths. -/
namespace TF075Prior

-- Conjectures.Tfc.Tf004.EndpointProfile
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Actual alpha-to-N normalized profile saturation: E0b and E1

Claim TfcTf000-F028. The radial hypothesis is the original weak positive-radius
representative. The support radius and jump amplitude are derived from the
original ground state; no support, trace, uniform potential, selected branch,
compactness or desired convergence is assumed.

The finite-volume Holder estimate below uses the actual Mathlib integral
inequality. Its original-state consumers prove genuine Lebesgue integral
errors for EVERY choice of centered radial ground states. Near-endpoint
uniqueness and the essential-Linfinity estimate remain distinct E2--E5 work.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.Endpoint

open RadialBoundary

def unitBall (N : ℕ) : Set (Space N) := Metric.ball 0 1

def ballVolume (N : ℕ) : ℝ := (lebesgue N).real (unitBall N)

def ballIndicator (N : ℕ) : Profile N := (unitBall N).indicator (fun _ => 1)

def BallProfile {N : ℕ} (w : Profile N) : Prop :=
  ∀ᵐ x ∂lebesgue N,
    (x ∈ unitBall N → 1 ≤ w x) ∧ (x ∉ unitBall N → w x = 0)

def profileError {N : ℕ} (r : ℝ) (w : Profile N) : ℝ :=
  localLq r (fun x => w x - ballIndicator N x)

def radialNormalizedProfile (params : Parameters) {u : Profile params.N}
    (w : WeakRadialWitness u) : Profile params.N :=
  normalizedProfile w.supportRadius (BoundaryScalar.jumpValue params.p params.q) u

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure ((lebesgue N).restrict (unitBall N)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

theorem unitBall_measurable (N : ℕ) : MeasurableSet (unitBall N) := measurableSet_ball

theorem ballVolume_pos (N : ℕ) : 0 < ballVolume N :=
  ENNReal.toReal_pos (Metric.measure_ball_pos (lebesgue N) 0 zero_lt_one).ne'
    measure_ball_lt_top.ne

theorem ballIndicator_memLp (N : ℕ) (r : ℝ≥0∞) :
    MemLp (ballIndicator N) r (lebesgue N) :=
  memLp_indicator_const (μ := lebesgue N) (s := unitBall N)
    r (unitBall_measurable N).nullMeasurableSet 1 (Or.inr measure_ball_lt_top.ne)

theorem ballIndicator_integrable (N : ℕ) : Integrable (ballIndicator N) (lebesgue N) :=
  memLp_one_iff_integrable.mp (ballIndicator_memLp N 1)

theorem ballIndicator_integral (N : ℕ) :
    (∫ x, ballIndicator N x ∂lebesgue N) = ballVolume N := by
  exact integral_indicator_one (unitBall_measurable N)

/-- E0b is a conclusion of the actual original weak radial J-STRICT theorem.
The radius is the supremum of the actual positivity radii, not an arbitrary
scale. The single origin and the sphere are handled in the a.e. class. -/
theorem radialNormalizedProfile_ballProfile {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : 2 < params.p) :
    BallProfile (radialNormalizedProfile params w) := by
  letI : Nonempty (Fin params.N) := ⟨⟨0, hu.isAdmissible.N_pos⟩⟩
  have hR : 0 < w.supportRadius :=
    w.supportRadius_pos hu.isAdmissible hu.isSolution hp2
  have hL := jumpValue_pos hp2 hu.isAdmissible.q_gt_p
  have hjump := (w.jump_law_of_groundState hu hp2).2.1
  have hrep :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Space params.N)) hR.ne').ae w.ae_eq
  have hz := (Measure.quasiMeasurePreserving_smul (volume : Measure (Space params.N)) hR.ne').ae
    (w.ae_zero_outside_ball hu.isAdmissible hu.isSolution hp2)
  have hne : ∀ᵐ x ∂lebesgue params.N, x ≠ 0 := by
    simpa [lebesgue] using (volume : Measure (Space params.N)).ae_ne (0 : Space params.N)
  unfold BallProfile
  filter_upwards [hrep, hz, hne] with x hx hxzero hxne
  have hnorm : ‖w.supportRadius • x‖ = w.supportRadius * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  constructor
  · intro hxb
    have hxlt : ‖x‖ < 1 := by
      simpa only [unitBall, Metric.mem_ball, dist_zero_right] using hxb
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    have hinside : ‖w.supportRadius • x‖ < w.supportRadius := by
      rw [hnorm]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hxlt hR
    have hlow : BoundaryScalar.jumpValue params.p params.q ≤ u (w.supportRadius • x) := by
      rw [hx, ← hjump]
      exact w.innerTrace_le_radial hR (by rw [hnorm]; exact mul_pos hR hxpos) hinside
    change 1 ≤ u (w.supportRadius • x) / BoundaryScalar.jumpValue params.p params.q
    exact (le_div_iff₀ hL).mpr (by simpa only [one_mul] using hlow)
  · intro hxb
    have hxge : 1 ≤ ‖x‖ := by
      simpa only [unitBall, Metric.mem_ball, dist_zero_right, not_lt] using hxb
    have hout : w.supportRadius ≤ ‖w.supportRadius • x‖ := by
      rw [hnorm]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hxge hR.le
    change u (w.supportRadius • x) / BoundaryScalar.jumpValue params.p params.q = 0
    rw [hxzero hout, zero_div]

theorem radialNormalizedProfile_admissible {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : 2 < params.p) :
    AdmissibleFunction params (radialNormalizedProfile params w) :=
  normalizedProfile_admissible hu.isSolution.1
    (w.supportRadius_pos hu.isAdmissible hu.isSolution hp2) _

private theorem moment_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {r : ℝ} (hr : 0 < r) (hf : MemLp f (ENNReal.ofReal r) μ) :
    Integrable (fun x => |f x| ^ r) μ := by
  simpa only [ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs] using
    hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top

/-- Actual finite-measure Holder, before its unit-ball specialization. -/
theorem finite_volume_holder {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {q : ℝ} (hq : 2 < q)
    (hf : MemLp f (ENNReal.ofReal q) μ) :
    (∫ x, |f x| ^ 2 ∂μ) ≤
      (μ.real univ) ^ (1 - 2 / q) * (∫ x, |f x| ^ q ∂μ) ^ (2 / q) := by
  have hq0 : 0 < q := by linarith
  have hq2 : 0 < q - 2 := sub_pos.mpr hq
  have hc : (q / 2).HolderConjugate (q / (q - 2)) := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨by linarith, ?_⟩
    field_simp [hq0.ne', hq2.ne'] <;> ring
  have hf2 : MemLp (fun x => |f x| ^ 2) (ENNReal.ofReal (q / 2)) μ := by
    simpa [Real.norm_eq_abs, Real.rpow_two, ENNReal.ofReal_div_of_pos two_pos] using
      hf.norm_rpow_div (2 : ℝ≥0∞)
  have hpower (x : α) : (|f x| ^ 2 : ℝ) ^ (q / 2) = |f x| ^ q := by
    rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  have hfirst : 1 / (q / 2) = 2 / q := by field_simp [hq0.ne']
  have hsecond : 1 / (q / (q - 2)) = 1 - 2 / q := by
    field_simp [hq0.ne', hq2.ne'] <;> ring
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (Eventually.of_forall fun x => sq_nonneg |f x|)
    (Eventually.of_forall fun _ => (zero_le_one : (0 : ℝ) ≤ 1))
    hf2 (memLp_const (1 : ℝ) : MemLp (fun _ : α => (1 : ℝ))
      (ENNReal.ofReal (q / (q - 2))) μ)
  simpa only [hpower, Real.one_rpow, mul_one, one_mul, integral_const, smul_eq_mul,
    hfirst, hsecond, mul_comm] using hh

theorem moment_eq_unitBall_integral {N : ℕ} {w : Profile N} {r : ℝ}
    (hr : 0 < r) (hw : BallProfile w) :
    localLq r w = ∫ x in unitBall N, |w x| ^ r ∂lebesgue N := by
  rw [← integral_indicator (unitBall_measurable N)]
  unfold localLq absPow
  apply integral_congr_ae
  filter_upwards [hw] with x hx
  by_cases hxb : x ∈ unitBall N
  · rw [indicator_of_mem hxb]
  · rw [indicator_of_notMem hxb, hx.2 hxb, abs_zero, Real.zero_rpow hr.ne']

theorem mass_eq_unitBall_integral {N : ℕ} {w : Profile N} (hw : BallProfile w) :
    massL2 w = ∫ x in unitBall N, |w x| ^ 2 ∂lebesgue N := by
  simpa only [localLq, absPow, massL2, Real.rpow_two] using
    moment_eq_unitBall_integral (by norm_num : (0 : ℝ) < 2) hw

theorem ballVolume_le_moment {N : ℕ} {w : Profile N} {r : ℝ}
    (hr : 0 < r) (hw : BallProfile w) (hlp : MemLp w (ENNReal.ofReal r) (lebesgue N)) :
    ballVolume N ≤ localLq r w := by
  rw [← ballIndicator_integral]
  apply integral_mono_ae (ballIndicator_integrable N) (moment_integrable hr hlp)
  filter_upwards [hw] with x hx
  by_cases hxb : x ∈ unitBall N
  · rw [ballIndicator, indicator_of_mem hxb]
    exact Real.one_le_rpow (le_trans (hx.1 hxb) (le_abs_self _)) hr.le
  · rw [ballIndicator, indicator_of_notMem hxb]
    exact Real.rpow_nonneg (abs_nonneg _) _

theorem ballVolume_le_mass {N : ℕ} {w : Profile N} (hw : BallProfile w)
    (hlp : MemLp w 2 (lebesgue N)) : ballVolume N ≤ massL2 w := by
  have hlpr : MemLp w (ENNReal.ofReal 2) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hlp
  simpa only [localLq, absPow, massL2, Real.rpow_two, ENNReal.ofReal_ofNat] using
    ballVolume_le_moment (by norm_num : (0 : ℝ) < 2) hw hlpr

private theorem upper_moments_of_holder {q a b omega eta : ℝ}
    (hq : 2 < q) (ha : 0 < a) (homega : 0 < omega) (heta : 0 ≤ eta)
    (hratio : b = (1 + eta) * a)
    (hh : a ≤ omega ^ (1 - 2 / q) * b ^ (2 / q)) :
    a ≤ omega * (1 + eta) ^ (2 / (q - 2)) ∧
      b ≤ omega * (1 + eta) ^ (q / (q - 2)) := by
  have hq0 : 0 < q := by linarith
  have hq2 : 0 < q - 2 := sub_pos.mpr hq
  have ht : 0 < 1 + eta := by linarith
  have hb : 0 < 1 - 2 / q := by
    have h : 2 / q < 1 := (div_lt_one hq0).mpr hq
    linarith
  have hcancel : 2 / (q - 2) * (1 - 2 / q) = 2 / q := by
    field_simp [hq0.ne', hq2.ne'] <;> ring
  have hleft : a ^ (1 - 2 / q) = a / a ^ (2 / q) := by
    rw [Real.rpow_sub ha, Real.rpow_one]
  have hright : (omega * (1 + eta) ^ (2 / (q - 2))) ^ (1 - 2 / q) =
      omega ^ (1 - 2 / q) * (1 + eta) ^ (2 / q) := by
    rw [Real.mul_rpow homega.le (Real.rpow_nonneg ht.le _),
      ← Real.rpow_mul ht.le, hcancel]
  have hupper : a ≤ omega * (1 + eta) ^ (2 / (q - 2)) := by
    apply (Real.rpow_le_rpow_iff ha.le
      (mul_nonneg homega.le (Real.rpow_nonneg ht.le _)) hb).mp
    rw [hleft, hright]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos ha (2 / q))).mpr
    rw [hratio, Real.mul_rpow ht.le ha.le] at hh
    simpa only [mul_assoc] using hh
  refine ⟨hupper, ?_⟩
  have hexp : q / (q - 2) = 1 + 2 / (q - 2) := by
    field_simp [hq2.ne'] <;> ring
  calc
    b = (1 + eta) * a := hratio
    _ ≤ (1 + eta) * (omega * (1 + eta) ^ (2 / (q - 2))) :=
      mul_le_mul_of_nonneg_left hupper ht.le
    _ = omega * (1 + eta) ^ (q / (q - 2)) := by
      rw [hexp, Real.rpow_add ht, Real.rpow_one]
      ring

/-- E1a: no Holder or integral conclusion is postulated for this consumer. -/
theorem ball_moment_bounds {N : ℕ} {w : Profile N} {q eta : ℝ}
    (hq : 2 < q) (hw2 : MemLp w 2 (lebesgue N))
    (hwq : MemLp w (ENNReal.ofReal q) (lebesgue N))
    (hw : BallProfile w) (heta : 0 ≤ eta)
    (hratio : localLq q w / massL2 w = 1 + eta) :
    (ballVolume N ≤ massL2 w ∧
      massL2 w ≤ ballVolume N * (1 + eta) ^ (2 / (q - 2))) ∧
    (ballVolume N ≤ localLq q w ∧
      localLq q w ≤ ballVolume N * (1 + eta) ^ (q / (q - 2))) := by
  have hq0 : 0 < q := by linarith
  have hlo := ballVolume_le_mass hw hw2
  have hA : 0 < massL2 w := (ballVolume_pos N).trans_le hlo
  have hrestrict : MemLp w (ENNReal.ofReal q) ((lebesgue N).restrict (unitBall N)) :=
    hwq.mono_measure Measure.restrict_le_self
  have hh : massL2 w ≤ ballVolume N ^ (1 - 2 / q) * localLq q w ^ (2 / q) := by
    rw [mass_eq_unitBall_integral hw, moment_eq_unitBall_integral hq0 hw]
    simpa only [ballVolume, measureReal_restrict_apply_univ] using
      finite_volume_holder hq hrestrict
  have hbalance := (div_eq_iff hA.ne').mp hratio
  obtain ⟨hAup, hBup⟩ := upper_moments_of_holder hq hA (ballVolume_pos N) heta hbalance hh
  exact ⟨⟨hlo, hAup⟩, ⟨ballVolume_le_moment hq0 hw hwq, hBup⟩⟩

theorem rpow_sub_one_le {t r : ℝ} (ht : 1 ≤ t) (hr : 1 ≤ r) :
    (t - 1) ^ r ≤ t ^ r - 1 := by
  have h := Real.add_rpow_le_rpow_add (sub_nonneg.mpr ht) (zero_le_one : (0 : ℝ) ≤ 1) hr
  simpa only [sub_add_cancel, Real.one_rpow, le_sub_iff_add_le] using h

theorem profileError_nonneg {N : ℕ} (r : ℝ) (w : Profile N) : 0 ≤ profileError r w :=
  localLq_nonneg _ _

/-- E1b before moment substitution: the entire original-space error integral
is bounded, and its integrability follows from genuine MemLp data. -/
theorem profileError_le_moment_sub_volume {N : ℕ} {w : Profile N} {r : ℝ}
    (hr : 1 ≤ r) (hw : BallProfile w)
    (hlp : MemLp w (ENNReal.ofReal r) (lebesgue N)) :
    profileError r w ≤ localLq r w - ballVolume N := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hdiff : MemLp (fun x => w x - ballIndicator N x)
      (ENNReal.ofReal r) (lebesgue N) := by
    simpa only [Pi.sub_def] using hlp.sub (ballIndicator_memLp N (ENNReal.ofReal r))
  unfold profileError localLq absPow
  rw [← ballIndicator_integral,
    ← integral_sub (moment_integrable hr0 hlp) (ballIndicator_integrable N)]
  apply integral_mono_ae (moment_integrable hr0 hdiff)
    ((moment_integrable hr0 hlp).sub (ballIndicator_integrable N))
  filter_upwards [hw] with x hx
  change |w x - ballIndicator N x| ^ r ≤ |w x| ^ r - ballIndicator N x
  by_cases hxb : x ∈ unitBall N
  · have ht := hx.1 hxb
    rw [ballIndicator, indicator_of_mem hxb, abs_of_nonneg (sub_nonneg.mpr ht),
      abs_of_nonneg (zero_le_one.trans ht)]
    exact rpow_sub_one_le ht hr
  · rw [ballIndicator, indicator_of_notMem hxb, hx.2 hxb]
    simp only [sub_zero, abs_zero, Real.zero_rpow hr0.ne', sub_self, le_refl]

theorem ball_profile_error_bounds {N : ℕ} {w : Profile N} {q eta : ℝ}
    (hq : 2 < q) (hw2 : MemLp w 2 (lebesgue N))
    (hwq : MemLp w (ENNReal.ofReal q) (lebesgue N))
    (hw : BallProfile w) (heta : 0 ≤ eta)
    (hratio : localLq q w / massL2 w = 1 + eta) :
    profileError 2 w ≤ ballVolume N * ((1 + eta) ^ (2 / (q - 2)) - 1) ∧
      profileError q w ≤ ballVolume N * ((1 + eta) ^ (q / (q - 2)) - 1) := by
  have hm := ball_moment_bounds hq hw2 hwq hw heta hratio
  have hw2r : MemLp w (ENNReal.ofReal 2) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hw2
  have htwo : profileError 2 w ≤ massL2 w - ballVolume N := by
    simpa only [localLq, absPow, massL2, Real.rpow_two, ENNReal.ofReal_ofNat] using
      profileError_le_moment_sub_volume (by norm_num : (1 : ℝ) ≤ 2) hw hw2r
  have hqerr := profileError_le_moment_sub_volume (by linarith : 1 ≤ q) hw hwq
  constructor <;> nlinarith only [htwo, hqerr, hm.1.2, hm.2.2]

theorem radial_ground_profile_error_bounds {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 < delta)
    (hmajor : delta ≤ deltaMajorant N p q) {u : Profile N}
    (hu : IsGroundState (nearNParameters N p q delta) u) (w : WeakRadialWitness u) :
    profileError 2 (radialNormalizedProfile (nearNParameters N p q delta) w) ≤
        ballVolume N * ((1 + eta N p q delta) ^ (2 / (q - 2)) - 1) ∧
      profileError q (radialNormalizedProfile (nearNParameters N p q delta) w) ≤
        ballVolume N * ((1 + eta N p q delta) ^ (q / (q - 2)) - 1) := by
  have hR := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hw := radialNormalizedProfile_admissible w hu hp
  have hshape := radialNormalizedProfile_ballProfile w hu hp
  have hratio := normalized_ground_moment_ratio hN hp hpq hdelta hmajor hu hR
  exact ball_profile_error_bounds (by linarith : 2 < q) hw.1 hw.2 hshape
    (eta_nonneg hN hp hpq hdelta.le hmajor) hratio

private theorem saturation_error_tendsto_zero {ι : Type*} {l : Filter ι}
    {N : ℕ} {p q : ℝ} (hN : 1 ≤ N) (hp : 2 < p) (hpq : p < q)
    {delta : ι → ℝ} (hdelta : Tendsto delta l (𝓝 0)) (r : ℝ) :
    Tendsto (fun i => ballVolume N * ((1 + eta N p q (delta i)) ^ (r / (q - 2)) - 1))
      l (𝓝 0) := by
  have het := (eta_tendsto_zero hN hp hpq).comp hdelta
  have ht : Tendsto (fun i => 1 + eta N p q (delta i)) l (𝓝 1) := by
    simpa using tendsto_const_nhds.add het
  have hpw := (Real.continuousAt_rpow_const 1 (r / (q - 2)) (Or.inl one_ne_zero)).tendsto.comp ht
  have hone : Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
  have hsub : Tendsto (fun i => (1 + eta N p q (delta i)) ^ (r / (q - 2)) - 1)
      l (𝓝 0) := by
    simpa only [Function.comp_def, Pi.sub_apply, Real.one_rpow, sub_self] using hpw.sub hone
  simpa only [mul_zero] using hsub.const_mul (ballVolume N)

/-- E1, universal whole-family integral formulation of strong L2 and Lq
convergence. The weak radial representative is arbitrary for every actual
state; no selected local branch or compactness subsequence is involved. -/
theorem all_radial_ground_profile_error_tendsto_zero {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 2 < p) (hpq : p < q)
    (delta : ι → ℝ) (u : ι → Profile N) (w : ∀ i, WeakRadialWitness (u i))
    (hdelta : Tendsto delta l (𝓝 0))
    (hrange : ∀ᶠ i in l, 0 < delta i ∧ delta i ≤ deltaMajorant N p q)
    (hu : ∀ᶠ i in l, IsGroundState (nearNParameters N p q (delta i)) (u i)) :
    Tendsto (fun i => profileError 2
      (radialNormalizedProfile (nearNParameters N p q (delta i)) (w i))) l (𝓝 0) ∧
    Tendsto (fun i => profileError q
      (radialNormalizedProfile (nearNParameters N p q (delta i)) (w i))) l (𝓝 0) := by
  have herr : ∀ᶠ i in l,
      profileError 2 (radialNormalizedProfile (nearNParameters N p q (delta i)) (w i)) ≤
        ballVolume N * ((1 + eta N p q (delta i)) ^ (2 / (q - 2)) - 1) ∧
      profileError q (radialNormalizedProfile (nearNParameters N p q (delta i)) (w i)) ≤
        ballVolume N * ((1 + eta N p q (delta i)) ^ (q / (q - 2)) - 1) := by
    filter_upwards [hrange, hu] with i hi hui
    exact radial_ground_profile_error_bounds hN hp hpq hi.1 hi.2 hui (w i)
  constructor
  · exact squeeze_zero' (Eventually.of_forall fun i => profileError_nonneg _ _)
      (herr.mono fun _ h => h.1) (saturation_error_tendsto_zero hN hp hpq hdelta 2)
  · exact squeeze_zero' (Eventually.of_forall fun i => profileError_nonneg _ _)
      (herr.mono fun _ h => h.2) (saturation_error_tendsto_zero hN hp hpq hdelta q)

/-- The error integrals correspond to the actual real-valued Lp norms.
The MemLp input also proves that the difference has a finite Lp norm. -/
theorem profileError_lpNorm {N : ℕ} {w : Profile N} {r : ℝ}
    (hr : 0 < r) (hlp : MemLp w (ENNReal.ofReal r) (lebesgue N)) :
    lpNorm (fun x => w x - ballIndicator N x) (ENNReal.ofReal r) (lebesgue N) =
      (profileError r w) ^ r⁻¹ := by
  have hdiff : MemLp (fun x => w x - ballIndicator N x)
      (ENNReal.ofReal r) (lebesgue N) := by
    simpa only [Pi.sub_def] using hlp.sub (ballIndicator_memLp N (ENNReal.ofReal r))
  simpa only [ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs, profileError, localLq, absPow] using
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hr)
      ENNReal.ofReal_ne_top hdiff.aestronglyMeasurable

private theorem lpNorm_tendsto_zero_of_profileError {ι : Type*} {l : Filter ι}
    {N : ℕ} {r : ℝ} (hr : 0 < r) {w : ι → Profile N}
    (hlp : ∀ᶠ i in l, MemLp (w i) (ENNReal.ofReal r) (lebesgue N))
    (herr : Tendsto (fun i => profileError r (w i)) l (𝓝 0)) :
    Tendsto (fun i => lpNorm (fun x => w i x - ballIndicator N x)
      (ENNReal.ofReal r) (lebesgue N)) l (𝓝 0) := by
  have hpow := (Real.continuousAt_rpow_const 0 r⁻¹
    (Or.inr (inv_nonneg.mpr hr.le))).tendsto.comp herr
  have hlim : Tendsto (fun i => (profileError r (w i)) ^ r⁻¹) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (inv_ne_zero hr.ne')] using hpow
  apply hlim.congr'
  filter_upwards [hlp] with i hi
  exact (profileError_lpNorm hr hi).symm

set_option maxHeartbeats 800000 in
/-- The actual all-choice strong L2 and Lq conclusion in standard real Lp
norm formulation, with finiteness derived for every eventual original state. -/
theorem all_radial_ground_profile_lpNorm_tendsto_zero {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 2 < p) (hpq : p < q)
    (delta : ι → ℝ) (u : ι → Profile N) (w : ∀ i, WeakRadialWitness (u i))
    (hdelta : Tendsto delta l (𝓝 0))
    (hrange : ∀ᶠ i in l, 0 < delta i ∧ delta i ≤ deltaMajorant N p q)
    (hu : ∀ᶠ i in l, IsGroundState (nearNParameters N p q (delta i)) (u i)) :
    Tendsto (fun i => lpNorm (fun x =>
      radialNormalizedProfile (nearNParameters N p q (delta i)) (w i) x - ballIndicator N x)
      2 (lebesgue N)) l (𝓝 0) ∧
    Tendsto (fun i => lpNorm (fun x =>
      radialNormalizedProfile (nearNParameters N p q (delta i)) (w i) x - ballIndicator N x)
      (ENNReal.ofReal q) (lebesgue N)) l (𝓝 0) := by
  let v : ι → Profile N := fun i =>
    radialNormalizedProfile (nearNParameters N p q (delta i)) (w i)
  obtain ⟨h2, hq⟩ :=
    all_radial_ground_profile_error_tendsto_zero hN hp hpq delta u w hdelta hrange hu
  have h2v : Tendsto (fun i => profileError 2 (v i)) l (𝓝 0) := h2
  have hqv : Tendsto (fun i => profileError q (v i)) l (𝓝 0) := hq
  have had : ∀ᶠ i in l, MemLp (v i) 2 (lebesgue N) ∧
      MemLp (v i) (ENNReal.ofReal q) (lebesgue N) := by
    apply hu.mono
    intro i hi
    have h : AdmissibleFunction (nearNParameters N p q (delta i)) (v i) :=
      radialNormalizedProfile_admissible
        (params := nearNParameters N p q (delta i)) (u := u i) (w i) hi hp
    exact h
  have h2lp : ∀ᶠ i in l, MemLp (v i) (ENNReal.ofReal 2) (lebesgue N) := by
    rw [ENNReal.ofReal_ofNat]
    exact had.mono fun _ h => h.1
  have h2norm := lpNorm_tendsto_zero_of_profileError (w := v)
    (by norm_num : (0 : ℝ) < 2) h2lp h2v
  have hqnorm := lpNorm_tendsto_zero_of_profileError (w := v)
    (by linarith : 0 < q) (had.mono fun _ h => h.2) hqv
  rw [ENNReal.ofReal_ofNat] at h2norm
  exact ⟨h2norm, hqnorm⟩

end TfcTf000.Endpoint
end
end

-- Conjectures.Tfc.Tf004.EndpointEquation
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The actual alpha-to-N normalized equation and scalar inverse branch

F028, existing source E2. Every physical consumer uses the original ground
state, its actual weak radial support radius, and the jump value proved by
J-STRICT. The literal original Gamma-Riesz coefficient is retained.
The separate endpoint kernel modules own uniform kernel error estimates.
No uniform profile bound, pair contraction, symmetry or uniqueness is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.Endpoint

open RadialBoundary BoundaryScalar

def bareKernelPotential (N : ℕ) (delta : ℝ) (rho : Profile N) (x : Space N) : ℝ :=
  ∫ y, ‖x - y‖ ^ (-delta) * rho y ∂lebesgue N

def kernelMass {N : ℕ} (rho : Profile N) : ℝ := ∫ y, rho y ∂lebesgue N

def kernelDeviation (N : ℕ) (delta : ℝ) (rho : Profile N) (x : Space N) : ℝ :=
  bareKernelPotential N delta rho x - kernelMass rho

theorem normalizedProfile_reconstruct {N : ℕ} (u : Profile N) {R L : ℝ}
    (hR : 0 < R) (hL : 0 < L) :
    u = fun y => L * dilate R (normalizedProfile R L u) y := by
  funext y
  simp only [dilate, normalizedProfile, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  field_simp [hL.ne']

theorem potential_const_mul (params : Parameters) (u : Profile params.N)
    {L : ℝ} (hL : 0 < L) (x : Space params.N) :
    potential params (fun y => L * u y) x = L ^ params.p * potential params u x := by
  unfold potential
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [absPow, abs_mul, abs_of_pos hL, Real.mul_rpow hL.le (abs_nonneg (u y))]
  ring

/-- Physical pointwise scaling, with the actual original exponent alpha. -/
theorem potential_normalizedProfile_smul (params : Parameters) (u : Profile params.N)
    {R L : ℝ} (hR : 0 < R) (hL : 0 < L) (x : Space params.N) :
    potential params u (R • x) = L ^ params.p * R ^ params.alpha *
      potential params (normalizedProfile R L u) x := by
  calc
    potential params u (R • x) =
        potential params (fun y => L * dilate R (normalizedProfile R L u) y) (R • x) := by
      conv_lhs => rw [normalizedProfile_reconstruct u hR hL]
    _ = L ^ params.p * potential params (dilate R (normalizedProfile R L u)) (R • x) :=
      potential_const_mul params _ hL _
    _ = L ^ params.p * R ^ params.alpha * potential params (normalizedProfile R L u) x := by
      rw [potential_dilate_smul params _ hR]
      ring

/-- Only the actual null singular point is removed in this Gamma factorization. -/
theorem potential_eq_Gamma_bareKernel {N : ℕ} (hN : 1 ≤ N) (p q delta : ℝ)
    (v : Profile N) (x : Space N) :
    potential (nearNParameters N p q delta) v x =
      rieszConstant N ((N : ℝ) - delta) * bareKernelPotential N delta (absPow p v) x := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hne : ∀ᵐ y ∂lebesgue N, y ≠ x := by
    simpa [lebesgue] using (volume : Measure (Space N)).ae_ne x
  change (∫ y : Space N, rieszKernel N ((N : ℝ) - delta) (x - y) * absPow p v y
    ∂lebesgue N) = rieszConstant N ((N : ℝ) - delta) *
      ∫ y : Space N, ‖x - y‖ ^ (-delta) * absPow p v y ∂lebesgue N
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hne] with y hy
  have hxy : x - y ≠ 0 := fun h => hy (sub_eq_zero.mp h).symm
  change rieszKernel N ((N : ℝ) - delta) (x - y) * absPow p v y = _
  rw [rieszKernel_eq_of_ne_zero N ((N : ℝ) - delta) hxy]
  rw [show (N : ℝ) - delta - (N : ℝ) = -delta by ring]
  ring

theorem boundaryNonlinearity_pos {p q s : ℝ} (hs : 0 < s) :
    0 < boundaryNonlinearity p q s := by
  exact add_pos (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos hs _)

/-- E2a with the exact true support normalization. -/
theorem radial_ground_potential_scale {N : ℕ} {p q delta : ℝ} (hp : 2 < p)
    {u : Profile N} (hu : IsGroundState (nearNParameters N p q delta) u)
    (w : WeakRadialWitness u) (x : Space N) :
    potential (nearNParameters N p q delta) u (w.supportRadius • x) =
      rieszConstant N ((N : ℝ) - delta) * (jumpValue p q) ^ p *
        w.supportRadius ^ ((N : ℝ) - delta) *
        bareKernelPotential N delta
          (absPow p (radialNormalizedProfile (nearNParameters N p q delta) w)) x := by
  have hR := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hL : 0 < jumpValue p q := jumpValue_pos hp hu.isAdmissible.q_gt_p
  have hN : 1 ≤ N := hu.isAdmissible.1
  have hscale := potential_normalizedProfile_smul (nearNParameters N p q delta) u hR hL x
  change potential (nearNParameters N p q delta) u (w.supportRadius • x) =
    (jumpValue p q) ^ p * w.supportRadius ^ ((N : ℝ) - delta) *
      potential (nearNParameters N p q delta)
        (normalizedProfile w.supportRadius (jumpValue p q) u) x at hscale
  have hbare := potential_eq_Gamma_bareKernel hN p q delta
    (normalizedProfile w.supportRadius (jumpValue p q) u) x
  have hsub := congrArg (fun V : ℝ => (jumpValue p q) ^ p *
    w.supportRadius ^ ((N : ℝ) - delta) * V) hbare
  have hfull := hscale.trans hsub
  change _ = (jumpValue p q) ^ p * w.supportRadius ^ ((N : ℝ) - delta) *
    (rieszConstant N ((N : ℝ) - delta) * bareKernelPotential N delta
      (absPow p (radialNormalizedProfile (nearNParameters N p q delta) w)) x) at hfull
  dsimp only [nearNParameters] at hfull ⊢
  calc
    _ = _ := hfull
    _ = _ := by ring

/-- E2/E5a uses the INNER trace, not the exterior representative at R*e. -/
theorem radial_ground_boundary_scale {N : ℕ} {p q delta : ℝ} (hp : 2 < p)
    {u : Profile N} (hu : IsGroundState (nearNParameters N p q delta) u)
    (w : WeakRadialWitness u) {e : Space N} (he : ‖e‖ = 1) :
    boundaryNonlinearity p q (jumpValue p q) =
      rieszConstant N ((N : ℝ) - delta) * (jumpValue p q) ^ p *
        w.supportRadius ^ ((N : ℝ) - delta) *
        bareKernelPotential N delta
          (absPow p (radialNormalizedProfile (nearNParameters N p q delta) w)) e := by
  have hR := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hnorm : ‖w.supportRadius • e‖ = w.supportRadius := by
    rw [norm_smul, Real.norm_eq_abs, he, mul_one]
    exact abs_of_pos hR
  have ht := w.potential_eq_on_support_sphere hu.isAdmissible hu.isSolution hp
    (w.supportRadius • e) hnorm
  rw [(w.jump_law_of_groundState hu hp).2.1] at ht
  exact ht.symm.trans (radial_ground_potential_scale hp hu w e)

theorem radial_ground_boundary_kernel_pos {N : ℕ} {p q delta : ℝ} (hp : 2 < p)
    {u : Profile N} (hu : IsGroundState (nearNParameters N p q delta) u)
    (w : WeakRadialWitness u) {e : Space N} (he : ‖e‖ = 1) :
    0 < bareKernelPotential N delta
      (absPow p (radialNormalizedProfile (nearNParameters N p q delta) w)) e := by
  have hR := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hL := jumpValue_pos hp hu.isAdmissible.q_gt_p
  have hcoeff : 0 < rieszConstant N ((N : ℝ) - delta) * (jumpValue p q) ^ p *
      w.supportRadius ^ ((N : ℝ) - delta) :=
    mul_pos (mul_pos (rieszConstant_pos hu.isAdmissible.alpha_pos hu.isAdmissible.alpha_lt_N)
      (Real.rpow_pos_of_pos hL _)) (Real.rpow_pos_of_pos hR _)
  have hb := radial_ground_boundary_scale hp hu w he
  by_contra h
  have hnon := mul_nonpos_of_nonneg_of_nonpos hcoeff.le (le_of_not_gt h)
  rw [← hb] at hnon
  exact (not_le_of_gt (boundaryNonlinearity_pos hL)) hnon

/-- Finiteness of the actual boundary row follows from its proved positive
integral; no finiteness oracle is supplied. -/
theorem radial_ground_boundary_kernel_integrable {N : ℕ} {p q delta : ℝ} (hp : 2 < p)
    {u : Profile N} (hu : IsGroundState (nearNParameters N p q delta) u)
    (w : WeakRadialWitness u) {e : Space N} (he : ‖e‖ = 1) :
    Integrable (fun y => ‖e - y‖ ^ (-delta) *
      absPow p (radialNormalizedProfile (nearNParameters N p q delta) w) y) (lebesgue N) :=
  Integrable.of_integral_ne_zero (radial_ground_boundary_kernel_pos hp hu w he).ne'

/-- E2b is derived from the literal original equation and the actual boundary
relation. Only centered weak radial ground-state hypotheses are supplied. -/
theorem radial_ground_normalized_equation {N : ℕ} {p q delta : ℝ} (hp : 2 < p)
    {u : Profile N} (hu : IsGroundState (nearNParameters N p q delta) u)
    (w : WeakRadialWitness u) {e : Space N} (he : ‖e‖ = 1) :
    ∀ᵐ x ∂lebesgue N, x ∈ unitBall N →
      boundaryNonlinearity p q
          (jumpValue p q * radialNormalizedProfile (nearNParameters N p q delta) w x) /
          boundaryNonlinearity p q (jumpValue p q) =
        bareKernelPotential N delta
            (absPow p (radialNormalizedProfile (nearNParameters N p q delta) w)) x /
          bareKernelPotential N delta
            (absPow p (radialNormalizedProfile (nearNParameters N p q delta) w)) e := by
  let L := jumpValue p q
  let R := w.supportRadius
  let v := radialNormalizedProfile (nearNParameters N p q delta) w
  let c := rieszConstant N ((N : ℝ) - delta) * L ^ p * R ^ ((N : ℝ) - delta)
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hL : 0 < L := jumpValue_pos hp hu.isAdmissible.q_gt_p
  have hc : 0 < c :=
    mul_pos (mul_pos (rieszConstant_pos hu.isAdmissible.alpha_pos hu.isAdmissible.alpha_lt_N)
      (Real.rpow_pos_of_pos hL _)) (Real.rpow_pos_of_pos hR _)
  have hD : 0 < bareKernelPotential N delta (absPow p v) e :=
    radial_ground_boundary_kernel_pos hp hu w he
  have hb : boundaryNonlinearity p q L = c * bareKernelPotential N delta (absPow p v) e :=
    radial_ground_boundary_scale hp hu w he
  have heq := (Measure.quasiMeasurePreserving_smul
    (volume : Measure (Space N)) hR.ne').ae hu.isSolution.2.2.2
  have hs := radialNormalizedProfile_ballProfile w hu hp
  filter_upwards [heq, hs] with x hx hxs hxb
  have hxv : 1 ≤ v x := hxs.1 hxb
  have hv : L * v x = u (R • x) := by
    change L * (u (R • x) / L) = u (R • x)
    field_simp [hL.ne']
  have hux : 0 < u (R • x) := by
    rw [← hv]
    exact mul_pos hL (zero_lt_one.trans_le hxv)
  have hxscalar : potential (nearNParameters N p q delta) u (R • x) =
      boundaryNonlinearity p q (L * v x) := by
    rw [hv]
    exact boundaryNonlinearity_of_equation hux hx
  have hxscale : boundaryNonlinearity p q (L * v x) =
      c * bareKernelPotential N delta (absPow p v) x :=
    hxscalar.symm.trans (radial_ground_potential_scale hp hu w x)
  change boundaryNonlinearity p q (L * v x) / boundaryNonlinearity p q L =
    bareKernelPotential N delta (absPow p v) x / bareKernelPotential N delta (absPow p v) e
  rw [hxscale, hb]
  field_simp [hc.ne', hD.ne'] <;> ring

private theorem jump_bracket {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    -(p - 2) + (q - p) * (jumpValue p q) ^ (q - 2) = (p - 2) * (q - 2) / 2 := by
  rw [jumpValue_power hp hpq]
  field_simp [(sub_pos.mpr hpq).ne'] <;> ring

private theorem jump_bracket_le {p q s : ℝ} (hp : 2 < p) (hpq : p < q)
    (hs : jumpValue p q ≤ s) :
    (p - 2) * (q - 2) / 2 ≤ -(p - 2) + (q - p) * s ^ (q - 2) := by
  have hpow := Real.rpow_le_rpow (jumpValue_pos hp hpq).le hs (by linarith : 0 ≤ q - 2)
  have h := mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hpq.le)
  rw [← jump_bracket hp hpq]
  linarith

theorem boundary_derivative_pos_on_jump_branch {p q s : ℝ} (hp : 2 < p)
    (hpq : p < q) (hs : jumpValue p q ≤ s) :
    0 < deriv (boundaryNonlinearity p q) s := by
  have hs0 : 0 < s := (jumpValue_pos hp hpq).trans_le hs
  rw [(hasDerivAt_boundaryNonlinearity hs0).deriv]
  apply mul_pos (Real.rpow_pos_of_pos hs0 _)
  exact (div_pos (mul_pos (sub_pos.mpr hp) (by linarith : 0 < q - 2)) two_pos).trans_le
    (jump_bracket_le hp hpq hs)

theorem boundary_strictMonoOn_jump_branch {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    StrictMonoOn (boundaryNonlinearity p q) (Ici (jumpValue p q)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro s hs
    exact (hasDerivAt_boundaryNonlinearity ((jumpValue_pos hp hpq).trans_le hs)).continuousAt.continuousWithinAt
  · intro s hs
    exact boundary_derivative_pos_on_jump_branch hp hpq (interior_subset hs)

/-- A parameter-only positive lower derivative bound on the captured branch. -/
def inverseSlope (p q : ℝ) : ℝ :=
  (2 * jumpValue p q) ^ (1 - p) * (p - 2) * (q - 2) / 2

theorem inverseSlope_pos {p q : ℝ} (hp : 2 < p) (hpq : p < q) : 0 < inverseSlope p q :=
  div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (mul_pos two_pos (jumpValue_pos hp hpq)) _)
    (sub_pos.mpr hp)) (by linarith)) two_pos

theorem inverseSlope_le_deriv {p q s : ℝ} (hp : 2 < p) (hpq : p < q)
    (hs : s ∈ Icc (jumpValue p q) (2 * jumpValue p q)) :
    inverseSlope p q ≤ deriv (boundaryNonlinearity p q) s := by
  have hs0 : 0 < s := (jumpValue_pos hp hpq).trans_le hs.1
  have hpow := Real.rpow_le_rpow_of_nonpos hs0 hs.2 (by linarith : 1 - p ≤ 0)
  have hb := jump_bracket_le hp hpq hs.1
  rw [(hasDerivAt_boundaryNonlinearity hs0).deriv]
  calc
    inverseSlope p q = (2 * jumpValue p q) ^ (1 - p) * ((p - 2) * (q - 2) / 2) := by
      unfold inverseSlope
      ring
    _ ≤ s ^ (1 - p) * (-(p - 2) + (q - p) * s ^ (q - 2)) :=
      mul_le_mul hpow hb
        (div_nonneg (mul_nonneg (sub_nonneg.mpr hp.le) (by linarith)) two_pos.le)
        (Real.rpow_nonneg hs0.le _)

/-- The actual lower derivative, rather than an assumed inverse-Lipschitz
estimate, controls every two points of the captured scalar interval. -/
theorem inverseSlope_mul_abs_sub_le {p q s t : ℝ} (hp : 2 < p) (hpq : p < q)
    (hs : s ∈ Icc (jumpValue p q) (2 * jumpValue p q))
    (ht : t ∈ Icc (jumpValue p q) (2 * jumpValue p q)) :
    inverseSlope p q * |s - t| ≤
      |boundaryNonlinearity p q s - boundaryNonlinearity p q t| := by
  have hcont : ContinuousOn (boundaryNonlinearity p q)
      (Icc (jumpValue p q) (2 * jumpValue p q)) := by
    intro a ha
    exact (hasDerivAt_boundaryNonlinearity ((jumpValue_pos hp hpq).trans_le ha.1)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (boundaryNonlinearity p q)
      (interior (Icc (jumpValue p q) (2 * jumpValue p q))) := by
    intro a ha
    exact (hasDerivAt_boundaryNonlinearity
      ((jumpValue_pos hp hpq).trans_le (interior_subset ha).1)).differentiableAt.differentiableWithinAt
  have hgrow := (convex_Icc (jumpValue p q) (2 * jumpValue p q)).mul_sub_le_image_sub_of_le_deriv hcont hdiff
    (fun a ha => inverseSlope_le_deriv hp hpq (interior_subset ha))
  by_cases hst : s ≤ t
  · have h := hgrow s hs t ht hst
    have hf : 0 ≤ boundaryNonlinearity p q t - boundaryNonlinearity p q s :=
      (mul_nonneg (inverseSlope_pos hp hpq).le (sub_nonneg.mpr hst)).trans h
    rw [abs_sub_comm s t, abs_sub_comm (boundaryNonlinearity p q s) (boundaryNonlinearity p q t),
      abs_of_nonneg (sub_nonneg.mpr hst), abs_of_nonneg hf]
    exact h
  · have hts : t ≤ s := le_of_lt (lt_of_not_ge hst)
    have h := hgrow t ht s hs hts
    have hf : 0 ≤ boundaryNonlinearity p q s - boundaryNonlinearity p q t :=
      (mul_nonneg (inverseSlope_pos hp hpq).le (sub_nonneg.mpr hts)).trans h
    rw [abs_of_nonneg (sub_nonneg.mpr hts), abs_of_nonneg hf]
    exact h

end TfcTf000.Endpoint
end
end

-- Conjectures.Tfc.Tf004.OriginalInverse
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Actual scalar inverse branches used by the original Newton regimes

The inverse is constructed on the stated ray by `Function.invFunOn`.
Its arbitrary values outside that ray carry no mathematical claim.
All continuity, smoothness, identities, and density derivatives below use
actual proved injectivity and range of the literal original nonlinearity.

EndpointEquation contributes only its proved p>2 upper-branch derivative
positivity and strict monotonicity. It is targeted-machine accepted and
independently reviewed, pending the enlarged aggregate proof audit.
No original profile, potential, or support premise is added.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace TfcTf000.OriginalPositiveInverse

open BoundaryScalar RadialBoundary

/-- The actual inverse on `[lower,infinity)`. Statements restrict the input
ray; no claim uses its classical default outside the actual image. -/
def branchInverse (p q lower : ℝ) : ℝ → ℝ :=
  Function.invFunOn (boundaryNonlinearity p q) (Ici lower)

def branchDensity (p q lower : ℝ) (t : ℝ) : ℝ :=
  (branchInverse p q lower t) ^ p

theorem boundaryNonlinearity_contDiffAt {p q s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ ∞ (boundaryNonlinearity p q) s := by
  exact (Real.contDiffAt_rpow_const_of_ne hs.ne').add
    (Real.contDiffAt_rpow_const_of_ne hs.ne')

theorem boundaryNonlinearity_tendsto_atTop {p q : ℝ} (hpq : p < q) :
    Tendsto (boundaryNonlinearity p q) atTop atTop := by
  refine tendsto_atTop_mono' atTop (f₁ := fun s : ℝ => s ^ (q - p)) ?_
    (tendsto_rpow_atTop (sub_pos.mpr hpq))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  exact le_add_of_nonneg_left (Real.rpow_nonneg hs (2 - p))

theorem branchInverse_left {p q lower s : ℝ}
    (hm : StrictMonoOn (boundaryNonlinearity p q) (Ici lower)) (hs : lower ≤ s) :
    branchInverse p q lower (boundaryNonlinearity p q s) = s :=
  hm.injOn.leftInvOn_invFunOn hs

theorem branchInverse_mem_and_right {p q lower t : ℝ}
    (hm : StrictMonoOn (boundaryNonlinearity p q) (Ici lower))
    (hc : ContinuousOn (boundaryNonlinearity p q) (Ici lower)) (hpq : p < q)
    (ht : boundaryNonlinearity p q lower ≤ t) :
    lower ≤ branchInverse p q lower t ∧
      boundaryNonlinearity p q (branchInverse p q lower t) = t := by
  have hi := hc.image_Ici_of_monotoneOn hm.monotoneOn
    (boundaryNonlinearity_tendsto_atTop hpq)
  have hmem : t ∈ boundaryNonlinearity p q '' Ici lower := by rw [hi]; exact ht
  exact Function.invFunOn_pos hmem

theorem branchInverse_gt {p q lower t : ℝ}
    (hm : StrictMonoOn (boundaryNonlinearity p q) (Ici lower))
    (hc : ContinuousOn (boundaryNonlinearity p q) (Ici lower)) (hpq : p < q)
    (ht : boundaryNonlinearity p q lower < t) :
    lower < branchInverse p q lower t := by
  obtain ⟨hs, heq⟩ := branchInverse_mem_and_right hm hc hpq ht.le
  apply (hm.lt_iff_lt (self_mem_Ici : lower ∈ Ici lower) hs).mp
  rwa [heq]

/-- Ray inverse continuity also includes the actual endpoint. The order
isomorphism is between two closed rays, so its inherited order topologies
are the actual subspace topologies. -/
theorem branchInverse_continuousOn {p q lower : ℝ}
    (hm : StrictMonoOn (boundaryNonlinearity p q) (Ici lower))
    (hc : ContinuousOn (boundaryNonlinearity p q) (Ici lower)) (hpq : p < q) :
    ContinuousOn (branchInverse p q lower)
      (Ici (boundaryNonlinearity p q lower)) := by
  let f := boundaryNonlinearity p q
  have hi : f '' Ici lower = Ici (f lower) :=
    hc.image_Ici_of_monotoneOn hm.monotoneOn (boundaryNonlinearity_tendsto_atTop hpq)
  let e : Ici lower ≃o Ici (f lower) :=
    (hm.orderIso f (Ici lower)).trans (OrderIso.setCongr _ _ hi)
  have he : Continuous (fun y : Ici (f lower) => (e.symm y : ℝ)) :=
    continuous_subtype_val.comp e.symm.continuous
  apply continuousOn_iff_continuous_restrict.mpr
  convert he using 1
  funext y
  apply hm.injOn
    ((branchInverse_mem_and_right hm hc hpq y.property).1) (e.symm y).property
  have heq : f (e.symm y : ℝ) = y := by
    have h := congrArg Subtype.val (e.apply_symm_apply y)
    exact h
  exact (branchInverse_mem_and_right hm hc hpq y.property).2.trans heq.symm

private theorem contDiffAt_of_eventual_left_inverse {f g : ℝ → ℝ} {s d : ℝ}
    (hf : ContDiffAt ℝ ∞ f s) (hd : HasDerivAt f d s) (hd0 : d ≠ 0)
    (hg : ∀ᶠ x in 𝓝 s, g (f x) = x) : ContDiffAt ℝ ∞ g (f s) := by
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd0)
  have he : HasFDerivAt f (e : ℝ →L[ℝ] ℝ) s := hd.hasFDerivAt_equiv hd0
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hf.hasStrictFDerivAt' he hn
  exact (hf.to_localInverse he hn).congr_of_eventuallyEq (hs.localInverse_unique hg)

theorem branchInverse_contDiffAt_image {p q lower s : ℝ}
    (hm : StrictMonoOn (boundaryNonlinearity p q) (Ici lower))
    (hs : lower < s) (hs0 : 0 < s)
    (hd : deriv (boundaryNonlinearity p q) s ≠ 0) :
    ContDiffAt ℝ ∞ (branchInverse p q lower) (boundaryNonlinearity p q s) := by
  have hf := boundaryNonlinearity_contDiffAt (p := p) (q := q) hs0
  apply contDiffAt_of_eventual_left_inverse hf
    (hasDerivAt_boundaryNonlinearity hs0).differentiableAt.hasDerivAt hd
  filter_upwards [Ioi_mem_nhds hs] with x hx
  exact branchInverse_left hm (Set.mem_Ioi.mp hx).le

theorem branchInverse_contDiffAt {p q lower t : ℝ}
    (hlower : 0 ≤ lower)
    (hm : StrictMonoOn (boundaryNonlinearity p q) (Ici lower))
    (hc : ContinuousOn (boundaryNonlinearity p q) (Ici lower)) (hpq : p < q)
    (hd : ∀ s > lower, 0 < deriv (boundaryNonlinearity p q) s)
    (ht : boundaryNonlinearity p q lower < t) :
    ContDiffAt ℝ ∞ (branchInverse p q lower) t := by
  have hs := branchInverse_gt hm hc hpq ht
  have h := branchInverse_contDiffAt_image hm hs (hlower.trans_lt hs) (hd _ hs).ne'
  rwa [(branchInverse_mem_and_right hm hc hpq ht.le).2] at h

theorem branchInverse_hasDerivAt {p q lower t : ℝ}
    (hlower : 0 ≤ lower)
    (hm : StrictMonoOn (boundaryNonlinearity p q) (Ici lower))
    (hc : ContinuousOn (boundaryNonlinearity p q) (Ici lower)) (hpq : p < q)
    (hd : ∀ s > lower, 0 < deriv (boundaryNonlinearity p q) s)
    (ht : boundaryNonlinearity p q lower < t) :
    HasDerivAt (branchInverse p q lower)
      (deriv (boundaryNonlinearity p q) (branchInverse p q lower t))⁻¹ t := by
  have hs := branchInverse_gt hm hc hpq ht
  have hs0 := hlower.trans_lt hs
  have hf := boundaryNonlinearity_contDiffAt (p := p) (q := q) hs0
  have hstrict := hf.hasStrictDerivAt' (hasDerivAt_boundaryNonlinearity hs0).differentiableAt.hasDerivAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hg : ∀ᶠ x in 𝓝 (branchInverse p q lower t),
      branchInverse p q lower (boundaryNonlinearity p q x) = x := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact branchInverse_left hm (Set.mem_Ioi.mp hx).le
  have h := (hstrict.to_local_left_inverse (hd _ hs).ne' hg).hasDerivAt
  rwa [(branchInverse_mem_and_right hm hc hpq ht.le).2] at h

theorem branchDensity_contDiffAt {p q lower t : ℝ}
    (hlower : 0 ≤ lower)
    (hm : StrictMonoOn (boundaryNonlinearity p q) (Ici lower))
    (hc : ContinuousOn (boundaryNonlinearity p q) (Ici lower)) (hpq : p < q)
    (hd : ∀ s > lower, 0 < deriv (boundaryNonlinearity p q) s)
    (ht : boundaryNonlinearity p q lower < t) :
    ContDiffAt ℝ ∞ (branchDensity p q lower) t :=
  (branchInverse_contDiffAt hlower hm hc hpq hd ht).rpow_const_of_ne
    (hlower.trans_lt (branchInverse_gt hm hc hpq ht)).ne'

theorem branchDensity_hasDerivAt {p q lower t : ℝ}
    (hlower : 0 ≤ lower)
    (hm : StrictMonoOn (boundaryNonlinearity p q) (Ici lower))
    (hc : ContinuousOn (boundaryNonlinearity p q) (Ici lower)) (hpq : p < q)
    (hd : ∀ s > lower, 0 < deriv (boundaryNonlinearity p q) s)
    (ht : boundaryNonlinearity p q lower < t) :
    HasDerivAt (branchDensity p q lower)
      (p * (branchInverse p q lower t) ^ (p - 1) /
        deriv (boundaryNonlinearity p q) (branchInverse p q lower t)) t := by
  change HasDerivAt (fun y => branchInverse p q lower y ^ p) _ t
  convert (branchInverse_hasDerivAt hlower hm hc hpq hd ht).rpow_const (p := p)
    (Or.inl (hlower.trans_lt (branchInverse_gt hm hc hpq ht)).ne') using 1
  simp only [div_eq_mul_inv]
  ring

theorem boundary_strictMonoOn_le_two {p q : ℝ} (hp2 : p ≤ 2) (hpq : p < q) :
    StrictMonoOn (boundaryNonlinearity p q) (Ici 0) := by
  intro s hs t ht hst
  exact add_lt_add_of_le_of_lt
    (Real.rpow_le_rpow hs hst.le (sub_nonneg.mpr hp2))
    (Real.rpow_lt_rpow hs hst (sub_pos.mpr hpq))

theorem boundary_continuous_le_two {p q : ℝ} (hp2 : p ≤ 2) (hpq : p < q) :
    Continuous (boundaryNonlinearity p q) := by
  exact (continuous_id.rpow_const fun _ => Or.inr (sub_nonneg.mpr hp2)).add
    (continuous_id.rpow_const fun _ => Or.inr (sub_pos.mpr hpq).le)

theorem boundary_zero_p_lt_two {p q : ℝ} (hp2 : p < 2) (hpq : p < q) :
    boundaryNonlinearity p q 0 = 0 := by
  simp only [boundaryNonlinearity, Real.zero_rpow (sub_pos.mpr hp2).ne',
    Real.zero_rpow (sub_pos.mpr hpq).ne', add_zero]

theorem boundary_derivative_pos_le_two {p q s : ℝ} (hp2 : p ≤ 2) (hpq : p < q)
    (hs : 0 < s) : 0 < deriv (boundaryNonlinearity p q) s := by
  rw [(hasDerivAt_boundaryNonlinearity hs).deriv]
  exact mul_pos (Real.rpow_pos_of_pos hs _) (add_pos_of_nonneg_of_pos
    (by linarith : 0 ≤ -(p - 2))
    (mul_pos (sub_pos.mpr hpq) (Real.rpow_pos_of_pos hs _)))

/-- The canonical original p<2 representative is obtained from the ACTUAL
continuous positive potential. Raw u keeps its original a.e. semantics. -/
def positiveGroundRepresentative (params : Parameters) (u : Profile params.N) : Profile params.N :=
  fun x => branchInverse params.p params.q 0 (potential params u x)

theorem ground_canonical_p_lt_two {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p < 2) :
    u =ᵐ[lebesgue params.N] positiveGroundRepresentative params u ∧
    Continuous (positiveGroundRepresentative params u) ∧
    (∀ x, 0 < positiveGroundRepresentative params u x) ∧
    (∀ x, boundaryNonlinearity params.p params.q (positiveGroundRepresentative params u x) =
      potential params u x) := by
  have hp := hu.isAdmissible
  have hm := boundary_strictMonoOn_le_two hp2.le hp.q_gt_p
  have hc : ContinuousOn (boundaryNonlinearity params.p params.q) (Ici 0) :=
    (boundary_continuous_le_two hp2.le hp.q_gt_p).continuousOn
  have hzero := boundary_zero_p_lt_two hp2 hp.q_gt_p
  have ht : ∀ x, boundaryNonlinearity params.p params.q 0 < potential params u x := by
    intro x; rw [hzero]; exact hu.isSolution.potential_pos hp x
  have hgC := branchInverse_continuousOn hm hc hp.q_gt_p
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [ground_positiveAE_p_lt_two w hu hp2, hu.isSolution.2.2.2] with x hpos heq
    change u x = branchInverse params.p params.q 0 (potential params u x)
    rw [boundaryNonlinearity_of_equation hpos heq]
    exact (branchInverse_left hm hpos.le).symm
  · apply continuous_iff_continuousAt.mpr
    intro x
    exact (hgC.continuousAt (Ici_mem_nhds (ht x))).comp
      (hu.isSolution.potential_continuous hp).continuousAt
  · intro x
    exact branchInverse_gt hm hc hp.q_gt_p (ht x)
  · intro x
    exact (branchInverse_mem_and_right hm hc hp.q_gt_p (ht x).le).2

/-- For p=2 the inverse above the level one is explicit. This identity does
not force a possibly dead-core ordinary solution to choose that branch. -/
def quadraticInverse (q t : ℝ) : ℝ := (max (t - 1) 0) ^ (q - 2)⁻¹

theorem quadraticInverse_continuous {q : ℝ} (hq : 2 < q) :
    Continuous (quadraticInverse q) := by
  exact ((continuous_id.sub continuous_const).max continuous_const).rpow_const
    fun _ => Or.inr (inv_pos.mpr (sub_pos.mpr hq)).le

theorem quadraticInverse_at_one {q : ℝ} (hq : 2 < q) : quadraticInverse q 1 = 0 := by
  simp only [quadraticInverse, sub_self, max_self,
    Real.zero_rpow (inv_pos.mpr (sub_pos.mpr hq)).ne']

theorem quadraticInverse_left {q s : ℝ} (hq : 2 < q) (hs : 0 ≤ s) :
    quadraticInverse q (boundaryNonlinearity 2 q s) = s := by
  have hr : 0 ≤ s ^ (q - 2) := Real.rpow_nonneg hs _
  simp only [quadraticInverse, boundaryNonlinearity, sub_self, Real.rpow_zero,
    max_eq_left hr, add_sub_cancel_left]
  exact Real.rpow_rpow_inv hs (sub_pos.mpr hq).ne'

theorem quadraticInverse_contDiffAt {q t : ℝ} (hq : 2 < q) (ht : 1 < t) :
    ContDiffAt ℝ ∞ (quadraticInverse q) t := by
  have hf : ContDiffAt ℝ ∞ (fun y : ℝ => (y - 1) ^ (q - 2)⁻¹) t :=
    (contDiffAt_id.sub contDiffAt_const).rpow_const_of_ne (sub_pos.mpr ht).ne'
  apply hf.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with y hy
  have hy' : 1 < y := Set.mem_Ioi.mp hy
  simp only [quadraticInverse, max_eq_left (sub_pos.mpr hy').le]

/-- Exact already-proved upper branch; its lower endpoint is the original
J-STRICT jump value, never the low branch or lambda-star. -/
theorem jump_branch_continuousOn {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    ContinuousOn (branchInverse p q (jumpValue p q))
      (Ici (boundaryNonlinearity p q (jumpValue p q))) := by
  apply branchInverse_continuousOn (Endpoint.boundary_strictMonoOn_jump_branch hp hpq) _ hpq
  intro s hs
  exact (hasDerivAt_boundaryNonlinearity ((Endpoint.jumpValue_pos hp hpq).trans_le hs)).continuousAt.continuousWithinAt

theorem jump_branch_contDiffAt {p q t : ℝ} (hp : 2 < p) (hpq : p < q)
    (ht : boundaryNonlinearity p q (jumpValue p q) < t) :
    ContDiffAt ℝ ∞ (branchInverse p q (jumpValue p q)) t := by
  apply branchInverse_contDiffAt (Endpoint.jumpValue_pos hp hpq).le
    (Endpoint.boundary_strictMonoOn_jump_branch hp hpq) _ hpq _ ht
  · intro s hs
    exact (hasDerivAt_boundaryNonlinearity ((Endpoint.jumpValue_pos hp hpq).trans_le hs)).continuousAt.continuousWithinAt
  · intro s hs
    exact Endpoint.boundary_derivative_pos_on_jump_branch hp hpq hs.le

theorem jump_branchDensity_contDiffAt {p q t : ℝ} (hp : 2 < p) (hpq : p < q)
    (ht : boundaryNonlinearity p q (jumpValue p q) < t) :
    ContDiffAt ℝ ∞ (branchDensity p q (jumpValue p q)) t := by
  exact (jump_branch_contDiffAt hp hpq ht).rpow_const_of_ne
    ((Endpoint.jumpValue_pos hp hpq).trans_le
      ((branchInverse_mem_and_right (Endpoint.boundary_strictMonoOn_jump_branch hp hpq)
        (fun s hs => (hasDerivAt_boundaryNonlinearity
          ((Endpoint.jumpValue_pos hp hpq).trans_le hs)).continuousAt.continuousWithinAt) hpq ht.le).1)).ne'

theorem jump_branch_at_boundary {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    branchInverse p q (jumpValue p q) (boundaryNonlinearity p q (jumpValue p q)) = jumpValue p q ∧
    branchDensity p q (jumpValue p q) (boundaryNonlinearity p q (jumpValue p q)) = (jumpValue p q) ^ p := by
  have h := branchInverse_left (Endpoint.boundary_strictMonoOn_jump_branch hp hpq)
    (show jumpValue p q ≤ jumpValue p q from le_rfl)
  exact ⟨h, congrArg (fun s : ℝ => s ^ p) h⟩

end TfcTf000.OriginalPositiveInverse
end
end

-- Conjectures.Tfc.Tf004.OriginalRepresentatives
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Canonical original ground representatives in the finite-support regimes

All public original consumers retain the original IsGroundState and its
full real own-P comparison class. The actual support, positive region,
p=2 zero trace, p>2 jump value, and continuous potential have been proved.
No desired support or inverse selection premise is accepted.

The canonical representative assigns zero on and outside the support sphere.
For p=2 this choice is globally continuous. For p>2 continuity is stated only
inside the support, preserving the actual jump. Weak witness values at radius
zero are unconstrained; radial pointwise identities use positive radii only.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace TfcTf000.OriginalPositiveInverse

open BoundaryScalar RadialBoundary

private theorem le_on_open_of_ae {N : ℕ} {f g : Profile N} {s : Set (Space N)}
    (hf : Continuous f) (hg : Continuous g) (hs : IsOpen s)
    (hae : ∀ᵐ x ∂lebesgue N, x ∈ s → f x ≤ g x) :
    ∀ x ∈ s, f x ≤ g x := by
  classical
  letI : (lebesgue N).IsOpenPosMeasure := by unfold lebesgue; infer_instance
  let S : Set (Space N) := {x | f x ≤ g x} ∪ sᶜ
  have hS : IsClosed S := (isClosed_le hf hg).union hs.isClosed_compl
  have ha : S =ᵐ[lebesgue N] univ := by
    filter_upwards [hae] with x hx
    change (f x ≤ g x ∨ x ∉ s) ↔ True
    apply iff_true_intro
    by_cases hxs : x ∈ s
    · exact Or.inl (hx hxs)
    · exact Or.inr hxs
  have he : S = univ := hS.ae_eq_univ_iff_eq.mp ha
  intro x hx
  have hxS : x ∈ S := he.symm ▸ mem_univ x
  rcases hxS with h | h
  · exact h
  · exact False.elim (h hx)

/-- A.e. divided equations and weak radial monotonicity give the actual
potential value at every positive interior radius. There is no origin value
or pre-existing continuity assumption on the weak radial function. -/
private theorem potential_eq_boundary_of_radial_positive {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsSolution params u) (hp : params.IsAdmissible) {R lower : ℝ}
    (hpos : ∀ r > 0, r < R → 0 < w.radial r)
    (hcap : ∀ r > 0, r < R → lower ≤ w.radial r)
    (hm : StrictMonoOn (boundaryNonlinearity params.p params.q) (Ici lower))
    {x : Space params.N} (hx0 : 0 < ‖x‖) (hxR : ‖x‖ < R) :
    potential params u x = boundaryNonlinearity params.p params.q (w.radial ‖x‖) := by
  letI : Nonempty (Fin params.N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1⟩⟩
  have hne : ∀ᵐ y ∂lebesgue params.N, y ≠ 0 := by
    simpa [lebesgue] using (volume : Measure (Space params.N)).ae_ne (0 : Space params.N)
  have hlow : ∀ᵐ y ∂lebesgue params.N,
      y ∈ Metric.ball (0 : Space params.N) ‖x‖ →
        boundaryNonlinearity params.p params.q (w.radial ‖x‖) ≤ potential params u y := by
    filter_upwards [w.ae_eq, hu.2.2.2, hne] with y hy heq hyne hym
    have hy0 := norm_pos_iff.mpr hyne
    have hyx : ‖y‖ < ‖x‖ := by simpa only [Metric.mem_ball, dist_zero_right] using hym
    have hyR := hyx.trans hxR
    have hup : 0 < u y := by rw [hy]; exact hpos ‖y‖ hy0 hyR
    rw [boundaryNonlinearity_of_equation hup heq, hy]
    exact hm.monotoneOn (hcap ‖x‖ hx0 hxR) (hcap ‖y‖ hy0 hyR)
      (w.antitone hy0 hx0 hyx.le)
  have hlowall := le_on_open_of_ae continuous_const (hu.potential_continuous hp)
    Metric.isOpen_ball hlow
  have hxcl : x ∈ closure (Metric.ball (0 : Space params.N) ‖x‖) := by
    rw [closure_ball (0 : Space params.N) hx0.ne']
    simp only [Metric.mem_closedBall, dist_zero_right, le_refl]
  have hle : boundaryNonlinearity params.p params.q (w.radial ‖x‖) ≤ potential params u x := by
    let L := boundaryNonlinearity params.p params.q (w.radial ‖x‖)
    have hclosed : IsClosed {y : Space params.N | L ≤ potential params u y} :=
      isClosed_le continuous_const (hu.potential_continuous hp)
    have hsub : Metric.ball (0 : Space params.N) ‖x‖ ⊆ {y | L ≤ potential params u y} :=
      fun _ hy => hlowall _ hy
    exact closure_minimal hsub hclosed hxcl
  let O : Set (Space params.N) :=
    (Metric.closedBall (0 : Space params.N) ‖x‖)ᶜ ∩ Metric.ball (0 : Space params.N) R
  have hopen : IsOpen O := Metric.isClosed_closedBall.isOpen_compl.inter Metric.isOpen_ball
  have hhigh : ∀ᵐ y ∂lebesgue params.N, y ∈ O →
      potential params u y ≤ boundaryNonlinearity params.p params.q (w.radial ‖x‖) := by
    filter_upwards [w.ae_eq, hu.2.2.2] with y hy heq hym
    have hxy : ‖x‖ < ‖y‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, mem_compl_iff, not_le] using hym.1
    have hyR : ‖y‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hym.2
    have hy0 := hx0.trans hxy
    have hup : 0 < u y := by rw [hy]; exact hpos ‖y‖ hy0 hyR
    rw [boundaryNonlinearity_of_equation hup heq, hy]
    exact hm.monotoneOn (hcap ‖y‖ hy0 hyR) (hcap ‖x‖ hx0 hxR)
      (w.antitone hx0 hy0 hxy.le)
  have hhighall := le_on_open_of_ae (hu.potential_continuous hp) continuous_const hopen hhigh
  have hxclO : x ∈ closure O := by
    have hxclout : x ∈ closure ((Metric.closedBall (0 : Space params.N) ‖x‖)ᶜ) := by
      rw [closure_compl, interior_closedBall (0 : Space params.N) hx0.ne']
      simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt, le_refl]
    apply mem_closure_iff.mpr
    intro S hS hxS
    have hxb : x ∈ Metric.ball (0 : Space params.N) R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hxR
    obtain ⟨y, hyS, hyout⟩ := mem_closure_iff.mp hxclout
      (S ∩ Metric.ball (0 : Space params.N) R) (hS.inter Metric.isOpen_ball) ⟨hxS, hxb⟩
    exact ⟨y, hyS.1, hyout, hyS.2⟩
  have hge : potential params u x ≤ boundaryNonlinearity params.p params.q (w.radial ‖x‖) := by
    let L := boundaryNonlinearity params.p params.q (w.radial ‖x‖)
    have hclosed : IsClosed {y : Space params.N | potential params u y ≤ L} :=
      isClosed_le (hu.potential_continuous hp) continuous_const
    have hsub : O ⊆ {y | potential params u y ≤ L} := fun _ hy => hhighall _ hy
    exact closure_minimal hsub hclosed hxclO
  exact le_antisymm hge hle

theorem ground_radial_inverse_p_lt_two {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p < 2)
    {x : Space params.N} (hx : 0 < ‖x‖) :
    w.radial ‖x‖ = branchInverse params.p params.q 0 (potential params u x) := by
  have hp := hu.isAdmissible
  have hm := boundary_strictMonoOn_le_two hp2.le hp.q_gt_p
  have hpos := ground_radial_positive_p_lt_two w hu hp2
  have heq := potential_eq_boundary_of_radial_positive w hu.isSolution hp
    (R := ‖x‖ + 1) (fun r hr _ => hpos r hr)
    (fun r hr _ => (hpos r hr).le) hm hx (by linarith)
  rw [heq]
  exact (branchInverse_left hm (hpos ‖x‖ hx).le).symm

theorem ground_radial_inverse_p_eq_two {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    {x : Space params.N} (hx : 0 < ‖x‖) (hxR : ‖x‖ < w.supportRadius) :
    w.radial ‖x‖ = quadraticInverse params.q (potential params u x) := by
  have hp := hu.isAdmissible
  have hsupport := ground_support_p_eq_two w hu hp2
  have hm := boundary_strictMonoOn_le_two hp2.le hp.q_gt_p
  have heq := potential_eq_boundary_of_radial_positive w hu.isSolution hp
    hsupport.2.1 (fun r hr hrR => (hsupport.2.1 r hr hrR).le) hm hx hxR
  rw [hp2] at heq
  rw [heq]
  exact (quadraticInverse_left hp.q_gt_two (w.nonnegative ‖x‖ hx)).symm

/-- Actual level separation includes the center, although the arbitrary weak
witness value at radius zero remains untouched. -/
theorem ground_potential_gt_one_p_eq_two {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    {x : Space params.N} (hx : ‖x‖ < w.supportRadius) : 1 < potential params u x := by
  have hp := hu.isAdmissible
  have hsupport := ground_support_p_eq_two w hu hp2
  let r : ℝ := (‖x‖ + w.supportRadius) / 2
  have hr : 0 < r := by dsimp [r]; have h := norm_nonneg x; linarith
  have hxr : ‖x‖ < r := by dsimp [r]; linarith
  have hrR : r < w.supportRadius := by dsimp [r]; linarith
  have hwr := hsupport.2.1 r hr hrR
  letI : Nonempty (Fin params.N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1⟩⟩
  have hne : ∀ᵐ y ∂lebesgue params.N, y ≠ 0 := by
    simpa [lebesgue] using (volume : Measure (Space params.N)).ae_ne (0 : Space params.N)
  have hm := boundary_strictMonoOn_le_two hp2.le hp.q_gt_p
  have hlow : ∀ᵐ y ∂lebesgue params.N, y ∈ Metric.ball (0 : Space params.N) r →
      boundaryNonlinearity 2 params.q (w.radial r) ≤ potential params u y := by
    filter_upwards [w.ae_eq, hu.isSolution.2.2.2, hne] with y hy heq hyne hym
    have hy0 := norm_pos_iff.mpr hyne
    have hyr : ‖y‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hym
    have hyR := hyr.trans hrR
    have hup : 0 < u y := by rw [hy]; exact hsupport.2.1 ‖y‖ hy0 hyR
    have hbound := hm.monotoneOn hwr.le (hsupport.2.1 ‖y‖ hy0 hyR).le
      (w.antitone hy0 hr hyr.le)
    rw [← hy, ← boundaryNonlinearity_of_equation hup heq, hp2] at hbound
    exact hbound
  have hxball : x ∈ Metric.ball (0 : Space params.N) r := by
    simpa only [Metric.mem_ball, dist_zero_right] using hxr
  have hbound := le_on_open_of_ae continuous_const (hu.isSolution.potential_continuous hp)
    Metric.isOpen_ball hlow x hxball
  have hgt : 1 < boundaryNonlinearity 2 params.q (w.radial r) := by
    simp only [boundaryNonlinearity, sub_self, Real.rpow_zero, lt_add_iff_pos_right]
    exact Real.rpow_pos_of_pos hwr _
  exact hgt.trans_le hbound

/-- The source p=2 canonical representative chooses the derived positive
branch inside the actual ball and zero outside, including its boundary. -/
def quadraticGroundRepresentative {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) : Profile params.N :=
  (Metric.ball (0 : Space params.N) w.supportRadius).indicator
    (fun x => quadraticInverse params.q (potential params u x))

private theorem quadraticInverse_right {q t : ℝ} (hq : 2 < q) (ht : 1 < t) :
    boundaryNonlinearity 2 q (quadraticInverse q t) = t := by
  have hd : 0 < t - 1 := sub_pos.mpr ht
  simp only [quadraticInverse, max_eq_left hd.le, boundaryNonlinearity,
    sub_self, Real.rpow_zero, Real.rpow_inv_rpow hd.le (sub_pos.mpr hq).ne']
  ring

theorem ground_canonical_p_eq_two {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    u =ᵐ[lebesgue params.N] quadraticGroundRepresentative (params := params) w ∧
    Continuous (quadraticGroundRepresentative (params := params) w) ∧
    (∀ x, 0 < quadraticGroundRepresentative (params := params) w x ↔ ‖x‖ < w.supportRadius) ∧
    (∀ x, ‖x‖ < w.supportRadius →
      boundaryNonlinearity params.p params.q (quadraticGroundRepresentative (params := params) w x) =
        potential params u x) := by
  classical
  have hp := hu.isAdmissible
  have hsupport := ground_support_p_eq_two w hu hp2
  have hbase : Continuous (fun x => quadraticInverse params.q (potential params u x)) :=
    (quadraticInverse_continuous hp.q_gt_two).comp (hu.isSolution.potential_continuous hp)
  have hnonzero : ∀ᵐ x ∂lebesgue params.N, x ≠ 0 := by
    letI : Nonempty (Fin params.N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1⟩⟩
    simpa [lebesgue] using (volume : Measure (Space params.N)).ae_ne (0 : Space params.N)
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [w.ae_eq, hsupport.2.2.2.1, hnonzero] with x hx hz hxne
    by_cases hxb : x ∈ Metric.ball (0 : Space params.N) w.supportRadius
    · rw [quadraticGroundRepresentative, Set.indicator_of_mem hxb, hx]
      exact ground_radial_inverse_p_eq_two w hu hp2 (norm_pos_iff.mpr hxne)
        (by simpa only [Metric.mem_ball, dist_zero_right] using hxb)
    · rw [quadraticGroundRepresentative, Set.indicator_of_notMem hxb, hz hxb]
  · apply hbase.indicator
    intro x hx
    have hxnorm : ‖x‖ = w.supportRadius := by
      simpa only [Metric.mem_sphere, dist_zero_right] using Metric.frontier_ball_subset_sphere hx
    rw [hsupport.2.2.2.2.2 x hxnorm]
    exact quadraticInverse_at_one hp.q_gt_two
  · intro x
    by_cases hx : ‖x‖ < w.supportRadius
    · have hxball : x ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
        simpa only [Metric.mem_ball, dist_zero_right] using hx
      rw [quadraticGroundRepresentative, Set.indicator_of_mem hxball]
      have ht := ground_potential_gt_one_p_eq_two w hu hp2 hx
      have hv : 0 < quadraticInverse params.q (potential params u x) := by
        rw [quadraticInverse, max_eq_left (sub_pos.mpr ht).le]
        exact Real.rpow_pos_of_pos (sub_pos.mpr ht) _
      exact ⟨fun _ => hx, fun _ => hv⟩
    · have hxball : x ∉ Metric.ball (0 : Space params.N) w.supportRadius := by
        simpa only [Metric.mem_ball, dist_zero_right] using hx
      rw [quadraticGroundRepresentative, Set.indicator_of_notMem hxball]
      exact ⟨fun h => False.elim ((lt_irrefl 0) h), fun h => False.elim (hx h)⟩
  · intro x hx
    have hxball : x ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    rw [quadraticGroundRepresentative, Set.indicator_of_mem hxball, hp2]
    exact quadraticInverse_right hp.q_gt_two (ground_potential_gt_one_p_eq_two w hu hp2 hx)

private theorem jump_cap_inside {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : 2 < params.p)
    {r : ℝ} (hr : 0 < r) (hrR : r < w.supportRadius) :
    jumpValue params.p params.q ≤ w.radial r := by
  rw [← (w.jump_law_of_groundState hu hp2).2.1]
  exact w.innerTrace_le_radial (w.supportRadius_pos hu.isAdmissible hu.isSolution hp2) hr hrR

theorem ground_radial_inverse_p_gt_two {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : 2 < params.p)
    {x : Space params.N} (hx : 0 < ‖x‖) (hxR : ‖x‖ < w.supportRadius) :
    w.radial ‖x‖ = branchInverse params.p params.q (jumpValue params.p params.q)
      (potential params u x) := by
  have hp := hu.isAdmissible
  have hm := Endpoint.boundary_strictMonoOn_jump_branch hp2 hp.q_gt_p
  have heq := potential_eq_boundary_of_radial_positive w hu.isSolution hp
    (fun _ hr hrR => w.radial_positive_inside hp hu.isSolution hp2 hr hrR)
    (fun _ hr hrR => jump_cap_inside w hu hp2 hr hrR) hm hx hxR
  rw [heq]
  exact (branchInverse_left hm (jump_cap_inside w hu hp2 hx hxR)).symm

/-- The true lower potential level is derived at every ball point, including
its center, from the captured positive branch and continuity. -/
theorem ground_potential_ge_jump_level {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : 2 < params.p)
    {x : Space params.N} (hx : ‖x‖ < w.supportRadius) :
    boundaryNonlinearity params.p params.q (jumpValue params.p params.q) ≤ potential params u x := by
  have hp := hu.isAdmissible
  have hm := Endpoint.boundary_strictMonoOn_jump_branch hp2 hp.q_gt_p
  have hne : ∀ᵐ y ∂lebesgue params.N, y ≠ 0 := by
    letI : Nonempty (Fin params.N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1⟩⟩
    simpa [lebesgue] using (volume : Measure (Space params.N)).ae_ne (0 : Space params.N)
  have hlow : ∀ᵐ y ∂lebesgue params.N,
      y ∈ Metric.ball (0 : Space params.N) w.supportRadius →
        boundaryNonlinearity params.p params.q (jumpValue params.p params.q) ≤ potential params u y := by
    filter_upwards [w.ae_eq, hu.isSolution.2.2.2, hne] with y hy heq hyne hym
    have hy0 := norm_pos_iff.mpr hyne
    have hyR : ‖y‖ < w.supportRadius := by simpa only [Metric.mem_ball, dist_zero_right] using hym
    have hpositive := w.radial_positive_inside hp hu.isSolution hp2 hy0 hyR
    have hup : 0 < u y := by rw [hy]; exact hpositive
    rw [boundaryNonlinearity_of_equation hup heq, hy]
    exact hm.monotoneOn (show jumpValue params.p params.q ≤ jumpValue params.p params.q from le_rfl)
      (jump_cap_inside w hu hp2 hy0 hyR) (jump_cap_inside w hu hp2 hy0 hyR)
  exact le_on_open_of_ae continuous_const (hu.isSolution.potential_continuous hp)
    Metric.isOpen_ball hlow x (by simpa only [Metric.mem_ball, dist_zero_right] using hx)

def jumpGroundRepresentative {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) : Profile params.N :=
  (Metric.ball (0 : Space params.N) w.supportRadius).indicator
    (fun x => branchInverse params.p params.q (jumpValue params.p params.q) (potential params u x))

/-- Canonical p>2 branch selection preserves the original jump. Global
continuity and strict decrease of the potential are not asserted here. -/
theorem ground_canonical_p_gt_two {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : 2 < params.p) :
    u =ᵐ[lebesgue params.N] jumpGroundRepresentative (params := params) w ∧
    ContinuousOn (jumpGroundRepresentative (params := params) w)
      (Metric.ball (0 : Space params.N) w.supportRadius) ∧
    (∀ x, ‖x‖ < w.supportRadius →
      jumpValue params.p params.q ≤ jumpGroundRepresentative (params := params) w x) ∧
    (∀ x, ‖x‖ < w.supportRadius →
      boundaryNonlinearity params.p params.q (jumpGroundRepresentative (params := params) w x) =
        potential params u x) := by
  classical
  have hp := hu.isAdmissible
  have hm := Endpoint.boundary_strictMonoOn_jump_branch hp2 hp.q_gt_p
  have hc : ContinuousOn (boundaryNonlinearity params.p params.q)
      (Ici (jumpValue params.p params.q)) := by
    intro s hs
    exact (hasDerivAt_boundaryNonlinearity ((Endpoint.jumpValue_pos hp2 hp.q_gt_p).trans_le hs)).continuousAt.continuousWithinAt
  have hzero := w.ae_zero_outside_ball hp hu.isSolution hp2
  have hne : ∀ᵐ y ∂lebesgue params.N, y ≠ 0 := by
    letI : Nonempty (Fin params.N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1⟩⟩
    simpa [lebesgue] using (volume : Measure (Space params.N)).ae_ne (0 : Space params.N)
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [w.ae_eq, hzero, hne] with x hx hz hxne
    by_cases hxb : x ∈ Metric.ball (0 : Space params.N) w.supportRadius
    · rw [jumpGroundRepresentative, Set.indicator_of_mem hxb, hx]
      exact ground_radial_inverse_p_gt_two w hu hp2 (norm_pos_iff.mpr hxne)
        (by simpa only [Metric.mem_ball, dist_zero_right] using hxb)
    · rw [jumpGroundRepresentative, Set.indicator_of_notMem hxb]
      exact hz (by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hxb)
  · have hmap : MapsTo (potential params u)
        (Metric.ball (0 : Space params.N) w.supportRadius)
        (Ici (boundaryNonlinearity params.p params.q (jumpValue params.p params.q))) := by
      intro x hx
      exact ground_potential_ge_jump_level w hu hp2
        (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
    have hcont : ContinuousOn
        (fun x => branchInverse params.p params.q (jumpValue params.p params.q) (potential params u x))
        (Metric.ball (0 : Space params.N) w.supportRadius) :=
      (jump_branch_continuousOn hp2 hp.q_gt_p).comp
        (hu.isSolution.potential_continuous hp).continuousOn hmap
    apply hcont.congr
    intro x hx
    exact Set.indicator_of_mem hx _
  · intro x hx
    have hxball : x ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    rw [jumpGroundRepresentative, Set.indicator_of_mem hxball]
    exact (branchInverse_mem_and_right hm hc hp.q_gt_p
      (ground_potential_ge_jump_level w hu hp2 hx)).1
  · intro x hx
    have hxball : x ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    rw [jumpGroundRepresentative, Set.indicator_of_mem hxball]
    exact (branchInverse_mem_and_right hm hc hp.q_gt_p
      (ground_potential_ge_jump_level w hu hp2 hx)).2

end TfcTf000.OriginalPositiveInverse
end
end

end TF075Prior
