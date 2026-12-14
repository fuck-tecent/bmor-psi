import Conjectures.Tfc.Tf001
import Conjectures.Tfc.Tf004.EndpointMoments
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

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
