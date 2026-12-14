import Conjectures.Tfc.Tf000
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

/-!
# Actual ball shells and averages in the original shell argument

Claim TfcTf000-F022, translating S3--S4 of the original shell-boundary-law source.
The sets and measures are literal Euclidean balls and Lebesgue measure. The
normalized integral limits are consequences of pointwise/a.e. uniform traces;
they are never hypotheses of the trace interface. Existence of the physical
radial trace, and regularity of the physical Riesz potential, are separate
source obligations.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.ShellAverages

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

/-- The literal shell removed from the ball of radius `R`. -/
def innerShell (N : ℕ) (R eps : ℝ) : Set (Space N) :=
  Metric.ball 0 R \ Metric.ball 0 (R - eps)

/-- The literal shell inserted outside the ball of radius `R`. -/
def outerShell (N : ℕ) (R eps : ℝ) : Set (Space N) :=
  Metric.ball 0 (R + eps) \ Metric.ball 0 R

def innerVolume (N : ℕ) (R eps : ℝ) : ℝ :=
  (lebesgue N).real (innerShell N R eps)

def outerVolume (N : ℕ) (R eps : ℝ) : ℝ :=
  (lebesgue N).real (outerShell N R eps)

def shellAverage {N : ℕ} (S : Set (Space N)) (f : Profile N) : ℝ :=
  (∫ x in S, f x ∂lebesgue N) / (lebesgue N).real S

@[simp] theorem mem_innerShell {N : ℕ} {R eps : ℝ} {x : Space N} :
    x ∈ innerShell N R eps ↔ ‖x‖ < R ∧ R - eps ≤ ‖x‖ := by
  simp [innerShell, Metric.mem_ball, dist_zero_right, not_lt]

@[simp] theorem mem_outerShell {N : ℕ} {R eps : ℝ} {x : Space N} :
    x ∈ outerShell N R eps ↔ ‖x‖ < R + eps ∧ R ≤ ‖x‖ := by
  simp [outerShell, Metric.mem_ball, dist_zero_right, not_lt]

theorem innerShell_measurable (N : ℕ) (R eps : ℝ) :
    MeasurableSet (innerShell N R eps) :=
  measurableSet_ball.diff measurableSet_ball

theorem outerShell_measurable (N : ℕ) (R eps : ℝ) :
    MeasurableSet (outerShell N R eps) :=
  measurableSet_ball.diff measurableSet_ball

theorem innerStrip_isOpen (N : ℕ) (R delta : ℝ) :
    IsOpen (innerStrip N R delta) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

theorem innerShell_volume_finite (N : ℕ) (R eps : ℝ) :
    lebesgue N (innerShell N R eps) < ∞ :=
  lt_of_le_of_lt (measure_mono diff_subset) measure_ball_lt_top

theorem outerShell_volume_finite (N : ℕ) (R eps : ℝ) :
    lebesgue N (outerShell N R eps) < ∞ :=
  lt_of_le_of_lt (measure_mono diff_subset) measure_ball_lt_top

private theorem ball_real (N : ℕ) {r : ℝ} (hr : 0 < r) :
    (lebesgue N).real (Metric.ball (0 : Space N) r) =
      r ^ N * (lebesgue N).real (Metric.ball (0 : Space N) 1) := by
  have h := Measure.addHaar_ball_of_pos (lebesgue N) (0 : Space N) hr
  change (lebesgue N (Metric.ball 0 r)).toReal =
    r ^ N * (lebesgue N (Metric.ball 0 1)).toReal
  simpa only [finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)] using congrArg ENNReal.toReal h

private theorem unitBall_real_pos (N : ℕ) :
    0 < (lebesgue N).real (Metric.ball (0 : Space N) 1) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos (lebesgue N) 0 zero_lt_one).ne'
    measure_ball_lt_top.ne

theorem innerVolume_eq {N : ℕ} {R eps : ℝ} (hR : 0 < R)
    (heps : 0 < eps) (hepsR : eps < R) :
    innerVolume N R eps =
      (R ^ N - (R - eps) ^ N) * (lebesgue N).real (Metric.ball (0 : Space N) 1) := by
  unfold innerVolume innerShell
  rw [measureReal_sdiff (Metric.ball_subset_ball (by linarith)) measurableSet_ball
    measure_ball_lt_top.ne, ball_real N hR, ball_real N (r := R - eps) (by linarith)]
  ring

theorem outerVolume_eq {N : ℕ} {R eps : ℝ} (hR : 0 < R) (heps : 0 < eps) :
    outerVolume N R eps =
      ((R + eps) ^ N - R ^ N) * (lebesgue N).real (Metric.ball (0 : Space N) 1) := by
  unfold outerVolume outerShell
  rw [measureReal_sdiff (Metric.ball_subset_ball (by linarith)) measurableSet_ball
    measure_ball_lt_top.ne, ball_real N (by linarith), ball_real N hR]
  ring

theorem innerVolume_pos {N : ℕ} (hN : 1 ≤ N) {R eps : ℝ} (hR : 0 < R)
    (heps : 0 < eps) (hepsR : eps < R) : 0 < innerVolume N R eps := by
  rw [innerVolume_eq hR heps hepsR]
  exact mul_pos (sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (by linarith)
    (by omega : N ≠ 0))) (unitBall_real_pos N)

theorem outerVolume_pos {N : ℕ} (hN : 1 ≤ N) {R eps : ℝ} (hR : 0 < R)
    (heps : 0 < eps) : 0 < outerVolume N R eps := by
  rw [outerVolume_eq hR heps]
  exact mul_pos (sub_pos.mpr (pow_lt_pow_left₀ (by linarith) hR.le
    (by omega : N ≠ 0))) (unitBall_real_pos N)

theorem innerShell_volume_pos {N : ℕ} (hN : 1 ≤ N) {R eps : ℝ} (hR : 0 < R)
    (heps : 0 < eps) (hepsR : eps < R) : 0 < lebesgue N (innerShell N R eps) := by
  exact ((measureReal_ne_zero_iff (innerShell_volume_finite N R eps).ne).mp
    (innerVolume_pos hN hR heps hepsR).ne').bot_lt

theorem outerShell_volume_pos {N : ℕ} (hN : 1 ≤ N) {R eps : ℝ} (hR : 0 < R)
    (heps : 0 < eps) : 0 < lebesgue N (outerShell N R eps) := by
  exact ((measureReal_ne_zero_iff (outerShell_volume_finite N R eps).ne).mp
    (outerVolume_pos hN hR heps).ne').bot_lt

theorem innerVolume_tendsto_zero {N : ℕ} {R : ℝ} (hR : 0 < R) :
    Tendsto (innerVolume N R) (𝓝[>] 0) (𝓝 0) := by
  have he : Tendsto (fun eps : ℝ => eps) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id'.2 nhdsWithin_le_nhds
  have h : Tendsto
      (fun eps : ℝ => (R ^ N - (R - eps) ^ N) *
        (lebesgue N).real (Metric.ball (0 : Space N) 1)) (𝓝[>] 0)
      (𝓝 ((R ^ N - (R - 0) ^ N) * (lebesgue N).real (Metric.ball (0 : Space N) 1))) :=
    (tendsto_const_nhds.sub ((tendsto_const_nhds.sub he).pow N)).mul_const
      ((lebesgue N).real (Metric.ball (0 : Space N) 1))
  have h' : Tendsto
      (fun eps : ℝ => (R ^ N - (R - eps) ^ N) *
        (lebesgue N).real (Metric.ball (0 : Space N) 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using h
  apply h'.congr'
  filter_upwards [Ioo_mem_nhdsGT hR] with eps heps
  exact (innerVolume_eq hR heps.1 heps.2).symm

theorem outerVolume_tendsto_zero {N : ℕ} {R : ℝ} (hR : 0 < R) :
    Tendsto (outerVolume N R) (𝓝[>] 0) (𝓝 0) := by
  have he : Tendsto (fun eps : ℝ => eps) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id'.2 nhdsWithin_le_nhds
  have h : Tendsto
      (fun eps : ℝ => ((R + eps) ^ N - R ^ N) *
        (lebesgue N).real (Metric.ball (0 : Space N) 1)) (𝓝[>] 0)
      (𝓝 (((R + 0) ^ N - R ^ N) * (lebesgue N).real (Metric.ball (0 : Space N) 1))) :=
    (((tendsto_const_nhds.add he).pow N).sub tendsto_const_nhds).mul_const
      ((lebesgue N).real (Metric.ball (0 : Space N) 1))
  have h' : Tendsto
      (fun eps : ℝ => ((R + eps) ^ N - R ^ N) *
        (lebesgue N).real (Metric.ball (0 : Space N) 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using h
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact (outerVolume_eq hR heps).symm

/-- Every boundary neighborhood meets an open inner annulus in positive volume.
The point is obtained by a small radial contraction of the specified boundary
point; no radial representative or equation hypothesis enters this geometry. -/
theorem ball_inter_innerStrip_nonempty {N : ℕ} {R delta eta : ℝ} {x : Space N}
    (hR : 0 < R) (hx : ‖x‖ = R) (hdelta : 0 < delta) (hdeltaR : delta < R)
    (heta : 0 < eta) : (Metric.ball x eta ∩ innerStrip N R delta).Nonempty := by
  let s : ℝ := min delta eta / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsd : s < delta := by
    have := min_le_left delta eta
    dsimp [s]
    linarith
  have hse : s < eta := by
    have := min_le_right delta eta
    dsimp [s]
    linarith
  have hsR : s < R := hsd.trans hdeltaR
  have ha : 0 < 1 - s / R := by
    apply sub_pos.mpr
    exact (div_lt_one hR).mpr hsR
  let y : Space N := (1 - s / R) • x
  have hnorm : ‖y‖ = R - s := by
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, hx]
    field_simp [hR.ne'] <;> ring
  have hdist : dist y x = s := by
    rw [dist_eq_norm]
    have hsub : y - x = (-s / R) • x := by
      dsimp [y]
      calc
        (1 - s / R) • x - x = ((1 - s / R) - 1) • x := by
          simpa only [one_smul] using (sub_smul (1 - s / R) 1 x).symm
        _ = (-s / R) • x := by congr 1; ring
    have hcoef : -s / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le
    rw [hsub, norm_smul, Real.norm_eq_abs, hx, abs_of_nonpos hcoef]
    field_simp [hR.ne'] <;> ring
  refine ⟨y, ?_, ?_⟩
  · exact Metric.mem_ball.mpr (by simpa only [hdist] using hse)
  · change R - delta < ‖y‖ ∧ ‖y‖ < R
    rw [hnorm]
    constructor <;> linarith

theorem ball_inter_innerStrip_volume_pos {N : ℕ} {R delta eta : ℝ} {x : Space N}
    (hR : 0 < R) (hx : ‖x‖ = R) (hdelta : 0 < delta) (hdeltaR : delta < R)
    (heta : 0 < eta) : 0 < lebesgue N (Metric.ball x eta ∩ innerStrip N R delta) :=
  (Metric.isOpen_ball.inter (innerStrip_isOpen N R delta)).measure_pos (lebesgue N)
    (ball_inter_innerStrip_nonempty hR hx hdelta hdeltaR heta)

theorem ball_inter_innerStrip_volume_finite (N : ℕ) (R delta eta : ℝ) (x : Space N) :
    lebesgue N (Metric.ball x eta ∩ innerStrip N R delta) < ∞ :=
  lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top

theorem exists_mem_ball_inter_innerStrip_of_ae {N : ℕ} {R delta eta : ℝ}
    {x : Space N} (hR : 0 < R) (hx : ‖x‖ = R) (hdelta : 0 < delta)
    (hdeltaR : delta < R) (heta : 0 < eta) {P : Space N → Prop}
    (hP : ∀ᵐ y ∂lebesgue N, P y) :
    ∃ y, y ∈ Metric.ball x eta ∩ innerStrip N R delta ∧ P y :=
  Measure.exists_mem_of_measure_ne_zero_of_ae
    (ball_inter_innerStrip_volume_pos hR hx hdelta hdeltaR heta).ne'
    (ae_restrict_of_ae hP)

/-- A genuine uniform pointwise/a.e. shell trace. This definition contains no
integrals, volume quotients, energy, or Pohozaev conclusions. -/
def UniformShellTrace {N : ℕ} (S : ℝ → Set (Space N)) (f : Profile N) (a : ℝ) : Prop :=
  ∀ eta > 0, ∃ delta > 0, ∀ eps, 0 < eps → eps < delta →
    ∀ᵐ x ∂lebesgue N, x ∈ S eps → |f x - a| ≤ eta

theorem UniformShellTrace.eventually_bounded {N : ℕ} {S : ℝ → Set (Space N)}
    {f : Profile N} {a : ℝ} (h : UniformShellTrace S f a) :
    ∃ delta > 0, ∀ eps, 0 < eps → eps < delta →
      ∀ᵐ x ∂lebesgue N, x ∈ S eps → ‖f x‖ ≤ 1 + |a| := by
  obtain ⟨delta, hd, hdelta⟩ := h 1 zero_lt_one
  refine ⟨delta, hd, fun eps he hed => ?_⟩
  filter_upwards [hdelta eps he hed] with x hx
  intro hxs
  rw [Real.norm_eq_abs]
  have htri : |f x| ≤ |f x - a| + |a| := by
    simpa only [sub_add_cancel] using abs_add_le (f x - a) a
  exact htri.trans (add_le_add (hx hxs) le_rfl)

theorem uniform_innerTrace_of_radial {N : ℕ} {R a : ℝ} {f : Profile N}
    {U : ℝ → ℝ} (hrep : f =ᵐ[lebesgue N] fun x => U ‖x‖)
    (htrace : Tendsto U (𝓝[<] R) (𝓝 a)) :
    UniformShellTrace (innerShell N R) f a := by
  intro eta heta
  obtain ⟨delta, hd, hdelta⟩ := Metric.tendsto_nhdsWithin_nhds.mp htrace eta heta
  refine ⟨delta, hd, fun eps he hed => ?_⟩
  filter_upwards [hrep] with x hx
  intro hxs
  obtain ⟨hxr, hxl⟩ := mem_innerShell.mp hxs
  have hdist : dist ‖x‖ R < delta := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith
  have h := (hdelta hxr hdist).le
  rw [Real.dist_eq] at h
  rw [hx]
  exact h

theorem uniform_outerTrace_of_radial {N : ℕ} {R a : ℝ} (hR : 0 < R)
    {f : Profile N} {U : ℝ → ℝ} (hrep : f =ᵐ[lebesgue N] fun x => U ‖x‖)
    (htrace : Tendsto U (𝓝[>] R) (𝓝 a)) :
    UniformShellTrace (outerShell N R) f a := by
  intro eta heta
  obtain ⟨delta, hd, hdelta⟩ := Metric.tendsto_nhdsWithin_nhds.mp htrace eta heta
  have hnot : ∀ᵐ x ∂lebesgue N, x ∉ Metric.sphere (0 : Space N) R := by
    apply (ae_iff.mpr ?_)
    simpa only [not_not, Set.setOf_mem_eq] using
      Measure.addHaar_sphere_of_ne_zero (lebesgue N) (0 : Space N) hR.ne'
  refine ⟨delta, hd, fun eps he hed => ?_⟩
  filter_upwards [hrep, hnot] with x hx hxn
  intro hxs
  obtain ⟨hxu, hxl⟩ := mem_outerShell.mp hxs
  have hneq : ‖x‖ ≠ R := by simpa only [Metric.mem_sphere, dist_zero_right] using hxn
  have hxr : R < ‖x‖ := lt_of_le_of_ne hxl (Ne.symm hneq)
  have hdist : dist ‖x‖ R < delta := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith
  have h := (hdelta hxr hdist).le
  rw [Real.dist_eq] at h
  rw [hx]
  exact h

/-- Compactness of the sphere upgrades continuity at each of its points and a
common sphere value to one uniform annular neighborhood. This does not require
the function to be radial, or continuous at the origin. -/
theorem boundary_uniform_neighborhood {N : ℕ} {R a : ℝ} (hR : 0 < R)
    {f : Profile N} (hcont : ∀ x, ‖x‖ = R → ContinuousAt f x)
    (hvalue : ∀ x, ‖x‖ = R → f x = a) :
    ∀ eta > 0, ∃ delta > 0, ∀ x, |‖x‖ - R| < delta → |f x - a| < eta := by
  intro eta heta
  have hu := (isCompact_sphere (0 : Space N) R).uniformContinuousAt_of_continuousAt f
    (fun x hx => hcont x (by simpa only [Metric.mem_sphere, dist_zero_right] using hx))
    (Metric.dist_mem_uniformity heta)
  obtain ⟨d, hd, hdu⟩ := Metric.mem_uniformity_dist.mp hu
  refine ⟨min d (R / 2), lt_min hd (by linarith), ?_⟩
  intro x hx
  have hxR : |‖x‖ - R| < R / 2 := hx.trans_le (min_le_right _ _)
  have hxn : 0 < ‖x‖ := by
    have := (abs_lt.mp hxR).1
    linarith
  let y : Space N := (R / ‖x‖) • x
  have hyn : ‖y‖ = R := by
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hxn)]
    field_simp [hxn.ne']
  have hsub : y - x = (R / ‖x‖ - 1) • x := by
    dsimp [y]
    rw [sub_smul, one_smul]
  have hdist : dist y x = |‖x‖ - R| := by
    calc
      dist y x = |(R / ‖x‖ - 1) * ‖x‖| := by
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hxn]
      _ = |R - ‖x‖| := by congr 1; field_simp [hxn.ne'] <;> ring
      _ = |‖x‖ - R| := abs_sub_comm _ _
  have hclose : dist (f y) (f x) < eta :=
    hdu (a := y) (b := x) (by rw [hdist]; exact hx.trans_le (min_le_left _ _))
      (by simpa only [Metric.mem_sphere, dist_zero_right] using hyn)
  rw [hvalue y hyn, dist_comm, Real.dist_eq] at hclose
  exact hclose

theorem uniform_innerTrace_of_boundary_continuous {N : ℕ} {R a : ℝ} (hR : 0 < R)
    {f : Profile N} (hcont : ∀ x, ‖x‖ = R → ContinuousAt f x)
    (hvalue : ∀ x, ‖x‖ = R → f x = a) :
    UniformShellTrace (innerShell N R) f a := by
  intro eta heta
  obtain ⟨delta, hd, hdelta⟩ := boundary_uniform_neighborhood hR hcont hvalue eta heta
  refine ⟨delta, hd, fun eps he hed => Eventually.of_forall fun x hxs => ?_⟩
  obtain ⟨hxr, hxl⟩ := mem_innerShell.mp hxs
  apply (hdelta x ?_).le
  rw [abs_of_neg (by linarith : ‖x‖ - R < 0)]
  linarith

theorem uniform_outerTrace_of_boundary_continuous {N : ℕ} {R a : ℝ} (hR : 0 < R)
    {f : Profile N} (hcont : ∀ x, ‖x‖ = R → ContinuousAt f x)
    (hvalue : ∀ x, ‖x‖ = R → f x = a) :
    UniformShellTrace (outerShell N R) f a := by
  intro eta heta
  obtain ⟨delta, hd, hdelta⟩ := boundary_uniform_neighborhood hR hcont hvalue eta heta
  refine ⟨delta, hd, fun eps he hed => Eventually.of_forall fun x hxs => ?_⟩
  obtain ⟨hxu, hxl⟩ := mem_outerShell.mp hxs
  apply (hdelta x ?_).le
  rw [abs_of_nonneg (by linarith : 0 ≤ ‖x‖ - R)]
  linarith

theorem integrableOn_of_ae_bounded {N : ℕ} {S : Set (Space N)}
    (hS : MeasurableSet S) (hfinite : lebesgue N S < ∞) {f : Profile N}
    (hf : AEStronglyMeasurable f (lebesgue N)) {K : ℝ}
    (hbound : ∀ᵐ x ∂lebesgue N, x ∈ S → ‖f x‖ ≤ K) :
    IntegrableOn f S (lebesgue N) :=
  IntegrableOn.of_bound hfinite hf.restrict K ((ae_restrict_iff' hS).mpr hbound)

theorem UniformShellTrace.eventually_integrableOn {N : ℕ}
    {S : ℝ → Set (Space N)} {f : Profile N} {a : ℝ}
    (h : UniformShellTrace S f a) (hf : AEStronglyMeasurable f (lebesgue N))
    (hS : ∀ eps, MeasurableSet (S eps)) (hfinite : ∀ eps, lebesgue N (S eps) < ∞) :
    ∃ delta > 0, ∀ eps, 0 < eps → eps < delta → IntegrableOn f (S eps) (lebesgue N) := by
  obtain ⟨delta, hd, hdelta⟩ := h.eventually_bounded
  exact ⟨delta, hd, fun eps he hed =>
    integrableOn_of_ae_bounded (hS eps) (hfinite eps) hf (hdelta eps he hed)⟩

theorem shellAverage_error_le {N : ℕ} {S : Set (Space N)} (hS : MeasurableSet S)
    (hfinite : lebesgue N S < ∞) (hpos : 0 < (lebesgue N).real S)
    {f : Profile N} (hf : AEStronglyMeasurable f (lebesgue N)) {a eta : ℝ}
    (hbound : ∀ᵐ x ∂lebesgue N, x ∈ S → |f x - a| ≤ eta) :
    |shellAverage S f - a| ≤ eta := by
  have hboundf : ∀ᵐ x ∂lebesgue N, x ∈ S → ‖f x‖ ≤ eta + |a| := by
    filter_upwards [hbound] with x hx
    intro hxs
    rw [Real.norm_eq_abs]
    have htri : |f x| ≤ |f x - a| + |a| := by
      simpa only [sub_add_cancel] using abs_add_le (f x - a) a
    exact htri.trans (add_le_add (hx hxs) le_rfl)
  have hfi := integrableOn_of_ae_bounded hS hfinite hf hboundf
  have hci : IntegrableOn (fun _ : Space N => a) S (lebesgue N) :=
    integrableOn_const hfinite.ne
  have hb : ‖∫ x in S, f x - a ∂lebesgue N‖ ≤ eta * (lebesgue N).real S :=
    norm_setIntegral_le_of_norm_le_const_ae' hfinite (by
      simpa only [Real.norm_eq_abs] using hbound)
  rw [integral_sub hfi hci, setIntegral_const, smul_eq_mul, Real.norm_eq_abs] at hb
  have heq : shellAverage S f - a =
      ((∫ x in S, f x ∂lebesgue N) - (lebesgue N).real S * a) /
        (lebesgue N).real S := by
    unfold shellAverage
    field_simp [hpos.ne'] <;> ring
  rw [heq, abs_div, abs_of_pos hpos]
  exact (div_le_iff₀ hpos).mpr hb

/-- The sole limit hypothesis here is the pointwise/a.e. trace. The actual
finite positive volumes are separate geometric inputs to this general lemma. -/
theorem UniformShellTrace.average_tendsto {N : ℕ} {S : ℝ → Set (Space N)}
    {f : Profile N} {a : ℝ} (h : UniformShellTrace S f a)
    (hf : AEStronglyMeasurable f (lebesgue N))
    (hS : ∀ eps, MeasurableSet (S eps)) (hfinite : ∀ eps, lebesgue N (S eps) < ∞)
    (hpositive : ∃ d > 0, ∀ eps, 0 < eps → eps < d → 0 < (lebesgue N).real (S eps)) :
    Tendsto (fun eps => shellAverage (S eps) f) (𝓝[>] 0) (𝓝 a) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro eta heta
  obtain ⟨delta, hd, hdelta⟩ := h (eta / 2) (by linarith)
  obtain ⟨d, hdp, hpd⟩ := hpositive
  refine ⟨min delta d, lt_min hd hdp, ?_⟩
  intro eps heps hdist
  have he : 0 < eps := heps
  have hemin : eps < min delta d := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos he] using hdist
  have hle := shellAverage_error_le (hS eps) (hfinite eps)
    (hpd eps he (hemin.trans_le (min_le_right _ _))) hf
    (hdelta eps he (hemin.trans_le (min_le_left _ _)))
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hle (by linarith)

theorem inner_average_tendsto {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    {f : Profile N} {a : ℝ} (hf : AEStronglyMeasurable f (lebesgue N))
    (h : UniformShellTrace (innerShell N R) f a) :
    Tendsto (fun eps => shellAverage (innerShell N R eps) f) (𝓝[>] 0) (𝓝 a) :=
  h.average_tendsto hf (innerShell_measurable N R) (innerShell_volume_finite N R)
    ⟨R, hR, fun _ he heR => innerVolume_pos hN hR he heR⟩

theorem outer_average_tendsto {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    {f : Profile N} {a : ℝ} (hf : AEStronglyMeasurable f (lebesgue N))
    (h : UniformShellTrace (outerShell N R) f a) :
    Tendsto (fun eps => shellAverage (outerShell N R eps) f) (𝓝[>] 0) (𝓝 a) :=
  h.average_tendsto hf (outerShell_measurable N R) (outerShell_volume_finite N R)
    ⟨1, zero_lt_one, fun _ he _ => outerVolume_pos hN hR he⟩

theorem UniformShellTrace.comp {N : ℕ} {S : ℝ → Set (Space N)}
    {f : Profile N} {a : ℝ} (h : UniformShellTrace S f a) {g : ℝ → ℝ}
    (hg : ContinuousAt g a) : UniformShellTrace S (fun x => g (f x)) (g a) := by
  intro eta heta
  obtain ⟨d, hd, hgd⟩ := Metric.continuousAt_iff.mp hg eta heta
  obtain ⟨delta, hdelta, hfdelta⟩ := h (d / 2) (by linarith)
  refine ⟨delta, hdelta, fun eps he hed => ?_⟩
  filter_upwards [hfdelta eps he hed] with x hx
  intro hxs
  have hdist : dist (f x) a < d := by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hx hxs) (by linarith)
  simpa only [Real.dist_eq] using (hgd hdist).le

theorem UniformShellTrace.comp₂ {N : ℕ} {S : ℝ → Set (Space N)}
    {f g : Profile N} {a b : ℝ} (hf : UniformShellTrace S f a)
    (hg : UniformShellTrace S g b) {F : ℝ × ℝ → ℝ} (hF : ContinuousAt F (a, b)) :
    UniformShellTrace S (fun x => F (f x, g x)) (F (a, b)) := by
  intro eta heta
  obtain ⟨d, hd, hFd⟩ := Metric.continuousAt_iff.mp hF eta heta
  obtain ⟨deltaF, hdF, hdf⟩ := hf (d / 2) (by linarith)
  obtain ⟨deltaG, hdG, hdg⟩ := hg (d / 2) (by linarith)
  refine ⟨min deltaF deltaG, lt_min hdF hdG, fun eps he hed => ?_⟩
  filter_upwards [hdf eps he (hed.trans_le (min_le_left _ _)),
    hdg eps he (hed.trans_le (min_le_right _ _))] with x hxf hxg
  intro hxs
  have hdist : dist (f x, g x) (a, b) < d := by
    simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq]
    exact ⟨lt_of_le_of_lt (hxf hxs) (by linarith),
      lt_of_le_of_lt (hxg hxs) (by linarith)⟩
  simpa only [Real.dist_eq] using (hFd hdist).le

theorem UniformShellTrace.mul {N : ℕ} {S : ℝ → Set (Space N)}
    {f g : Profile N} {a b : ℝ} (hf : UniformShellTrace S f a)
    (hg : UniformShellTrace S g b) :
    UniformShellTrace S (fun x => f x * g x) (a * b) := by
  have hF : ContinuousAt (fun z : ℝ × ℝ => z.1 * z.2) (a, b) :=
    ((continuous_fst : Continuous fun z : ℝ × ℝ => z.1).mul
      (continuous_snd : Continuous fun z : ℝ × ℝ => z.2)).continuousAt
  exact UniformShellTrace.comp₂ (N := N) (S := S) (f := f) (g := g)
    (a := a) (b := b) (F := fun z : ℝ × ℝ => z.1 * z.2) hf hg hF

theorem UniformShellTrace.absPow {N : ℕ} {S : ℝ → Set (Space N)}
    {f : Profile N} {a : ℝ} (h : UniformShellTrace S f a) (r : ℝ)
    (ha : a ≠ 0 ∨ 0 ≤ r) : UniformShellTrace S (absPow r f) (|a| ^ r) := by
  change UniformShellTrace S (fun x => |f x| ^ r) (|a| ^ r)
  exact h.comp (g := fun x : ℝ => |x| ^ r)
    (continuous_abs.continuousAt.rpow_const (ha.imp_left (fun h => abs_ne_zero.mpr h)))

theorem absPow_aestronglyMeasurable {N : ℕ} {f : Profile N}
    (hf : AEStronglyMeasurable f (lebesgue N)) (r : ℝ) :
    AEStronglyMeasurable (absPow r f) (lebesgue N) := by
  change AEStronglyMeasurable (fun x => |f x| ^ r) (lebesgue N)
  simpa only [Real.norm_eq_abs] using
    (hf.norm.aemeasurable.pow_const r).aestronglyMeasurable

theorem inner_absPow_average_tendsto {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    {f : Profile N} {a : ℝ} (hf : AEStronglyMeasurable f (lebesgue N))
    (h : UniformShellTrace (innerShell N R) f a) (r : ℝ) (ha : a ≠ 0 ∨ 0 ≤ r) :
    Tendsto (fun eps => shellAverage (innerShell N R eps) (absPow r f))
      (𝓝[>] 0) (𝓝 (|a| ^ r)) :=
  inner_average_tendsto hN hR (absPow_aestronglyMeasurable hf r) (h.absPow r ha)

theorem outer_absPow_average_tendsto {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    {f : Profile N} {a : ℝ} (hf : AEStronglyMeasurable f (lebesgue N))
    (h : UniformShellTrace (outerShell N R) f a) (r : ℝ) (ha : a ≠ 0 ∨ 0 ≤ r) :
    Tendsto (fun eps => shellAverage (outerShell N R eps) (absPow r f))
      (𝓝[>] 0) (𝓝 (|a| ^ r)) :=
  outer_average_tendsto hN hR (absPow_aestronglyMeasurable hf r) (h.absPow r ha)

theorem inner_product_average_tendsto {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    {f g : Profile N} {a b : ℝ} (hf : AEStronglyMeasurable f (lebesgue N))
    (hg : AEStronglyMeasurable g (lebesgue N))
    (hft : UniformShellTrace (innerShell N R) f a)
    (hgt : UniformShellTrace (innerShell N R) g b) :
    Tendsto (fun eps => shellAverage (innerShell N R eps) (fun x => f x * g x))
      (𝓝[>] 0) (𝓝 (a * b)) :=
  inner_average_tendsto hN hR (hf.mul hg) (hft.mul hgt)

theorem outer_product_average_tendsto {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    {f g : Profile N} {a b : ℝ} (hf : AEStronglyMeasurable f (lebesgue N))
    (hg : AEStronglyMeasurable g (lebesgue N))
    (hft : UniformShellTrace (outerShell N R) f a)
    (hgt : UniformShellTrace (outerShell N R) g b) :
    Tendsto (fun eps => shellAverage (outerShell N R eps) (fun x => f x * g x))
      (𝓝[>] 0) (𝓝 (a * b)) :=
  outer_average_tendsto hN hR (hf.mul hg) (hft.mul hgt)

end TfcTf000.ShellAverages
