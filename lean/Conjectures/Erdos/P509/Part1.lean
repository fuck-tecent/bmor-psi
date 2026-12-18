import Mathlib
/-
Erdős 509, ported to Goldbach (toolchain v4.36.0, Mathlib fc4f59e5).
Source: lefttosolve2/open-math-agents pull request 298833, author ksepehr,
file proofs/Erdos509.erdos_509.lean at commit 20df56514ddfece41847a827cc3bfc15aedffc86.
https://github.com/lefttosolve2/open-math-agents/pull/298833
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Changes: the statement of Erdos509.BoundedDiscCover is inlined as ECover.Goal,
the file is split into modules, and the final theorem is named for the task.
-/

/-
# Erdős 509. A disk cover with sum of radii at most two

Prepared with Codex for @ksepehr. Reused results from the LTS Wiki are credited in place.

We prove a covering estimate with twice the logarithmic capacity for a finite
union of nondegenerate continua. The equilibrium law is constructed by maximizing
energies of truncated kernels. The sign convention uses the logarithm of distance.
The polynomial sublevel has capacity one, by factorization and integration of
its logarithm over the equilibrium law.

The geometric argument minimizes capacity at fixed lower bounds for the real
part of the centroid and the capacities of all proper subfamilies. Filling and
merging reduce the number of pieces. On the real axis a contraction closes up
the gaps and an arcsine integral estimates the individual intervals.

Away from the axis we compress vertically, then enlarge using a sublevel of the
compressed potential. This lowers the full capacity and preserves the real part
of the centroid. A local energy inequality from circle means and a strict test
obtained by two weak limits ensure that no proper subfamily loses capacity.
The strict test uses the interaction with the omitted labels.

Main intermediate results in ECover include existence_proof, stable, attain,
real_dichotomy, horizontal, strict_obj, local_gain, gain_step and improvement.
The final theorem combines these results with induction on the number of pieces.
-/

namespace ECover

/-- The platform statement of Erdős 509. -/
abbrev Goal : Prop :=
  ∀ f : Polynomial ℂ, f.Monic → f.natDegree ≠ 0 →
    ∃ (I : Type) (c : I → ℂ) (r : I → ℝ), (∀ i, 0 < r i) ∧ Summable r ∧
      (∑' i, r i) ≤ 2 ∧ {z : ℂ | ‖f.eval z‖ ≤ 1} ⊆ ⋃ i, Metric.closedBall (c i) (r i)

end ECover

section

/- Equilibrium certificates for the logarithmic disk covering problem. -/

open MeasureTheory Set Filter Topology
noncomputable section

namespace ECover

/-- The logarithmic kernel truncated from below at radius `h > 0`. -/
def cut (h : ℝ) (z : ℂ) : ℝ := Real.log (max h ‖z‖)

/-- The continuous truncated potential of a compactly supported law. -/
def pot (h : ℝ) (μ : Measure ℂ) (z : ℂ) : ℝ := ∫ w, cut h (z - w) ∂μ

/-- The first moment of a probability measure. -/
def cen (μ : Measure ℂ) : ℂ := ∫ z, z ∂μ

/-- A compactly supported probability law with continuous potential. -/
structure Regular (μ : Measure ℂ) (U : ℂ → ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  bounded : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R
  lim : TendstoUniformly (fun h => pot h μ) U (𝓝[>] 0)
  cont : Continuous U
  na : NullSingletonClass μ

/-- A potential certificate for logarithmic capacity `exp M`. -/
structure Cert (K : Set ℂ) (μ : Measure ℂ) (U : ℂ → ℝ) (M : ℝ) : Prop
    extends Regular μ U where
  onK : ∀ᵐ z ∂μ, z ∈ K
  eq : ∀ z ∈ K, U z = M
  low : ∀ z, M ≤ U z

/-- A local distance condition shared by any finite union of nondegenerate continua. -/
def Thick (K : Set ℂ) (a : ℝ) : Prop :=
  ∀ x ∈ K, ∀ r ∈ Icc 0 a, ∃ y ∈ K, ‖x - y‖ = r

end ECover
end

end

section

/- Integrability and reciprocity of bounded-support logarithmic potentials. -/
open MeasureTheory Set Filter Topology
noncomputable section

namespace ECover

variable {μ ν : Measure ℂ} {U V : ℂ → ℝ} {h : ℝ}

set_option maxHeartbeats 2000000 in
theorem continuous_cut (hh : 0 < h) : Continuous (cut h) := by
  unfold cut
  exact (continuous_const.max continuous_norm).log fun _ =>
    (lt_of_lt_of_le hh (le_max_left _ _)).ne'

set_option maxHeartbeats 2000000 in
theorem cut_neg (h : ℝ) (x : ℂ) : cut h (-x) = cut h x := by
  simp [cut]

set_option maxHeartbeats 2000000 in
theorem cut_symm (h : ℝ) (x y : ℂ) : cut h (x-y) = cut h (y-x) := by
  simp only [cut, norm_sub_rev x y]

set_option maxHeartbeats 2000000 in
theorem cut_mono {r : ℝ} (hr : 0 < r) (hrh : r ≤ h) (x : ℂ) :
    cut r x ≤ cut h x :=
  Real.log_le_log (lt_of_lt_of_le hr (le_max_left _ _)) (max_le_max hrh le_rfl)

set_option maxHeartbeats 2000000 in
theorem ae_closedBall {R : ℝ} (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) :
    ∀ᵐ z ∂μ, z ∈ Metric.closedBall (0 : ℂ) R := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using hμ

set_option maxHeartbeats 2000000 in
theorem int_cont {E : Type*} [NormedAddCommGroup E] [IsFiniteMeasure μ]
    (hμ : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R) {f : ℂ → E} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨R,hR⟩ := hμ
  have hi : IntegrableOn f (Metric.closedBall (0 : ℂ) R) μ :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_closedBall hR)] at hi

set_option maxHeartbeats 2000000 in
theorem int_cont_prod [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R) (hν : ∃ R : ℝ, ∀ᵐ z ∂ν, ‖z‖ ≤ R)
    {f : ℂ × ℂ → ℝ} (hf : Continuous f) : Integrable f (μ.prod ν) := by
  obtain ⟨R,hR⟩ := hμ
  obtain ⟨S,hS⟩ := hν
  let A := Metric.closedBall (0 : ℂ) R ×ˢ Metric.closedBall (0 : ℂ) S
  have ha : IsCompact A := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hm : ∀ᵐ p ∂μ.prod ν, p ∈ A := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem ha.measurableSet).mpr
    filter_upwards [ae_closedBall hR] with x hx
    filter_upwards [ae_closedBall hS] with y hy
    exact ⟨hx,hy⟩
  have hi : IntegrableOn f A (μ.prod ν) := hf.continuousOn.integrableOn_compact ha
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at hi

set_option maxHeartbeats 2000000 in
theorem continuous_pot [IsFiniteMeasure μ] (hμ : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hh : 0 < h) : Continuous (pot h μ) := by
  obtain ⟨R,hR⟩ := hμ
  have hc := continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun z w : ℂ => cut h (z-w))
    ((continuous_cut hh).comp (continuous_fst.sub continuous_snd))
    (isCompact_closedBall (0 : ℂ) R)
  rw [Measure.restrict_eq_self_of_ae_mem (ae_closedBall hR)] at hc
  exact hc

set_option maxHeartbeats 2000000 in
theorem int_cut [IsFiniteMeasure μ] (hμ : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hh : 0 < h) (z : ℂ) : Integrable (fun w => cut h (z-w)) μ :=
  int_cont hμ ((continuous_cut hh).comp (continuous_const.sub continuous_id))

set_option maxHeartbeats 2000000 in
theorem pot_swap [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R) (hν : ∃ R : ℝ, ∀ᵐ z ∂ν, ‖z‖ ≤ R)
    (hh : 0 < h) : (∫ z, pot h μ z ∂ν) = ∫ z, pot h ν z ∂μ := by
  unfold pot
  rw [integral_integral_swap (f := fun z w : ℂ => cut h (z-w))
    (int_cont_prod hν hμ ((continuous_cut hh).comp (continuous_fst.sub continuous_snd)))]
  exact integral_congr_ae (Eventually.of_forall fun w =>
    integral_congr_ae (Eventually.of_forall fun z => cut_symm h z w))

set_option maxHeartbeats 2000000 in
theorem Regular.integrable (hμ : Regular μ U) (hν : Regular ν V) : Integrable U ν := by
  let := hν.prob
  exact int_cont hν.bounded hμ.cont

set_option maxHeartbeats 2000000 in
theorem Regular.tendsto_int (hμ : Regular μ U) (hν : Regular ν V) :
    Tendsto (fun h => ∫ z, pot h μ z ∂ν) (𝓝[>] 0) (𝓝 (∫ z, U z ∂ν)) := by
  let := hμ.prob
  let := hν.prob
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, Metric.tendstoUniformly_iff.mp hμ.lim (ε/2)
    (half_pos hε)] with h hh hu
  have hi := int_cont hν.bounded (continuous_pot hμ.bounded (show 0 < h from hh))
  rw [dist_comm, dist_eq_norm, ← integral_sub (hμ.integrable hν) hi]
  have hle : ∀ᵐ x ∂ν, ‖U x - pot h μ x‖ ≤ ε/2 :=
    Eventually.of_forall fun x => by simpa only [dist_eq_norm] using (hu x).le
  have hn := norm_integral_le_of_norm_le_const hle
  exact hn.trans_lt (show ε/2 * ν.real univ < ε by simpa using half_lt_self hε)

set_option maxHeartbeats 2000000 in
theorem Regular.mutual (hμ : Regular μ U) (hν : Regular ν V) :
    (∫ z, U z ∂ν) = ∫ z, V z ∂μ := by
  let := hμ.prob
  let := hν.prob
  refine tendsto_nhds_unique_of_eventuallyEq (hμ.tendsto_int hν) (hν.tendsto_int hμ) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact pot_swap hμ.bounded hν.bounded hh

end ECover
end

end

section

/- The uniform circle law and the regularized mean value formula. -/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section

namespace ECover

def ringLaw (c : ℂ) (h : ℝ) : Measure ℂ :=
  (ENNReal.ofReal (2 * π))⁻¹ •
    Measure.map (circleMap c h) (volume.restrict (Ioc 0 (2 * π)))

instance ringLaw_prob (c : ℂ) (h : ℝ) : IsProbabilityMeasure (ringLaw c h) where
  measure_univ := by
    rw [ringLaw, Measure.smul_apply, Measure.map_apply (measurable_circleMap _ _)
      MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, Real.volume_Ioc, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr two_pi_pos).ne' ENNReal.ofReal_ne_top

set_option maxHeartbeats 2000000 in
theorem integral_ringLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f : ℂ → E} (hf : Measurable f) (c : ℂ) (h : ℝ) :
    (∫ z, f z ∂ringLaw c h) = circleAverage f c h := by
  rw [ringLaw, integral_smul_measure, integral_map (measurable_circleMap _ _).aemeasurable
    hf.aestronglyMeasurable, ENNReal.toReal_inv, ENNReal.toReal_ofReal two_pi_pos.le,
    circleAverage_def, intervalIntegral.integral_of_le two_pi_pos.le]

set_option maxHeartbeats 2000000 in
theorem ringLaw_sphere (c : ℂ) (h : ℝ) :
    ∀ᵐ z ∂ringLaw c h, z ∈ Metric.sphere c |h| := by
  rw [ae_iff]
  change ringLaw c h (Metric.sphere c |h|)ᶜ = 0
  rw [ringLaw, Measure.smul_apply, Measure.map_apply
    (measurable_circleMap _ _) (show MeasurableSet (Metric.sphere c |h|)ᶜ from
      Metric.isClosed_sphere.measurableSet.compl)]
  have hz : circleMap c h ⁻¹' (Metric.sphere c |h|)ᶜ = ∅ := by
    ext θ
    simp only [mem_preimage, mem_compl_iff, circleMap_mem_sphere', not_true_eq_false,
      mem_empty_iff_false]
  rw [hz, measure_empty, smul_zero]

set_option maxHeartbeats 2000000 in
theorem ringLaw_bounded (c : ℂ) (h : ℝ) : ∃ R : ℝ, ∀ᵐ z ∂ringLaw c h, ‖z‖ ≤ R := by
  refine ⟨|h| + ‖c‖, ?_⟩
  filter_upwards [ringLaw_sphere c h] with z hz
  calc
    ‖z‖ ≤ ‖z-c‖ + ‖c‖ := norm_le_norm_sub_add z c
    _ = _ := by rw [mem_sphere_iff_norm.mp hz]

set_option maxHeartbeats 2000000 in
theorem ringLaw_na (c : ℂ) {h : ℝ} (hh : h ≠ 0) : NullSingletonClass (ringLaw c h) where
  measure_singleton z := by
    rw [ringLaw, Measure.smul_apply,
      Measure.map_apply (measurable_circleMap _ _) (measurableSet_singleton z),
      Measure.restrict_apply ((measurable_circleMap _ _) (measurableSet_singleton z))]
    have hi : InjOn (circleMap c h) (Ioc 0 (2 * π)) := by
      rw [← uIoc_of_le two_pi_pos.le]
      exact injOn_circleMap_of_abs_sub_le hh (by simp [abs_of_pos two_pi_pos])
    have hf : (circleMap c h ⁻¹' {z} ∩ Ioc 0 (2 * π)).Finite := by
      apply Set.Finite.of_finite_image (f := circleMap c h) _ (hi.mono inter_subset_right)
      exact (finite_singleton z).subset (image_subset_iff.mpr inter_subset_left)
    rw [hf.measure_zero volume, smul_zero]

end ECover
end

end

section

/- Mean identity for continuous potentials and support of equilibrium laws. -/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section

namespace ECover

variable {μ : Measure ℂ} {U : ℂ → ℝ} {c : ℂ} {h r : ℝ}

set_option maxHeartbeats 2000000 in
theorem ringLaw_log_integrable (c : ℂ) (h : ℝ) (a : ℂ) :
    Integrable (fun z : ℂ => log ‖z-a‖) (ringLaw c h) := by
  apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr two_pi_pos).ne')
  have hm : Measurable (fun z : ℂ => log ‖z-a‖) := by fun_prop
  rw [integrable_map_measure hm.aestronglyMeasurable (measurable_circleMap _ _).aemeasurable]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mp
    (circleIntegrable_log_norm_sub_const (a := a) (c := c) h)

set_option maxHeartbeats 2000000 in
theorem ringLaw_log (c : ℂ) (hh : 0 < h) (a : ℂ) :
    (∫ z, log ‖z-a‖ ∂ringLaw c h) = cut h (c-a) := by
  rw [integral_ringLaw (by fun_prop), circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hh.ne',
    posLog_eq_log_max_one (by positivity), ← log_mul hh.ne' (by positivity),
    mul_max_of_nonneg _ _ hh.le, mul_one, mul_inv_cancel_left₀ hh.ne']
  rfl

set_option maxHeartbeats 2000000 in
theorem ringLaw_log_le (c : ℂ) (hh : 0 < h) (hr : 0 < r) (a : ℂ) :
    cut h (c-a) ≤ pot r (ringLaw c h) a := by
  let := ringLaw_na c hh.ne'
  rw [← ringLaw_log c hh a]
  apply integral_mono_ae (ringLaw_log_integrable c h a) (int_cut (ringLaw_bounded c h) hr a)
  filter_upwards [(ringLaw c h).ae_ne a] with z hz
  rw [cut_symm r a z]
  exact log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) (le_max_right _ _)

set_option maxHeartbeats 2000000 in
theorem norm_le_edge_sum {x y z : ℝ} (hx : x ≤ y) (hz : y ≤ z) :
    ‖y‖ ≤ ‖x‖ + ‖z‖ := by
  simp only [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [neg_le_abs x, abs_nonneg z],
    by linarith [le_abs_self z, abs_nonneg x]⟩

set_option maxHeartbeats 2000000 in
theorem pot_ringLaw_limit (c : ℂ) (hh : 0 < h) (a : ℂ) :
    Tendsto (fun r => pot r (ringLaw c h) a) (𝓝[>] 0) (𝓝 (cut h (c-a))) := by
  let := ringLaw_na c hh.ne'
  rw [← ringLaw_log c hh a]
  unfold pot
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖log ‖z-a‖‖ + ‖cut 1 (a-z)‖) ?_ ?_
    ((ringLaw_log_integrable c h a).norm.add
      (int_cut (ringLaw_bounded c h) zero_lt_one a).norm) ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (int_cut (ringLaw_bounded c h) hr a).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds zero_lt_one)] with r hr hr1
    filter_upwards [(ringLaw c h).ae_ne a] with z hz
    refine norm_le_edge_sum ?_ (cut_mono hr (le_of_lt hr1) _)
    rw [cut_symm r a z]
    exact log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) (le_max_right _ _)
  · filter_upwards [(ringLaw c h).ae_ne a] with z hz
    apply Tendsto.congr' _ tendsto_const_nhds
    have hp : 0 < ‖z-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hp)] with r hr
    rw [cut_symm r a z, cut, max_eq_right (le_of_lt hr)]

set_option maxHeartbeats 2000000 in
theorem pot_mono [IsFiniteMeasure μ] (hμ : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hr : 0 < r) (hrh : r ≤ h) (x : ℂ) : pot r μ x ≤ pot h μ x :=
  integral_mono (int_cut hμ hr x) (int_cut hμ (hr.trans_le hrh) x)
    fun _ => cut_mono hr hrh _

set_option maxHeartbeats 2000000 in
theorem pot_ringLaw_int_limit [IsFiniteMeasure μ]
    (hμ : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R) (c : ℂ) (hh : 0 < h) :
    Tendsto (fun r => ∫ z, pot r (ringLaw c h) z ∂μ) (𝓝[>] 0) (𝓝 (pot h μ c)) := by
  unfold pot
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖cut h (c-z)‖ + ‖pot 1 (ringLaw c h) z‖) ?_ ?_
    ((int_cut hμ hh c).norm.add
      (int_cont hμ (continuous_pot (ringLaw_bounded c h) zero_lt_one)).norm) ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (continuous_pot (ringLaw_bounded c h) hr).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds zero_lt_one)] with r hr hr1
    exact Eventually.of_forall fun z =>
      norm_le_edge_sum (ringLaw_log_le c hh hr z)
        (pot_mono (ringLaw_bounded c h) hr hr1.le z)
  · exact Eventually.of_forall fun z => pot_ringLaw_limit c hh z

set_option maxHeartbeats 2000000 in
theorem Regular.circle (hμ : Regular μ U) (hh : 0 < h) (z : ℂ) :
    circleAverage U z h = pot h μ z := by
  let := hμ.prob
  rw [← integral_ringLaw hμ.cont.measurable]
  have hl : Tendsto (fun r => ∫ w, pot r μ w ∂ringLaw z h)
      (𝓝[>] 0) (𝓝 (∫ w, U w ∂ringLaw z h)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, Metric.tendstoUniformly_iff.mp hμ.lim (ε/2)
      (half_pos hε)] with r hr hu
    have hi := int_cont (ringLaw_bounded z h) (continuous_pot hμ.bounded (show 0 < r from hr))
    rw [dist_comm, dist_eq_norm, ← integral_sub (int_cont (ringLaw_bounded z h) hμ.cont) hi]
    have hle : ∀ᵐ x ∂ringLaw z h, ‖U x - pot r μ x‖ ≤ ε/2 :=
      Eventually.of_forall fun x => by simpa only [dist_eq_norm] using (hu x).le
    have hn := norm_integral_le_of_norm_le_const hle
    exact hn.trans_lt (show ε/2 * (ringLaw z h).real univ < ε by simpa using half_lt_self hε)
  refine tendsto_nhds_unique_of_eventuallyEq hl (pot_ringLaw_int_limit hμ.bounded z hh) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact pot_swap hμ.bounded (ringLaw_bounded z h) hr

set_option maxHeartbeats 2000000 in
theorem Regular.le_pot (hμ : Regular μ U) (hh : 0 < h) (z : ℂ) : U z ≤ pot h μ z := by
  let := hμ.prob
  apply le_of_tendsto (hμ.lim.tendsto_at z)
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hh)] with r hr hrh
  exact pot_mono hμ.bounded hr hrh.le z

set_option maxHeartbeats 2000000 in
theorem Cert.frontier_ae {K : Set ℂ} {M : ℝ} (c : Cert K μ U M) (hK : IsCompact K) :
    ∀ᵐ z ∂μ, z ∈ frontier K := by
  let := c.prob
  have hs : ∀ᵐ z ∂μ, z ∈ μ.support := Measure.support_mem_ae
  filter_upwards [c.onK, hs] with z hz hzs
  rw [frontier, hK.isClosed.closure_eq]
  refine ⟨hz, ?_⟩
  intro hz'
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hz')
  have hpot : ∀ s : ℝ, 0 < s → s ≤ r → pot s μ z = M := by
    intro s hp hle
    rw [← c.toRegular.circle hp, ← integral_ringLaw c.cont.measurable]
    apply integral_eq_const
    filter_upwards [ringLaw_sphere z s] with x hx
    apply c.eq x (hball _)
    rw [Metric.mem_closedBall, Metric.mem_sphere.mp hx, abs_of_pos hp]
    exact hle
  have hhr := half_pos hr
  have hae : (fun w => cut (r/2) (z-w)) =ᵐ[μ] (fun w => cut r (z-w)) := by
    apply (integral_eq_iff_of_ae_le (int_cut c.bounded hhr z) (int_cut c.bounded hr z)
      (Eventually.of_forall fun _ => cut_mono hhr (half_le_self hr.le) _)).mp
    exact (hpot _ hhr (half_le_self hr.le)).trans (hpot _ hr le_rfl).symm
  have hclosed : IsClosed {w : ℂ | cut (r/2) (z-w) = cut r (z-w)} :=
    isClosed_eq ((continuous_cut hhr).comp (continuous_const.sub continuous_id))
      ((continuous_cut hr).comp (continuous_const.sub continuous_id))
  have hz0 : cut (r/2) (z-z) = cut r (z-z) :=
    (Measure.support_subset_of_isClosed hclosed hae) hzs
  simp only [cut, sub_self, norm_zero, max_eq_left hhr.le, max_eq_left hr.le] at hz0
  exact (Real.log_lt_log hhr (half_lt_self hr)).ne hz0

end ECover
end

end

section

/- Finite decomposition of the complete polynomial sublevel. -/
open Polynomial Set Filter Topology

namespace ECover

def Piece (K : Set ℂ) : Prop :=
  IsCompact K ∧ IsConnected K ∧ K.Nontrivial

def Family (K : Set ℂ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (A : ι → Set ℂ),
    (∀ i, Piece (A i)) ∧ K = ⋃ i, A i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f1c780fe0d8f9d6df1fcd27728d6f3bf4156c874/proofs/Erdos1041.exists_connected_component_contains_two_roots.lean#L155-L187 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
theorem polynomial_component_surj (p : ℂ[X]) (hdeg : 0 < p.natDegree)
    {z : ℂ} (hz : ‖p.eval z‖ < 1) :
    p.eval '' connectedComponentIn {q : ℂ | ‖p.eval q‖ < 1} z = Metric.ball 0 1 := by
  let S := {q : ℂ | ‖p.eval q‖ < 1}
  let D := Metric.ball (0 : ℂ) 1
  let U := connectedComponentIn S z
  have hzS : z ∈ S := hz
  have hUS : U ⊆ S := connectedComponentIn_subset S z
  have hzU : z ∈ U := mem_connectedComponentIn hzS
  have hU : IsConnected U := isConnected_connectedComponentIn_iff.mpr hzS
  have hD : IsPreconnected D := (convex_ball (0 : ℂ) 1).isPreconnected
  have hSopen : IsOpen S := isOpen_lt (p.continuous.norm) continuous_const
  have hmap : IsOpenMap p.eval := by
    rcases (AnalyticOnNhd.eval_polynomial p).is_constant_or_isOpenMap with ⟨w, heq⟩ | hopen
    · have hpconst : p = C w := Polynomial.funext (by simpa using heq)
      simp [hpconst] at hdeg
    · exact hopen
  have himage : p.eval '' U ⊆ D := by
    rintro w ⟨q, hq, rfl⟩
    simpa [S, D, Metric.mem_ball, dist_zero_right] using hUS hq
  have hpart : closure U ∩ S ⊆ U := by
    have hpre : IsPreconnected (closure U ∩ S) :=
      hU.isPreconnected.subset_closure
        (fun q hq => ⟨subset_closure hq, hUS hq⟩) inter_subset_left
    exact hpre.subset_connectedComponentIn ⟨subset_closure hzU, hzS⟩ inter_subset_right
  have hclSub := p.isClosedMap_eval.closure_image_subset U
  refine Subset.antisymm himage (hD.subset_of_closure_inter_subset
    (hmap _ hSopen.connectedComponentIn) ⟨p.eval z, himage ⟨z, hzU, rfl⟩, ⟨z, hzU, rfl⟩⟩ ?_)
  intro w hw
  obtain ⟨q, hq, rfl⟩ := hclSub hw.1
  have hqS : q ∈ S := by
    simpa [S, D, Metric.mem_ball, dist_zero_right] using hw.2
  exact ⟨q, hpart ⟨hq, hqS⟩, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f1c780fe0d8f9d6df1fcd27728d6f3bf4156c874/proofs/Erdos1048.erdos_1048.variants.diam_gt_two_sub_sq.lean#L187-L192 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
theorem escape_sublevel_compact (p : ℂ[X])
    (hdeg : 0 < p.natDegree) (c : ℝ) :
    IsCompact {z : ℂ | ‖p.eval z‖ ≤ c} := by
  simpa only [Metric.closedBall, dist_zero_right, preimage_ofPred_eq] using
    (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hdeg)).isCompact_preimage
      (isCompact_closedBall (0 : ℂ) c)

set_option maxHeartbeats 2000000 in
theorem poly_openMap (p : ℂ[X]) (hdeg : 0 < p.natDegree) : IsOpenMap p.eval := by
  rcases (AnalyticOnNhd.eval_polynomial p).is_constant_or_isOpenMap with ⟨w, heq⟩ | hopen
  · have hpconst : p = C w := Polynomial.funext (by simpa using heq)
    simp [hpconst] at hdeg
  · exact hopen

set_option maxHeartbeats 2000000 in
theorem poly_closure (p : ℂ[X]) (hdeg : 0 < p.natDegree) :
    closure {z : ℂ | ‖p.eval z‖ < 1} = {z : ℂ | ‖p.eval z‖ ≤ 1} := by
  have h := (poly_openMap p hdeg).preimage_closure_eq_closure_preimage
    p.continuous (Metric.ball 0 1)
  rw [closure_ball _ one_ne_zero] at h
  simpa only [Metric.ball, Metric.closedBall, dist_zero_right, preimage_ofPred_eq] using h.symm

set_option maxHeartbeats 2000000 in
theorem poly_family (p : ℂ[X]) (hp : p.Monic) (hdeg : 0 < p.natDegree) :
    Family {z : ℂ | ‖p.eval z‖ ≤ 1} := by
  classical
  let S := {z : ℂ | ‖p.eval z‖ < 1}
  let B := p.roots.toFinset
  have hroot (a : ℂ) (ha : a ∈ B) : a ∈ S := by
    have hzero : p.eval a = 0 := (mem_roots hp.ne_zero).mp (Multiset.mem_toFinset.mp ha)
    simp [S,hzero]
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.mp hdeg).ne'
  have hB : Nonempty B :=
    ⟨⟨a, Multiset.mem_toFinset.mpr ((mem_roots hp.ne_zero).mpr ha)⟩⟩
  let A : B → Set ℂ := fun i => connectedComponentIn S i.val
  have hU : S = ⋃ i, A i := by
    apply Subset.antisymm
    · intro z hz
      have hz0 : 0 ∈ p.eval '' connectedComponentIn S z := by
        rw [polynomial_component_surj p hdeg hz]
        exact Metric.mem_ball_self one_pos
      obtain ⟨w, hw, hw0⟩ := hz0
      let i : B := ⟨w,Multiset.mem_toFinset.mpr ((mem_roots hp.ne_zero).mpr hw0)⟩
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      change z ∈ connectedComponentIn S w
      rw [← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hz
    · exact iUnion_subset fun i => connectedComponentIn_subset S i.val
  refine ⟨B, inferInstance, hB, fun i => closure (A i), ?_, ?_⟩
  · intro i
    have hi : (i : ℂ) ∈ S := hroot _ i.property
    have hrest : A i ⊆ S := connectedComponentIn_subset _ _
    have hc : IsCompact (closure S) := by
      rw [poly_closure p hdeg]
      exact escape_sublevel_compact p hdeg 1
    refine ⟨hc.of_isClosed_subset isClosed_closure (closure_mono hrest),
      (isConnected_connectedComponentIn_iff.mpr hi).closure, ?_⟩
    have hiA : (i : ℂ) ∈ A i := mem_connectedComponentIn hi
    have hop : IsOpen S := isOpen_lt p.continuous.norm continuous_const
    have hoA : IsOpen (A i) := hop.connectedComponentIn
    have hn : ∀ᶠ z in 𝓝[≠] (i : ℂ), z ∈ A i := mem_nhdsWithin_of_mem_nhds (hoA.mem_nhds hiA)
    obtain ⟨w, hw, hne⟩ := (hn.and eventually_mem_nhdsWithin).exists
    exact ⟨w,subset_closure hw,_,subset_closure hiA,hne⟩
  · rw [← poly_closure p hdeg]
    change closure S = _
    rw [hU, closure_iUnion_of_finite]

end ECover

end

section

/- The equilibrium level of a monic unit sublevel from its boundary integral. -/
open Polynomial Set Filter Topology MeasureTheory

namespace ECover

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed5baad274ffe710547ffe3ccd035f75848576f0/reductions/Erdos1042.erdos_1042.variants.universal.R1.H1.R1.lean#L268-L273 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
theorem counting_prod_index {R M : Type*} [CommMonoid M] (s : Multiset R)
    (g : R → M) : (s.map g).prod = ∏ i : Fin s.toList.length, g (s.toList.get i) := by
  rw [← List.prod_ofFn]
  change _ = (List.ofFn (g ∘ s.toList.get)).prod
  rw [← List.map_ofFn, List.ofFn_get]
  simp

set_option maxHeartbeats 2000000 in
theorem Cert.interior_eval {K : Set ℂ} {μ : Measure ℂ} {U : ℂ → ℝ} {M : ℝ}
    (c : Cert K μ U M) (hμ : ∀ᵐ z ∂μ, z ∈ frontier K)
    {a : ℂ} (ha : a ∈ interior K) :
    Integrable (fun z => Real.log ‖z-a‖) μ ∧ (∫ z, Real.log ‖z-a‖ ∂μ) = M := by
  let := c.prob
  obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.mp isOpen_interior a ha
  have heq (s : ℝ) (hs : s ≤ r) :
      (fun z => cut s (a-z)) =ᵐ[μ] fun z => Real.log ‖z-a‖ := by
    filter_upwards [hμ] with z hz
    have hza : r ≤ ‖z-a‖ := by
      by_contra! h
      exact hz.2 (hrK (by rwa [Metric.mem_ball,dist_eq_norm]))
    simp only [cut, norm_sub_rev a z, max_eq_right (hs.trans hza)]
  refine ⟨(int_cut c.bounded hr a).congr (heq r le_rfl), ?_⟩
  have hp : (fun s => pot s μ a) =ᶠ[𝓝[>] (0:ℝ)] fun _ => ∫ z, Real.log ‖z-a‖ ∂μ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with s hs
    exact integral_congr_ae (heq s (le_of_lt hs))
  have hlim := (c.lim.tendsto_at a).congr' hp
  exact (tendsto_nhds_unique tendsto_const_nhds hlim).trans (c.eq a (interior_subset ha))

set_option maxHeartbeats 2000000 in
theorem poly_level (p : ℂ[X]) (hp : p.Monic) (hdeg : 0 < p.natDegree)
    {μ : Measure ℂ} {U : ℂ → ℝ} {M : ℝ}
    (c : Cert {z : ℂ | ‖p.eval z‖ ≤ 1} μ U M)
    (hbd : ∀ᵐ z ∂μ, z ∈ frontier {z : ℂ | ‖p.eval z‖ ≤ 1}) : M = 0 := by
  classical
  let n := p.roots.toList.length
  let a : Fin n → ℂ := p.roots.toList.get
  have hn : n = p.natDegree := by
    simpa [n] using (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  have hroot (i : Fin n) : p.eval (a i) = 0 :=
    (mem_roots hp.ne_zero).mp (Multiset.mem_toList.mp (List.get_mem _ i))
  let f (i : Fin n) (z : ℂ) := Real.log ‖z - a i‖
  have hf (i : Fin n) : Integrable (f i) μ ∧ (∫ z, f i z ∂μ) = M := by
    apply c.interior_eval hbd
    apply mem_interior_iff_mem_nhds.mpr
    have hop : IsOpen {z : ℂ | ‖p.eval z‖ < 1} := isOpen_lt p.continuous.norm continuous_const
    apply Filter.mem_of_superset (hop.mem_nhds (show ‖p.eval (a i)‖ < 1 by simp [hroot]))
    exact fun z hz => (show ‖p.eval z‖ < 1 from hz).le
  have hsum : (fun z => ∑ i, f i z) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [hbd] with z hz
    have h1 : ‖p.eval z‖ = 1 :=
      frontier_le_subset_eq p.continuous.norm continuous_const hz
    have hprod : ∏ i : Fin n, ‖z - a i‖ = 1 := by
      rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hp, counting_prod_index,
        norm_prod] at h1
      exact h1
    have hnz : ∀ i ∈ (Finset.univ : Finset (Fin n)), ‖z - a i‖ ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (hprod.trans_ne one_ne_zero)
    exact (Real.log_prod hnz).symm.trans ((congrArg Real.log hprod).trans Real.log_one)
  have htot := integral_congr_ae hsum
  rw [integral_finsetSum Finset.univ (f:=f) (fun i _ => (hf i).1)] at htot
  have hz : (n : ℝ) * M = 0 := by
    simpa [fun i => (hf i).2] using htot
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast ((hn.trans_ne hdeg.ne')))

end ECover

end

section

/- Combining finite covers under the capacity dichotomy. -/
open Polynomial Set Filter Topology MeasureTheory

namespace ECover

def Block {ι : Type} (A : ι → Set ℂ) (S : Set ι) : Set ℂ :=
  ⋃ i : S, A i

def Proper {ι : Type} (S : Set ι) : Prop :=
  S.Nonempty ∧ ∃ i, i ∉ S

/-- A finite cover by proper subfamilies with total capacity at most r.
The subfamilies need not be disjoint. -/
def Split {ι : Type} (A : ι → Set ℂ) (c : Set ℂ → ℝ) (r : ℝ) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (J : β → Set ι),
    (∀ j, Proper (J j)) ∧ (∀ i, ∃ j, i ∈ J j) ∧ (∑ j, c (Block A (J j))) ≤ r

structure Pack (K : Set ℂ) (r : ℝ) where
  ι : Type
  inst : Fintype ι
  center : ι → ℂ
  rad : ι → ℝ
  pos : ∀ i, 0 < rad i
  budget : ∑ i, rad i ≤ 2 * r
  covers : ∀ z ∈ K, ∃ i, ‖z - center i‖ ≤ rad i

set_option maxHeartbeats 2000000 in
theorem onePack {K : Set ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∃ x : ℂ, ∀ z ∈ K, ‖z - x‖ ≤ 2*r) : Nonempty (Pack K r) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨⟨Unit, inferInstance, fun _ => x, fun _ => 2*r,
    fun _ => by positivity, by simp, fun z hz => ⟨(),hx z hz⟩⟩⟩

set_option maxHeartbeats 2000000 in
theorem splitPack {ι : Type} {A : ι → Set ℂ} {c : Set ℂ → ℝ} {r : ℝ}
    (hs : Split A c r)
    (hp : ∀ S, Proper S → Nonempty (Pack (Block A S) (c (Block A S)))) :
    Nonempty (Pack (⋃ i, A i) r) := by
  classical
  obtain ⟨β,hβ,J,hJ,hi,hr⟩ := hs
  let p := fun j => Classical.choice (hp (J j) (hJ j))
  let fi : ∀ j, Fintype (p j).ι := fun j => (p j).inst
  refine ⟨⟨Σ j, (p j).ι, inferInstance, fun q => (p q.1).center q.2,
    fun q => (p q.1).rad q.2, fun q => (p q.1).pos q.2, ?_, ?_⟩⟩
  · rw [Fintype.sum_sigma]
    calc
      _ ≤ ∑ j, 2 * c (Block A (J j)) := Finset.sum_le_sum fun j _ => (p j).budget
      _ ≤ 2 * r := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hr (by norm_num)
  · intro z hz
    obtain ⟨i, hi'⟩ := mem_iUnion.mp hz
    obtain ⟨j, hj⟩ := hi i
    have hmem : z ∈ Block A (J j) := mem_iUnion.mpr ⟨⟨i,hj⟩,hi'⟩
    obtain ⟨q,hq⟩ := (p j).covers z hmem
    exact ⟨⟨j,q⟩,hq⟩

def Dichotomy (c : Set ℂ → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : ι → Set ℂ),
    (∀ i, Piece (A i)) →
    (∃ x : ℂ, ∀ z ∈ ⋃ i, A i, ‖z - x‖ ≤ 2 * c (⋃ i, A i)) ∨
    Split A c (c (⋃ i, A i))

set_option maxHeartbeats 2000000 in
theorem family_pack {c : Set ℂ → ℝ} (hc : ∀ S, 0 < c S) (h : Dichotomy c)
    {K : Set ℂ} (hK : Family K) : Nonempty (Pack K (c K)) := by
  classical
  have go (n : ℕ) : ∀ (ι : Type) [Fintype ι] [Nonempty ι],
      Fintype.card ι = n → ∀ A : ι → Set ℂ, (∀ i, Piece (A i)) →
       Nonempty (Pack (⋃ i, A i) (c (⋃ i, A i))) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro ι fin ne hn A hA
      rcases h ι A hA with hor | hsplit
      · exact onePack (hc _) hor
      apply splitPack hsplit
      rintro S ⟨hne, x, hx⟩
      let : Nonempty S := hne.to_subtype
      have hlt : Fintype.card S < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (p := fun i => i ∈ S) hx
      exact ih _ hlt S rfl (fun i => A i) (fun i => hA i)
  obtain ⟨ι,fi,ne,A,hA,rfl⟩ := hK
  let := Fintype.ofFinite ι
  exact go _ ι rfl A hA

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed5baad274ffe710547ffe3ccd035f75848576f0/reductions/Erdos509.erdos_509.R2.lean#L182-L190 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
lemma finite_cover (S : Set ℂ) (ι : Type) [Fintype ι] (c : ι → ℂ) (r : ι → ℝ)
    (hpos : ∀ i, 0 < r i) (hsum : ∑ i, r i ≤ 2)
    (hcover : ∀ z ∈ S, ∃ i, ‖z - c i‖ ≤ r i) :
    ∃ (I : Type) (c : I → ℂ) (r : I → ℝ), (∀ i, 0 < r i) ∧ Summable r ∧
      (∑' i, r i) ≤ 2 ∧ S ⊆ ⋃ i, Metric.closedBall (c i) (r i) := by
  refine ⟨ι, c, r, hpos, (hasSum_fintype r).summable, ?_, ?_⟩
  · simpa [tsum_fintype] using hsum
  · intro z hz
    obtain ⟨i, hi⟩ := hcover z hz
    exact Set.mem_iUnion.mpr ⟨i, by simpa [Metric.mem_closedBall, dist_eq_norm] using hi⟩

set_option maxHeartbeats 2000000 in
theorem poly_from_dichotomy {c : Set ℂ → ℝ} (hc : ∀ S, 0 < c S)
    (h : Dichotomy c) (hcert : ∀ K, Family K →
      ∃ μ U M, Cert K μ U M ∧ (∀ᵐ z ∂μ, z ∈ frontier K) ∧ c K = Real.exp M) :
    Goal := by
  intro p hp hn
  have hK := poly_family p hp (Nat.pos_of_ne_zero hn)
  obtain ⟨μ,U,M,hμ,hbd,he⟩ := hcert _ hK
  have hzero := poly_level p hp (Nat.pos_of_ne_zero hn) hμ hbd
  obtain ⟨P⟩ := family_pack hc h hK
  let := P.inst
  refine finite_cover _ _ P.center P.rad P.pos ?_ P.covers
  simpa only [he, hzero, Real.exp_zero, mul_one] using P.budget

end ECover

end

section

/- Geometric families and their logarithmic capacity. -/
open Polynomial Set Filter Topology MeasureTheory Metric

noncomputable section
namespace ECover

def level (K : Set ℂ) : ℝ := sSup {M | ∃ μ U, Cert K μ U M}
def cap (K : Set ℂ) : ℝ := Real.exp (level K)

def Existence : Prop :=
  ∀ K : Set ℂ, IsCompact K → K.Nonempty → ∀ a : ℝ, 0 < a → Thick K a →
    ∃ μ U M, Cert K μ U M

variable {K L : Set ℂ} {μ ν : Measure ℂ} {U V : ℂ → ℝ} {M N : ℝ}

set_option maxHeartbeats 2000000 in
theorem level_le (c : Cert K μ U M) (d : Cert L ν V N) (hs : K ⊆ L) : M ≤ N := by
  let := c.prob
  let := d.prob
  calc
    M ≤ ∫ z, U z ∂ν := by
      have h : (∫ _ : ℂ, M ∂ν) ≤ ∫ z, U z ∂ν :=
        integral_mono (integrable_const M) (c.toRegular.integrable d.toRegular) c.low
      simpa using h
    _ = ∫ z, V z ∂μ := c.toRegular.mutual d.toRegular
    _ = N := integral_eq_const (c.onK.mono fun z hz => d.eq z (hs hz))

set_option maxHeartbeats 2000000 in
theorem Cert.level_eq (c : Cert K μ U M) : level K = M := by
  have hs : {r | ∃ μ U, Cert K μ U r} = {M} := by
    ext r
    constructor
    · rintro ⟨ν,V,d⟩
      exact (level_le d c subset_rfl).antisymm (level_le c d subset_rfl)
    · rintro rfl
      exact ⟨μ,U,c⟩
  rw [level,hs,csSup_singleton]

set_option maxHeartbeats 2000000 in
theorem Cert.cap_eq (c : Cert K μ U M) : cap K = Real.exp M := by
  rw [cap,c.level_eq]

set_option maxHeartbeats 2000000 in
theorem cap_pos (K : Set ℂ) : 0 < cap K := Real.exp_pos _

set_option maxHeartbeats 2000000 in
theorem Piece.family (ha : Piece K) : Family K :=
  ⟨Unit, inferInstance, inferInstance, fun _ => K, fun _ => ha, by ext z; exact ⟨fun hz => mem_iUnion.mpr ⟨(),hz⟩, fun hz => (mem_iUnion.mp hz).choose_spec⟩⟩

set_option maxHeartbeats 2000000 in
theorem family_union {ι : Type} [Finite ι] [Nonempty ι] {A : ι → Set ℂ}
    (h : ∀ i, Piece (A i)) : Family (⋃ i, A i) :=
  ⟨ι, inferInstance, inferInstance, A, h, rfl⟩

set_option maxHeartbeats 2000000 in
theorem family_block {ι : Type} [Finite ι] {A : ι → Set ℂ}
    (h : ∀ i, Piece (A i)) {S : Set ι} (hne : S.Nonempty) : Family (Block A S) := by
  let : Nonempty S := hne.to_subtype
  exact family_union (A := fun i : S => A i) fun i => h i

set_option maxHeartbeats 2000000 in
theorem Family.compact (h : Family K) : IsCompact K := by
  obtain ⟨ι,fi,ne,A,hA,rfl⟩ := h
  exact isCompact_iUnion fun i => (hA i).1

set_option maxHeartbeats 2000000 in
theorem Family.nonempty (h : Family K) : K.Nonempty := by
  obtain ⟨ι,fi,⟨i⟩,A,hA,rfl⟩ := h
  exact (hA i).2.1.nonempty.mono (subset_iUnion A i)

set_option maxHeartbeats 2000000 in
theorem intermediate_norm (hc : IsConnected K) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K)
    {r : ℝ} (hr : 0 ≤ r) (h : r ≤ ‖x-y‖) : ∃ z ∈ K, ‖x-z‖ = r := by
  have hf : Continuous (fun z : ℂ => ‖x-z‖) := by fun_prop
  exact hc.isPreconnected.intermediate_value hx hy hf.continuousOn
    (show r ∈ Icc ‖x-x‖ ‖x-y‖ from ⟨by simpa using hr,h⟩)

set_option maxHeartbeats 2000000 in
theorem thick_of_diam (h : IsConnected K) {a : ℝ} (ha : 0 < a)
    (hd : a ≤ diam K) : Thick K (a/3) := by
  intro x hx r hr
  obtain ⟨y,hy,hxy⟩ : ∃ y ∈ K, r ≤ ‖x-y‖ := by
    by_contra! hsmall
    have hle : diam K ≤ 2 * r := by
      apply diam_le_of_forall_dist_le (by linarith [hr.1])
      intro y hy z hz
      have htri := dist_triangle y x z
      rw [dist_comm y x, dist_eq_norm x y, dist_eq_norm x z] at htri
      linarith [hsmall y hy, hsmall z hz]
    linarith [hr.2]
  exact intermediate_norm h hx hy hr.1 hxy

set_option maxHeartbeats 2000000 in
theorem Family.thick (h : Family K) : ∃ a, 0 < a ∧ Thick K a := by
  obtain ⟨ι,fi,ne,A,hA,rfl⟩ := h
  obtain ⟨i,hi⟩ := Finite.exists_min (fun i => diam (A i))
  have hp := diam_pos (hA i).2.2 (hA i).1.isBounded
  refine ⟨diam (A i) / 3, by positivity, ?_⟩
  intro z hz r hr
  obtain ⟨j,hj⟩ := mem_iUnion.mp hz
  obtain ⟨w,hw,he⟩ := thick_of_diam (hA j).2.1 hp (hi j) z hj r hr
  exact ⟨w,mem_iUnion.mpr ⟨j,hw⟩,he⟩

set_option maxHeartbeats 2000000 in
theorem Family.cert (h : Family K) (ex : Existence) :
    ∃ μ U, Cert K μ U (level K) := by
  obtain ⟨a,ha,hth⟩ := h.thick
  obtain ⟨μ,U,M,c⟩ := ex K h.compact h.nonempty a ha hth
  exact ⟨μ,U,by rw [c.level_eq]; exact c⟩

set_option maxHeartbeats 2000000 in
theorem cap_mono (ex : Existence) (hk : Family K) (hl : Family L) (hs : K ⊆ L) :
    cap K ≤ cap L := by
  obtain ⟨μ,U,c⟩ := hk.cert ex
  obtain ⟨ν,V,d⟩ := hl.cert ex
  exact Real.exp_le_exp.mpr (level_le c d hs)

set_option maxHeartbeats 2000000 in
theorem poly_reduction (ex : Existence) (h : Dichotomy cap) : Goal := by
  apply poly_from_dichotomy cap_pos h
  intro K hK
  obtain ⟨μ,U,c⟩ := hK.cert ex
  exact ⟨μ,U,level K,c,c.frontier_ae hK.compact,rfl⟩

end ECover
end

end

section

/- Weak continuity of energy at a fixed positive cutoff on a compact set. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section

namespace ECover

/-- Probability measures on the plane carried by the indicated set. -/
def laws (K : Set ℂ) : Set (ProbabilityMeasure ℂ) :=
  {μ | ∀ᵐ z ∂(μ : Measure ℂ), z ∈ K}

variable {K : Set ℂ}

set_option maxHeartbeats 2000000 in
theorem compact_laws (hK : IsCompact K) : IsCompact (laws K) := by
  have hs : laws K = {μ : ProbabilityMeasure ℂ | ∀ _n : ℕ, μ Kᶜ ≤ 0} := by
    ext μ
    simp only [laws, mem_ofPred_eq, forall_const, nonpos_iff_eq_zero,
      ProbabilityMeasure.null_iff_toMeasure_null]
    rfl
  rw [hs]
  exact isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (u := fun _ => 0) (K := fun _ => K) tendsto_const_nhds (fun _ => hK) (.inl inferInstance)

set_option maxHeartbeats 2000000 in
theorem laws_nonempty (hne : K.Nonempty) : (laws K).Nonempty := by
  obtain ⟨x,hx⟩ := hne
  refine ⟨⟨Measure.dirac x, inferInstance⟩, ?_⟩
  change ∀ᵐ z ∂Measure.dirac x, z ∈ K
  simpa using hx

set_option maxHeartbeats 2000000 in
theorem bounded_of_law {μ : Measure ℂ} (hK : IsCompact K) (hμ : ∀ᵐ z ∂μ, z ∈ K) :
    ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R := by
  obtain ⟨R,hR⟩ := hK.bddAbove_image continuous_norm.continuousOn
  exact ⟨R,hμ.mono fun z hz => hR (mem_image_of_mem _ hz)⟩

set_option maxHeartbeats 2000000 in
theorem bound_cont_on {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsCompact S) {f : X → ℝ} (hf : Continuous f) :
    ∃ g : X →ᵇ ℝ, ∀ x ∈ S, g x = f x := by
  obtain ⟨b,hb⟩ := hS.bddAbove_image hf.norm.continuousOn
  let a := max b 0
  have ha : 0 ≤ a := le_max_right _ _
  let g : C(X,ℝ) := ⟨fun x => max (-a) (min a (f x)),
    continuous_const.max (continuous_const.min hf)⟩
  have hu (x : X) : -a ≤ g x ∧ g x ≤ a :=
    ⟨le_max_left _ _, max_le (neg_le_self ha) (min_le_left _ _)⟩
  refine ⟨BoundedContinuousFunction.mkOfBound g (2*a) ?_, ?_⟩
  · intro x y
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hu x, hu y]
  · intro x hx
    have hn : ‖f x‖ ≤ a := (hb (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_le] at hn
    change max (-a) (min a (f x)) = f x
    rw [min_eq_right hn.2, max_eq_right hn.1]

set_option maxHeartbeats 2000000 in
theorem continuousOn_laws_int (hK : IsCompact K) {f : ℂ → ℝ} (hf : Continuous f) :
    ContinuousOn (fun μ : ProbabilityMeasure ℂ => ∫ z, f z ∂(μ : Measure ℂ)) (laws K) := by
  obtain ⟨g,hg⟩ := bound_cont_on hK hf
  apply (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).continuousOn.congr
  intro μ hμ
  exact integral_congr_ae ((show ∀ᵐ z ∂(μ : Measure ℂ), z ∈ K from hμ).mono
    fun z hz => (hg z hz).symm)

set_option maxHeartbeats 2000000 in
theorem continuousOn_laws_prod_int (hK : IsCompact K) {f : ℂ × ℂ → ℝ}
    (hf : Continuous f) :
    ContinuousOn (fun μ : ProbabilityMeasure ℂ =>
      ∫ z, f z ∂(μ : Measure ℂ).prod (μ : Measure ℂ)) (laws K) := by
  obtain ⟨g,hg⟩ := bound_cont_on (hK.prod hK) hf
  have hc : Continuous (fun μ : ProbabilityMeasure ℂ => μ.prod μ) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  apply ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp hc
    ).continuousOn.congr
  intro μ hμ
  have hm : ∀ᵐ z ∂(μ : Measure ℂ), z ∈ K := hμ
  have hp : ∀ᵐ z ∂(μ : Measure ℂ).prod (μ : Measure ℂ), z ∈ K ×ˢ K := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hK.prod hK).measurableSet).mpr
    filter_upwards [hm] with x hx
    filter_upwards [hm] with y hy
    exact ⟨hx,hy⟩
  exact integral_congr_ae (hp.mono fun z hz => (hg z hz).symm)

/-- Energy with a fixed positive truncation radius. -/
def energy (h : ℝ) (μ : Measure ℂ) := ∫ z, pot h μ z ∂μ

set_option maxHeartbeats 2000000 in
theorem continuousOn_energy (hK : IsCompact K) {h : ℝ} (hh : 0 < h) :
    ContinuousOn (fun μ : ProbabilityMeasure ℂ => energy h μ) (laws K) := by
  have hc : Continuous (fun z : ℂ × ℂ => cut h (z.1-z.2)) :=
    (continuous_cut hh).comp (continuous_fst.sub continuous_snd)
  apply (continuousOn_laws_prod_int hK hc).congr
  intro μ hμ
  have hb := bounded_of_law (μ := (μ : Measure ℂ)) hK hμ
  exact (integral_prod _ (int_cont_prod hb hb hc)).symm

set_option maxHeartbeats 2000000 in
theorem max_energy (hK : IsCompact K) (hne : K.Nonempty) {h : ℝ} (hh : 0 < h) :
    ∃ μ : ProbabilityMeasure ℂ, μ ∈ laws K ∧
      ∀ ν ∈ laws K, energy h ν ≤ energy h μ :=
  (compact_laws hK).exists_isMaxOn (laws_nonempty hne) (continuousOn_energy hK hh)

end ECover
end

end

section

/- A first variation of truncated energy among probability measures. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section

namespace ECover

variable {K : Set ℂ} {μ : Measure ℂ} {x : ℂ} {h t : ℝ}

def spike (μ : Measure ℂ) (x : ℂ) (t : ℝ) : Measure ℂ :=
  ENNReal.ofReal (1-t) • μ + ENNReal.ofReal t • Measure.dirac x

set_option maxHeartbeats 2000000 in
theorem spike_prob [IsProbabilityMeasure μ] (x : ℂ) (ht : t ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (spike μ x t) where
  measure_univ := by
    simp only [spike, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel,
      ENNReal.ofReal_one]

set_option maxHeartbeats 2000000 in
theorem spike_ae (hμ : ∀ᵐ z ∂μ, z ∈ K) (hx : x ∈ K) (t : ℝ) :
    ∀ᵐ z ∂spike μ x t, z ∈ K := by
  unfold spike
  exact ae_add_measure_iff.mpr
    ⟨Measure.ae_smul_measure hμ _, Measure.ae_smul_measure (by simpa using hx) _⟩

set_option maxHeartbeats 2000000 in
theorem integral_spike {f : ℂ → ℝ} (hf : Integrable f μ) (x : ℂ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ z, f z ∂spike μ x t) = (1-t) * (∫ z, f z ∂μ) + t * f x := by
  have hd : Integrable f (Measure.dirac x) := integrable_dirac (by simp)
  rw [spike, integral_add_measure (hf.smul_measure ENNReal.ofReal_ne_top)
    (hd.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), ENNReal.toReal_ofReal ht.1,
    smul_eq_mul, smul_eq_mul]

set_option maxHeartbeats 2000000 in
theorem energy_spike [IsProbabilityMeasure μ] (hK : IsCompact K) (hμ : ∀ᵐ z ∂μ, z ∈ K)
    (hx : x ∈ K) (ht : t ∈ Icc (0 : ℝ) 1) (hh : 0 < h) :
    energy h (spike μ x t) = (1-t)^2 * energy h μ +
      2*t*(1-t) * pot h μ x + t^2 * cut h 0 := by
  let := spike_prob (μ := μ) x ht
  have hb := bounded_of_law hK hμ
  have hs := bounded_of_law hK (spike_ae hμ hx t)
  have hp : pot h (spike μ x t) x = (1-t) * pot h μ x + t * cut h 0 := by
    unfold pot
    rw [integral_spike (int_cut hb hh x) x ht, sub_self]
  unfold energy
  rw [integral_spike (int_cont hb (continuous_pot hs hh)) x ht, pot_swap hs hb hh,
    integral_spike (int_cont hb (continuous_pot hb hh)) x ht, hp]
  ring

set_option maxHeartbeats 2000000 in
theorem scalar_spike {A B C : ℝ}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, (1-t)^2*A + 2*t*(1-t)*B + t^2*C ≤ A) :
    B ≤ A := by
  have hl : Tendsto (fun t : ℝ => t * (A - 2*B + C)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t * (A - 2*B + C)) (𝓝[>] 0)
      (𝓝 (0 * (A - 2*B + C))) from
        (tendsto_nhdsWithin_of_tendsto_nhds (f := fun t : ℝ => t) tendsto_id).mul_const
          (A - 2*B + C))
  have hh : 0 ≤ 2*(A-B) := by
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds zero_lt_one)] with t ht hu
    apply (mul_le_mul_iff_right₀ (show 0 < t from ht)).mp
    linarith only [h t ⟨ht,hu⟩]
  linarith

/-- The continuous energy equilibrium conditions at a fixed radius. -/
structure CutEq (K : Set ℂ) (μ : Measure ℂ) (M h : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  onK : ∀ᵐ z ∂μ, z ∈ K
  up : ∀ z ∈ K, pot h μ z ≤ M
  eq : ∀ᵐ z ∂μ, pot h μ z = M

set_option maxHeartbeats 2000000 in
theorem exists_cutEq (hK : IsCompact K) (hne : K.Nonempty) (hh : 0 < h) :
    ∃ (μ : Measure ℂ) (M : ℝ), CutEq K μ M h := by
  obtain ⟨ρ,hρ,hmax⟩ := max_energy hK hne hh
  let μ := (ρ : Measure ℂ)
  have hp : IsProbabilityMeasure μ := ρ.property
  have hm : ∀ᵐ z ∂μ, z ∈ K := hρ
  have hu : ∀ z ∈ K, pot h μ z ≤ energy h μ := by
    intro z hz
    apply scalar_spike (C := cut h 0)
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
    rw [← energy_spike hK hm hz ht' hh]
    exact hmax ⟨spike μ z t, spike_prob z ht'⟩ (spike_ae hm hz t)
  refine ⟨μ,energy h μ,hp,hm,hu,?_⟩
  have hb := bounded_of_law hK hm
  have hi := int_cont hb (continuous_pot hb hh)
  apply (integral_eq_iff_of_ae_le hi (integrable_const (energy h μ))
    (hm.mono fun z hz => hu z hz)).mp
  exact (integral_eq_const (μ := μ) (Eventually.of_forall fun _ => rfl)).symm

end ECover
end

end

section

/- A one-dimensional lower test for the truncated planar kernel. -/
open MeasureTheory Set Filter Topology Real
open scoped ComplexConjugate
noncomputable section

namespace ECover

section
open Complex

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed5baad274ffe710547ffe3ccd035f75848576f0/proofs/Erdos509.erdos_509.R1.H1.lean#L52-L57 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
lemma re_sq_add_im_sq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z.re ^ 2 + z.im ^ 2 = 1 := by
  have h := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at h
  norm_num at h
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed5baad274ffe710547ffe3ccd035f75848576f0/proofs/Erdos509.erdos_509.R1.H1.lean#L59-L63 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
lemma mul_sub_conj_eq_two_mul_re_sub {z ρ : ℂ} (hz : ‖z‖ = 1) (hρ : ‖ρ‖ = 1) :
    (z - ρ) * (z - conj ρ) = 2 * z * (z.re - ρ.re) := by
  have hz' := re_sq_add_im_sq_of_norm_eq_one hz
  have hρ' := re_sq_add_im_sq_of_norm_eq_one hρ
  apply Complex.ext <;> simp [mul_re, mul_im] <;> nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed5baad274ffe710547ffe3ccd035f75848576f0/proofs/Erdos509.erdos_509.R1.H1.lean#L65-L70 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
lemma norm_mul_sub_conj {z ρ : ℂ} (hz : ‖z‖ = 1) (hρ : ‖ρ‖ = 1) :
    ‖z - ρ‖ * ‖z - conj ρ‖ = 2 * |z.re - ρ.re| := by
  rw [← Complex.norm_mul, mul_sub_conj_eq_two_mul_re_sub hz hρ, norm_mul, norm_mul]
  have hc : ((z.re : ℂ) - ρ.re) = ((z.re - ρ.re : ℝ) : ℂ) := by norm_num
  rw [hc, Complex.norm_real, Real.norm_eq_abs]
  norm_num [hz]

end

def arc (s : ℝ) (z : ℂ) := s * (1 + z.re) / 2

variable {h s d : ℝ} {z a : ℂ}

set_option maxHeartbeats 2000000 in
theorem continuous_arc (s : ℝ) : Continuous (arc s) := by
  unfold arc
  fun_prop

set_option maxHeartbeats 2000000 in
theorem arc_mem (hs : 0 < s) (hz : ‖z‖ = 1) : arc s z ∈ Icc 0 s := by
  have h := abs_le.mp ((Complex.abs_re_le_norm z).trans_eq hz)
  unfold arc
  constructor <;> nlinarith [h.1,h.2]

set_option maxHeartbeats 2000000 in
theorem arc_surj (hs : 0 < s) (hd : d ∈ Icc 0 s) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ arc s a = d := by
  let u := 2*d/s - 1
  have huu : -1 ≤ u ∧ u ≤ 1 := by
    have hi : 0 ≤ 2*d/s := div_nonneg (by linarith [hd.1]) hs.le
    have hj : 2*d/s ≤ 2 := (div_le_iff₀ hs).mpr (by linarith [hd.2])
    unfold u
    constructor <;> linarith
  have hnn : 0 ≤ 1-u*u := by nlinarith [huu.1,huu.2]
  refine ⟨⟨u,√(1-u*u)⟩,?_,?_⟩
  · rw [Complex.norm_def, Complex.normSq_apply]
    change √(u*u + √(1-u*u) * √(1-u*u)) = 1
    rw [Real.mul_self_sqrt hnn, add_sub_cancel, Real.sqrt_one]
  · change s * (1 + (2*d/s - 1)) / 2 = d
    field_simp
    ring

set_option maxHeartbeats 2000000 in
theorem ringLaw_one : ∀ᵐ z ∂ringLaw 0 1, ‖z‖ = 1 := by
  filter_upwards [ringLaw_sphere 0 1] with w hw
  simpa only [mem_sphere_iff_norm, sub_zero, abs_one] using hw

set_option maxHeartbeats 2000000 in
theorem arc_sub (hs : 0 < s) (hz : ‖z‖ = 1) (ha : ‖a‖ = 1) :
    s/4 * (‖z-a‖ * ‖z-conj a‖) = |arc s z - arc s a| := by
  rw [norm_mul_sub_conj hz ha]
  have hi : arc s z - arc s a = (s/2)*(z.re-a.re) := by unfold arc; ring
  rw [hi, abs_mul, abs_of_pos (half_pos hs)]
  ring

set_option maxHeartbeats 2000000 in
theorem arc_log_lower (hs : 0 < s) (hd : 0 ≤ d) (h : ℝ) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ᵐ z ∂ringLaw 0 1,
      log (s/4) + (log ‖z-a‖ + log ‖z-conj a‖) ≤ log (max h |d-arc s z|) := by
  obtain ⟨a,ha,had⟩ := arc_surj hs (show min d s ∈ Icc 0 s from
    ⟨le_min hd hs.le,min_le_right _ _⟩)
  let := ringLaw_na 0 one_ne_zero
  refine ⟨a,ha,?_⟩
  filter_upwards [ringLaw_one, (ringLaw 0 1).ae_ne a, (ringLaw 0 1).ae_ne (conj a)]
    with w hw hwa hwc
  have hp : 0 < ‖w-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwa)
  have hq : 0 < ‖w-conj a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwc)
  rw [← log_mul hp.ne' hq.ne', ← log_mul (by positivity) (mul_pos hp hq).ne']
  apply log_le_log (by positivity)
  rw [arc_sub hs hw ha, had, abs_sub_comm]
  apply le_trans _ (le_max_right _ _)
  rcases le_total d s with hds|hsd
  · rw [min_eq_left hds]
  · have ht := (arc_mem hs hw).2
    rw [min_eq_right hsd, abs_of_nonneg (sub_nonneg.mpr ht),
      abs_of_nonneg (sub_nonneg.mpr (ht.trans hsd))]
    exact sub_le_sub_right hsd _

def arcPot (h s d : ℝ) := ∫ z, log (max h |d-arc s z|) ∂ringLaw 0 1

set_option maxHeartbeats 2000000 in
theorem cont_arcKernel (hh : 0 < h) (s : ℝ) :
    Continuous (fun p : ℝ × ℂ => log (max h |p.1-arc s p.2|)) :=
  (continuous_const.max (continuous_fst.sub ((continuous_arc s).comp continuous_snd)).abs).log
    fun _ => (lt_of_lt_of_le hh (le_max_left _ _)).ne'

set_option maxHeartbeats 2000000 in
theorem cont_arcKernel_comp {X : Type*} [TopologicalSpace X] {h : ℝ} (hh : 0 < h) (s : ℝ)
    {g : X → ℝ} {k : X → ℂ} (hg : Continuous g) (hk : Continuous k) :
    Continuous (fun p => log (max h |g p - arc s (k p)|)) :=
  (continuous_const.max (hg.sub ((continuous_arc s).comp hk)).abs).log
    fun _ => (lt_of_lt_of_le hh (le_max_left _ _)).ne'

set_option maxHeartbeats 2000000 in
theorem cont_arcPot (hh : 0 < h) (s : ℝ) : Continuous (arcPot h s) := by
  obtain ⟨R,hR⟩ := ringLaw_bounded 0 1
  have hc := continuous_parametric_integral_of_continuous (μ := ringLaw 0 1)
    (f := fun d z => log (max h |d-arc s z|)) (cont_arcKernel hh s)
    (isCompact_closedBall (0 : ℂ) R)
  rw [Measure.restrict_eq_self_of_ae_mem (ae_closedBall hR)] at hc
  exact hc

set_option maxHeartbeats 2000000 in
theorem arcPot_ge (hh : 0 < h) (hs : 0 < s) (hd : 0 ≤ d) : log (s/4) ≤ arcPot h s d := by
  obtain ⟨a,ha,he⟩ := arc_log_lower hs hd h
  have ha1 := ringLaw_log_integrable 0 1 a
  have ha2 := ringLaw_log_integrable 0 1 (conj a)
  have hc : Continuous (fun z => log (max h |d-arc s z|)) :=
    cont_arcKernel_comp hh s continuous_const continuous_id
  have hp := integral_mono_ae ((integrable_const (log (s/4))).add (ha1.add ha2))
    (int_cont (ringLaw_bounded 0 1) hc) he
  rw [integral_add' (integrable_const (log (s/4))) (ha1.add ha2), integral_add' ha1 ha2,
    ringLaw_log 0 zero_lt_one a, ringLaw_log 0 zero_lt_one (conj a)] at hp
  simpa [arcPot, cut, Complex.norm_conj, ha] using hp

variable {K : Set ℂ} {μ : Measure ℂ} {M : ℝ}

set_option maxHeartbeats 2000000 in
theorem arc_le_of_pot_le [IsProbabilityMeasure μ] (hk : ∀ᵐ z ∂μ, z ∈ K)
    (hu : ∀ z ∈ K, pot h μ z ≤ M) (hK : IsCompact K) (hh : 0 < h)
    (x : ℂ) (hs : 0 < s) (hc : ∀ r ∈ Icc 0 s, ∃ y ∈ K, ‖x-y‖ = r) :
    (∫ w, arcPot h s ‖x-w‖ ∂μ) ≤ M := by
  have hb := bounded_of_law hK hk
  have hr := ringLaw_bounded 0 1
  have hp : Continuous (fun p : ℂ × ℂ => log (max h |‖x-p.1‖-arc s p.2|)) :=
    cont_arcKernel_comp hh s (continuous_const.sub continuous_fst).norm continuous_snd
  have hi := int_cont_prod hb hr hp
  unfold arcPot
  rw [integral_integral_swap (f := fun w z : ℂ => log (max h |‖x-w‖-arc s z|)) hi]
  have hl := hi.integral_prod_right
  apply le_trans (integral_mono_ae hl (integrable_const M) ?_)
  · simp
  filter_upwards [ringLaw_one] with z hz
  obtain ⟨y,hy,hxy⟩ := hc _ (arc_mem hs hz)
  refine le_trans ?_ (hu y hy)
  have hq : Continuous (fun w : ℂ => log (max h |‖x-w‖-arc s z|)) :=
    cont_arcKernel_comp hh s (continuous_const.sub continuous_id).norm continuous_const
  apply integral_mono (int_cont hb hq) (int_cut hb hh y)
  intro w
  change log (max h |‖x-w‖-arc s z|) ≤ cut h (y-w)
  rw [← hxy]
  have hm : |‖x-w‖-‖x-y‖| ≤ ‖y-w‖ := by
    simpa only [sub_sub_sub_cancel_left] using abs_norm_sub_norm_le (x-w) (x-y)
  exact log_le_log (lt_of_lt_of_le hh (le_max_left _ _)) (max_le_max le_rfl hm)

set_option maxHeartbeats 2000000 in
theorem CutEq.arc_le (c : CutEq K μ M h) (hK : IsCompact K) (hh : 0 < h)
    (x : ℂ) (hs : 0 < s) (hc : ∀ r ∈ Icc 0 s, ∃ y ∈ K, ‖x-y‖ = r) :
    (∫ w, arcPot h s ‖x-w‖ ∂μ) ≤ M := by
  let := c.prob
  exact arc_le_of_pot_le c.onK c.up hK hh x hs hc

end ECover
end

end

section

/- Capacity under a real-valued contraction and under separation of two components. -/

open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

variable {K L : Set ℂ} {μ ν : Measure ℂ} {U V : ℂ → ℝ} {M N s : ℝ}

set_option maxHeartbeats 2000000 in
theorem Cert.le_diam (c : Cert K μ U M) (hk : IsCompact K) (ht : K.Nontrivial) :
    cap K ≤ diam K := by
  let := c.prob
  have hd := diam_pos ht hk.isBounded
  obtain ⟨x,hx⟩ := ht.nonempty
  have hp := c.toRegular.le_pot hd x
  rw [c.eq _ hx] at hp
  have he : pot (diam K) μ x = log (diam K) := by
    apply integral_eq_const
    filter_upwards [c.onK] with z hz
    have h := dist_le_diam_of_mem hk.isBounded hx hz
    rw [dist_eq_norm] at h
    rw [cut,max_eq_left h]
  rw [c.cap_eq]
  exact (exp_le_exp.mpr (hp.trans_eq he)).trans_eq (exp_log hd)

set_option maxHeartbeats 2000000 in
theorem Cert.contraction (c : Cert K μ U M) (hs : 0 < s)
    {f : ℂ → ℝ} (hf : Continuous f) (hp : ∀ w ∈ K, 0 ≤ f w)
    (hc : ∀ y ∈ K, ∀ w ∈ K, |f w - f y| ≤ ‖y-w‖)
    (hi : Icc 0 s ⊆ f '' K) : s ≤ 4 * cap K := by
  let := c.prob
  suffices hl : log (s/4) ≤ M by
    have hle := Real.exp_le_exp.mpr hl
    rw [Real.exp_log (by positivity)] at hle
    rw [c.cap_eq]
    linarith
  by_contra! hbad
  let ε := (log (s/4)-M)/2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨h,hh,hu⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s:=Ioi 0)).and
    (Metric.tendstoUniformly_iff.mp c.lim ε he)).exists
  change 0 < h at hh
  have hir : Integrable (fun w => arcPot h s (f w)) μ :=
    int_cont c.bounded ((cont_arcPot hh s).comp hf)
  have hl : log (s/4) ≤ ∫ w, arcPot h s (f w) ∂μ := by
    have hle := integral_mono_ae (integrable_const (log (s/4))) hir
      (c.onK.mono fun w hw => arcPot_ge hh hs (hp w hw))
    simpa using hle
  have hb := ringLaw_bounded 0 1
  have hco : Continuous (fun p : ℂ × ℂ => log (max h |f p.1-arc s p.2|)) :=
    cont_arcKernel_comp hh s (hf.comp continuous_fst) continuous_snd
  have hprod := int_cont_prod c.bounded hb hco
  unfold arcPot at hl
  rw [integral_integral_swap (f := fun w z : ℂ => log (max h |f w-arc s z|)) hprod] at hl
  have hlo := hprod.integral_prod_right
  have hl' : log (s/4) ≤ M+ε := by
    refine hl.trans (le_trans (integral_mono_ae hlo (integrable_const (M+ε)) ?_) ?_)
    swap
    · simp
    filter_upwards [ringLaw_one] with z hz
    obtain ⟨y,hy,hyz⟩ := hi (arc_mem hs hz)
    have htest : pot h μ y ≤ M+ε := by
      have ht := hu y
      rw [Real.dist_eq,c.eq _ hy] at ht
      linarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2]
    refine le_trans ?_ htest
    have hq : Continuous (fun w : ℂ => log (max h |f w-arc s z|)) :=
      cont_arcKernel_comp hh s hf continuous_const
    apply integral_mono_ae (int_cont c.bounded hq) (int_cut c.bounded hh y)
    filter_upwards [c.onK] with w hw
    change log (max h |f w-arc s z|) ≤ cut h (y-w)
    rw [← hyz]
    exact log_le_log (lt_of_lt_of_le hh (le_max_left _ _))
      (max_le_max le_rfl (hc y hy w hw))
  unfold ε at hl'
  linarith

set_option maxHeartbeats 2000000 in
theorem piece_dist_bound (ex : Existence) (h : Piece K) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) :
    ‖x-y‖ ≤ 4 * cap K := by
  obtain ⟨μ,U,c⟩ := h.family.cert ex
  rcases lt_or_ge 0 ‖x-y‖ with hd|hd
  · apply c.contraction hd (f:=fun z => ‖x-z‖) (by fun_prop) (fun _ _ => norm_nonneg _)
    · intro z _ w _
      simpa only [sub_sub_sub_cancel_left] using abs_norm_sub_norm_le (x-w) (x-z)
    · exact fun _ hr => intermediate_norm h.2.1 hx hy hr.1 hr.2
  · exact hd.trans (mul_pos (by norm_num) (cap_pos K)).le

end ECover
end

end
