import Conjectures.Tfc.Tf029.CriticalProfileSmoothTests

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Genuine positive-power and Riesz transport for the bounded test approximation

F042 / TF029, original Section 1 classical approximation consumer. Actual
common support and value bounds pay every positive-power majorant, including
exponents below one. A genuine Riesz pair of the common ball indicator pays
the singular product majorant. AE convergence is lifted to actual product
AE convergence with Haar Fubini projections. The final consumer invokes the
proved construction of compact Lipschitz tests; its convergence inputs are
not assumed. The original full-class passage remains separate.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

/-- No continuity is required for this actual bounded finite-support Lp fact. -/
theorem bounded_compact_memLp {N : ℕ} {f : Profile N} {B R : ℝ}
    (hm : AEStronglyMeasurable f (lebesgue N)) (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) (e : ENNReal) :
    MemLp f e (lebesgue N) :=
  (compact_test_hasCompactSupport hsupport).memLp_of_bound hm B
    (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hB x).1] using (hB x).2)

/-- The literal singular common-ball pair, not an assumed kernel bound. -/
def commonBallRieszBound (N : ℕ) (alpha B R : ℝ) (z : Space N × Space N) : ℝ :=
  B ^ 2 * AlphaZero.pairIntegrand (rieszKernel N alpha)
    ((Metric.closedBall (0 : Space N) R).indicator (fun _ => (1 : ℝ)))
    ((Metric.closedBall (0 : Space N) R).indicator (fun _ => (1 : ℝ))) z

theorem commonBallRieszBound_integrable {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (B R : ℝ) :
    Integrable (commonBallRieszBound N alpha B R)
      ((lebesgue N).prod (lebesgue N)) := by
  classical
  let S : Set (Space N) := Metric.closedBall 0 R
  let b : Profile N := S.indicator (fun _ => (1 : ℝ))
  have hbN : NonnegativeAE b := Eventually.of_forall fun x => by
    by_cases hx : x ∈ S <;> simp [b, hx]
  have hbL (e : ENNReal) : MemLp b e (lebesgue N) :=
    memLp_indicator_const e measurableSet_closedBall.nullMeasurableSet (1 : ℝ)
      (Or.inr (isCompact_closedBall (0 : Space N) R).measure_lt_top.ne)
  exact (riesz_pair_integrable_of_memLp_one_two hN ha haN hbN (hbL 1) (hbL 2)).const_mul (B ^ 2)

theorem norm_pair_le_commonBallRieszBound {N : ℕ} {alpha B R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hB0 : 0 ≤ B)
    {f : Profile N} (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) (z : Space N × Space N) :
    ‖AlphaZero.pairIntegrand (rieszKernel N alpha) f f z‖ ≤
      commonBallRieszBound N alpha B R z := by
  classical
  let S : Set (Space N) := Metric.closedBall 0 R
  let b : Profile N := S.indicator (fun _ => (1 : ℝ))
  have hb0 (x : Space N) : 0 ≤ b x := by
    by_cases hx : x ∈ S <;> simp [b, hx]
  have hfB (x : Space N) : f x ≤ B * b x := by
    by_cases hx : x ∈ S
    · simpa only [b, indicator_of_mem hx, mul_one] using (hB x).2
    · have hxR : R < ‖x‖ := by
        simpa only [S, Metric.mem_closedBall, dist_zero_right, not_le] using hx
      simp only [hsupport x hxR, b, indicator_of_notMem hx, mul_zero, le_refl]
  have hk : 0 ≤ rieszKernel N alpha (z.1 - z.2) := rieszKernel_nonneg ha haN _
  have hpair : 0 ≤ AlphaZero.pairIntegrand (rieszKernel N alpha) f f z :=
    mul_nonneg (mul_nonneg (hB z.1).1 hk) (hB z.2).1
  rw [Real.norm_eq_abs, abs_of_nonneg hpair]
  calc
    _ = f z.1 * (rieszKernel N alpha (z.1 - z.2) * f z.2) := by
      simp only [AlphaZero.pairIntegrand, mul_assoc]
    _ ≤ (B * b z.1) * (rieszKernel N alpha (z.1 - z.2) * (B * b z.2)) :=
      mul_le_mul (hfB z.1) (mul_le_mul_of_nonneg_left (hfB z.2) hk)
        (mul_nonneg hk (hB z.2).1) (mul_nonneg hB0 (hb0 z.1))
    _ = _ := by simp only [commonBallRieszBound, b, S, AlphaZero.pairIntegrand]; ring

/-- Every positive power is genuinely transported, without an r>=1 premise. -/
theorem bounded_ae_power_tendsto {N : ℕ} {f : ℕ → Profile N} {v : Profile N}
    {B R r : ℝ} (hr : 0 < r) (hB0 : 0 ≤ B)
    (hm : ∀ j, AEStronglyMeasurable (f j) (lebesgue N))
    (hB : ∀ j x, 0 ≤ f j x ∧ f j x ≤ B)
    (hsupport : ∀ j x, R < ‖x‖ → f j x = 0)
    (hpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun j => f j x) atTop (𝓝 (v x))) :
    Tendsto (fun j => localLq r (f j)) atTop (𝓝 (localLq r v)) := by
  classical
  let S : Set (Space N) := Metric.closedBall 0 R
  let bound : Profile N := S.indicator (fun _ => B ^ r)
  have hbI : Integrable bound (lebesgue N) :=
    (integrableOn_const (isCompact_closedBall (0 : Space N) R).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hbound (j : ℕ) : ∀ᵐ x ∂lebesgue N, ‖absPow r (f j) x‖ ≤ bound x := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ S
    · change ‖absPow r (f j) x‖ ≤ S.indicator (fun _ => B ^ r) x
      rw [indicator_of_mem hx]
      simp only [absPow, Real.norm_eq_abs,
        abs_of_nonneg (hB j x).1, abs_of_nonneg (Real.rpow_nonneg (hB j x).1 r)]
      exact Real.rpow_le_rpow (hB j x).1 (hB j x).2 hr.le
    · have hxR : R < ‖x‖ := by
        simpa only [S, Metric.mem_closedBall, dist_zero_right, not_le] using hx
      simp only [absPow, hsupport j x hxR, abs_zero, Real.zero_rpow hr.ne', norm_zero,
        bound, indicator_of_notMem hx, le_refl]
  have hmeas (j : ℕ) : AEStronglyMeasurable (absPow r (f j)) (lebesgue N) :=
    (finite_power_integrable hr (bounded_compact_memLp (hm j) (hB j) (hsupport j)
      (ENNReal.ofReal r))).aestronglyMeasurable
  have hlim : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun j => absPow r (f j) x) atTop (𝓝 (absPow r v x)) := by
    filter_upwards [hpoint] with x hx
    exact hx.abs.rpow_const (Or.inr hr.le)
  exact tendsto_integral_of_dominated_convergence bound hmeas hbI hbound hlim

/-- The singular actual pair is transported by genuine product AE DCT. -/
theorem bounded_ae_rieszDensityEnergy_tendsto {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {f : ℕ → Profile N} {v : Profile N} {B R : ℝ} (hB0 : 0 ≤ B)
    (hm : ∀ j, AEStronglyMeasurable (f j) (lebesgue N))
    (hB : ∀ j x, 0 ≤ f j x ∧ f j x ≤ B)
    (hsupport : ∀ j x, R < ‖x‖ → f j x = 0)
    (hpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun j => f j x) atTop (𝓝 (v x))) :
    Tendsto (fun j => rieszDensityEnergy N alpha (f j)) atTop
      (𝓝 (rieszDensityEnergy N alpha v)) := by
  have hfI (j : ℕ) : Integrable (AlphaZero.pairIntegrand (rieszKernel N alpha) (f j) (f j))
      ((lebesgue N).prod (lebesgue N)) :=
    riesz_pair_integrable_of_memLp_one_two hN ha haN
      (Eventually.of_forall fun x => (hB j x).1)
      (bounded_compact_memLp (hm j) (hB j) (hsupport j) 1)
      (bounded_compact_memLp (hm j) (hB j) (hsupport j) 2)
  have hfst := (MeasureTheory.Measure.quasiMeasurePreserving_fst
    (μ := lebesgue N) (ν := lebesgue N)).ae hpoint
  have hsnd := (MeasureTheory.Measure.quasiMeasurePreserving_snd
    (μ := lebesgue N) (ν := lebesgue N)).ae hpoint
  have hlim : ∀ᵐ z ∂((lebesgue N).prod (lebesgue N)),
      Tendsto (fun j => AlphaZero.pairIntegrand (rieszKernel N alpha) (f j) (f j) z) atTop
        (𝓝 (AlphaZero.pairIntegrand (rieszKernel N alpha) v v z)) := by
    filter_upwards [hfst, hsnd] with z hz1 hz2
    exact (hz1.mul_const (rieszKernel N alpha (z.1 - z.2))).mul hz2
  exact tendsto_integral_of_dominated_convergence (commonBallRieszBound N alpha B R)
    (fun j => (hfI j).aestronglyMeasurable) (commonBallRieszBound_integrable hN ha haN B R)
    (fun j => Eventually.of_forall fun z =>
      norm_pair_le_commonBallRieszBound ha haN hB0 (hB j) (hsupport j) z) hlim

/-- Actual compact Lipschitz approximants with ALL positive-power moments
and the original singular interaction converging to the bounded source. -/
theorem exists_bounded_compact_tests_moments_energy {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {f : Profile N} {B R : ℝ}
    (hR : 0 ≤ R) (hB0 : 0 ≤ B) (hm : AEStronglyMeasurable f (lebesgue N))
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    ∃ g : ℕ → Profile N, (∀ j, ∃ K : NNReal, LipschitzWith K (g j)) ∧
      (∀ j x, 0 ≤ g j x ∧ g j x ≤ B) ∧
      (∀ j x, R + 2 < ‖x‖ → g j x = 0) ∧
      (∀ r : ℝ, 0 < r → Tendsto (fun j => localLq r (g j)) atTop (𝓝 (localLq r f))) ∧
      Tendsto (fun j => massL2 (g j)) atTop (𝓝 (massL2 f)) ∧
      Tendsto (fun j => rieszDensityEnergy N alpha (g j)) atTop (𝓝 (rieszDensityEnergy N alpha f)) := by
  obtain ⟨g, hgLip, hgB, hgSupport, hgAE⟩ :=
    exists_bounded_compact_lipschitz_tests hR hB0 hm hB hsupport
  have hgMeas (j : ℕ) : AEStronglyMeasurable (g j) (lebesgue N) :=
    (hgLip j).choose_spec.continuous.aestronglyMeasurable
  have hpower (r : ℝ) (hr : 0 < r) :=
    bounded_ae_power_tendsto hr hB0 hgMeas hgB hgSupport hgAE
  have hmass : Tendsto (fun j => massL2 (g j)) atTop (𝓝 (massL2 f)) := by
    simpa only [localLq, massL2, absPow, Real.rpow_two] using hpower 2 (by norm_num)
  exact ⟨g, hgLip, hgB, hgSupport, hpower, hmass,
    bounded_ae_rieszDensityEnergy_tendsto hN ha haN hB0 hgMeas hgB hgSupport hgAE⟩

end TfcTf000.CriticalProfile
