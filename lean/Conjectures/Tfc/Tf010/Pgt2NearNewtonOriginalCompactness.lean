import Conjectures.Tfc.Tf000.ConstraintConsequences
import Conjectures.Tfc.Tf000.InteractionPositivity
import Conjectures.Tfc.Tf001.RestorationDerivatives
import Conjectures.Tfc.Tf010.AlphaZeroQuotient
import Conjectures.Tfc.Tf010.CriticalProfilePowerConvergence
import Conjectures.Tfc.Tf010.NearNewtonFixedInteraction
import Conjectures.Tfc.Tf010.NearNewtonRadialExtraction
import Conjectures.Tfc.Tf010.Pgt2NearNewtonEquationPassage
import Conjectures.Tfc.Tf010.Pgt2NearNewtonOriginalExtraction
import Conjectures.Tfc.Tf010.Pgt2NearNewtonSharpMoments
import Conjectures.Tfc.Tf010.Pgt2NearNewtonUniformDensityCap
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.Pgt2NearNewtonLimitAdmissibility
open TfcTf000.NearNewtonParameters TfcTf000.NearNewtonGroundMoments

/-- A compact p-density bound gives a finite-ball dominator for every positive
power. The inverse p-power is applied to the density, including at zero. -/
private theorem compact_density_power_bound {N : ℕ} {p r R M : ℝ}
    (hp : 0 < p) (hr : 0 < r) {f : Profile N} {x : Space N}
    (hcompact : ‖absPow p f x‖ ≤ M ∧
      (R < ‖x‖ → absPow p f x = 0)) :
    ‖absPow r f x‖ ≤
      (Metric.closedBall (0 : Space N) R).indicator
        (fun _ => (M ^ (1 / p)) ^ r) x := by
  classical
  by_cases hx : ‖x‖ ≤ R
  · have hxBall : x ∈ Metric.closedBall (0 : Space N) R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    rw [Set.indicator_of_mem hxBall]
    have hpower : |f x| ^ p ≤ M := by
      simpa only [absPow, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (f x)) p)] using hcompact.1
    have hrootPower := Real.rpow_le_rpow
      (Real.rpow_nonneg (abs_nonneg (f x)) p) hpower (inv_nonneg.mpr hp.le)
    have hroot : |f x| ≤ M ^ (1 / p) := by
      simpa only [one_div, Real.rpow_rpow_inv (abs_nonneg (f x)) hp.ne']
        using hrootPower
    have hbound := Real.rpow_le_rpow (abs_nonneg (f x)) hroot hr.le
    simpa only [absPow, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (f x)) r)] using hbound
  · have hxBall : x ∉ Metric.closedBall (0 : Space N) R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have hzeroPower : |f x| ^ p = 0 := hcompact.2 (lt_of_not_ge hx)
    have hzeroAbs : |f x| = 0 :=
      (Real.rpow_eq_zero (abs_nonneg (f x)) hp.ne').mp hzeroPower
    have hzero : f x = 0 := abs_eq_zero.mp hzeroAbs
    rw [Set.indicator_of_notMem hxBall]
    simp only [absPow, hzero, abs_zero, Real.zero_rpow hr.ne', norm_zero, le_refl]

/-- Only the tail has a compact envelope. Every indexed power is measurable
from its original MemLp input, while filter dominated convergence uses the tail. -/
private theorem power_moment_tendsto_of_compact_density_envelope
    {N : ℕ} {p r R M : ℝ} (hp : 0 < p) (hr : 0 < r)
    {f : ℕ → Profile N} {v : Profile N}
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal r) (lebesgue N))
    (hpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => f n x) atTop (𝓝 (v x)))
    (hcompact : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
      ‖absPow p (f n) x‖ ≤ M ∧ (R < ‖x‖ → absPow p (f n) x = 0)) :
    Tendsto (fun n => localLq r (f n)) atTop (𝓝 (localLq r v)) := by
  classical
  let bound : Space N → ℝ :=
    (Metric.closedBall (0 : Space N) R).indicator
      (fun _ => (M ^ (1 / p)) ^ r)
  have hboundI : Integrable bound (lebesgue N) := by
    letI : IsFiniteMeasureOnCompacts (lebesgue N) := by unfold lebesgue; infer_instance
    dsimp only [bound]
    apply (integrable_indicator_iff measurableSet_closedBall).2
    exact integrableOn_const
      (measure_closedBall_lt_top (μ := lebesgue N) (x := (0 : Space N)) (r := R)).ne
  have hpowerI (n : ℕ) : Integrable (absPow r (f n)) (lebesgue N) :=
    TfcTf000.CriticalProfile.finite_power_integrable hr (hf n)
  have hpowerMeas : ∀ᶠ n in atTop,
      AEStronglyMeasurable (absPow r (f n)) (lebesgue N) :=
    Eventually.of_forall fun n => (hpowerI n).aestronglyMeasurable
  have hpowerBound : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
      ‖absPow r (f n) x‖ ≤ bound x := by
    filter_upwards [hcompact] with n hn
    filter_upwards [hn] with x hx
    exact compact_density_power_bound hp hr hx
  have hpowerCont : Continuous (fun z : ℝ => |z| ^ r) :=
    continuous_abs.rpow_const (fun _ => Or.inr hr.le)
  have hpowerPoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => absPow r (f n) x) atTop (𝓝 (absPow r v x)) := by
    filter_upwards [hpoint] with x hx
    simpa only [absPow, Function.comp_def] using
      (hpowerCont.tendsto (v x)).comp hx
  simpa only [localLq] using
    tendsto_integral_filter_of_dominated_convergence bound
      hpowerMeas hpowerBound hboundI hpowerPoint

/-- The supplied same-sequence AE limit and eventual compact density envelope
pay the exact endpoint moments, original IsSolution class and strong L2/Lq.
The extraction and original all-ground envelope are separate obligations. -/
theorem original_ground_solution_limit_of_compact_density_envelope
    {N : ℕ} {p q : ℝ} (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N} {sigma : ℕ → ℕ}
    (hsigma : StrictMono sigma) {v : Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (hpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x)))
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hcompact : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
      ‖absPow p (u (sigma n)) x‖ ≤ M ∧
        (R < ‖x‖ → absPow p (u (sigma n)) x = 0)) :
    IsSolution (nearParameters N p q 2) v ∧
      massL2 v = commonMass N p q 2 ∧
      localLq q v = commonLocal N p q 2 ∧
      Tendsto (fun n => eLpNorm (u (sigma n) - v) 2 (lebesgue N))
        atTop (𝓝 (0 : ℝ≥0∞)) ∧
      Tendsto (fun n => eLpNorm (u (sigma n) - v) (ENNReal.ofReal q) (lebesgue N))
        atTop (𝓝 (0 : ℝ≥0∞)) := by
  have hp0 : 0 < p := by linarith
  have hNewton : (nearParameters N p q 2).IsAdmissible :=
    TfcTf000.Pgt2NearNewton.newton_admissible hN hp hq
  have hq2 : 2 < q := hNewton.q_gt_two
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hAlphaSeq : Tendsto (fun n => alpha (sigma n)) atTop (𝓝 (2 : ℝ)) :=
    halpha.comp hsigma.tendsto_atTop
  have hContinuity :=
    TfcTf000.Pgt2NearNewtonSharpMoments.common_moments_continuousAt_two hN hp hq
  have hMassSeq : Tendsto (fun n => massL2 (u (sigma n))) atTop
      (𝓝 (commonMass N p q 2)) :=
    (hContinuity.1.tendsto.comp hAlphaSeq).congr fun n =>
      (ground_moments_eq_common (hu (sigma n))).1.symm
  have hLocalSeq : Tendsto (fun n => localLq q (u (sigma n))) atTop
      (𝓝 (commonLocal N p q 2)) :=
    (hContinuity.2.1.tendsto.comp hAlphaSeq).congr fun n =>
      (ground_moments_eq_common (hu (sigma n))).2.1.symm
  have hTwoSeq : Tendsto (fun n => localLq 2 (u (sigma n))) atTop
      (𝓝 (commonMass N p q 2)) := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hMassSeq
  have hu2 (n : ℕ) : MemLp (u (sigma n)) 2 (lebesgue N) :=
    (hu (sigma n)).isSolution.1.1
  have hu2r (n : ℕ) : MemLp (u (sigma n)) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hu2 n
  have huq (n : ℕ) : MemLp (u (sigma n)) (ENNReal.ofReal q) (lebesgue N) :=
    (hu (sigma n)).isSolution.1.2
  have hFatouTwo := TfcTf000.NearNewtonRadialExtraction.power_moment_fatou_of_tendsto
    (r := 2) (by norm_num) hu2r hTwoSeq hpoint
  have hFatouQ := TfcTf000.NearNewtonRadialExtraction.power_moment_fatou_of_tendsto
    hq0 huq hLocalSeq hpoint
  have hv2r : MemLp v (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := hFatouTwo.1
  have hv2 : MemLp v 2 (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hv2r
  have hvq : MemLp v (ENNReal.ofReal q) (lebesgue N) := hFatouQ.1
  have hvAdmissible : AdmissibleFunction (nearParameters N p q 2) v := ⟨hv2, hvq⟩
  have hTwoDCT : Tendsto (fun n => localLq 2 (u (sigma n))) atTop
      (𝓝 (localLq 2 v)) :=
    power_moment_tendsto_of_compact_density_envelope
      (r := 2) hp0 (by norm_num) hu2r hpoint hcompact
  have hQDCT : Tendsto (fun n => localLq q (u (sigma n))) atTop
      (𝓝 (localLq q v)) :=
    power_moment_tendsto_of_compact_density_envelope hp0 hq0 huq hpoint hcompact
  have hMass : massL2 v = commonMass N p q 2 := by
    have hTwoEqual : localLq 2 v = commonMass N p q 2 :=
      tendsto_nhds_unique hTwoDCT hTwoSeq
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hTwoEqual
  have hLocal : localLq q v = commonLocal N p q 2 :=
    tendsto_nhds_unique hQDCT hLocalSeq
  have hMassPos : 0 < massL2 v := by
    rw [hMass]
    exact (common_moments_pos hNewton).1
  have hvNonzero : NonzeroAE v := by
    intro hz
    have hzeroMass : massL2 v = 0 := hvAdmissible.massL2_eq_zero_iff.mpr hz
    linarith
  obtain ⟨hvNonnegative, _, _, _, hvEquation⟩ :=
    TfcTf000.Pgt2NearNewtonEquationPassage.original_ground_equation_limit_of_compact_density_envelope
      hN hp hq hsigma halpha hu hpoint hR hM hcompact
  have hvSolution : IsSolution (nearParameters N p q 2) v :=
    ⟨hvAdmissible, hvNonnegative, hvNonzero, hvEquation⟩
  have huNonnegative (n : ℕ) : NonnegativeAE (u (sigma n)) :=
    (hu (sigma n)).isSolution.2.1
  have hTwoError := TfcTf000.NearNewtonDensityConvergence.variable_power_error_tendsto
    (r := 2) (by norm_num) huNonnegative hvNonnegative hu2r hv2r hTwoDCT hpoint
  have hQError := TfcTf000.NearNewtonDensityConvergence.variable_power_error_tendsto
    hq1 huNonnegative hvNonnegative huq hvq hQDCT hpoint
  have hTwoNormReal := TfcTf000.CriticalProfile.eLpNorm_tendsto_zero_of_power_error
    (r := 2) (by norm_num)
    (Eventually.of_forall fun n => (hu2r n).sub hv2r) hTwoError
  have hTwoNorm : Tendsto (fun n => eLpNorm (u (sigma n) - v) 2 (lebesgue N))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_ofNat] using hTwoNormReal
  have hQNorm : Tendsto (fun n => eLpNorm (u (sigma n) - v)
      (ENNReal.ofReal q) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) :=
    TfcTf000.CriticalProfile.eLpNorm_tendsto_zero_of_power_error hq0
      (Eventually.of_forall fun n => (huq n).sub hvq) hQError
  exact ⟨hvSolution, hMass, hLocal, hTwoNorm, hQNorm⟩

end TfcTf000.Pgt2NearNewtonLimitAdmissibility
end
end


section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.Pgt2NearNewtonFullRealMinimum
open TfcTf000.NearNewtonParameters TfcTf000.NearNewtonGroundMoments TfcTf000.AlphaZero

private theorem tendsto_div_pointwise {ι : Type*} {l : Filter ι}
    {f g : ι → ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun i => f i / g i) l (𝓝 (a / b)) := by
  have hdiv := Filter.Tendsto.div hf hg hb
  exact Filter.Tendsto.congr' (Eventually.of_forall fun i => rfl) hdiv

private theorem tendsto_sub_pointwise {ι : Type*} {l : Filter ι}
    {f g : ι → ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => f i - g i) l (𝓝 (a - b)) := by
  have hneg : Tendsto (fun i => (-1 : ℝ) * g i) l (𝓝 ((-1 : ℝ) * b)) :=
    Filter.Tendsto.mul tendsto_const_nhds hg
  have hsum := Filter.Tendsto.add hf hneg
  have hsub : Tendsto (fun i => f i - g i) l (𝓝 (a + (-1 : ℝ) * b)) :=
    Filter.Tendsto.congr' (Eventually.of_forall fun i => by ring) hsum
  have hab : a + (-1 : ℝ) * b = a - b := by ring
  rw [hab] at hsub
  exact hsub

private theorem admissible_function_at_alpha {N : ℕ} {p q : ℝ}
    {w : Profile N} (hw : AdmissibleFunction (nearParameters N p q 2) w)
    (alpha : ℝ) : AdmissibleFunction (nearParameters N p q alpha) w := by
  constructor
  · exact hw.1
  · exact hw.2

private theorem normalizedProfile_at_alpha {N : ℕ} (p q alpha : ℝ)
    (w : Profile N) :
    normalizedProfile (nearParameters N p q alpha) w =
      normalizedProfile (nearParameters N p q 2) w := by
  rfl

set_option maxHeartbeats 800000 in
private theorem momentProduct_continuousAt_two
    {N : ℕ} {p q : ℝ} (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {w : Profile N} (hw : AdmissibleFunction (nearParameters N p q 2) w)
    (hnz : NonzeroAE w) :
    ContinuousAt (fun alpha : ℝ => momentProduct (nearParameters N p q alpha) w) 2 := by
  have hparams := TfcTf000.Pgt2NearNewton.newton_admissible hN hp hq
  have hA : 0 < massL2 w := hw.massL2_pos hnz
  have hqTwo : 2 < q := hparams.q_gt_two
  have hqPos : 0 < q := by linarith
  have hB : 0 < localLq q w := TfcTf000.P2Mass.localLq_pos (params := nearParameters N p q 2) (u := w) hw hqPos hnz
  have hMassExp : ContinuousAt
      (fun alpha : ℝ => massExponent (nearParameters N p q alpha)) 2 := by
    change ContinuousAt (fun alpha : ℝ =>
      (q * ((N : ℝ) + alpha) - 2 * (N : ℝ) * p) /
        ((N : ℝ) * (q - 2))) 2
    fun_prop
  have hLocalExp : ContinuousAt
      (fun alpha : ℝ => localExponent (nearParameters N p q alpha)) 2 := by
    change ContinuousAt (fun alpha : ℝ =>
      2 * ((N : ℝ) * (p - 1) - alpha) / ((N : ℝ) * (q - 2))) 2
    fun_prop
  have hMassPower : ContinuousAt
      (fun alpha : ℝ => massL2 w ^ massExponent (nearParameters N p q alpha)) 2 :=
    Filter.Tendsto.rpow tendsto_const_nhds hMassExp (Or.inl hA.ne')
  have hLocalPower : ContinuousAt
      (fun alpha : ℝ => localLq q w ^ localExponent (nearParameters N p q alpha)) 2 :=
    Filter.Tendsto.rpow tendsto_const_nhds hLocalExp (Or.inl hB.ne')
  change Tendsto (fun alpha : ℝ =>
    massL2 w ^ massExponent (nearParameters N p q alpha) *
      localLq q w ^ localExponent (nearParameters N p q alpha)) (𝓝 (2 : ℝ))
    (𝓝 (massL2 w ^ massExponent (nearParameters N p q 2) *
      localLq q w ^ localExponent (nearParameters N p q 2)))
  exact Filter.Tendsto.mul hMassPower hLocalPower

private theorem normalized_interaction_continuousAt_two
    {N : ℕ} {p q : ℝ} (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {w : Profile N} (hw : AdmissibleFunction (nearParameters N p q 2) w)
    (hA : massL2 w = 1) (hB : localLq q w = 1) :
    ContinuousAt (fun alpha : ℝ => interaction (nearParameters N p q alpha) w) 2 := by
  obtain ⟨epsilon, L, hepsilon, hL, hwindow, hLip⟩ :=
    TfcTf000.Pgt2NearNewtonSharpMoments.normalized_interaction_lipschitz_window hN hp hq
  apply Metric.continuousAt_iff.2
  intro eta heta
  have hLone : 0 < L + 1 := by linarith
  refine ⟨min epsilon (eta / (L + 1)), lt_min hepsilon (div_pos heta hLone), ?_⟩
  intro alpha halpha
  have haWindow : |alpha - 2| < epsilon := by
    have hd := lt_of_lt_of_le halpha (min_le_left epsilon (eta / (L + 1)))
    simpa only [Real.dist_eq] using hd
  have haSmall : |alpha - 2| < eta / (L + 1) := by
    have hd := lt_of_lt_of_le halpha (min_le_right epsilon (eta / (L + 1)))
    simpa only [Real.dist_eq] using hd
  have hbase : |(2 : ℝ) - 2| < epsilon := by simpa using hepsilon
  have hbound := hLip alpha 2 haWindow hbase w hw hA hB
  have hscaled := (lt_div_iff₀ hLone).mp haSmall
  have hsmall : L * |alpha - 2| < eta := by nlinarith [abs_nonneg (alpha - 2)]
  simpa only [Real.dist_eq] using lt_of_le_of_lt hbound hsmall

theorem signed_interaction_continuousAt_two
    {N : ℕ} {p q : ℝ} (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {w : Profile N} (hw : AdmissibleFunction (nearParameters N p q 2) w)
    (hnz : NonzeroAE w) :
    ContinuousAt (fun alpha : ℝ => interaction (nearParameters N p q alpha) w) 2 := by
  have hparams := TfcTf000.Pgt2NearNewton.newton_admissible hN hp hq
  have hqTwo : 2 < q := hparams.q_gt_two
  have hqPos : 0 < q := by linarith
  let W : Profile N := normalizedProfile (nearParameters N p q 2) w
  have hW : AdmissibleFunction (nearParameters N p q 2) W :=
    normalizedProfile_admissible hparams hw hnz
  have hWA : massL2 W = 1 := normalizedProfile_massL2 hparams hw hnz
  have hWB : localLq q W = 1 := normalizedProfile_localLq hparams hw hnz
  have hWCont := normalized_interaction_continuousAt_two hN hp hq hW hWA hWB
  have hMCont := momentProduct_continuousAt_two hN hp hq hw hnz
  have hProduct : Tendsto
      (fun alpha : ℝ => interaction (nearParameters N p q alpha) W *
        momentProduct (nearParameters N p q alpha) w) (𝓝 (2 : ℝ))
      (𝓝 (interaction (nearParameters N p q 2) W *
        momentProduct (nearParameters N p q 2) w)) :=
    Filter.Tendsto.mul hWCont hMCont
  obtain ⟨epsilon, hepsilon, hwindow⟩ :=
    TfcTf000.Pgt2NearNewton.exists_admissible_window hN hp hq
  have hnear : ∀ᶠ alpha : ℝ in 𝓝 (2 : ℝ), |alpha - 2| < epsilon := by
    have hball := Metric.ball_mem_nhds (2 : ℝ) hepsilon
    filter_upwards [hball] with alpha halpha
    simpa only [Metric.mem_ball, Real.dist_eq] using halpha
  have hRawEq : ∀ᶠ alpha : ℝ in 𝓝 (2 : ℝ),
      interaction (nearParameters N p q alpha) W *
        momentProduct (nearParameters N p q alpha) w =
      interaction (nearParameters N p q alpha) w := by
    filter_upwards [hnear] with alpha halpha
    have hpAlpha := hwindow alpha halpha
    have hwAlpha := admissible_function_at_alpha hw alpha
    have hid := normalizedProfile_interaction_eq_quotient hpAlpha hwAlpha hnz
    change interaction (nearParameters N p q alpha)
      (normalizedProfile (nearParameters N p q alpha) w) =
      interaction (nearParameters N p q alpha) w /
        momentProduct (nearParameters N p q alpha) w at hid
    rw [normalizedProfile_at_alpha p q alpha w] at hid
    have hmp : momentProduct (nearParameters N p q alpha) w ≠ 0 :=
      (momentProduct_pos hwAlpha hqPos hnz).ne'
    change interaction (nearParameters N p q alpha)
      (normalizedProfile (nearParameters N p q 2) w) *
        momentProduct (nearParameters N p q alpha) w =
      interaction (nearParameters N p q alpha) w
    rw [hid]
    field_simp [hmp]
  have hidTwo := normalizedProfile_interaction_eq_quotient hparams hw hnz
  change interaction (nearParameters N p q 2) W =
    interaction (nearParameters N p q 2) w /
      momentProduct (nearParameters N p q 2) w at hidTwo
  have hmpTwo : momentProduct (nearParameters N p q 2) w ≠ 0 :=
    (momentProduct_pos hw hqPos hnz).ne'
  have hProductTwo : interaction (nearParameters N p q 2) W *
      momentProduct (nearParameters N p q 2) w =
      interaction (nearParameters N p q 2) w := by
    rw [hidTwo]
    field_simp [hmpTwo]
  have hRaw := Filter.Tendsto.congr' hRawEq hProduct
  rw [hProductTwo] at hRaw
  exact hRaw

theorem signed_restored_energy_continuousAt_two
    {N : ℕ} {p q : ℝ} (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {w : Profile N} (hw : AdmissibleFunction (nearParameters N p q 2) w)
    (hnz : NonzeroAE w) :
    ContinuousAt (fun alpha : ℝ => Restoration.restoredEnergy (N : ℝ) alpha p
      (localEnergy (nearParameters N p q alpha) w)
      (interaction (nearParameters N p q alpha) w)) 2 := by
  have hparams := TfcTf000.Pgt2NearNewton.newton_admissible hN hp hq
  have hNreal : 0 < (N : ℝ) := hparams.N_pos_real
  have hpPos : 0 < p := by linarith
  let C : ℝ := localEnergy (nearParameters N p q 2) w
  have hC : 0 < C := hw.localEnergy_pos hparams hnz
  have hD : 0 < interaction (nearParameters N p q 2) w :=
    hw.interaction_pos hparams hnz
  have hDCont := signed_interaction_continuousAt_two hN hp hq hw hnz
  have hSum : ContinuousAt (fun alpha : ℝ => (N : ℝ) + alpha) 2 := by fun_prop
  have hDen : ContinuousAt (fun alpha : ℝ =>
      ((N : ℝ) + alpha) * interaction (nearParameters N p q alpha) w) 2 :=
    Filter.Tendsto.mul hSum hDCont
  have hDenNe : ((N : ℝ) + 2) * interaction (nearParameters N p q 2) w ≠ 0 :=
    (mul_pos (by linarith) hD).ne'
  have hRatio : ContinuousAt (fun alpha : ℝ =>
      Restoration.restoringRatio (N : ℝ) alpha p C
        (interaction (nearParameters N p q alpha) w)) 2 := by
    change Tendsto (fun alpha : ℝ =>
      2 * p * (N : ℝ) * C /
        (((N : ℝ) + alpha) * interaction (nearParameters N p q alpha) w))
      (𝓝 (2 : ℝ)) (𝓝 (2 * p * (N : ℝ) * C /
        (((N : ℝ) + 2) * interaction (nearParameters N p q 2) w)))
    exact tendsto_div_pointwise tendsto_const_nhds hDen hDenNe
  have hExponent : ContinuousAt (fun alpha : ℝ => (N : ℝ) / alpha) 2 :=
    tendsto_div_pointwise tendsto_const_nhds continuousAt_id (by norm_num)
  have hRatioPos : 0 < Restoration.restoringRatio (N : ℝ) 2 p C
      (interaction (nearParameters N p q 2) w) :=
    Restoration.restoringRatio_pos hNreal (by norm_num) hpPos hC hD
  have hPower : ContinuousAt (fun alpha : ℝ =>
      (Restoration.restoringRatio (N : ℝ) alpha p C
        (interaction (nearParameters N p q alpha) w)) ^ ((N : ℝ) / alpha)) 2 :=
    Filter.Tendsto.rpow hRatio hExponent (Or.inl hRatioPos.ne')
  have hFraction : ContinuousAt (fun alpha : ℝ => alpha / ((N : ℝ) + alpha)) 2 :=
    tendsto_div_pointwise continuousAt_id hSum (by linarith)
  have hPrefactor : ContinuousAt
      (fun alpha : ℝ => alpha / ((N : ℝ) + alpha) * C) 2 :=
    Filter.Tendsto.mul hFraction tendsto_const_nhds
  have hAll : ContinuousAt (fun alpha : ℝ =>
      alpha / ((N : ℝ) + alpha) * C *
        (Restoration.restoringRatio (N : ℝ) alpha p C
          (interaction (nearParameters N p q alpha) w)) ^ ((N : ℝ) / alpha)) 2 :=
    Filter.Tendsto.mul hPrefactor hPower
  exact Filter.Tendsto.congr' (Eventually.of_forall fun alpha => rfl) hAll

private theorem energy_pohozaev_tendsto_of_moments
    {N : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N} {v : Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hA : Tendsto (fun n => massL2 (u n)) atTop (𝓝 (massL2 v)))
    (hB : Tendsto (fun n => localLq q (u n)) atTop (𝓝 (localLq q v)))
    (hD : Tendsto (fun n => interaction (nearParameters N p q (alpha n)) (u n))
      atTop (𝓝 (interaction (nearParameters N p q 2) v))) :
    Tendsto (fun n => energy (nearParameters N p q (alpha n)) (u n))
        atTop (𝓝 (energy (nearParameters N p q 2) v)) ∧
      Tendsto (fun n => pohozaev (nearParameters N p q (alpha n)) (u n))
        atTop (𝓝 (pohozaev (nearParameters N p q 2) v)) := by
  have hpTwo : 2 * p ≠ 0 := (mul_pos (by norm_num) hp).ne'
  have hAhalf : Tendsto (fun n => massL2 (u n) / 2) atTop (𝓝 (massL2 v / 2)) :=
    tendsto_div_pointwise hA tendsto_const_nhds (by norm_num)
  have hBq : Tendsto (fun n => localLq q (u n) / q) atTop (𝓝 (localLq q v / q)) :=
    tendsto_div_pointwise hB tendsto_const_nhds hq.ne'
  have hLocal : Tendsto (fun n => localEnergy (nearParameters N p q (alpha n)) (u n))
      atTop (𝓝 (localEnergy (nearParameters N p q 2) v)) :=
    Filter.Tendsto.congr' (Eventually.of_forall fun n => rfl)
      (Filter.Tendsto.add hAhalf hBq)
  have hDdiv : Tendsto
      (fun n => interaction (nearParameters N p q (alpha n)) (u n) / (2 * p))
      atTop (𝓝 (interaction (nearParameters N p q 2) v / (2 * p))) :=
    tendsto_div_pointwise hD tendsto_const_nhds hpTwo
  have hEnergy : Tendsto (fun n => energy (nearParameters N p q (alpha n)) (u n))
      atTop (𝓝 (energy (nearParameters N p q 2) v)) :=
    Filter.Tendsto.congr' (Eventually.of_forall fun n => rfl)
      (tendsto_sub_pointwise hLocal hDdiv)
  have hNLocal : Tendsto
      (fun n => (N : ℝ) * localEnergy (nearParameters N p q (alpha n)) (u n))
      atTop (𝓝 ((N : ℝ) * localEnergy (nearParameters N p q 2) v)) :=
    Filter.Tendsto.mul tendsto_const_nhds hLocal
  have hNalpha : Tendsto (fun n => (N : ℝ) + alpha n) atTop (𝓝 ((N : ℝ) + 2)) :=
    Filter.Tendsto.add tendsto_const_nhds halpha
  have hProduct : Tendsto
      (fun n => ((N : ℝ) + alpha n) *
        interaction (nearParameters N p q (alpha n)) (u n))
      atTop (𝓝 (((N : ℝ) + 2) * interaction (nearParameters N p q 2) v)) :=
    Filter.Tendsto.mul hNalpha hD
  have hProductDiv := tendsto_div_pointwise hProduct tendsto_const_nhds hpTwo
  have hPraw := tendsto_sub_pointwise hNLocal hProductDiv
  have hPohozaev : Tendsto
      (fun n => pohozaev (nearParameters N p q (alpha n)) (u n)) atTop
      (𝓝 ((N : ℝ) * localEnergy (nearParameters N p q 2) v -
        ((N : ℝ) + 2) * interaction (nearParameters N p q 2) v / (2 * p))) :=
    Filter.Tendsto.congr' (Eventually.of_forall fun n =>
      (pohozaev_eq_localEnergy (nearParameters N p q (alpha n)) (u n)).symm) hPraw
  have hPtwo := pohozaev_eq_localEnergy (nearParameters N p q 2) v
  change pohozaev (nearParameters N p q 2) v =
    (N : ℝ) * localEnergy (nearParameters N p q 2) v -
      ((N : ℝ) + 2) * interaction (nearParameters N p q 2) v / (2 * p) at hPtwo
  rw [← hPtwo] at hPohozaev
  exact ⟨hEnergy, hPohozaev⟩

private theorem restoredEnergy_eq_energy_of_own_P {params : Parameters}
    {w : Profile params.N} (hparams : params.IsAdmissible)
    (hw : IsPohozaevCompetitor params w) :
    Restoration.restoredEnergy (params.N : ℝ) params.alpha params.p
      (localEnergy params w) (interaction params w) = energy params w := by
  have hD : 0 < interaction params w := hw.1.interaction_pos hparams hw.2.1
  have hP : Restoration.scalarPohozaev (params.N : ℝ) params.alpha params.p
      (localEnergy params w) (interaction params w) = 0 := by
    change (params.N : ℝ) * localEnergy params w -
      ((params.N : ℝ) + params.alpha) * interaction params w / (2 * params.p) = 0
    rw [← pohozaev_eq_localEnergy params w]
    exact hw.2.2
  have hRatio := Restoration.restoringRatio_eq_one_at_constraint
    hparams.N_pos_real hparams.alpha_pos hparams.p_pos hD hP
  calc
    Restoration.restoredEnergy (params.N : ℝ) params.alpha params.p
        (localEnergy params w) (interaction params w) =
        params.alpha / ((params.N : ℝ) + params.alpha) * localEnergy params w := by
      simp only [Restoration.restoredEnergy, hRatio, Real.one_rpow, mul_one]
    _ = energy params w := (hw.energy_eq_local hparams).symm

theorem original_ground_newton_limit_isGroundState_of_compact_density_envelope
    {N : ℕ} {p q : ℝ} (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N} {sigma : ℕ → ℕ}
    (hsigma : StrictMono sigma) {v : Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (hpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x)))
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hcompact : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
      ‖absPow p (u (sigma n)) x‖ ≤ M ∧
        (R < ‖x‖ → absPow p (u (sigma n)) x = 0)) :
    IsGroundState (nearParameters N p q 2) v := by
  have hparams := TfcTf000.Pgt2NearNewton.newton_admissible hN hp hq
  have hpPos : 0 < p := by linarith
  have hqTwo : 2 < q := hparams.q_gt_two
  have hqPos : 0 < q := by linarith
  rcases TfcTf000.Pgt2NearNewtonLimitAdmissibility.original_ground_solution_limit_of_compact_density_envelope
      hN hp hq hsigma halpha hu hpoint hR hM hcompact with ⟨hv, hvA, hvB, _, _⟩
  have hNehari := hv.nehari hparams
  change interaction (nearParameters N p q 2) v = massL2 v + localLq q v at hNehari
  have hvD : interaction (nearParameters N p q 2) v = commonInteraction N p q 2 := by
    rw [hNehari, hvA, hvB]
    rfl
  have hAlphaSigma : Tendsto (fun n => alpha (sigma n)) atTop (𝓝 (2 : ℝ)) :=
    halpha.comp hsigma.tendsto_atTop
  have hMom (n : ℕ) := ground_moments_eq_common (hu (sigma n))
  have hContinuity := TfcTf000.Pgt2NearNewtonSharpMoments.common_moments_continuousAt_two hN hp hq
  have hAlimit : Tendsto (fun n => massL2 (u (sigma n))) atTop (𝓝 (massL2 v)) := by
    have hCommon := hContinuity.1.tendsto.comp hAlphaSigma
    have hActual : Tendsto (fun n => massL2 (u (sigma n)))
        atTop (𝓝 (commonMass N p q 2)) :=
      Filter.Tendsto.congr' (Eventually.of_forall fun n => (hMom n).1.symm) hCommon
    rw [← hvA] at hActual
    exact hActual
  have hBlimit : Tendsto (fun n => localLq q (u (sigma n))) atTop (𝓝 (localLq q v)) := by
    have hCommon := hContinuity.2.1.tendsto.comp hAlphaSigma
    have hActual : Tendsto (fun n => localLq q (u (sigma n)))
        atTop (𝓝 (commonLocal N p q 2)) :=
      Filter.Tendsto.congr' (Eventually.of_forall fun n => (hMom n).2.1.symm) hCommon
    rw [← hvB] at hActual
    exact hActual
  have hDlimit : Tendsto
      (fun n => interaction (nearParameters N p q (alpha (sigma n))) (u (sigma n)))
      atTop (𝓝 (interaction (nearParameters N p q 2) v)) := by
    have hCommon := hContinuity.2.2.tendsto.comp hAlphaSigma
    have hActual : Tendsto
        (fun n => interaction (nearParameters N p q (alpha (sigma n))) (u (sigma n)))
        atTop (𝓝 (commonInteraction N p q 2)) :=
      Filter.Tendsto.congr' (Eventually.of_forall fun n => (hMom n).2.2.symm) hCommon
    rw [← hvD] at hActual
    exact hActual
  have hEnergyP := energy_pohozaev_tendsto_of_moments
    hpPos hqPos hAlphaSigma hAlimit hBlimit hDlimit
  have hPzero : Tendsto
      (fun n => pohozaev (nearParameters N p q (alpha (sigma n))) (u (sigma n)))
      atTop (𝓝 (0 : ℝ)) := by
    have heq : ∀ᶠ n : ℕ in atTop, (0 : ℝ) =
        pohozaev (nearParameters N p q (alpha (sigma n))) (u (sigma n)) :=
      Eventually.of_forall fun n => (hu (sigma n)).isPohozaevCompetitor.2.2.symm
    exact Filter.Tendsto.congr' heq tendsto_const_nhds
  have hvP : pohozaev (nearParameters N p q 2) v = 0 :=
    tendsto_nhds_unique hEnergyP.2 hPzero
  refine ⟨hparams, hv, ⟨hv.1, hv.2.2.1, hvP⟩, ?_⟩
  intro w hw
  have hRestored : Tendsto (fun n =>
      Restoration.restoredEnergy (N : ℝ) (alpha (sigma n)) p
        (localEnergy (nearParameters N p q (alpha (sigma n))) w)
        (interaction (nearParameters N p q (alpha (sigma n))) w)) atTop
      (𝓝 (Restoration.restoredEnergy (N : ℝ) 2 p
        (localEnergy (nearParameters N p q 2) w)
        (interaction (nearParameters N p q 2) w))) :=
    (signed_restored_energy_continuousAt_two hN hp hq hw.1 hw.2.1).tendsto.comp hAlphaSigma
  have hCompare : ∀ᶠ n : ℕ in atTop,
      energy (nearParameters N p q (alpha (sigma n))) (u (sigma n)) ≤
        Restoration.restoredEnergy (N : ℝ) (alpha (sigma n)) p
          (localEnergy (nearParameters N p q (alpha (sigma n))) w)
          (interaction (nearParameters N p q (alpha (sigma n))) w) :=
    Eventually.of_forall fun n => (hu (sigma n)).le_restored_energy
      (admissible_function_at_alpha hw.1 (alpha (sigma n))) hw.2.1
  have hMinimum := le_of_tendsto_of_tendsto hEnergyP.1 hRestored hCompare
  have hOwn := restoredEnergy_eq_energy_of_own_P hparams hw
  change Restoration.restoredEnergy (N : ℝ) 2 p
      (localEnergy (nearParameters N p q 2) w)
      (interaction (nearParameters N p q 2) w) = energy (nearParameters N p q 2) w at hOwn
  rw [hOwn] at hMinimum
  exact hMinimum

end TfcTf000.Pgt2NearNewtonFullRealMinimum
end
end


section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.Pgt2NearNewtonOriginalCompactness

open TfcTf000.NearNewtonParameters TfcTf000.RadialBoundary

theorem original_ground_newton_compactness {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    {u : ℕ → Profile N}
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧
      ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
        ∃ v : Profile N, ∃ wv : WeakRadialWitness v,
          NonnegativeAE v ∧ AEStronglyMeasurable v (lebesgue N) ∧
          NonzeroAE v ∧ AdmissibleFunction (nearParameters N p q 2) v ∧
          IsSolution (nearParameters N p q 2) v ∧
          IsGroundState (nearParameters N p q 2) v ∧
          (∀ᵐ x ∂lebesgue N,
            Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
          MemLp v 2 (lebesgue N) ∧
          MemLp v (ENNReal.ofReal q) (lebesgue N) ∧
          Tendsto (fun n => eLpNorm (u (sigma n) - v) 2 (lebesgue N))
            atTop (𝓝 (0 : ℝ≥0∞)) ∧
          Tendsto (fun n => eLpNorm (u (sigma n) - v)
            (ENNReal.ofReal q) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) ∧
          (∀ᶠ n in atTop, (w (sigma n)).supportRadius ≤ R ∧
            (∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ →
              u (sigma n) x = 0 ∧ absPow p (u (sigma n)) x = 0)) ∧
          (∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
            ‖absPow p (u (sigma n)) x‖ ≤ M ∧
              (R < ‖x‖ → absPow p (u (sigma n)) x = 0)) ∧
          (∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ →
            v x = 0 ∧ absPow p v x = 0) := by
  rcases TfcTf000.Pgt2NearNewtonOriginalExtraction.original_ground_ae_subsequence_with_uniform_support
      hN hp hq halpha hu w with
    ⟨R, hR, sigma, hsigma, v, wv, hvNonnegative, hvMeasurable, hpoint,
      hvL2, hvLq, hsupport, hexterior⟩
  rcases TfcTf000.Pgt2NearNewtonUniformDensityCap.original_ground_uniform_density_cap_window
      hN hp hq with ⟨epsilon, CV, M, hepsilon, _, hM, hcap⟩
  have halphaSigma : Tendsto (fun n => alpha (sigma n)) atTop (𝓝 (2 : ℝ)) :=
    halpha.comp hsigma.tendsto_atTop
  have hwindow : ∀ᶠ n in atTop, |alpha (sigma n) - 2| < epsilon := by
    have hball : ∀ᶠ n in atTop, alpha (sigma n) ∈ Metric.ball (2 : ℝ) epsilon :=
      halphaSigma.eventually (Metric.ball_mem_nhds (2 : ℝ) hepsilon)
    simpa only [Metric.mem_ball, Real.dist_eq] using hball
  have hcompact : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
      ‖absPow p (u (sigma n)) x‖ ≤ M ∧
        (R < ‖x‖ → absPow p (u (sigma n)) x = 0) := by
    filter_upwards [hwindow, hsupport] with n hn hsn
    have hDensityCap : ∀ᵐ x ∂lebesgue N, ‖absPow p (u (sigma n)) x‖ ≤ M :=
      ((hcap (alpha (sigma n)) hn).2 (u (sigma n)) (hu (sigma n))).2
    filter_upwards [hDensityCap, hsn.2] with x hcx hsx
    exact ⟨hcx, fun hx => (hsx (le_of_lt hx)).2⟩
  rcases TfcTf000.Pgt2NearNewtonLimitAdmissibility.original_ground_solution_limit_of_compact_density_envelope
      (N := N) (p := p) (q := q) (alpha := alpha) (u := u)
      (sigma := sigma) (v := v) (R := R) (M := M)
      hN hp hq hsigma halpha hu hpoint (le_of_lt hR) hM hcompact with
    ⟨hsolution, _, _, hstrongL2, hstrongLq⟩
  have hground : IsGroundState (nearParameters N p q 2) v :=
    TfcTf000.Pgt2NearNewtonFullRealMinimum.original_ground_newton_limit_isGroundState_of_compact_density_envelope
      (N := N) (p := p) (q := q) (alpha := alpha) (u := u)
      (sigma := sigma) (v := v) (R := R) (M := M)
      hN hp hq hsigma halpha hu hpoint (le_of_lt hR) hM hcompact
  exact ⟨R, M, hR, hM, sigma, hsigma, v, wv, hvNonnegative, hvMeasurable,
    hsolution.2.2.1, hsolution.1, hsolution, hground, hpoint, hvL2, hvLq,
    hstrongL2, hstrongLq, hsupport, hcompact, hexterior⟩

end TfcTf000.Pgt2NearNewtonOriginalCompactness
end
end
