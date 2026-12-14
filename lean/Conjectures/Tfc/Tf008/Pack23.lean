import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Tfc.Tf008.Pack03
import Conjectures.Tfc.Tf008.Pack21
import Conjectures.Tfc.Tf008.Pack22

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Exact original two-moment restoring cost and a strictly improving trial

F040, original (6.6)-(6.7). The actual arbitrary-p original quotient is
specialized at q=2p, preserving the Gamma prefactor and N>=1,p>1 scope.
Actual fixed-trial expansion and the genuine scalar denominator derivative
give the restored interaction's full-real alpha first-order limit. The
proved true moment derivatives and true critical-form derivative then
give a strictly positive restored first variation. One actual legal small
trial is selected; neither its legality nor improvement is a premise.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def criticalTrialDenominator (N : ℕ) (p A B alpha : ℝ) : ℝ :=
  A ^ (p * alpha / ((N : ℝ) * (p - 1))) * B ^ (1 - alpha / ((N : ℝ) * (p - 1)))

def criticalTrialQuotient (N : ℕ) (p t alpha : ℝ) : ℝ :=
  pairEnergy (rieszKernel N alpha) (perturbedBall N t) (perturbedBall N t) /
    criticalTrialDenominator N p (massL2 (trialRoot N p t)) (massL2 (perturbedBall N t)) alpha

def trialRestoredCriticalForm (N : ℕ) (p t : ℝ) : ℝ :=
  criticalForm (perturbedBall N t) / massL2 (perturbedBall N t) +
    (Real.log (massL2 (perturbedBall N t)) - p * Real.log (massL2 (trialRoot N p t))) /
      ((N : ℝ) * (p - 1))

theorem critical_massExponent {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) (alpha : ℝ) :
    massExponent (zeroParameters N p (2 * p) alpha) = p * alpha / ((N : ℝ) * (p - 1)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hp0 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hq : 2 * p - 2 ≠ 0 := by linarith
  dsimp only [massExponent, zeroParameters]
  field_simp [hn.ne', hp0, hq]
  <;> ring

theorem critical_localExponent {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) (alpha : ℝ) :
    localExponent (zeroParameters N p (2 * p) alpha) = 1 - alpha / ((N : ℝ) * (p - 1)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hp0 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hq : 2 * p - 2 ≠ 0 := by linarith
  dsimp only [localExponent, zeroParameters]
  field_simp [hn.ne', hp0, hq]
  <;> ring

theorem criticalTrialDenominator_zero (N : ℕ) (p A B : ℝ) :
    criticalTrialDenominator N p A B 0 = B := by
  simp only [criticalTrialDenominator, mul_zero, zero_div, sub_zero,
    Real.rpow_zero, Real.rpow_one, one_mul]

theorem criticalTrialDenominator_pos (N : ℕ) (p : ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (alpha : ℝ) : 0 < criticalTrialDenominator N p A B alpha :=
  mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)

theorem criticalTrialDenominator_hasDerivAt_zero (N : ℕ) (p : ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) :
    HasDerivAt (criticalTrialDenominator N p A B)
      (B * (p * Real.log A - Real.log B) / ((N : ℝ) * (p - 1))) 0 := by
  let d : ℝ := (N : ℝ) * (p - 1)
  have hEA : HasDerivAt (fun alpha : ℝ => p * alpha / d) (p / d) 0 := by
    have hmul : HasDerivAt (fun alpha : ℝ => p * alpha) p 0 := hasDerivAt_const_mul p
    exact hmul.div_const d
  have hEB : HasDerivAt (fun alpha : ℝ => 1 - alpha / d) (-(1 / d)) 0 := by
    have hraw : HasDerivAt (fun alpha : ℝ => 1 - alpha / d) ((0 : ℝ) - 1 / d) 0 :=
      Eq.mp (by rfl) ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
        ((hasDerivAt_id (0 : ℝ)).div_const d))
    simpa only [zero_sub] using hraw
  have h := (hEA.const_rpow hA).mul (hEB.const_rpow hB)
  change HasDerivAt (criticalTrialDenominator N p A B) _ 0 at h
  convert h using 1 <;>
    simp only [mul_zero, zero_div, sub_zero, Real.rpow_zero, Real.rpow_one, one_mul, mul_one, d] <;> ring

/-- The scalar step uses a genuine difference-quotient limit, since the
totalized Gamma energy at alpha=0 is not its alpha-downarrow-zero value. -/
theorem critical_quotient_first_order_tendsto {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {A B J : ℝ} (hA : 0 < A) (hB : 0 < B)
    {D : ℝ → ℝ} (hD : Tendsto (fun alpha : ℝ => (D alpha - B) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 J)) :
    Tendsto (fun alpha : ℝ => (D alpha / criticalTrialDenominator N p A B alpha - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (J / B + (Real.log B - p * Real.log A) / ((N : ℝ) * (p - 1)))) := by
  let X := criticalTrialDenominator N p A B
  let d : ℝ := (N : ℝ) * (p - 1)
  let L : ℝ := B * (p * Real.log A - Real.log B) / d
  have hx : HasDerivAt X L 0 := criticalTrialDenominator_hasDerivAt_zero N p hA hB
  have hx0 : X 0 = B := criticalTrialDenominator_zero N p A B
  have hs : Tendsto (fun alpha : ℝ => (X alpha - B) / alpha) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    simpa only [zero_add, hx0, smul_eq_mul, div_eq_mul_inv, mul_comm] using hx.tendsto_slope_zero_right
  have hX : Tendsto X (𝓝[>] (0 : ℝ)) (𝓝 B) := by
    simpa only [hx0] using hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := (hD.sub hs).div hX hB.ne'
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hd : 0 < d := mul_pos hNr (sub_pos.mpr hp)
  have hvalue : (J - L) / B = J / B + (Real.log B - p * Real.log A) / d := by
    dsimp only [L]
    field_simp [hB.ne', hd.ne']
    <;> ring
  rw [hvalue] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with alpha ha
  have hxpos : 0 < X alpha := criticalTrialDenominator_pos N p hA hB alpha
  change ((D alpha - B) / alpha - (X alpha - B) / alpha) / X alpha =
    (D alpha / X alpha - 1) / alpha
  field_simp [(show 0 < alpha from ha).ne', hxpos.ne']
  <;> ring

/-- Exact binding to the ACTUAL original normalized trial interaction;
both constraints and the full-real own-P legality were paid by TrialRoot. -/
theorem criticalTrial_normalized_interaction_eq {N : ℕ} (hN : 1 ≤ N) {p alpha t : ℝ}
    (hp : 1 < p) (hparams : (zeroParameters N p (2 * p) alpha).IsAdmissible)
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) :
    interaction (zeroParameters N p (2 * p) alpha)
      (normalizedProfile (zeroParameters N p (2 * p) alpha) (trialRoot N p t)) =
      criticalTrialQuotient N p t alpha := by
  let params := zeroParameters N p (2 * p) alpha
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hv : AdmissibleFunction params (trialRoot N p t) := trialRoot_admissible hN hp0 ht
  have hn : NonzeroAE (trialRoot N p t) := trialRoot_nonzero hN hp0 ht
  rw [normalizedProfile_interaction_eq_quotient hparams hv hn]
  change interaction params (trialRoot N p t) /
    (massL2 (trialRoot N p t) ^ massExponent params *
      localLq (2 * p) (trialRoot N p t) ^ localExponent params) = criticalTrialQuotient N p t alpha
  have hD : interaction params (trialRoot N p t) =
      pairEnergy (rieszKernel N alpha) (perturbedBall N t) (perturbedBall N t) :=
    trialRoot_interaction hparams ht
  rw [hD, trialRoot_critical_localLq hp0, critical_massExponent hN hp alpha,
    critical_localExponent hN hp alpha]
  rfl

theorem criticalTrialQuotient_first_order_tendsto {N : ℕ} (hN : 1 ≤ N) {p t : ℝ}
    (hp : 1 < p) (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) :
    Tendsto (fun alpha : ℝ => (criticalTrialQuotient N p t alpha - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (trialRestoredCriticalForm N p t)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hv : AdmissibleFunction (zeroParameters N p (2 * p) 0) (trialRoot N p t) :=
    trialRoot_admissible hN hp0 ht
  have hn : NonzeroAE (trialRoot N p t) := trialRoot_nonzero hN hp0 ht
  have hA : 0 < massL2 (trialRoot N p t) := hv.massL2_pos hn
  have hB : 0 < massL2 (perturbedBall N t) := by
    rw [perturbedBall_massL2_quadratic hN t]
    have h := mul_nonneg (sq_nonneg t) (massL2_nonneg (interiorPerturbation N))
    linarith
  exact critical_quotient_first_order_tendsto hN hp hA hB
    (perturbedBall_pairEnergy_first_order_tendsto hN t)

theorem perturbedBall_zero (N : ℕ) : perturbedBall N 0 = ballTrial N := by
  funext x
  simp only [perturbedBall, Pi.add_apply, P2Mass.amplitude, zero_mul, add_zero]

theorem trialRoot_massL2_zero {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    massL2 (trialRoot N p 0) = 1 := by
  rw [trialRoot_massL2, perturbedBall_zero]
  exact ballTrial_localLq hN (div_pos (by norm_num) hp)

theorem trialRestoredCriticalForm_zero {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    trialRestoredCriticalForm N p 0 = criticalForm (ballTrial N) := by
  unfold trialRestoredCriticalForm
  rw [trialRoot_massL2_zero hN hp, perturbedBall_zero, ballTrial_massL2 hN]
  simp only [div_one, Real.log_one, mul_zero, sub_self, zero_div, add_zero]

/-- True first variation of the ACTUAL original restoring coefficient,
including every p>2 sector. Both moment derivatives are actually zero. -/
theorem trialRestoredCriticalForm_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (trialRestoredCriticalForm N p) (2 * interiorSignedPairing N) 0 := by
  have hA := (trialRoot_moments_hasDerivAt_zero hN hp).1
  have hB := perturbedBall_massL2_hasDerivAt_zero hN
  have hAz := trialRoot_massL2_zero hN hp
  have hBz : massL2 (perturbedBall N 0) = 1 := by rw [perturbedBall_zero, ballTrial_massL2 hN]
  have hAn : massL2 (trialRoot N p 0) ≠ 0 := by rw [hAz]; norm_num
  have hBn : massL2 (perturbedBall N 0) ≠ 0 := by rw [hBz]; norm_num
  have hJ := (perturbedBall_criticalForm_hasDerivAt_zero hN).div hB hBn
  have hlog := ((hB.log hBn).sub ((hA.log hAn).const_mul p)).div_const ((N : ℝ) * (p - 1))
  have h := hJ.add hlog
  change HasDerivAt (trialRestoredCriticalForm N p) _ 0 at h
  simpa only [hAz, hBz, mul_one, div_one, mul_zero, zero_mul, sub_zero, zero_sub,
    one_pow, zero_div, add_zero] using h

/-- One actual source-legal fixed small trial STRICTLY improves the restored
critical coefficient of the ball. This is derived, not a target premise. -/
theorem exists_strictly_improving_critical_trial {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) :
    ∃ t : ℝ, 0 < t ∧ |t| * interiorPerturbationBound N ≤ 1 / 2 ∧
      criticalForm (ballTrial N) < trialRestoredCriticalForm N p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hd := trialRestoredCriticalForm_hasDerivAt_zero hN hp0
  have hP := interiorSignedPairing_pos hN
  have hs : Tendsto (fun t : ℝ => (trialRestoredCriticalForm N p t - criticalForm (ballTrial N)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * interiorSignedPairing N)) := by
    simpa only [zero_add, trialRestoredCriticalForm_zero hN hp0, smul_eq_mul,
      div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 <
      (trialRestoredCriticalForm N p t - criticalForm (ballTrial N)) / t :=
    hs.eventually (lt_mem_nhds (mul_pos (show (0 : ℝ) < 2 from two_pos) hP))
  have hC := interiorPerturbationBound_pos hN
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < (1 / 2 : ℝ) / interiorPerturbationBound N :=
    (gt_mem_nhds (div_pos (by norm_num) hC)).filter_mono nhdsWithin_le_nhds
  have hpositive : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htsmall, htpos⟩ := (hpositive.and (hsmall.and hpos)).exists
  have ht0 : 0 < t := ht
  have hbound : |t| * interiorPerturbationBound N ≤ 1 / 2 := by
    rw [abs_of_pos ht0]
    exact ((lt_div_iff₀ hC).mp htsmall).le
  refine ⟨t, ht0, hbound, ?_⟩
  have hdifference : 0 < trialRestoredCriticalForm N p t - criticalForm (ballTrial N) :=
    (div_pos_iff_of_pos_right ht0).mp htpos
  exact sub_pos.mp hdifference

end TfcTf000.AlphaZero
end S01

section S02
/-!
# The actual compact Newton inverse at its lower source endpoint

F027 / G4b. The actual potential is C1 through the support sphere, so its
constructed inverse and inverse slope are continuous there. The actual
interior second-radius equation and right continuity of the inverse reaction
pay the right derivative at the compact endpoint. The p=2 reaction is not
required to be Lipschitz or differentiable in the time variable.
-/



open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInverseEndpoint

open TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation TfcTf000.NewtonCompact
open TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive TfcTf000.NewtonInverseRadius
open TfcTf000.NewtonInverseEquation

/-- The literal inverse state, with its actual derivative as second coordinate. -/
def inverseState (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (t : ℝ) : ℝ × ℝ :=
  (inverseRadius params u theta t, deriv (inverseRadius params u theta) t)

/-- The source inverse vector field. Its time dependence is only the genuine
inverse reaction; uniqueness will require Lipschitz regularity in the state. -/
def inverseField (params : Parameters) (t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.2, ((params.N : ℝ) - 1) / y.1 * y.2 ^ 2 + sourceReaction params t * y.2 ^ 3)

/-- Actual C1 potential regularity pays continuity of the level speed even
at a compact boundary jump. -/
theorem ground_inverseSpeed_continuousAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    ContinuousAt (inverseSpeed params u theta) t := by
  have hr := ground_inverseRadius_pos hu w theta ht htA
  have hc : ContinuousAt (deriv (rayPotential params u theta))
      (inverseRadius params u theta t) :=
    solution_potential_deriv_continuousAt hu.isSolution hu.isAdmissible hN ha w theta hr
  have hir := (ground_inverseRadius_hasDerivAt hu hN ha w theta ht htA).continuousAt
  change ContinuousAt (fun s => -deriv (rayPotential params u theta)
    (inverseRadius params u theta s)) t
  exact (hc.comp hir).neg

/-- The derivative of the actual inverse is continuous throughout its
strict positive level range, including the compact boundary level. -/
theorem ground_inverseRadius_deriv_continuousAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    ContinuousAt (deriv (inverseRadius params u theta)) t := by
  have hw := ground_inverseSpeed_pos hu hN ha w theta ht htA
  have hc : ContinuousAt (fun s : ℝ => -1 / inverseSpeed params u theta s) t :=
    continuousAt_const.div (ground_inverseSpeed_continuousAt hu hN ha w theta ht htA) hw.ne'
  apply hc.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht, Iio_mem_nhds htA] with s hs hsA
  exact (ground_inverseRadius_hasDerivAt hu hN ha w theta hs hsA).deriv

/-- Actual continuity of both coordinates, with no presumed inverse-state
regularity supplied as a hypothesis. -/
theorem ground_inverseState_continuousAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    ContinuousAt (inverseState params u theta) t := by
  exact (ground_inverseRadius_hasDerivAt hu hN ha w theta ht htA).continuousAt.prodMk
    (ground_inverseRadius_deriv_continuousAt hu hN ha w theta ht htA)

/-- The literal second inverse-radius derivative has its original interior
right derivative at beta. No two-sided second derivative through the density
jump is asserted. -/
theorem ground_inverseRadius_hasDerivWithinAt_deriv_boundary
    {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    HasDerivWithinAt (deriv (inverseRadius params u theta))
      (((params.N : ℝ) - 1) / inverseRadius params u theta (compactLevel params) *
          (deriv (inverseRadius params u theta) (compactLevel params)) ^ 2 +
        sourceReaction params (compactLevel params) *
          (deriv (inverseRadius params u theta) (compactLevel params)) ^ 3)
      (Ici (compactLevel params)) (compactLevel params) := by
  have hsl : sourceLevel params = compactLevel params := by
    simp only [sourceLevel, if_neg (not_lt_of_ge hp2)]
  have hb0 := ground_compact_level_pos hu w hp2 theta
  have hbA := ground_compact_center_gt_level hu hN ha w hp2 theta
  have hr0 := ground_inverseRadius_pos hu w theta hb0 hbA
  have hr : Tendsto (inverseRadius params u theta) (𝓝[>] compactLevel params)
      (𝓝 (inverseRadius params u theta (compactLevel params))) :=
    (ground_inverseRadius_hasDerivAt hu hN ha w theta hb0 hbA).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hz : Tendsto (deriv (inverseRadius params u theta)) (𝓝[>] compactLevel params)
      (𝓝 (deriv (inverseRadius params u theta) (compactLevel params))) :=
    (ground_inverseRadius_deriv_continuousAt hu hN ha w theta hb0 hbA).tendsto.mono_left
      nhdsWithin_le_nhds
  have hfc : ContinuousWithinAt (sourceReaction params) (Ici (compactLevel params))
      (compactLevel params) := by
    rw [← hsl]
    exact sourceReaction_continuousOn hu.isAdmissible _ (mem_Ici.mpr le_rfl)
  have hf : Tendsto (sourceReaction params) (𝓝[>] compactLevel params)
      (𝓝 (sourceReaction params (compactLevel params))) :=
    hfc.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hG : Tendsto (fun s : ℝ => ((params.N : ℝ) - 1) / inverseRadius params u theta s *
        (deriv (inverseRadius params u theta) s) ^ 2 +
      sourceReaction params s * (deriv (inverseRadius params u theta) s) ^ 3)
      (𝓝[>] compactLevel params)
      (𝓝 (((params.N : ℝ) - 1) / inverseRadius params u theta (compactLevel params) *
          (deriv (inverseRadius params u theta) (compactLevel params)) ^ 2 +
        sourceReaction params (compactLevel params) *
          (deriv (inverseRadius params u theta) (compactLevel params)) ^ 3)) :=
    ((tendsto_const_nhds.div hr hr0.ne').mul (hz.pow 2)).add (hf.mul (hz.pow 3))
  have hlim : Tendsto (deriv (deriv (inverseRadius params u theta)))
      (𝓝[>] compactLevel params)
      (𝓝 (((params.N : ℝ) - 1) / inverseRadius params u theta (compactLevel params) *
          (deriv (inverseRadius params u theta) (compactLevel params)) ^ 2 +
        sourceReaction params (compactLevel params) *
          (deriv (inverseRadius params u theta) (compactLevel params)) ^ 3)) := by
    apply hG.congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hbA).filter_mono nhdsWithin_le_nhds] with s hs hsA
    have hs' : sourceLevel params < s := by simpa only [hsl] using (mem_Ioi.mp hs)
    exact (ground_inverseRadius_ode hu hN ha w theta hs' hsA).symm
  apply hasDerivWithinAt_Ici_of_tendsto_deriv
    (s := Ioo (compactLevel params) (potential params u 0)) _
    (ground_inverseRadius_deriv_continuousAt hu hN ha w theta hb0 hbA).continuousWithinAt _ hlim
  · intro s hs
    have hs' : sourceLevel params < s := by simpa only [hsl] using hs.1
    exact (ground_inverseRadius_hasDerivAt_deriv hu hN ha w theta hs' hs.2).differentiableAt.differentiableWithinAt
  · exact inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds hbA))

/-- The actual compact state solves G4.2 with a right derivative at the
lower endpoint and ordinary derivatives at all strictly interior levels. -/
theorem ground_inverseState_hasDerivWithinAt
    {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {t : ℝ} (ht : compactLevel params ≤ t)
    (htA : t < potential params u 0) :
    HasDerivWithinAt (inverseState params u theta)
      (inverseField params t (inverseState params u theta t)) (Ici t) t := by
  have ht0 := (ground_compact_level_pos hu w hp2 theta).trans_le ht
  have hr := (ground_inverseRadius_hasDerivAt hu hN ha w theta ht0 htA).differentiableAt.hasDerivAt
  by_cases hbt : t = compactLevel params
  · subst t
    exact hr.hasDerivWithinAt.prodMk
      (ground_inverseRadius_hasDerivWithinAt_deriv_boundary hu hN ha w hp2 theta)
  · have hs : sourceLevel params < t := by
      simp only [sourceLevel, if_neg (not_lt_of_ge hp2)]
      exact lt_of_le_of_ne ht (Ne.symm hbt)
    exact (hr.prodMk (ground_inverseRadius_hasDerivAt_deriv hu hN ha w theta hs htA)).hasDerivWithinAt

/-- Actual state continuity on every compact level interval below the center. -/
theorem ground_inverseState_continuousOn {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {b : ℝ} (hb : b < potential params u 0) :
    ContinuousOn (inverseState params u theta) (Icc (compactLevel params) b) := by
  intro t ht
  exact (ground_inverseState_continuousAt hu hN ha w theta
    ((ground_compact_level_pos hu w hp2 theta).trans_le ht.1) (ht.2.trans_lt hb)).continuousWithinAt

/-- G4b's actual common initial data are consequences of the shell flux.
The value of the second coordinate is not a prescribed shooting datum. -/
theorem ground_inverseState_compact_boundary {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    inverseState params u theta (compactLevel params) =
      (w.supportRadius, -w.supportRadius / (((params.N : ℝ) - 2) * compactLevel params)) := by
  have hb := ground_compact_boundary hu w hp2 theta
  have hb0 := ground_compact_level_pos hu w hp2 theta
  have hbA := ground_compact_center_gt_level hu hN ha w hp2 theta
  have hd := (ground_inverseRadius_hasStrictDerivAt hu hN ha w theta hb0 hbA).hasDerivAt.deriv
  rw [ground_inverseRadius_compact_boundary hu hN ha w hp2 theta] at hd
  change deriv (inverseRadius params u theta) (compactLevel params) =
    (deriv (fun r : ℝ => potential params u (r • theta.1)) w.supportRadius)⁻¹ at hd
  rw [ground_compact_boundary_flux hu hN ha w hp2 theta] at hd
  apply Prod.ext
  · exact ground_inverseRadius_compact_boundary hu hN ha w hp2 theta
  · change deriv (inverseRadius params u theta) (compactLevel params) = _
    rw [hd]
    have hm : 0 < (params.N : ℝ) - 2 := by
      have hNr : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
      exact sub_pos.mpr hNr
    field_simp [hb.1.ne', hb0.ne', hm.ne'] <;> ring

end TfcTf000.NewtonInverseEndpoint
end S02

section S03
/-!
# Actual subcritical source endpoint asymptotics

F027 / the p<2 inputs of G3 and G4. The literal amplitude right inverse
factorizes t=s^(2-p)(1+s^(q-2)). Actual normalized H/F then gives the leading
F, H and K coefficients at zero. No source asymptotic or tail is assumed.
-/


open Set Filter
open scoped Topology

namespace TfcTf000.NewtonSourceAsymptotics

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive TfcTf000.NewtonPohozaev

def sourceDensityExponent (params : Parameters) : ℝ := params.p / (2 - params.p)

def sourcePrimitiveExponent (params : Parameters) : ℝ := 2 / (2 - params.p)

theorem sourcePrimitiveExponent_eq_density_add_one {params : Parameters} (hp2 : params.p < 2) :
    sourcePrimitiveExponent params = sourceDensityExponent params + 1 := by
  unfold sourcePrimitiveExponent sourceDensityExponent
  field_simp [(sub_pos.mpr hp2).ne'] <;> ring

theorem sourceAmplitude_zero {params : Parameters} (hp : params.IsAdmissible) (hp2 : params.p < 2) :
    sourceAmplitude params 0 = 0 := by
  have h := branchInverse_left (boundary_strictMonoOn_le_two hp2.le hp.q_gt_p)
    (show (0 : ℝ) ≤ 0 from le_rfl)
  rw [boundary_zero_p_lt_two hp2 hp.q_gt_p] at h
  simpa only [sourceAmplitude, if_pos hp2] using h

theorem sourceAmplitude_tendsto_zero {params : Parameters} (hp : params.IsAdmissible) (hp2 : params.p < 2) :
    Tendsto (sourceAmplitude params) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousWithinAt (sourceAmplitude params) (Ici (0 : ℝ)) 0 := by
    simpa only [sourceLevel, if_pos hp2] using
      (sourceAmplitude_continuousOn hp) (sourceLevel params) self_mem_Ici
  have h : Tendsto (sourceAmplitude params) (𝓝[>] 0) (𝓝 (sourceAmplitude params 0)) :=
    hc.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  simpa only [sourceAmplitude_zero hp hp2] using h

private theorem amplitude_inputs {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {t : ℝ} (ht : 0 < t) :
    0 < sourceAmplitude params t ∧
      t = (sourceAmplitude params t) ^ (2 - params.p) *
        (1 + (sourceAmplitude params t) ^ (params.q - 2)) := by
  have hs := sourceAmplitude_branch_properties hp (show sourceLevel params < t by
    simpa only [sourceLevel, if_pos hp2] using ht)
  refine ⟨hs.1, ?_⟩
  have hpow : (sourceAmplitude params t) ^ (2 - params.p) *
      (sourceAmplitude params t) ^ (params.q - 2) =
      (sourceAmplitude params t) ^ (params.q - params.p) := by
    rw [← Real.rpow_add hs.1]
    congr 1
    ring
  calc
    t = boundaryNonlinearity params.p params.q (sourceAmplitude params t) := hs.2.1.symm
    _ = _ := by rw [boundaryNonlinearity, ← hpow]; ring

/-- The exact factorized actual density ratio above zero. -/
theorem sourceReaction_scaled_eq {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {t : ℝ} (ht : 0 < t) :
    sourceReaction params t / t ^ sourceDensityExponent params =
      1 / (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^ sourceDensityExponent params := by
  have hs := amplitude_inputs hp hp2 ht
  have hbase : 0 < 1 + (sourceAmplitude params t) ^ (params.q - 2) := add_pos_of_pos_of_nonneg (by norm_num) (Real.rpow_nonneg hs.1.le _)
  have he : (2 - params.p) * sourceDensityExponent params = params.p := by
    unfold sourceDensityExponent
    exact mul_div_cancel₀ _ (sub_pos.mpr hp2).ne'
  have hden : t ^ sourceDensityExponent params = (sourceAmplitude params t) ^ params.p *
      (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^ sourceDensityExponent params := by
    calc
      _ = ((sourceAmplitude params t) ^ (2 - params.p) *
          (1 + (sourceAmplitude params t) ^ (params.q - 2))) ^ sourceDensityExponent params :=
        congrArg (fun z : ℝ => z ^ sourceDensityExponent params) hs.2
      _ = _ := by rw [Real.mul_rpow (Real.rpow_pos_of_pos hs.1 _).le hbase.le,
        ← Real.rpow_mul hs.1.le, he]
  rw [sourceReaction_eq_amplitude_power, hden]
  field_simp [(Real.rpow_pos_of_pos hs.1 params.p).ne',
    (Real.rpow_pos_of_pos hbase (sourceDensityExponent params)).ne'] <;> ring

/-- The exact factorized normalized primitive ratio above zero. -/
theorem sourcePrimitive_scaled_eq {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {t : ℝ} (ht : 0 < t) :
    sourcePrimitive params t / t ^ sourcePrimitiveExponent params =
      ((2 - params.p) / 2 + (params.q - params.p) / params.q *
        (sourceAmplitude params t) ^ (params.q - 2)) /
        (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^ sourcePrimitiveExponent params := by
  have hs := amplitude_inputs hp hp2 ht
  have hbase : 0 < 1 + (sourceAmplitude params t) ^ (params.q - 2) := add_pos_of_pos_of_nonneg (by norm_num) (Real.rpow_nonneg hs.1.le _)
  have he : (2 - params.p) * sourcePrimitiveExponent params = 2 := by
    unfold sourcePrimitiveExponent
    exact mul_div_cancel₀ _ (sub_pos.mpr hp2).ne'
  have hqpow : (sourceAmplitude params t) ^ params.q =
      (sourceAmplitude params t) ^ (2 : ℕ) * (sourceAmplitude params t) ^ (params.q - 2) := by
    rw [← Real.rpow_natCast (sourceAmplitude params t) 2, ← Real.rpow_add hs.1]
    congr 1
    ring
  have hden : t ^ sourcePrimitiveExponent params = (sourceAmplitude params t) ^ (2 : ℕ) *
      (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^ sourcePrimitiveExponent params := by
    calc
      _ = ((sourceAmplitude params t) ^ (2 - params.p) *
          (1 + (sourceAmplitude params t) ^ (params.q - 2))) ^ sourcePrimitiveExponent params :=
        congrArg (fun z : ℝ => z ^ sourcePrimitiveExponent params) hs.2
      _ = _ := by rw [Real.mul_rpow (Real.rpow_pos_of_pos hs.1 _).le hbase.le,
        ← Real.rpow_mul hs.1.le, he, Real.rpow_ofNat]
  have hnum : sourcePrimitive params t = (sourceAmplitude params t) ^ (2 : ℕ) *
      ((2 - params.p) / 2 + (params.q - params.p) / params.q *
        (sourceAmplitude params t) ^ (params.q - 2)) := by
    rw [sourcePrimitive, amplitudePrimitive, hqpow]
    ring
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hs.1.ne')

/-- The exact factorized literal H/F ratio divided by its actual level. -/
theorem sourceRatio_div_level_eq {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {t : ℝ} (ht : 0 < t) :
    sourceRatio params t / t =
      ((2 - params.p) / 2 + (params.q - params.p) / params.q *
        (sourceAmplitude params t) ^ (params.q - 2)) /
        (1 + (sourceAmplitude params t) ^ (params.q - 2)) := by
  have hs := amplitude_inputs hp hp2 ht
  have hbase : 0 < 1 + (sourceAmplitude params t) ^ (params.q - 2) := add_pos_of_pos_of_nonneg (by norm_num) (Real.rpow_nonneg hs.1.le _)
  have hpow : (sourceAmplitude params t) ^ params.p * (sourceAmplitude params t) ^ (2 - params.p) =
      (sourceAmplitude params t) ^ (2 : ℕ) := by
    rw [← Real.rpow_add hs.1]
    have he : params.p + (2 - params.p) = 2 := by ring
    rw [he, Real.rpow_ofNat]
  have hFt : sourceReaction params t * t = (sourceAmplitude params t) ^ (2 : ℕ) *
      (1 + (sourceAmplitude params t) ^ (params.q - 2)) := by
    calc
      _ = (sourceAmplitude params t) ^ params.p * t := by rw [sourceReaction_eq_amplitude_power]
      _ = (sourceAmplitude params t) ^ params.p * ((sourceAmplitude params t) ^ (2 - params.p) *
          (1 + (sourceAmplitude params t) ^ (params.q - 2))) :=
        congrArg (fun z : ℝ => (sourceAmplitude params t) ^ params.p * z) hs.2
      _ = _ := by rw [← mul_assoc, hpow]
  have hqpow : (sourceAmplitude params t) ^ params.q =
      (sourceAmplitude params t) ^ (2 : ℕ) * (sourceAmplitude params t) ^ (params.q - 2) := by
    rw [← Real.rpow_natCast (sourceAmplitude params t) 2, ← Real.rpow_add hs.1]
    congr 1
    ring
  have hnum : sourcePrimitive params t = (sourceAmplitude params t) ^ (2 : ℕ) *
      ((2 - params.p) / 2 + (params.q - params.p) / params.q *
        (sourceAmplitude params t) ^ (params.q - 2)) := by
    rw [sourcePrimitive, amplitudePrimitive, hqpow]
    ring
  rw [sourceRatio, div_div, hFt, hnum]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hs.1.ne')

private theorem amplitudePower_tendsto_zero {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) :
    Tendsto (fun t : ℝ => (sourceAmplitude params t) ^ (params.q - 2)) (𝓝[>] 0) (𝓝 0) :=
  (sourceAmplitude_tendsto_zero hp hp2).rpow_const_nhds_zero (sub_pos.mpr hp.q_gt_two)

/-- Actual F(t)~t^k with its exact leading coefficient one. -/
theorem sourceReaction_scaled_tendsto_zero {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) :
    Tendsto (fun t : ℝ => sourceReaction params t / t ^ sourceDensityExponent params)
      (𝓝[>] 0) (𝓝 1) := by
  have hb : Tendsto (fun t : ℝ => 1 + (sourceAmplitude params t) ^ (params.q - 2))
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using (amplitudePower_tendsto_zero hp hp2).const_add 1
  have h : Tendsto (fun t : ℝ => 1 /
      (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^ sourceDensityExponent params)
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.one_rpow, inv_one, one_div] using
      (hb.rpow_const (Or.inl one_ne_zero)).inv₀ (by simp)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (sourceReaction_scaled_eq hp hp2 (mem_Ioi.mp ht)).symm

/-- Actual normalized H(t)~(2-p)t^(k+1)/2. -/
theorem sourcePrimitive_scaled_tendsto_zero {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) :
    Tendsto (fun t : ℝ => sourcePrimitive params t / t ^ sourcePrimitiveExponent params)
      (𝓝[>] 0) (𝓝 ((2 - params.p) / 2)) := by
  have hx := amplitudePower_tendsto_zero hp hp2
  have hn : Tendsto (fun t : ℝ => (2 - params.p) / 2 + (params.q - params.p) / params.q *
      (sourceAmplitude params t) ^ (params.q - 2)) (𝓝[>] 0) (𝓝 ((2 - params.p) / 2)) := by
    simpa only [mul_zero, add_zero] using (hx.const_mul ((params.q - params.p) / params.q)).const_add ((2 - params.p) / 2)
  have hb : Tendsto (fun t : ℝ => 1 + (sourceAmplitude params t) ^ (params.q - 2))
      (𝓝[>] 0) (𝓝 1) := by simpa only [add_zero] using hx.const_add 1
  have hd := hb.rpow_const (p := sourcePrimitiveExponent params) (Or.inl one_ne_zero)
  have h := hn.div hd (by simp)
  simp only [Real.one_rpow, div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (sourcePrimitive_scaled_eq hp hp2 (mem_Ioi.mp ht)).symm

/-- The actual common K is retained: its leading linear coefficient is
proved here, without discarding any later common terms in G4.4. -/
theorem sourceRatio_div_level_tendsto_zero {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) :
    Tendsto (fun t : ℝ => sourceRatio params t / t) (𝓝[>] 0) (𝓝 ((2 - params.p) / 2)) := by
  have hx := amplitudePower_tendsto_zero hp hp2
  have hn : Tendsto (fun t : ℝ => (2 - params.p) / 2 + (params.q - params.p) / params.q *
      (sourceAmplitude params t) ^ (params.q - 2)) (𝓝[>] 0) (𝓝 ((2 - params.p) / 2)) := by
    simpa only [mul_zero, add_zero] using (hx.const_mul ((params.q - params.p) / params.q)).const_add ((2 - params.p) / 2)
  have hd : Tendsto (fun t : ℝ => 1 + (sourceAmplitude params t) ^ (params.q - 2))
      (𝓝[>] 0) (𝓝 1) := by simpa only [add_zero] using hx.const_add 1
  have h := hn.div hd one_ne_zero
  simp only [div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (sourceRatio_div_level_eq hp hp2 (mem_Ioi.mp ht)).symm

/-- Actual K tends to zero at the subcritical lower source endpoint. -/
theorem sourceRatio_tendsto_zero {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : Tendsto (sourceRatio params) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (sourceRatio_div_level_tendsto_zero hp hp2).mul ht
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht0
  exact div_mul_cancel₀ _ (mem_Ioi.mp ht0).ne'

end TfcTf000.NewtonSourceAsymptotics
end S03

section S04
/-!
# Actual K' and Phi for the original Newton source

F027 / G3.1--G3.2. The normalized actual primitive and actual inverse reaction
pay the rational K' formula. The already proved rational sign lemmas then
apply to the literal source ratio, with the original strict parameters.
No actual Y/J positivity or shooting comparison is assumed or asserted.
-/


open Set
open scoped Topology

namespace TfcTf000.NewtonSourceSigns

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive TfcTf000.NewtonPohozaev TfcTf000.NewtonScalarSigns

def sourcePhi (params : Parameters) (t : ℝ) : ℝ :=
  deriv (sourceRatio params) t - ((params.N : ℝ) - 2) / (2 * (params.N : ℝ))

def sourceCrossingLevel (params : Parameters) : ℝ :=
  boundaryNonlinearity params.p params.q
    ((crossingThreshold (params.N : ℝ) params.p params.q) ^ (params.q - 2)⁻¹)

private theorem newton_parameter_bounds {params : Parameters}
    (hp : params.IsAdmissible) (ha : params.alpha = 2) :
    (params.N : ℝ) + 2 < (params.N : ℝ) * params.p ∧
      2 * (params.N : ℝ) * params.p < ((params.N : ℝ) + 2) * params.q := by
  have hlow := (div_lt_iff₀ hp.N_pos_real).mp hp.2.2.2.1
  have hupp := (div_lt_iff₀ hp.N_add_alpha_pos).mp hp.2.2.2.2
  rw [ha] at hlow hupp
  constructor <;> nlinarith

/-- The rational denominator is positive because it is the factor of the
already proved positive derivative of the ACTUAL inverse branch. -/
theorem sourceAmplitude_denominator_pos {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    0 < (2 - params.p) + (params.q - params.p) *
      (sourceAmplitude params t) ^ (params.q - 2) := by
  have hs := sourceAmplitude_branch_properties hp ht
  have hd := hs.2.2.1
  rw [(hasDerivAt_boundaryNonlinearity (p := params.p) (q := params.q) hs.1).deriv] at hd
  simpa only [neg_sub] using
    pos_of_mul_pos_right hd (Real.rpow_pos_of_pos hs.1 (1 - params.p)).le

private theorem ratio_coefficient_eq_kPrime {p q s : ℝ} (hs : 0 < s) (hq : q ≠ 0)
    (hden : (2 - p) + (q - p) * s ^ (q - 2) ≠ 0) :
    1 - amplitudePrimitive p q s * (p * s ^ (p - 1) /
      deriv (boundaryNonlinearity p q) s) / (s ^ p) ^ 2 =
      kPrime p q (s ^ (q - 2)) := by
  have hqpow : s ^ q = s ^ (2 : ℕ) * s ^ (q - 2) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs]
    congr 1
    ring
  have hscale : s ^ (2 : ℕ) * s ^ (p - 1) = (s ^ p) ^ 2 * s ^ (1 - p) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul_natCast hs.le p 2,
      ← Real.rpow_add hs, ← Real.rpow_add hs]
    congr 1
    ring
  have hnum : amplitudePrimitive p q s * (p * s ^ (p - 1)) =
      p * ((2 - p) / 2 + (q - p) / q * s ^ (q - 2)) * (s ^ p) ^ 2 * s ^ (1 - p) := by
    rw [amplitudePrimitive, hqpow]
    calc
      _ = p * ((2 - p) / 2 + (q - p) / q * s ^ (q - 2)) *
          (s ^ (2 : ℕ) * s ^ (p - 1)) := by ring
      _ = _ := by rw [hscale]; ring
  have hc : amplitudePrimitive p q s *
        (p * s ^ (p - 1) / (s ^ (1 - p) * ((2 - p) + (q - p) * s ^ (q - 2)))) /
        (s ^ p) ^ 2 =
      p * ((2 - p) / 2 + (q - p) / q * s ^ (q - 2)) /
        ((2 - p) + (q - p) * s ^ (q - 2)) := by
    rw [← mul_div_assoc, div_div, hnum]
    field_simp [hq, hden, (Real.rpow_pos_of_pos hs p).ne',
      (Real.rpow_pos_of_pos hs (1 - p)).ne'] <;> ring
  rw [(hasDerivAt_boundaryNonlinearity (p := p) (q := q) hs).deriv]
  simp only [neg_sub]
  rw [hc]
  unfold kPrime
  field_simp [hq, hden] <;> ring

/-- G3.1 is a derivative of the literal normalized H/F, not a formal symbol. -/
theorem sourceRatio_deriv_eq_kPrime {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    deriv (sourceRatio params) t =
      kPrime params.p params.q ((sourceAmplitude params t) ^ (params.q - 2)) := by
  rw [(sourceRatio_hasDerivAt hp ht).deriv,
    (sourceReaction_hasDerivAt hp ht).deriv, sourceReaction_eq_amplitude_power]
  change 1 - amplitudePrimitive params.p params.q (sourceAmplitude params t) *
      (params.p * (sourceAmplitude params t) ^ (params.p - 1) /
        deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t)) /
        ((sourceAmplitude params t) ^ params.p) ^ 2 = _
  exact ratio_coefficient_eq_kPrime (sourceAmplitude_branch_properties hp ht).1 hp.q_pos.ne'
    (sourceAmplitude_denominator_pos hp ht).ne'

/-- The actual compact Phi is positive at every original interior level. -/
theorem sourcePhi_compact_pos {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : 2 ≤ params.p)
    {t : ℝ} (ht : sourceLevel params < t) : 0 < sourcePhi params t := by
  rw [sourcePhi, sourceRatio_deriv_eq_kPrime hp ht]
  exact sub_pos.mpr (kPrime_compact_strict_sign hp.N_pos_real hp2 hp.q_gt_p
    (newton_parameter_bounds hp ha).2 (sourceAmplitude_denominator_pos hp ht))

/-- The literal power threshold is positive under the unchanged Newton
strict lower and upper parameter inequalities. -/
theorem sourceCrossingThreshold_pos {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : params.p < 2) :
    0 < crossingThreshold (params.N : ℝ) params.p params.q :=
  crossingThreshold_pos hp.N_pos_real hp2 hp.q_pos hp.q_gt_p
    (newton_parameter_bounds hp ha).1 (newton_parameter_bounds hp ha).2

private theorem crossing_power_and_order {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : params.p < 2)
    {t : ℝ} (ht : sourceLevel params < t) :
    ((crossingThreshold (params.N : ℝ) params.p params.q <
        (sourceAmplitude params t) ^ (params.q - 2)) ↔ sourceCrossingLevel params < t) ∧
      (((sourceAmplitude params t) ^ (params.q - 2) <
        crossingThreshold (params.N : ℝ) params.p params.q) ↔ t < sourceCrossingLevel params) := by
  have hc := sourceCrossingThreshold_pos hp ha hp2
  have hs := sourceAmplitude_branch_properties hp ht
  let z := (crossingThreshold (params.N : ℝ) params.p params.q) ^ (params.q - 2)⁻¹
  have hz : 0 < z := Real.rpow_pos_of_pos hc _
  have hpow : z ^ (params.q - 2) = crossingThreshold (params.N : ℝ) params.p params.q :=
    Real.rpow_inv_rpow hc.le (sub_pos.mpr hp.q_gt_two).ne'
  have hm := boundary_strictMonoOn_le_two hp2.le hp.q_gt_p
  have h1 := hm.lt_iff_lt (mem_Ici.mpr hz.le) (mem_Ici.mpr hs.1.le)
  have h2 := hm.lt_iff_lt (mem_Ici.mpr hs.1.le) (mem_Ici.mpr hz.le)
  rw [hs.2.1] at h1 h2
  constructor
  · rw [← hpow, Real.rpow_lt_rpow_iff hz.le hs.1.le (sub_pos.mpr hp.q_gt_two)]
    exact h1.symm
  · rw [← hpow, Real.rpow_lt_rpow_iff hs.1.le hz.le (sub_pos.mpr hp.q_gt_two)]
    exact h2.symm

/-- The actual crossing LEVEL, obtained from the original nonlinearity. -/
theorem sourceCrossingLevel_pos {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : params.p < 2) : 0 < sourceCrossingLevel params := by
  have hz : 0 < (crossingThreshold (params.N : ℝ) params.p params.q) ^ (params.q - 2)⁻¹ :=
    Real.rpow_pos_of_pos (sourceCrossingThreshold_pos hp ha hp2) _
  exact add_pos (Real.rpow_pos_of_pos hz _) (Real.rpow_pos_of_pos hz _)

/-- G3.2's single positive-sign threshold holds for the actual source Phi. -/
theorem sourcePhi_subcritical_pos_iff {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : params.p < 2)
    {t : ℝ} (ht : sourceLevel params < t) :
    0 < sourcePhi params t ↔ sourceCrossingLevel params < t := by
  rw [sourcePhi, sub_pos, sourceRatio_deriv_eq_kPrime hp ht]
  exact (kPrime_subcritical_sign_iff hp.N_pos_real hp2 hp.q_pos hp.q_gt_p
    (newton_parameter_bounds hp ha).2
    (Real.rpow_nonneg (sourceAmplitude_branch_properties hp ht).1.le _)).trans
      (crossing_power_and_order hp ha hp2 ht).1

/-- The actual Phi factors into a strictly positive coefficient and the
exact distance of the amplitude power from the source threshold. -/
theorem sourcePhi_eq_crossing_factor {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : params.p < 2)
    {t : ℝ} (ht : sourceLevel params < t) :
    sourcePhi params t =
      ((params.q - params.p) * (((params.N : ℝ) + 2) * params.q -
        2 * (params.N : ℝ) * params.p) *
        ((sourceAmplitude params t) ^ (params.q - 2) -
          crossingThreshold (params.N : ℝ) params.p params.q)) /
        (2 * (params.N : ℝ) * params.q * ((2 - params.p) +
          (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2))) := by
  have hA : (params.q - params.p) * (((params.N : ℝ) + 2) * params.q -
      2 * (params.N : ℝ) * params.p) ≠ 0 :=
    (mul_pos (sub_pos.mpr hp.q_gt_p) (sub_pos.mpr (newton_parameter_bounds hp ha).2)).ne'
  have hc : (params.q - params.p) * (((params.N : ℝ) + 2) * params.q -
      2 * (params.N : ℝ) * params.p) * crossingThreshold (params.N : ℝ) params.p params.q =
      params.q * (2 - params.p) * ((params.N : ℝ) * params.p - (params.N : ℝ) - 2) := by
    exact mul_div_cancel₀ _ hA
  rw [sourcePhi, sourceRatio_deriv_eq_kPrime hp ht,
    kPrime_sub_threshold hp.N_pos_real.ne' hp.q_pos.ne'
      (sourceAmplitude_denominator_pos hp ht).ne']
  congr 1
  rw [← hc]
  ring

/-- The negative side of the single crossing is paid from the actual
rational factor, with no positivity assumption about Y. -/
theorem sourcePhi_subcritical_neg_iff {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : params.p < 2)
    {t : ℝ} (ht : sourceLevel params < t) :
    sourcePhi params t < 0 ↔ t < sourceCrossingLevel params := by
  have hA : 0 < (params.q - params.p) * (((params.N : ℝ) + 2) * params.q -
      2 * (params.N : ℝ) * params.p) :=
    mul_pos (sub_pos.mpr hp.q_gt_p) (sub_pos.mpr (newton_parameter_bounds hp ha).2)
  have hD : 0 < 2 * (params.N : ℝ) * params.q * ((2 - params.p) +
      (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2)) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hp.N_pos_real) hp.q_pos)
      (sourceAmplitude_denominator_pos hp ht)
  rw [sourcePhi_eq_crossing_factor hp ha hp2 ht]
  have he : ((params.q - params.p) * (((params.N : ℝ) + 2) * params.q -
        2 * (params.N : ℝ) * params.p) *
        ((sourceAmplitude params t) ^ (params.q - 2) -
          crossingThreshold (params.N : ℝ) params.p params.q)) /
        (2 * (params.N : ℝ) * params.q * ((2 - params.p) +
          (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2))) < 0 ↔
      (sourceAmplitude params t) ^ (params.q - 2) <
        crossingThreshold (params.N : ℝ) params.p params.q := by
    constructor
    · intro h
      have hm := (div_lt_iff₀ hD).mp h
      simp only [zero_mul] at hm
      apply sub_neg.mp
      by_contra hn
      exact (not_lt_of_ge (mul_nonneg hA.le (le_of_not_gt hn))) hm
    · intro h
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hA (sub_neg.mpr h)) hD
  exact he.trans (crossing_power_and_order hp ha hp2 ht).2

/-- The source Phi has exactly one zero on its actual positive source ray. -/
theorem sourcePhi_subcritical_zero_iff {params : Parameters} (hp : params.IsAdmissible)
    (ha : params.alpha = 2) (hp2 : params.p < 2)
    {t : ℝ} (ht : sourceLevel params < t) :
    sourcePhi params t = 0 ↔ t = sourceCrossingLevel params := by
  constructor
  · intro hz
    apply le_antisymm
    · apply le_of_not_gt
      intro h
      have hh := (sourcePhi_subcritical_pos_iff hp ha hp2 ht).mpr h
      rw [hz] at hh
      exact lt_irrefl _ hh
    · apply le_of_not_gt
      intro h
      have hh := (sourcePhi_subcritical_neg_iff hp ha hp2 ht).mpr h
      rw [hz] at hh
      exact lt_irrefl _ hh
  · intro heq
    apply le_antisymm
    · apply le_of_not_gt
      rw [sourcePhi_subcritical_pos_iff hp ha hp2 ht, heq]
      exact lt_irrefl _
    · apply le_of_not_gt
      rw [sourcePhi_subcritical_neg_iff hp ha hp2 ht, heq]
      exact lt_irrefl _

end TfcTf000.NewtonSourceSigns
end S04
