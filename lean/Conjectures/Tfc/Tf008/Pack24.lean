import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Conjectures.Tfc.Tf008.Pack16
import Conjectures.Tfc.Tf008.Pack18
import Conjectures.Tfc.Tf008.Pack21
import Conjectures.Tfc.Tf008.Pack22
import Conjectures.Tfc.Tf008.Pack23

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Uniform strong-density separation for every original critical ground

F040 / TF027, original shape-proof Section 7. The actual legal fixed trial
with its paid original restoring coefficient is compared against EVERY
original full-real own-P ground. Its true first-order limit contradicts
the already-derived upper bound under an alleged strong-density ball limit.
Failure of uniform separation would select just such an actual sequence.
The final theorem has no state-convergence, radiality, compactness, energy
improvement, logarithmic-domain or ground-existence premise. The literal
L2 seminorm is obtained from the actual original density's paid L2 domain.
Fixed N>=1,p>1,q=2p; all p>2 / m=2/p<1 sectors are retained.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

/-- No actual critical original-ground sequence can approach the normalized
ball in density L2 as alpha tends to zero. This consumes the ACTUAL original
maximization, not just two moment conditions on artificial densities. -/
theorem original_critical_sequence_no_ball_limit {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hu : ∀ n, IsGroundState (zeroParameters N p (2 * p) (alpha n)) (u n)) :
    ¬ Tendsto (fun n => massL2 (N := N)
      (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - ballTrial N))
      atTop (𝓝 (0 : ℝ)) := by
  intro hlimit
  obtain ⟨t, _, ht, himprove⟩ := exists_strictly_improving_critical_trial hN hp
  have hpos : ∀ n, 0 < alpha n := fun n => (hu n).isAdmissible.alpha_pos
  have hright : Tendsto alpha atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall hpos⟩
  have htrial : Tendsto (fun n => (criticalTrialQuotient N p t (alpha n) - 1) / alpha n)
      atTop (𝓝 (trialRestoredCriticalForm N p t)) := by
    simpa only [Function.comp_def] using
      (criticalTrialQuotient_first_order_tendsto hN hp ht).comp hright
  have hcompare (n : ℕ) : criticalTrialQuotient N p t (alpha n) ≤
      interaction (zeroParameters N p (2 * p) (alpha n))
        (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) := by
    have hraw := (trialRoot_normalized_comparison (hu n) ht).2.2.2.2
    change interaction (zeroParameters N p (2 * p) (alpha n))
      (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (trialRoot N p t)) ≤
        interaction (zeroParameters N p (2 * p) (alpha n))
          (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) at hraw
    rw [criticalTrial_normalized_interaction_eq hN hp (hu n).isAdmissible ht] at hraw
    exact hraw
  let epsilon : ℝ := (trialRestoredCriticalForm N p t - criticalForm (ballTrial N)) / 3
  have hepsilon : 0 < epsilon := div_pos (sub_pos.mpr himprove) (by norm_num)
  have hgap : criticalForm (ballTrial N) + 2 * epsilon < trialRestoredCriticalForm N p t := by
    dsimp only [epsilon]
    linarith
  have hlower : ∀ᶠ n in atTop,
      criticalForm (ballTrial N) + 2 * epsilon < (criticalTrialQuotient N p t (alpha n) - 1) / alpha n :=
    htrial.eventually (lt_mem_nhds hgap)
  have hupper := original_ground_critical_first_order_upper_of_ball_limit hN hp ha hu hlimit
    epsilon hepsilon
  obtain ⟨n, hnlow, hnup⟩ := (hlower.and hupper).exists
  have hdiv := div_le_div_of_nonneg_right (sub_le_sub_right (hcompare n) 1) (hpos n).le
  linarith

/-- The uniform original-state quantifiers are derived from the forbidden
sequence. No selected branch or existence of a ground is assumed. -/
theorem original_critical_uniform_massL2_separation {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) :
    ∃ epsilon > 0, ∃ alpha0 > 0, ∀ (alpha : ℝ) (u : Profile N),
      0 < alpha → alpha < alpha0 → IsGroundState (zeroParameters N p (2 * p) alpha) u →
        epsilon ≤ massL2 (N := N)
          (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) alpha) u) - ballTrial N) := by
  classical
  by_contra hsep
  push_neg at hsep
  have hbad : ∀ n : ℕ, ∃ a : ℝ, ∃ v : Profile N,
      0 < a ∧ a < 1 / ((n : ℝ) + 1) ∧ IsGroundState (zeroParameters N p (2 * p) a) v ∧
        massL2 (N := N)
          (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) a) v) - ballTrial N) <
            1 / ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact hsep (1 / ((n : ℝ) + 1)) hn (1 / ((n : ℝ) + 1)) hn
  choose alpha u hpos hsmall hu hdist using hbad
  have hreciprocal : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : Tendsto alpha atTop (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)))
      hreciprocal (fun n => (hpos n).le) (fun n => (hsmall n).le)
  have hlimit : Tendsto (fun n => massL2 (N := N)
      (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - ballTrial N))
      atTop (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)))
      hreciprocal (fun n => massL2_nonneg _) (fun n => (hdist n).le)
  exact original_critical_sequence_no_ball_limit hN hp ha hu hlimit

/-- The exact library L2 seminorm, using the original critical density's
actual paid L2 membership. Projected dimensions are transported explicitly. -/
theorem original_critical_density_difference_eLpNorm_eq {N : ℕ} {p alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (zeroParameters N p (2 * p) alpha) u) :
    eLpNorm (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) alpha) u) - ballTrial N)
      2 (lebesgue N) =
      ENNReal.ofReal (Real.sqrt (massL2 (N := N)
        (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) alpha) u) - ballTrial N))) := by
  let rho : Profile N := absPow (N := N) p
    (normalizedProfile (zeroParameters N p (2 * p) alpha) u)
  have hraw := (ground_normalized_density_data hu (by rfl)).1
  have hrho : MemLp rho 2 (lebesgue N) := by exact Eq.mp (by rfl) hraw
  have hdiff := hrho.sub (ballTrial_memLp N 2)
  have hdiffR : MemLp (rho - ballTrial N) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hdiff
  have hnorm := MemLp.eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num : (0 : ℝ) < 2)) ENNReal.ofReal_ne_top hdiffR
  have hout : eLpNorm (rho - ballTrial N) 2 (lebesgue N) =
      ENNReal.ofReal ((massL2 (rho - ballTrial N)) ^ (2 : ℝ)⁻¹) := by
    simpa only [ENNReal.ofReal_ofNat, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
      Real.norm_eq_abs, Real.rpow_two, massL2] using hnorm
  change eLpNorm (rho - ballTrial N) 2 (lebesgue N) =
    ENNReal.ofReal (Real.sqrt (massL2 (rho - ballTrial N)))
  rw [hout, Real.sqrt_eq_rpow]
  simp only [one_div]

/-- The original TF027 critical conclusion: some positive epsilon and
alpha threshold work for EVERY original ground at fixed N>=1,p>1,q=2p.
This is literal strong-density L2 separation, including all m<1 sectors. -/
theorem every_original_critical_ground_uniform_density_separation {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) :
    ∃ epsilon > 0, ∃ alpha0 > 0, ∀ (alpha : ℝ) (u : Profile N),
      0 < alpha → alpha < alpha0 → IsGroundState (zeroParameters N p (2 * p) alpha) u →
        ENNReal.ofReal epsilon ≤
          eLpNorm (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) alpha) u) - ballTrial N)
            2 (lebesgue N) := by
  obtain ⟨epsilon, hepsilon, alpha0, halpha0, hsep⟩ :=
    original_critical_uniform_massL2_separation hN hp
  refine ⟨Real.sqrt epsilon, Real.sqrt_pos.mpr hepsilon, alpha0, halpha0, ?_⟩
  intro alpha u hpos hsmall hu
  rw [original_critical_density_difference_eLpNorm_eq hu]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hsep alpha u hpos hsmall hu))

end TfcTf000.AlphaZero
end S01

section S02
/-!
# Actual compact Newton profiles with equal support radii

F027 / G4b. A smooth coefficient-state map gives a uniform state Lipschitz
bound on each compact positive-radius box. Actual inverse states supply
all box bounds and the endpoint derivatives. Gronwall then gives equality
below the smaller center; the actual center inverse limit forces the center
heights to agree. This is IVP uniqueness for proved common endpoint data.
-/



open Set Filter MeasureTheory
open scoped Topology NNReal

namespace TfcTf000.NewtonCompactIVP

open TfcTf000.NewtonRepresentation TfcTf000.NewtonMonotonicity TfcTf000.NewtonCompact
open TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive TfcTf000.NewtonInverseRadius
open TfcTf000.NewtonInverseEquation TfcTf000.NewtonInverseEndpoint

private def coefficientField (params : Parameters) (y : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  (y.2.2, ((params.N : ℝ) - 1) / y.2.1 * y.2.2 ^ 2 + y.1 * y.2.2 ^ 3)

private theorem coefficientField_contDiffAt (params : Parameters)
    {y : ℝ × (ℝ × ℝ)} (hy : y.2.1 ≠ 0) :
    ContDiffAt ℝ 1 (coefficientField params) y := by
  have hr : ContDiffAt ℝ 1 (fun x : ℝ × (ℝ × ℝ) => x.2.1) y := contDiffAt_snd.fst
  have hz : ContDiffAt ℝ 1 (fun x : ℝ × (ℝ × ℝ) => x.2.2) y := contDiffAt_snd.snd
  have hc : ContDiffAt ℝ 1 (fun x : ℝ × (ℝ × ℝ) => x.1) y := contDiffAt_fst
  have hn : ContDiffAt ℝ 1 (fun _ : ℝ × (ℝ × ℝ) => (params.N : ℝ) - 1) y :=
    contDiffAt_const
  exact hz.prodMk (((hn.div hr hy).mul (hz.pow 2)).add (hc.mul (hz.pow 3)))

/-- Uniform Lipschitz regularity is in the STATE coordinates. A bounded
time coefficient is sufficient; its derivative is unused. The original
consumer below derives all bounds on an actual compact level interval. -/
theorem inverseField_lipschitzOnWith_on_box (params : Parameters)
    {eps U C : ℝ} (heps : 0 < eps) :
    ∃ K : ℝ≥0, ∀ t : ℝ, ‖sourceReaction params t‖ ≤ C →
      LipschitzOnWith K (inverseField params t)
        (Icc eps U ×ˢ Icc (-C) C) := by
  let box : Set (ℝ × (ℝ × ℝ)) := Icc (-C) C ×ˢ (Icc eps U ×ˢ Icc (-C) C)
  have hd : ContDiffOn ℝ 1 (coefficientField params) box := by
    intro y hy
    exact (coefficientField_contDiffAt params (heps.trans_le hy.2.1.1).ne').contDiffWithinAt
  have hc : Convex ℝ box := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have hk : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨K, hK⟩ := hd.exists_lipschitzOnWith (by simp) hc hk
  refine ⟨K, ?_⟩
  intro t ht
  have ht' : sourceReaction params t ∈ Icc (-C) C := by
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using ht)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hx' : (sourceReaction params t, x) ∈ box := ⟨ht', hx⟩
  have hy' : (sourceReaction params t, y) ∈ box := ⟨ht', hy⟩
  have hd : dist (sourceReaction params t, x) (sourceReaction params t, y) = dist x y := by
    change max (dist (sourceReaction params t) (sourceReaction params t)) (dist x y) = dist x y
    rw [dist_self, max_eq_right dist_nonneg]
  have h := hK.dist_le_mul _ hx' _ hy'
  rw [hd] at h
  simpa only [coefficientField, inverseField] using h

private theorem ground_inverseState_mem_box {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {b eps U C : ℝ} (hb : b < potential params u 0)
    (heps : eps ≤ inverseRadius params u theta b) (hU : w.supportRadius ≤ U)
    (hC : ∀ t ∈ Icc (compactLevel params) b, ‖inverseState params u theta t‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc (compactLevel params) b) :
    inverseState params u theta t ∈ Icc eps U ×ˢ Icc (-C) C := by
  have hb0 := (ground_compact_level_pos hu w hp2 theta).trans_le (ht.1.trans ht.2)
  have ht0 := (ground_compact_level_pos hu w hp2 theta).trans_le ht.1
  have hlo := (ground_inverseRadius_strictAntiOn hu hN ha w theta).antitoneOn
    (show t ∈ Ioc (0 : ℝ) (potential params u 0) from ⟨ht0, (ht.2.trans_lt hb).le⟩)
    (show b ∈ Ioc (0 : ℝ) (potential params u 0) from ⟨hb0, hb.le⟩) ht.2
  have hhi := (ground_inverseRadius_strictAntiOn hu hN ha w theta).antitoneOn
    (show compactLevel params ∈ Ioc (0 : ℝ) (potential params u 0) from
      ⟨ground_compact_level_pos hu w hp2 theta,
        (ground_compact_center_gt_level hu hN ha w hp2 theta).le⟩)
    (show t ∈ Ioc (0 : ℝ) (potential params u 0) from ⟨ht0, (ht.2.trans_lt hb).le⟩) ht.1
  rw [ground_inverseRadius_compact_boundary hu hN ha w hp2 theta] at hhi
  have hz : ‖(inverseState params u theta t).2‖ ≤ C :=
    (norm_snd_le (inverseState params u theta t)).trans (hC t ht)
  exact ⟨⟨heps.trans hlo, hhi.trans hU⟩,
    abs_le.mp (by simpa only [Real.norm_eq_abs] using hz)⟩

private theorem ground_inverseState_eqOn_Icc {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hR : w1.supportRadius = w2.supportRadius) {b : ℝ}
    (hb0 : compactLevel params ≤ b) (hb1 : b < potential params u1 0)
    (hb2 : b < potential params u2 0) :
    EqOn (inverseState params u1 theta1) (inverseState params u2 theta2)
      (Icc (compactLevel params) b) := by
  have hc1 := ground_inverseState_continuousOn hu1 hN ha w1 hp2 theta1 hb1
  have hc2 := ground_inverseState_continuousOn hu2 hN ha w2 hp2 theta2 hb2
  have hsl : sourceLevel params = compactLevel params := by
    simp only [sourceLevel, if_neg (not_lt_of_ge hp2)]
  have hF : ContinuousOn (sourceReaction params) (Icc (compactLevel params) b) :=
    (sourceReaction_continuousOn hu1.isAdmissible).mono
      (fun _ ht => mem_Ici.mpr (by simpa only [hsl] using ht.1))
  obtain ⟨CF, hCF⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  let C : ℝ := max (max CF C1) (max C2 1)
  have hFbound : ∀ t ∈ Icc (compactLevel params) b, ‖sourceReaction params t‖ ≤ C :=
    fun t ht => (hCF t ht).trans ((le_max_left CF C1).trans (le_max_left _ _))
  have h1bound : ∀ t ∈ Icc (compactLevel params) b, ‖inverseState params u1 theta1 t‖ ≤ C :=
    fun t ht => (hC1 t ht).trans ((le_max_right CF C1).trans (le_max_left _ _))
  have h2bound : ∀ t ∈ Icc (compactLevel params) b, ‖inverseState params u2 theta2 t‖ ≤ C :=
    fun t ht => (hC2 t ht).trans ((le_max_left C2 1).trans (le_max_right _ _))
  let eps : ℝ := min (inverseRadius params u1 theta1 b) (inverseRadius params u2 theta2 b)
  have ht0 := (ground_compact_level_pos hu1 w1 hp2 theta1).trans_le hb0
  have heps : 0 < eps := lt_min
    (ground_inverseRadius_pos hu1 w1 theta1 ht0 hb1)
    (ground_inverseRadius_pos hu2 w2 theta2 ht0 hb2)
  let U : ℝ := max w1.supportRadius w2.supportRadius
  obtain ⟨K, hK⟩ := inverseField_lipschitzOnWith_on_box params (U := U) (C := C) heps
  have hstate1 : ∀ t ∈ Icc (compactLevel params) b,
      inverseState params u1 theta1 t ∈ Icc eps U ×ˢ Icc (-C) C := fun t ht =>
    ground_inverseState_mem_box hu1 hN ha w1 hp2 theta1 hb1 (min_le_left _ _)
      (le_max_left _ _) h1bound ht
  have hstate2 : ∀ t ∈ Icc (compactLevel params) b,
      inverseState params u2 theta2 t ∈ Icc eps U ×ˢ Icc (-C) C := fun t ht =>
    ground_inverseState_mem_box hu2 hN ha w2 hp2 theta2 hb2 (min_le_right _ _)
      (le_max_right _ _) h2bound ht
  have hinit : inverseState params u1 theta1 (compactLevel params) =
      inverseState params u2 theta2 (compactLevel params) := by
    rw [ground_inverseState_compact_boundary hu1 hN ha w1 hp2 theta1,
      ground_inverseState_compact_boundary hu2 hN ha w2 hp2 theta2, hR]
  exact ODE_solution_unique_of_mem_Icc_right
    (s := fun _ => Icc eps U ×ˢ Icc (-C) C)
    (fun t ht => hK t (hFbound t ⟨ht.1, ht.2.le⟩)) hc1
    (fun t ht => ground_inverseState_hasDerivWithinAt hu1 hN ha w1 hp2 theta1 ht.1
      (ht.2.trans hb1)) (fun t ht => hstate1 t ⟨ht.1, ht.2.le⟩) hc2
    (fun t ht => ground_inverseState_hasDerivWithinAt hu2 hN ha w2 hp2 theta2 ht.1
      (ht.2.trans hb2)) (fun t ht => hstate2 t ⟨ht.1, ht.2.le⟩) hinit

/-- Equal ACTUAL support radii determine the actual inverse state on every
level strictly below both centers. All Lipschitz and box inputs are paid from
the unchanged original ground assumptions. -/
theorem ground_inverseState_eqOn_of_supportRadius_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hR : w1.supportRadius = w2.supportRadius) :
    EqOn (inverseState params u1 theta1) (inverseState params u2 theta2)
      (Ico (compactLevel params) (min (potential params u1 0) (potential params u2 0))) := by
  intro t ht
  exact ground_inverseState_eqOn_Icc hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hR ht.1
    (lt_of_lt_of_le ht.2 (min_le_left _ _)) (lt_of_lt_of_le ht.2 (min_le_right _ _))
    ⟨ht.1, le_rfl⟩

private theorem ground_center_not_lt_of_supportRadius_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hR : w1.supportRadius = w2.supportRadius)
    (hA : potential params u1 0 < potential params u2 0) : False := by
  have heq := ground_inverseState_eqOn_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2
    theta1 theta2 hR
  have hbeta := ground_compact_center_gt_level hu1 hN ha w1 hp2 theta1
  have ht0 := (ground_compact_level_pos hu1 w1 hp2 theta1).trans hbeta
  have hsame : inverseRadius params u1 theta1 =ᶠ[𝓝[<] potential params u1 0]
      inverseRadius params u2 theta2 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hbeta).filter_mono nhdsWithin_le_nhds] with t ht hbt
    apply congrArg Prod.fst (heq (x := t) _)
    exact ⟨hbt.le, by simpa only [min_eq_left hA.le] using mem_Iio.mp ht⟩
  have hz : Tendsto (inverseRadius params u2 theta2) (𝓝[<] potential params u1 0) (𝓝 0) :=
    (ground_inverseRadius_tendsto_center hu1 hN ha w1 theta1).congr' hsame
  have hv : Tendsto (inverseRadius params u2 theta2) (𝓝[<] potential params u1 0)
      (𝓝 (inverseRadius params u2 theta2 (potential params u1 0))) :=
    (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 hA).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hzero := tendsto_nhds_unique hv hz
  exact (ground_inverseRadius_pos hu2 w2 theta2 ht0 hA).ne' hzero

/-- G4b's center equality is forced by the genuine zero inverse-center
limit and the strictly positive inverse at any lower interior level. -/
theorem ground_center_eq_of_supportRadius_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hR : w1.supportRadius = w2.supportRadius) : potential params u1 0 = potential params u2 0 := by
  exact le_antisymm
    (le_of_not_gt (fun h => ground_center_not_lt_of_supportRadius_eq hu2 hu1 hN ha w2 w1
      hp2 theta2 theta1 hR.symm h))
    (le_of_not_gt (fun h => ground_center_not_lt_of_supportRadius_eq hu1 hu2 hN ha w1 w2
      hp2 theta1 theta2 hR h))

/-- The complete actual ray potentials agree for compact original grounds
with the same support radius, including the center and harmonic exterior. -/
theorem ground_rayPotential_eq_of_supportRadius_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hR : w1.supportRadius = w2.supportRadius) {r : ℝ} (hr : 0 ≤ r) :
    rayPotential params u1 theta1 r = rayPotential params u2 theta2 r := by
  have hA := ground_center_eq_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hR
  rcases eq_or_lt_of_le hr with hr0 | hr0
  · simp only [← hr0, rayPotential, zero_smul, hA]
  · by_cases hrR : r < w1.supportRadius
    · let t := rayPotential params u1 theta1 r
      have htb : compactLevel params < t :=
        ground_compact_potential_gt_level hu1 hN ha w1 hp2 theta1 hr0 hrR
      have htA : t < potential params u1 0 := ground_potential_center_gt hu1 hN ha w1 theta1 hr0
      have ht0 := (ground_compact_level_pos hu1 w1 hp2 theta1).trans htb
      have htA2 : t < potential params u2 0 := by simpa only [hA] using htA
      have heq := congrArg Prod.fst
        (ground_inverseState_eqOn_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hR
          (x := t) ⟨htb.le, by simpa only [hA, min_self] using htA⟩)
      change inverseRadius params u1 theta1 t = inverseRadius params u2 theta2 t at heq
      have hl : inverseRadius params u1 theta1 t = r :=
        ground_inverseRadius_left hu1 hN ha w1 theta1 hr
      have hr2 : inverseRadius params u2 theta2 t = r := heq.symm.trans hl
      have hv := (ground_inverseRadius_mem_and_right hu2 w2 theta2 ht0 htA2.le).2
      rw [hr2] at hv
      exact hv.symm
    · have hRr : w1.supportRadius ≤ r := le_of_not_gt hrR
      have hRr2 : w2.supportRadius ≤ r := by simpa only [hR] using hRr
      change potential params u1 (r • theta1.1) = potential params u2 (r • theta2.1)
      rw [ground_compact_exterior hu1 hN ha w1 hp2 theta1 hRr,
        ground_compact_exterior hu2 hN ha w2 hp2 theta2 hRr2, hR]

end TfcTf000.NewtonCompactIVP
end S02

section S03
/-!
# Actual original radial and level Pohozaev consumers

F027 / G2.2--G2.5 and the literal compact boundary value G3.3. The genuine
original radius/speed equations and normalized primitive pay J and Y for the
unchanged Gamma potential. The actual origin slope expansion pays the center
limit. No J/Y equation, center limit or boundary datum is assumed.
-/


open Set Filter
open scoped Topology

namespace TfcTf000.NewtonLevelPohozaev

open TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation TfcTf000.NewtonMonotonicity
open TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation
open TfcTf000.NewtonPrimitive TfcTf000.NewtonSourceSigns TfcTf000.NewtonPohozaev

def radialSpeed (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (r : ℝ) : ℝ := -deriv (rayPotential params u theta) r

def actualRadialJ (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) : ℝ → ℝ :=
  radialJ (params.N : ℝ) (rayPotential params u theta) (radialSpeed params u theta)
    (sourcePrimitive params) (sourceRatio params)

def actualInverseJ (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (t : ℝ) : ℝ :=
  actualRadialJ params u theta (inverseRadius params u theta t)

def actualInverseY (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) : ℝ → ℝ :=
  levelY (params.N : ℝ) (inverseRadius params u theta) (inverseSpeed params u theta)
    (sourcePrimitive params) (sourceRatio params)

private theorem actual_level_inputs {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    0 < t ∧ 0 < inverseRadius params u theta t ∧
      (params.p < 2 ∨ inverseRadius params u theta t < w.supportRadius) := by
  by_cases hp2 : params.p < 2
  · have ht0 : 0 < t := by simpa only [sourceLevel, if_pos hp2] using ht
    exact ⟨ht0, ground_inverseRadius_pos hu w theta ht0 htA, Or.inl hp2⟩
  · have hpc := le_of_not_gt hp2
    have htc : compactLevel params < t := by simpa only [sourceLevel, if_neg hp2] using ht
    have ht0 := (ground_compact_level_pos hu w hpc theta).trans htc
    exact ⟨ht0, ground_inverseRadius_pos hu w theta ht0 htA,
      Or.inr (ground_inverseRadius_lt_support hu hN ha w hpc theta htc htA)⟩

private theorem primitive_eq_reaction_mul_ratio {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    sourcePrimitive params t = sourceReaction params t * sourceRatio params t := by
  simp only [sourceRatio]
  field_simp [(sourceReaction_pos hp ht).ne'] <;> ring

/-- Actual original radial identity G2.3 on the genuine interior. -/
theorem ground_radialJ_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) (hi : params.p < 2 ∨ r < w.supportRadius) :
    HasDerivAt (actualRadialJ params u theta)
      ((params.N : ℝ) * r ^ ((params.N : ℝ) - 1) * (radialSpeed params u theta r) ^ 2 *
        sourcePhi params (rayPotential params u theta r)) r := by
  have ht := ground_potential_above_sourceLevel hu hN ha w theta hr hi
  have hV : HasDerivAt (rayPotential params u theta) (-radialSpeed params u theta r) r := by
    change HasDerivAt (fun t : ℝ => potential params u (t • theta.1))
      (-(-deriv (fun t : ℝ => potential params u (t • theta.1)) r)) r
    simpa only [neg_neg] using
      (solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta hr).differentiableAt.hasDerivAt
  have hw : HasDerivAt (radialSpeed params u theta)
      (sourceReaction params (rayPotential params u theta r) -
        ((params.N : ℝ) - 1) * radialSpeed params u theta r / r) r := by
    apply (ground_hasDerivAt_deriv_reaction hu hN ha w theta hr hi).neg.congr_deriv
    change -(-((params.N : ℝ) - 1) / r *
        deriv (fun t : ℝ => potential params u (t • theta.1)) r -
        sourceReaction params (potential params u (r • theta.1))) =
      sourceReaction params (potential params u (r • theta.1)) -
        ((params.N : ℝ) - 1) * (-deriv (fun t : ℝ => potential params u (t • theta.1)) r) / r
    ring
  exact radialJ_hasDerivAt hu.isAdmissible.N_pos_real.ne' hr hV hw
    (sourcePrimitive_hasDerivAt hu.isAdmissible ht)
    ((sourceRatio_hasDerivAt hu.isAdmissible ht).differentiableAt.hasDerivAt)
    (primitive_eq_reaction_mul_ratio hu.isAdmissible ht)

/-- The actual level quotient is exactly G2.2; its denominator is the actual
positive original integrated mass, by the frozen inverse-mass theorem. -/
theorem ground_inverseJ_div_mass {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    actualInverseJ params u theta t / inverseMass params u theta t =
      actualInverseY params u theta t := by
  have hi := actual_level_inputs hu hN ha w theta ht htA
  have hw := ground_inverseSpeed_pos hu hN ha w theta hi.1 htA
  have heq := (ground_inverseRadius_mem_and_right hu w theta hi.1 htA.le).2
  have h := radialJ_quotient (N := (params.N : ℝ))
    (V := rayPotential params u theta) (w := radialSpeed params u theta)
    (H := sourcePrimitive params) (K := sourceRatio params) hi.2.1 hw.ne'
  rw [heq] at h
  exact h

/-- Multiply the genuine quotient by its positive actual mass. -/
theorem ground_inverseJ_eq_mass_mul_Y {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    actualInverseJ params u theta t =
      inverseMass params u theta t * actualInverseY params u theta t := by
  have hi := actual_level_inputs hu hN ha w theta ht htA
  have hm := ground_inverseMass_pos hu hN ha w theta hi.1 htA
  have h := (div_eq_iff hm.ne').mp (ground_inverseJ_div_mass hu hN ha w theta ht htA)
  simpa only [mul_comm] using h

/-- The actual level J satisfies J'=-N*mu*Phi. -/
theorem ground_inverseJ_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    HasDerivAt (actualInverseJ params u theta)
      (-(params.N : ℝ) * inverseMass params u theta t * sourcePhi params t) t := by
  have hi := actual_level_inputs hu hN ha w theta ht htA
  have hw := ground_inverseSpeed_pos hu hN ha w theta hi.1 htA
  have h := (ground_radialJ_hasDerivAt hu hN ha w theta hi.2.1 hi.2.2).comp t
    (ground_inverseRadius_hasDerivAt hu hN ha w theta hi.1 htA)
  apply h.congr_deriv
  rw [(ground_inverseRadius_mem_and_right hu w theta hi.1 htA.le).2]
  change ((params.N : ℝ) * (inverseRadius params u theta t) ^ ((params.N : ℝ) - 1) *
      (inverseSpeed params u theta t) ^ 2 * sourcePhi params t) *
      (-1 / inverseSpeed params u theta t) = _
  simp only [inverseMass]
  field_simp [hw.ne'] <;> ring

/-- Actual level identity G2.4 uses the genuine radius/speed equations and
the proved normalized H'=F and literal K=H/F derivative. -/
theorem ground_inverseY_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    HasDerivAt (actualInverseY params u theta)
      (-(params.N : ℝ) * sourcePhi params t + sourceReaction params t /
        (inverseSpeed params u theta t) ^ 2 * actualInverseY params u theta t) t := by
  have hi := actual_level_inputs hu hN ha w theta ht htA
  exact levelY_hasDerivAt hu.isAdmissible.N_pos_real.ne' hi.2.1.ne'
    (ground_inverseSpeed_pos hu hN ha w theta hi.1 htA).ne'
    (ground_inverseRadius_hasDerivAt hu hN ha w theta hi.1 htA)
    (ground_inverseSpeed_hasDerivAt hu hN ha w theta ht htA)
    (sourcePrimitive_hasDerivAt hu.isAdmissible ht)
    ((sourceRatio_hasDerivAt hu.isAdmissible ht).differentiableAt.hasDerivAt)
    (primitive_eq_reaction_mul_ratio hu.isAdmissible ht)

private theorem inverseRadius_tendsto_center_right {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (inverseRadius params u theta) (𝓝[<] potential params u 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨ground_inverseRadius_tendsto_center hu hN ha w theta, ?_⟩
  have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht ht0
  exact ground_inverseRadius_pos hu w theta ht0 (mem_Iio.mp ht)

/-- The actual inverse speed has its source-derived center coefficient.
The original density limit and radius inverse limit are paid dependencies. -/
theorem ground_inverseSpeed_div_radius_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => inverseSpeed params u theta t / inverseRadius params u theta t)
      (𝓝[<] potential params u 0)
      (𝓝 (sourceReaction params (potential params u 0) / (params.N : ℝ))) := by
  have h := (ground_deriv_div_tendsto_center_reaction hu hN ha w theta).neg.comp
    (inverseRadius_tendsto_center_right hu hN ha w theta)
  change Tendsto (fun t : ℝ => -deriv (fun r : ℝ => potential params u (r • theta.1))
      (inverseRadius params u theta t) / inverseRadius params u theta t)
    (𝓝[<] potential params u 0)
    (𝓝 (sourceReaction params (potential params u 0) / (params.N : ℝ)))
  simpa only [Function.comp_def, neg_div, neg_neg] using h

/-- Genuine speed tends to zero as the level tends to the actual center. -/
theorem ground_inverseSpeed_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (inverseSpeed params u theta) (𝓝[<] potential params u 0) (𝓝 0) := by
  have h := (ground_inverseSpeed_div_radius_tendsto_center hu hN ha w theta).mul
    (ground_inverseRadius_tendsto_center hu hN ha w theta)
  simp only [mul_zero] at h
  apply h.congr'
  have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht ht0
  exact div_mul_cancel₀ _ (ground_inverseRadius_pos hu w theta ht0 (mem_Iio.mp ht)).ne'

/-- Exact source center limit G2.5. The totalized value Y(A) is not used;
only the physical one-sided limit from actual interior levels is asserted. -/
theorem ground_inverseY_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (actualInverseY params u theta) (𝓝[<] potential params u 0) (𝓝 0) := by
  have hA := ground_center_above_sourceLevel hu hN ha w theta
  have hF := sourceReaction_pos hu.isAdmissible hA
  have hc := div_pos hF hu.isAdmissible.N_pos_real
  have hrw : Tendsto (fun t : ℝ => inverseRadius params u theta t / inverseSpeed params u theta t)
      (𝓝[<] potential params u 0)
      (𝓝 ((params.N : ℝ) / sourceReaction params (potential params u 0))) := by
    simpa only [inv_div] using
      (ground_inverseSpeed_div_radius_tendsto_center hu hN ha w theta).inv₀ hc.ne'
  have hH : Tendsto (sourcePrimitive params) (𝓝[<] potential params u 0)
      (𝓝 (sourcePrimitive params (potential params u 0))) :=
    (sourcePrimitive_hasDerivAt hu.isAdmissible hA).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hK : Tendsto (sourceRatio params) (𝓝[<] potential params u 0)
      (𝓝 (sourceRatio params (potential params u 0))) :=
    (sourceRatio_hasDerivAt hu.isAdmissible hA).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hfirst := ((ground_inverseRadius_tendsto_center hu hN ha w theta).mul
    (ground_inverseSpeed_tendsto_center hu hN ha w theta)).div_const 2
  simp only [zero_mul, zero_div] at hfirst
  have h := (hfirst.add (hrw.mul hH)).sub (hK.const_mul (params.N : ℝ))
  have he : (0 : ℝ) + (params.N : ℝ) / sourceReaction params (potential params u 0) *
      sourcePrimitive params (potential params u 0) -
      (params.N : ℝ) * sourceRatio params (potential params u 0) = 0 := by
    simp only [sourceRatio, div_eq_mul_inv]
    ring
  rw [he] at h
  apply h.congr'
  exact Eventually.of_forall (fun t => by
    simp only [actualInverseY, levelY, div_eq_mul_inv]
    ring)

/-- Actual compact boundary G3.3, with the literal support radius and flux,
independent of that radius. No supplied boundary data are accepted. -/
theorem ground_inverseY_compact_boundary {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    actualInverseY params u theta (sourceLevel params) =
      ((params.N : ℝ) - 2) * sourceLevel params / 2 := by
  have he : sourceLevel params = compactLevel params := by
    simp only [sourceLevel, if_neg (not_lt_of_ge hp2)]
  have hR := (ground_compact_boundary hu w hp2 theta).1
  have hw : inverseSpeed params u theta (compactLevel params) =
      ((params.N : ℝ) - 2) * compactLevel params / w.supportRadius := by
    change -deriv (fun r : ℝ => potential params u (r • theta.1))
      (inverseRadius params u theta (compactLevel params)) = _
    rw [ground_inverseRadius_compact_boundary hu hN ha w hp2 theta]
    rw [ground_compact_boundary_flux hu hN ha w hp2 theta]
    ring
  rw [he]
  exact compact_boundary_levelY hR.ne'
    (ground_inverseRadius_compact_boundary hu hN ha w hp2 theta) hw
    (by simpa only [he] using sourcePrimitive_at_sourceLevel hu.isAdmissible)
    (by simpa only [he] using sourceRatio_at_sourceLevel hu.isAdmissible)

/-- At the physical center the actual radial J is zero. -/
theorem ground_radialJ_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (theta : UnitSphere params.N) :
    actualRadialJ params u theta 0 = 0 := by
  have hn1 : (0 : ℝ) < (params.N : ℝ) - 1 := by
    have hn : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
    linarith
  simp only [actualRadialJ, radialJ, Real.zero_rpow hu.isAdmissible.N_pos_real.ne',
    Real.zero_rpow hn1.ne', zero_mul, mul_zero, sub_zero]

end TfcTf000.NewtonLevelPohozaev
end S03

section S04
/-!
# Actual subcritical inputs for G4a and G4c

The fixed branch derivative pays the reaction power bound. The literal
Newton formula and actual total mass pay G4.1, and the actual first tail
and source asymptotics pay the density power coefficient. No Volterra
identity, density tail or asymptotic derivative is a source premise.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonSubcriticalTailInputs

open TfcTf000.BoundaryScalar TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal
open TfcTf000.NewtonDifferentiation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonInverseRadius TfcTf000.NewtonTail

/-- The strict original source range pays both the prescribed-tail
contraction exponent and the stronger second-tail coefficient exponent. -/
theorem sourceDensityExponent_subcritical_bounds {params : Parameters}
    (hp : params.IsAdmissible) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (hp2 : params.p < 2) :
    1 < sourceDensityExponent params ∧
      (params.N : ℝ) + 2 < ((params.N : ℝ) - 2) * sourceDensityExponent params := by
  have ha0 : 0 < 2 - params.p := sub_pos.mpr hp2
  have hk : 1 < sourceDensityExponent params := by
    unfold sourceDensityExponent
    apply (lt_div_iff₀ ha0).mpr
    linarith [hp.p_gt_one]
  have hl := (div_lt_iff₀ hp.N_pos_real).mp hp.2.2.2.1
  rw [ha] at hl
  refine ⟨hk, ?_⟩
  unfold sourceDensityExponent
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ ha0).mpr
  nlinarith

private theorem densityExponent_gt_one {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : 1 < sourceDensityExponent params := by
  unfold sourceDensityExponent
  apply (lt_div_iff₀ (sub_pos.mpr hp2)).mpr
  linarith [hp.p_gt_one]

/-- The actual reaction satisfies the original derivative bound globally
above zero, with the explicit constant k=p/(2-p). -/
theorem sourceReaction_deriv_power_bounds {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {t : ℝ} (ht : 0 < t) :
    0 < deriv (sourceReaction params) t ∧
      deriv (sourceReaction params) t ≤ sourceDensityExponent params * t ^ (sourceDensityExponent params - 1) := by
  have hsl : sourceLevel params < t := by simpa only [sourceLevel, if_pos hp2] using ht
  have hs := sourceAmplitude_branch_properties hp hsl
  have ha0 : 0 < 2 - params.p := sub_pos.mpr hp2
  have hx : 0 ≤ (sourceAmplitude params t) ^ (params.q - 2) := Real.rpow_nonneg hs.1.le _
  have hfac : 0 < (2 - params.p) + (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2) := add_pos_of_pos_of_nonneg ha0 (mul_nonneg (sub_pos.mpr hp.q_gt_p).le hx)
  have hpow : (sourceAmplitude params t) ^ (1 - params.p) *
      (sourceAmplitude params t) ^ (2 * params.p - 2) = (sourceAmplitude params t) ^ (params.p - 1) := by
    rw [← Real.rpow_add hs.1]
    congr 1
    ring
  have hd : deriv (sourceReaction params) t =
      params.p * (sourceAmplitude params t) ^ (2 * params.p - 2) /
        ((2 - params.p) + (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2)) := by
    rw [(sourceReaction_hasDerivAt hp hsl).deriv,
      (hasDerivAt_boundaryNonlinearity hs.1).deriv,
      show -(params.p - 2) = 2 - params.p by ring]
    apply (div_eq_div_iff (mul_ne_zero (Real.rpow_pos_of_pos hs.1 _).ne' hfac.ne') hfac.ne').mpr
    rw [← hpow]
    ring
  have hDpos : 0 < deriv (sourceReaction params) t := by
    rw [hd]
    exact div_pos (mul_pos hp.p_pos (Real.rpow_pos_of_pos hs.1 _)) hfac
  refine ⟨hDpos, ?_⟩
  have hfacge : 2 - params.p ≤ (2 - params.p) + (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2) :=
    le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr hp.q_gt_p).le hx)
  have hnum : 0 ≤ params.p * (sourceAmplitude params t) ^ (2 * params.p - 2) :=
    mul_nonneg hp.p_pos.le (Real.rpow_nonneg hs.1.le _)
  have hu : (sourceAmplitude params t) ^ (2 - params.p) ≤ t := by
    calc
      _ ≤ (sourceAmplitude params t) ^ (2 - params.p) + (sourceAmplitude params t) ^ (params.q - params.p) :=
        le_add_of_nonneg_right (Real.rpow_nonneg hs.1.le _)
      _ = t := hs.2.1
  have he : (2 - params.p) * (sourceDensityExponent params - 1) = 2 * params.p - 2 := by
    unfold sourceDensityExponent
    field_simp [ha0.ne'] <;> ring
  have hpw : (sourceAmplitude params t) ^ (2 * params.p - 2) =
      ((sourceAmplitude params t) ^ (2 - params.p)) ^ (sourceDensityExponent params - 1) := by
    rw [← Real.rpow_mul hs.1.le, he]
  have hbound : (sourceAmplitude params t) ^ (2 * params.p - 2) ≤ t ^ (sourceDensityExponent params - 1) := by
    rw [hpw]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hs.1.le _) hu (sub_pos.mpr (densityExponent_gt_one hp hp2)).le
  have hk : 0 ≤ sourceDensityExponent params := (zero_lt_one.trans (densityExponent_gt_one hp hp2)).le
  calc
    _ = params.p * (sourceAmplitude params t) ^ (2 * params.p - 2) /
        ((2 - params.p) + (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2)) := hd
    _ ≤ params.p * (sourceAmplitude params t) ^ (2 * params.p - 2) / (2 - params.p) :=
      div_le_div_of_nonneg_left hnum ha0 hfacge
    _ = sourceDensityExponent params * (sourceAmplitude params t) ^ (2 * params.p - 2) := by
      unfold sourceDensityExponent
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound hk

/-- The ordinary mean-value estimate needed by G4a is paid on each
actual positive range. Zero-endpoint differentiability is unnecessary. -/
theorem sourceReaction_norm_sub_le_power {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (haC : a ≤ C) (hbC : b ≤ C) :
    ‖sourceReaction params a - sourceReaction params b‖ ≤
      (sourceDensityExponent params * C ^ (sourceDensityExponent params - 1)) * ‖a - b‖ := by
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s := Ioc (0 : ℝ) C)
    (fun x hx => (sourceReaction_contDiffAt hp (by simpa only [sourceLevel, if_pos hp2] using hx.1)).differentiableAt (by simp))
    ?_ (convex_Ioc _ _) ⟨hb, hbC⟩ ⟨ha, haC⟩
  intro x hx
  have h := sourceReaction_deriv_power_bounds hp hp2 hx.1
  rw [Real.norm_of_nonneg h.1.le]
  exact h.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx.1.le hx.2 (sub_pos.mpr (densityExponent_gt_one hp hp2)).le)
    (zero_lt_one.trans (densityExponent_gt_one hp hp2)).le)

private theorem actual_potential_tendsto_zero_right {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) :
    Tendsto (rayPotential params u theta) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨ground_ray_tendsto_zero hu w theta,
    Eventually.of_forall (fun r => hu.isSolution.potential_pos hu.isAdmissible (r • theta.1))⟩

/-- The literal original density has the exact G4c leading power
coefficient ell^k, derived from the actual first Newton tail. -/
theorem ground_sourceReaction_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params) *
      sourceReaction params (rayPotential params u theta r)) atTop
      (𝓝 ((tailCoefficient params u) ^ sourceDensityExponent params)) := by
  have hF := (sourceReaction_scaled_tendsto_zero hu.isAdmissible hp2).comp
    (actual_potential_tendsto_zero_right hu w theta)
  have hV : Tendsto (fun r : ℝ => (r ^ ((params.N : ℝ) - 2) * rayPotential params u theta r) ^ sourceDensityExponent params)
      atTop (𝓝 ((tailCoefficient params u) ^ sourceDensityExponent params)) :=
    (solution_potential_scaled_tendsto hu.isSolution hu.isAdmissible hN ha w theta).rpow_const
      (Or.inl (solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN).ne')
  have h := hF.mul hV
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hv : 0 < rayPotential params u theta r := hu.isSolution.potential_pos hu.isAdmissible _
  dsimp only [Function.comp_def]
  rw [Real.mul_rpow (Real.rpow_nonneg hr.le _) hv.le, ← Real.rpow_mul hr.le]
  field_simp [(Real.rpow_pos_of_pos hv (sourceDensityExponent params)).ne'] <;> ring

private theorem ground_source_tail_inputs {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    IntegrableOn (fun s : ℝ => s ^ ((params.N : ℝ) - 1) * sourceReaction params (rayPotential params u theta s)) (Ioi (0 : ℝ)) ∧
      IntegrableOn (fun s : ℝ => s * sourceReaction params (rayPotential params u theta s)) (Ioi (0 : ℝ)) ∧
      (∫ s in Ioi (0 : ℝ), s ^ ((params.N : ℝ) - 1) * sourceReaction params (rayPotential params u theta s)) =
        ((params.N : ℝ) - 2) * tailCoefficient params u := by
  have hmass := solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w
  have htail := solution_radialTail_integrable hu.isSolution hu.isAdmissible hN w
  have heq : EqOn (fun s : ℝ => |w.radial s| ^ params.p)
      (fun s : ℝ => sourceReaction params (rayPotential params u theta s)) (Ioi (0 : ℝ)) := by
    intro s hs
    exact ground_density_eq_reaction hu w theta hs (Or.inl hp2)
  have heqm : EqOn (fun s : ℝ => s ^ ((params.N : ℝ) - 1) * (|w.radial s| ^ params.p))
      (fun s : ℝ => s ^ ((params.N : ℝ) - 1) * sourceReaction params (rayPotential params u theta s)) (Ioi (0 : ℝ)) :=
    fun s hs => congrArg (fun y : ℝ => s ^ ((params.N : ℝ) - 1) * y) (heq hs)
  have heqt : EqOn (fun s : ℝ => s * (|w.radial s| ^ params.p))
      (fun s : ℝ => s * sourceReaction params (rayPotential params u theta s)) (Ioi (0 : ℝ)) :=
    fun s hs => congrArg (fun y : ℝ => s * y) (heq hs)
  refine ⟨hmass.congr_fun heqm measurableSet_Ioi, htail.congr_fun heqt measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi (fun s hs => heqm hs),
    solution_radial_totalMass_eq hu.isSolution hu.isAdmissible hN w, tailCoefficient]
  have hm : (params.N : ℝ) - 2 ≠ 0 := (sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))).ne'
  have hw := (angularFactor_pos hN).ne'
  field_simp [hm, hw] <;> ring

/-- The exact original G4.1 Volterra formula with the actual mass coefficient
and literal reaction. Its kernel integral is proved integrable; no presumed
Volterra equation or finite-density tail is inserted in the consumer. -/
theorem ground_subcritical_volterra {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ =>
      (r ^ (2 - (params.N : ℝ)) * s ^ ((params.N : ℝ) - 1) - s) *
        sourceReaction params (rayPotential params u theta s)) (Ioi r) ∧
      rayPotential params u theta r = tailCoefficient params u * r ^ (2 - (params.N : ℝ)) -
        (∫ s in Ioi r, (r ^ (2 - (params.N : ℝ)) * s ^ ((params.N : ℝ) - 1) - s) *
          sourceReaction params (rayPotential params u theta s)) / ((params.N : ℝ) - 2) := by
  let rho : ℝ → ℝ := fun s => sourceReaction params (rayPotential params u theta s)
  have hi := ground_source_tail_inputs hu hN ha w hp2 theta
  have hsub : Ioi r ⊆ Ioi (0 : ℝ) := fun _ hs => hr.trans hs
  have hM0 : IntegrableOn (fun s : ℝ => s ^ ((params.N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)) := hi.1
  have htotal : (∫ s in Ioi (0 : ℝ), s ^ ((params.N : ℝ) - 1) * rho s) =
      ((params.N : ℝ) - 2) * tailCoefficient params u := hi.2.2
  have hM : IntegrableOn (fun s : ℝ => s ^ ((params.N : ℝ) - 1) * rho s) (Ioi r) := hM0.mono_set hsub
  have hT : IntegrableOn (fun s : ℝ => s * rho s) (Ioi r) := hi.2.1.mono_set hsub
  have hK : IntegrableOn (fun s : ℝ => (r ^ (2 - (params.N : ℝ)) * s ^ ((params.N : ℝ) - 1) - s) * rho s) (Ioi r) :=
    IntegrableOn.congr_fun ((hM.const_mul (r ^ (2 - (params.N : ℝ)))).sub hT)
      (fun _ _ => by dsimp; ring) measurableSet_Ioi
  refine ⟨hK, ?_⟩
  have hraw : ∀ s > 0, |w.radial s| ^ params.p = rho s :=
    fun s hs => ground_density_eq_reaction hu w theta hs (Or.inl hp2)
  have hmass : radialMass params.N (fun s => |w.radial s| ^ params.p) r = radialMass params.N rho r := by
    apply intervalIntegral.integral_congr_Ioo_of_le hr.le
    intro s hs
    exact congrArg (fun y : ℝ => s ^ ((params.N : ℝ) - 1) * y) (hraw s hs.1)
  have htail : radialTail (fun s => |w.radial s| ^ params.p) r = radialTail rho r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    exact congrArg (fun y : ℝ => s * y) (hraw s (hr.trans hs))
  have hx : r • theta.1 ≠ 0 := norm_pos_iff.mp (by rw [norm_positive_smul_sphere theta hr]; exact hr)
  have hV : rayPotential params u theta r =
      (r ^ (2 - (params.N : ℝ)) * radialMass params.N rho r + radialTail rho r) / ((params.N : ℝ) - 2) := by
    change potential params u (r • theta.1) = _
    rw [solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx,
      norm_positive_smul_sphere theta hr, radialPotential, hmass, htail]
  have hrest : (∫ s in Ioi r, s ^ ((params.N : ℝ) - 1) * rho s) =
      ((params.N : ℝ) - 2) * tailCoefficient params u - radialMass params.N rho r := by
    have h := setIntegral_sdiff measurableSet_Ioc hM0
      (show Ioc (0 : ℝ) r ⊆ Ioi (0 : ℝ) from fun _ hs => hs.1)
    rw [Ioi_sdiff_Ioc, max_eq_right hr.le, htotal] at h
    simpa only [radialMass, intervalIntegral.integral_of_le hr.le] using h
  have hkernel : (∫ s in Ioi r, (r ^ (2 - (params.N : ℝ)) * s ^ ((params.N : ℝ) - 1) - s) * rho s) =
      r ^ (2 - (params.N : ℝ)) * (((params.N : ℝ) - 2) * tailCoefficient params u - radialMass params.N rho r) - radialTail rho r := by
    calc
      _ = ∫ s in Ioi r, r ^ (2 - (params.N : ℝ)) * (s ^ ((params.N : ℝ) - 1) * rho s) - s * rho s := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        ring
      _ = r ^ (2 - (params.N : ℝ)) * (∫ s in Ioi r, s ^ ((params.N : ℝ) - 1) * rho s) - radialTail rho r := by
        rw [integral_sub (hM.const_mul _) hT, integral_const_mul]
        rfl
      _ = _ := by rw [hrest]
  change rayPotential params u theta r = tailCoefficient params u * r ^ (2 - (params.N : ℝ)) -
    (∫ s in Ioi r, (r ^ (2 - (params.N : ℝ)) * s ^ ((params.N : ℝ) - 1) - s) * rho s) / ((params.N : ℝ) - 2)
  rw [hV, hkernel]
  have hm : (params.N : ℝ) - 2 ≠ 0 := (sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))).ne'
  field_simp [hm] <;> ring

end TfcTf000.NewtonSubcriticalTailInputs
end S04
