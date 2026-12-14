import Conjectures.Tfc.Tf010.NearNewtonGroundMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.Pgt2NearNewtonSharpMoments

open TfcTf000.AlphaZero TfcTf000.NearNewtonParameters TfcTf000.NearNewtonInteraction
open TfcTf000.NearNewtonSharpConstant TfcTf000.NearNewtonGroundMoments

private theorem pgt2_parameter_lower {N : ℕ} {p : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p) :
    1 + 2 / (N : ℝ) < p := by
  have hNreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  have hRatio : 2 / (N : ℝ) < 1 :=
    (div_lt_iff₀ hNpos).2 (by linarith)
  linarith

private theorem sharpConstant_le_of_normalized_le
    {N : ℕ} {p q alpha beta d : ℝ}
    (hAlpha : (nearParameters N p q alpha).IsAdmissible)
    (hBeta : (nearParameters N p q beta).IsAdmissible)
    (hCompare : ∀ u ∈ normalizedClass N q,
      interaction (nearParameters N p q alpha) u ≤
        interaction (nearParameters N p q beta) u + d) :
    sharpConstant N p q alpha ≤ sharpConstant N p q beta + d := by
  have hNOne : 1 ≤ N := hAlpha.1
  have hQTwo : (2 : ℝ) < q := hAlpha.q_gt_two
  have hQPos : 0 < q := by linarith
  have hClass : (normalizedClass N q).Nonempty :=
    TfcTf000.NearNewtonSharpConstant.normalizedClass_nonempty hNOne hQPos
  have hBoundResult : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ normalizedClass N q,
      |interaction (nearParameters N p q beta) u| ≤ B :=
    TfcTf000.NearNewtonSharpConstant.normalized_interactions_bounded hBeta
  obtain ⟨B, hB, hBound⟩ := hBoundResult
  have hBounded : BddAbove (normalizedInteractionValues N p q beta) := by
    change BddAbove ((fun u : Profile N =>
      interaction (nearParameters N p q beta) u) '' normalizedClass N q)
    refine ⟨B, ?_⟩
    rintro z ⟨u, hu, rfl⟩
    exact (le_abs_self _).trans (hBound u hu)
  have hValues : (normalizedInteractionValues N p q alpha).Nonempty := by
    obtain ⟨u, hu⟩ := hClass
    exact ⟨interaction (nearParameters N p q alpha) u, u, hu, rfl⟩
  change sSup (normalizedInteractionValues N p q alpha) ≤ sharpConstant N p q beta + d
  apply csSup_le hValues
  rintro z ⟨u, hu, rfl⟩
  have hImage : interaction (nearParameters N p q beta) u ∈
      normalizedInteractionValues N p q beta := ⟨u, hu, rfl⟩
  have hBetaLe : interaction (nearParameters N p q beta) u ≤
      sharpConstant N p q beta := le_csSup hBounded hImage
  have hComp : interaction (nearParameters N p q alpha) u ≤
      interaction (nearParameters N p q beta) u + d := hCompare u hu
  linarith

theorem normalized_interaction_lipschitz_window {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon L : ℝ, 0 < epsilon ∧ 0 ≤ L ∧
      (∀ alpha : ℝ, |alpha - 2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible) ∧
      ∀ alpha beta : ℝ, |alpha - 2| < epsilon → |beta - 2| < epsilon →
      ∀ u : Profile N, AdmissibleFunction (nearParameters N p q 2) u →
      massL2 u = 1 → localLq q u = 1 →
      |interaction (nearParameters N p q alpha) u -
          interaction (nearParameters N p q beta) u| ≤ L * |alpha - beta| := by
  have hpLower : 1 + 2 / (N : ℝ) < p := pgt2_parameter_lower hN hp
  have hWindowResult : ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ alpha : ℝ, |alpha - 2| < epsilon0 →
        (nearParameters N p q alpha).IsAdmissible :=
    TfcTf000.NearNewtonParameters.exists_admissible_window hN hpLower hq
  obtain ⟨epsilon0, hEpsilon0, hWindow⟩ := hWindowResult
  let a : ℝ := 2 - epsilon0 / 2
  let b : ℝ := 2 + epsilon0 / 2
  let c : ℝ := 2 - epsilon0 / 4
  let e : ℝ := 2 + epsilon0 / 4
  have hpa : (nearParameters N p q a).IsAdmissible := hWindow a (by
    rw [abs_lt]
    dsimp only [a]
    constructor <;> linarith)
  have hpb : (nearParameters N p q b).IsAdmissible := hWindow b (by
    rw [abs_lt]
    dsimp only [b]
    constructor <;> linarith)
  have hac : a < c := by dsimp only [a, c]; linarith
  have hce : c ≤ e := by dsimp only [c, e]; linarith
  have heb : e < b := by dsimp only [e, b]; linarith
  have hLipResult : ∃ L : ℝ, 0 ≤ L ∧
      ∀ alpha ∈ Icc c e, ∀ beta ∈ Icc c e,
        ∀ u : Profile N, AdmissibleFunction (nearParameters N p q a) u →
          massL2 u = 1 → localLq q u = 1 →
          |interaction (nearParameters N p q alpha) u -
            interaction (nearParameters N p q beta) u| ≤ L * |alpha - beta| :=
    TfcTf000.NearNewtonInteraction.normalized_interaction_parameter_lipschitz
      hpa hpb hac hce heb
  obtain ⟨L, hL, hLip⟩ := hLipResult
  refine ⟨epsilon0 / 4, L, by linarith, hL, ?_, ?_⟩
  · intro alpha hAlpha
    exact hWindow alpha (lt_of_lt_of_le hAlpha (by linarith))
  · intro alpha beta hAlpha hBeta u hu hA hB
    have hAlphaPair : -(epsilon0 / 4) < alpha - 2 ∧
        alpha - 2 < epsilon0 / 4 := abs_lt.mp hAlpha
    have hBetaPair : -(epsilon0 / 4) < beta - 2 ∧
        beta - 2 < epsilon0 / 4 := abs_lt.mp hBeta
    have hAlphaIcc : alpha ∈ Icc c e := by
      constructor <;> dsimp only [c, e] <;> linarith [hAlphaPair.1, hAlphaPair.2]
    have hBetaIcc : beta ∈ Icc c e := by
      constructor <;> dsimp only [c, e] <;> linarith [hBetaPair.1, hBetaPair.2]
    have hNormalizedTransfer : AdmissibleFunction (nearParameters N p q a) u := hu
    exact hLip alpha hAlphaIcc beta hBetaIcc u hNormalizedTransfer hA hB

theorem sharpConstant_lipschitz_window {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon L : ℝ, 0 < epsilon ∧ 0 ≤ L ∧
      (∀ alpha : ℝ, |alpha - 2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible) ∧
      ∀ alpha beta : ℝ, |alpha - 2| < epsilon → |beta - 2| < epsilon →
        |sharpConstant N p q alpha - sharpConstant N p q beta| ≤ L * |alpha - beta| := by
  have hResult : ∃ epsilon L : ℝ, 0 < epsilon ∧ 0 ≤ L ∧
      (∀ alpha : ℝ, |alpha - 2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible) ∧
      ∀ alpha beta : ℝ, |alpha - 2| < epsilon → |beta - 2| < epsilon →
        ∀ u : Profile N, AdmissibleFunction (nearParameters N p q 2) u →
          massL2 u = 1 → localLq q u = 1 →
          |interaction (nearParameters N p q alpha) u -
            interaction (nearParameters N p q beta) u| ≤ L * |alpha - beta| :=
    normalized_interaction_lipschitz_window hN hp hq
  obtain ⟨epsilon, L, hEpsilon, hL, hAdm, hLip⟩ := hResult
  refine ⟨epsilon, L, hEpsilon, hL, hAdm, ?_⟩
  intro alpha beta hAlpha hBeta
  have hAB : sharpConstant N p q alpha ≤
      sharpConstant N p q beta + L * |alpha - beta| := by
    apply sharpConstant_le_of_normalized_le (hAdm alpha hAlpha) (hAdm beta hBeta)
    intro u hu
    have hUnit : AdmissibleFunction (nearParameters N p q 2) u ∧
        massL2 u = 1 ∧ localLq q u = 1 :=
      ⟨⟨hu.1, hu.2.1⟩, hu.2.2.1, hu.2.2.2⟩
    have hBound : |interaction (nearParameters N p q alpha) u -
        interaction (nearParameters N p q beta) u| ≤ L * |alpha - beta| :=
      hLip alpha beta hAlpha hBeta u hUnit.1 hUnit.2.1 hUnit.2.2
    linarith [(abs_le.mp hBound).2]
  have hBA : sharpConstant N p q beta ≤
      sharpConstant N p q alpha + L * |alpha - beta| := by
    apply sharpConstant_le_of_normalized_le (hAdm beta hBeta) (hAdm alpha hAlpha)
    intro u hu
    have hUnit : AdmissibleFunction (nearParameters N p q 2) u ∧
        massL2 u = 1 ∧ localLq q u = 1 :=
      ⟨⟨hu.1, hu.2.1⟩, hu.2.2.1, hu.2.2.2⟩
    have hBound : |interaction (nearParameters N p q beta) u -
        interaction (nearParameters N p q alpha) u| ≤ L * |beta - alpha| :=
      hLip beta alpha hBeta hAlpha u hUnit.1 hUnit.2.1 hUnit.2.2
    have hBound' : |interaction (nearParameters N p q beta) u -
        interaction (nearParameters N p q alpha) u| ≤ L * |alpha - beta| := by
      simpa only [abs_sub_comm] using hBound
    linarith [(abs_le.mp hBound').2]
  apply abs_le.mpr
  constructor <;> linarith

theorem sharpConstant_continuousAt_two {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ContinuousAt (fun alpha : ℝ => sharpConstant N p q alpha) 2 := by
  have hResult : ∃ epsilon L : ℝ, 0 < epsilon ∧ 0 ≤ L ∧
      (∀ alpha : ℝ, |alpha - 2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible) ∧
      ∀ alpha beta : ℝ, |alpha - 2| < epsilon → |beta - 2| < epsilon →
        |sharpConstant N p q alpha - sharpConstant N p q beta| ≤ L * |alpha - beta| :=
    sharpConstant_lipschitz_window hN hp hq
  obtain ⟨epsilon, L, hEpsilon, hL, hAdm, hLip⟩ := hResult
  apply Metric.continuousAt_iff.mpr
  intro eta hEta
  have hLone : 0 < L + 1 := by linarith
  refine ⟨min epsilon (eta / (L + 1)),
    lt_min_iff.mpr ⟨hEpsilon, div_pos hEta hLone⟩, ?_⟩
  intro alpha hAlpha
  have hAbs : |alpha - 2| < min epsilon (eta / (L + 1)) := by
    simpa only [Real.dist_eq] using hAlpha
  have hWindow : |alpha - 2| < epsilon :=
    lt_of_lt_of_le hAbs (min_le_left _ _)
  have hRadius : |alpha - 2| < eta / (L + 1) :=
    lt_of_lt_of_le hAbs (min_le_right _ _)
  have hProduct : |alpha - 2| * (L + 1) < eta :=
    (lt_div_iff₀ hLone).mp hRadius
  have hSmall : L * |alpha - 2| < eta := by
    nlinarith [abs_nonneg (alpha - 2)]
  have hBound : |sharpConstant N p q alpha - sharpConstant N p q 2| ≤
      L * |alpha - 2| := hLip alpha 2 hWindow (by simpa using hEpsilon)
  simpa only [Real.dist_eq] using lt_of_le_of_lt hBound hSmall

theorem sharpConstant_bounds_window {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon lower upper : ℝ, 0 < epsilon ∧ 0 < lower ∧ 0 < upper ∧
      ∀ alpha : ℝ, |alpha - 2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible ∧
        lower ≤ sharpConstant N p q alpha ∧ sharpConstant N p q alpha ≤ upper := by
  have hpLower : 1 + 2 / (N : ℝ) < p := pgt2_parameter_lower hN hp
  have hNewton : (nearParameters N p q 2).IsAdmissible :=
    TfcTf000.NearNewtonParameters.newton_admissible hN hpLower hq
  have hPositive : 0 < sharpConstant N p q 2 :=
    TfcTf000.NearNewtonSharpConstant.sharpConstant_pos hNewton
  have hWindowResult : ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ alpha : ℝ, |alpha - 2| < epsilon0 →
        (nearParameters N p q alpha).IsAdmissible :=
    TfcTf000.NearNewtonParameters.exists_admissible_window hN hpLower hq
  obtain ⟨epsilon0, hEpsilon0, hAdm⟩ := hWindowResult
  have hContinuity : ContinuousAt (fun alpha : ℝ => sharpConstant N p q alpha) 2 :=
    sharpConstant_continuousAt_two hN hp hq
  have hMetricResult : ∃ delta : ℝ, 0 < delta ∧
      ∀ ⦃alpha : ℝ⦄, dist alpha 2 < delta →
        dist (sharpConstant N p q alpha) (sharpConstant N p q 2) <
          sharpConstant N p q 2 / 2 :=
    (Metric.continuousAt_iff.mp hContinuity) _ (by linarith)
  obtain ⟨delta, hDelta, hNear⟩ := hMetricResult
  refine ⟨min epsilon0 delta, sharpConstant N p q 2 / 2,
    3 * sharpConstant N p q 2 / 2, lt_min_iff.mpr ⟨hEpsilon0, hDelta⟩,
    by linarith, by linarith, ?_⟩
  intro alpha hAlpha
  have hAdmissible : (nearParameters N p q alpha).IsAdmissible :=
    hAdm alpha (lt_of_lt_of_le hAlpha (min_le_left _ _))
  have hDist : dist alpha 2 < delta := by
    simpa only [Real.dist_eq] using lt_of_lt_of_le hAlpha (min_le_right _ _)
  have hNearAbs : |sharpConstant N p q alpha - sharpConstant N p q 2| <
      sharpConstant N p q 2 / 2 := by
    simpa only [Real.dist_eq] using hNear hDist
  have hPair : -(sharpConstant N p q 2 / 2) <
      sharpConstant N p q alpha - sharpConstant N p q 2 ∧
      sharpConstant N p q alpha - sharpConstant N p q 2 <
        sharpConstant N p q 2 / 2 := abs_lt.mp hNearAbs
  exact ⟨hAdmissible, by linarith [hPair.1], by linarith [hPair.2]⟩

theorem common_moments_continuousAt_two {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ContinuousAt (fun alpha : ℝ => commonMass N p q alpha) 2 ∧
      ContinuousAt (fun alpha : ℝ => commonLocal N p q alpha) 2 ∧
      ContinuousAt (fun alpha : ℝ => commonInteraction N p q alpha) 2 := by
  have hpLower : 1 + 2 / (N : ℝ) < p := pgt2_parameter_lower hN hp
  have hNewton : (nearParameters N p q 2).IsAdmissible :=
    TfcTf000.NearNewtonParameters.newton_admissible hN hpLower hq
  have hNreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  have hQ : 2 < q := hNewton.q_gt_two
  have hNtwo : 0 < (N : ℝ) + 2 := by linarith
  have hDenPositive : 0 < q * ((N : ℝ) + 2) - 2 * (N : ℝ) * p := by
    have hCross : 2 * (N : ℝ) * p < q * ((N : ℝ) + 2) :=
      (div_lt_iff₀ hNtwo).mp hq
    linarith
  have hExponentDen : 0 < (N : ℝ) * (q - 2) :=
    mul_pos hNpos (sub_pos.mpr hQ)
  have hKappaPos : 0 < kappa N p q 2 :=
    TfcTf000.NearNewtonGroundMoments.kappa_pos hNewton
  have hSharpPos : 0 < sharpConstant N p q 2 :=
    TfcTf000.NearNewtonSharpConstant.sharpConstant_pos hNewton
  have hNumerator : ContinuousAt
      (fun alpha : ℝ => q * ((N : ℝ) * p - (N : ℝ) - alpha)) 2 :=
    continuousAt_const.mul ((continuousAt_const.sub continuousAt_const).sub continuousAt_id)
  have hDenominator : ContinuousAt
      (fun alpha : ℝ => q * ((N : ℝ) + alpha) - 2 * (N : ℝ) * p) 2 :=
    (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).sub continuousAt_const
  have hKappa : ContinuousAt (fun alpha : ℝ => kappa N p q alpha) 2 := by
    simpa only [kappa, Pi.div_def] using hNumerator.div hDenominator (ne_of_gt hDenPositive)
  have hExponent : ContinuousAt
      (fun alpha : ℝ => localExponent (nearParameters N p q alpha)) 2 := by
    change ContinuousAt (fun alpha : ℝ =>
      2 * ((N : ℝ) * (p - 1) - alpha) / ((N : ℝ) * (q - 2))) 2
    exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
      continuousAt_const (ne_of_gt hExponentDen)
  have hPower : ContinuousAt (fun alpha : ℝ =>
      kappa N p q alpha ^ localExponent (nearParameters N p q alpha)) 2 :=
    hKappa.rpow hExponent (Or.inl (ne_of_gt hKappaPos))
  have hPowerPos : 0 < kappa N p q 2 ^ localExponent (nearParameters N p q 2) :=
    Real.rpow_pos_of_pos hKappaPos _
  have hSharp : ContinuousAt (fun alpha : ℝ => sharpConstant N p q alpha) 2 :=
    sharpConstant_continuousAt_two hN hp hq
  have hBase : ContinuousAt (fun alpha : ℝ =>
      (1 + kappa N p q alpha) /
        (sharpConstant N p q alpha *
          kappa N p q alpha ^ localExponent (nearParameters N p q alpha))) 2 :=
    (continuousAt_const.add hKappa).div (hSharp.mul hPower)
      (mul_ne_zero (ne_of_gt hSharpPos) (ne_of_gt hPowerPos))
  have hBasePos : 0 < (1 + kappa N p q 2) /
      (sharpConstant N p q 2 *
        kappa N p q 2 ^ localExponent (nearParameters N p q 2)) :=
    div_pos (by linarith) (mul_pos hSharpPos hPowerPos)
  have hMassExponent : ContinuousAt (fun alpha : ℝ => (N : ℝ) / alpha) 2 :=
    continuousAt_const.div continuousAt_id (by norm_num)
  have hMass : ContinuousAt (fun alpha : ℝ => commonMass N p q alpha) 2 := by
    simpa only [commonMass] using hBase.rpow hMassExponent (Or.inl (ne_of_gt hBasePos))
  have hLocal : ContinuousAt (fun alpha : ℝ => commonLocal N p q alpha) 2 := by
    simpa only [commonLocal, Pi.mul_def] using hKappa.mul hMass
  have hInteraction : ContinuousAt (fun alpha : ℝ => commonInteraction N p q alpha) 2 := by
    simpa only [commonInteraction, Pi.add_def] using hMass.add hLocal
  exact ⟨hMass, hLocal, hInteraction⟩

theorem common_moments_bounds_window {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon lower upper : ℝ, 0 < epsilon ∧ 0 < lower ∧ 0 < upper ∧
      ∀ alpha : ℝ, |alpha - 2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible ∧
        lower ≤ commonMass N p q alpha ∧ commonMass N p q alpha ≤ upper ∧
        lower ≤ commonLocal N p q alpha ∧ commonLocal N p q alpha ≤ upper ∧
        lower ≤ commonInteraction N p q alpha ∧ commonInteraction N p q alpha ≤ upper := by
  have hpLower : 1 + 2 / (N : ℝ) < p := pgt2_parameter_lower hN hp
  have hNewton : (nearParameters N p q 2).IsAdmissible :=
    TfcTf000.NearNewtonParameters.newton_admissible hN hpLower hq
  have hPositive : 0 < commonMass N p q 2 ∧ 0 < commonLocal N p q 2 ∧
      0 < commonInteraction N p q 2 :=
    TfcTf000.NearNewtonGroundMoments.common_moments_pos hNewton
  have hContinuity : ContinuousAt (fun alpha : ℝ => commonMass N p q alpha) 2 ∧
      ContinuousAt (fun alpha : ℝ => commonLocal N p q alpha) 2 ∧
      ContinuousAt (fun alpha : ℝ => commonInteraction N p q alpha) 2 :=
    common_moments_continuousAt_two hN hp hq
  have hWindowResult : ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ alpha : ℝ, |alpha - 2| < epsilon0 →
        (nearParameters N p q alpha).IsAdmissible :=
    TfcTf000.NearNewtonParameters.exists_admissible_window hN hpLower hq
  obtain ⟨epsilon0, hEpsilon0, hAdm⟩ := hWindowResult
  have hMassResult : ∃ deltaA : ℝ, 0 < deltaA ∧
      ∀ ⦃alpha : ℝ⦄, dist alpha 2 < deltaA →
        dist (commonMass N p q alpha) (commonMass N p q 2) < commonMass N p q 2 / 2 :=
    (Metric.continuousAt_iff.mp hContinuity.1) _ (by linarith [hPositive.1])
  have hLocalResult : ∃ deltaB : ℝ, 0 < deltaB ∧
      ∀ ⦃alpha : ℝ⦄, dist alpha 2 < deltaB →
        dist (commonLocal N p q alpha) (commonLocal N p q 2) < commonLocal N p q 2 / 2 :=
    (Metric.continuousAt_iff.mp hContinuity.2.1) _ (by linarith [hPositive.2.1])
  have hInteractionResult : ∃ deltaD : ℝ, 0 < deltaD ∧
      ∀ ⦃alpha : ℝ⦄, dist alpha 2 < deltaD →
        dist (commonInteraction N p q alpha) (commonInteraction N p q 2) <
          commonInteraction N p q 2 / 2 :=
    (Metric.continuousAt_iff.mp hContinuity.2.2) _ (by linarith [hPositive.2.2])
  obtain ⟨deltaA, hDeltaA, hNearA⟩ := hMassResult
  obtain ⟨deltaB, hDeltaB, hNearB⟩ := hLocalResult
  obtain ⟨deltaD, hDeltaD, hNearD⟩ := hInteractionResult
  let epsilon : ℝ := min epsilon0 (min deltaA (min deltaB deltaD))
  let lower : ℝ := min (commonMass N p q 2 / 2)
    (min (commonLocal N p q 2 / 2) (commonInteraction N p q 2 / 2))
  let upper : ℝ := max (3 * commonMass N p q 2 / 2)
    (max (3 * commonLocal N p q 2 / 2) (3 * commonInteraction N p q 2 / 2))
  have hEpsilon : 0 < epsilon := by
    exact lt_min_iff.mpr ⟨hEpsilon0, lt_min_iff.mpr ⟨hDeltaA,
      lt_min_iff.mpr ⟨hDeltaB, hDeltaD⟩⟩⟩
  have hLower : 0 < lower := by
    exact lt_min_iff.mpr ⟨by linarith [hPositive.1],
      lt_min_iff.mpr ⟨by linarith [hPositive.2.1], by linarith [hPositive.2.2]⟩⟩
  have hUpper : 0 < upper :=
    lt_of_lt_of_le (by linarith [hPositive.1]) (le_max_left _ _)
  refine ⟨epsilon, lower, upper, hEpsilon, hLower, hUpper, ?_⟩
  intro alpha hAlpha
  have hE0 : epsilon ≤ epsilon0 := min_le_left _ _
  have hEA : epsilon ≤ deltaA :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hEB : epsilon ≤ deltaB :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hED : epsilon ≤ deltaD :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hAdmissible : (nearParameters N p q alpha).IsAdmissible :=
    hAdm alpha (lt_of_lt_of_le hAlpha hE0)
  have hDistA : dist alpha 2 < deltaA := by
    simpa only [Real.dist_eq] using lt_of_lt_of_le hAlpha hEA
  have hDistB : dist alpha 2 < deltaB := by
    simpa only [Real.dist_eq] using lt_of_lt_of_le hAlpha hEB
  have hDistD : dist alpha 2 < deltaD := by
    simpa only [Real.dist_eq] using lt_of_lt_of_le hAlpha hED
  have hAbsA : |commonMass N p q alpha - commonMass N p q 2| <
      commonMass N p q 2 / 2 := by simpa only [Real.dist_eq] using hNearA hDistA
  have hAbsB : |commonLocal N p q alpha - commonLocal N p q 2| <
      commonLocal N p q 2 / 2 := by simpa only [Real.dist_eq] using hNearB hDistB
  have hAbsD : |commonInteraction N p q alpha - commonInteraction N p q 2| <
      commonInteraction N p q 2 / 2 := by simpa only [Real.dist_eq] using hNearD hDistD
  have hAlo : commonMass N p q 2 / 2 ≤ commonMass N p q alpha := by
    linarith [(abs_lt.mp hAbsA).1]
  have hAhi : commonMass N p q alpha ≤ 3 * commonMass N p q 2 / 2 := by
    linarith [(abs_lt.mp hAbsA).2]
  have hBlo : commonLocal N p q 2 / 2 ≤ commonLocal N p q alpha := by
    linarith [(abs_lt.mp hAbsB).1]
  have hBhi : commonLocal N p q alpha ≤ 3 * commonLocal N p q 2 / 2 := by
    linarith [(abs_lt.mp hAbsB).2]
  have hDlo : commonInteraction N p q 2 / 2 ≤ commonInteraction N p q alpha := by
    linarith [(abs_lt.mp hAbsD).1]
  have hDhi : commonInteraction N p q alpha ≤ 3 * commonInteraction N p q 2 / 2 := by
    linarith [(abs_lt.mp hAbsD).2]
  refine ⟨hAdmissible, (min_le_left _ _).trans hAlo,
    hAhi.trans (le_max_left _ _), ?_, ?_, ?_, ?_⟩
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans hBlo
  · exact hBhi.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans hDlo
  · exact hDhi.trans ((le_max_right _ _).trans (le_max_right _ _))

theorem ground_moment_bounds_window {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon lower upper : ℝ, 0 < epsilon ∧ 0 < lower ∧ 0 < upper ∧
      ∀ alpha : ℝ, |alpha - 2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible ∧
        ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
          lower ≤ massL2 u ∧ massL2 u ≤ upper ∧
          lower ≤ localLq q u ∧ localLq q u ≤ upper ∧
          lower ≤ interaction (nearParameters N p q alpha) u ∧
          interaction (nearParameters N p q alpha) u ≤ upper := by
  have hResult : ∃ epsilon lower upper : ℝ,
      0 < epsilon ∧ 0 < lower ∧ 0 < upper ∧
      ∀ alpha : ℝ, |alpha - 2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible ∧
        lower ≤ commonMass N p q alpha ∧ commonMass N p q alpha ≤ upper ∧
        lower ≤ commonLocal N p q alpha ∧ commonLocal N p q alpha ≤ upper ∧
        lower ≤ commonInteraction N p q alpha ∧ commonInteraction N p q alpha ≤ upper :=
    common_moments_bounds_window hN hp hq
  obtain ⟨epsilon, lower, upper, hEpsilon, hLower, hUpper, hBounds⟩ := hResult
  refine ⟨epsilon, lower, upper, hEpsilon, hLower, hUpper, ?_⟩
  intro alpha hAlpha
  have hAtAlpha : (nearParameters N p q alpha).IsAdmissible ∧
      lower ≤ commonMass N p q alpha ∧ commonMass N p q alpha ≤ upper ∧
      lower ≤ commonLocal N p q alpha ∧ commonLocal N p q alpha ≤ upper ∧
      lower ≤ commonInteraction N p q alpha ∧ commonInteraction N p q alpha ≤ upper :=
    hBounds alpha hAlpha
  refine ⟨hAtAlpha.1, ?_⟩
  intro u hu
  have hExact : massL2 u = commonMass N p q alpha ∧
      localLq q u = commonLocal N p q alpha ∧
      interaction (nearParameters N p q alpha) u = commonInteraction N p q alpha :=
    TfcTf000.NearNewtonGroundMoments.ground_moments_eq_common hu
  rw [hExact.1, hExact.2.1, hExact.2.2]
  exact hAtAlpha.2

end TfcTf000.Pgt2NearNewtonSharpMoments
