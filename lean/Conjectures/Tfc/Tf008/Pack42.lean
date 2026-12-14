import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic
import Conjectures.Tfc.Tf008.Pack36
import Conjectures.Tfc.Tf008.Pack41

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# The original local integral branch from an actual Newton ground

F043 / TF008, weighted-map Section 5. The main original consumer derives
its weighted Newton anchor and actual bounded inverse. Joint continuity
pays one uniform derivative bound and center displacement. The mean value
theorem and complete closed-ball contraction then produce exactly one real
fixed point for each nearby alpha. No alpha derivative, positive open cone,
branch-entry, compactness or inverse premise is inserted in that consumer.
Every-ground capture and the parameter-only existence/limit anchor remain
separate original source obligations.
-/

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace TfcTf000.NearNewtonLocalBranch

open TfcTf000.NearNewtonSpace TfcTf000.NearNewtonNonlinearMap TfcTf000.NearNewtonRieszParameter
open TfcTf000.NearNewtonAnchor TfcTf000.NearNewtonLinearization TfcTf000.NewtonSourceAsymptotics

section Correction

variable {params : Parameters} (hp : params.IsAdmissible) (hp2 : params.p < 2)
variable (sigma : ℝ) (hs : 0 ≤ sigma)
variable {a c e b : ℝ} (ha : 0 < a) (hac : a < c) (heb : e < b)
variable (hbN : b < (params.N : ℝ))
variable (hd : (params.N : ℝ) < sourceDensityExponent params * sigma)
variable (hσ : sigma + b ≤ (params.N : ℝ))

/-- The exact source residual correction using a continuous linear inverse. -/
def correction
    (E : WeightedRadial params.N sigma ≃L[ℝ] WeightedRadial params.N sigma)
    (alpha : Icc c e) (V : WeightedRadial params.N sigma) : WeightedRadial params.N sigma :=
  V - E.symm (V - parameterNonlinearMap hp hp2 sigma hs ha hac heb hbN hd hσ alpha V)

def correctionDerivative
    (E : WeightedRadial params.N sigma ≃L[ℝ] WeightedRadial params.N sigma)
    (alpha : Icc c e) (V : WeightedRadial params.N sigma) :
    WeightedRadial params.N sigma →L[ℝ] WeightedRadial params.N sigma :=
  1 - E.symm.toContinuousLinearMap.comp
    (1 - parameterNonlinearDerivative hp hp2 sigma hs ha hac heb hbN hd hσ alpha V)

/-- The derivative is derived from the paid signed map on all real inputs. -/
theorem correction_hasFDerivAt
    (E : WeightedRadial params.N sigma ≃L[ℝ] WeightedRadial params.N sigma)
    (alpha : Icc c e) (V : WeightedRadial params.N sigma) :
    HasFDerivAt (correction hp hp2 sigma hs ha hac heb hbN hd hσ E alpha)
      (correctionDerivative hp hp2 sigma hs ha hac heb hbN hd hσ E alpha V) V := by
  apply HasFDerivAt.of_isLittleOTVS
  have hrem := (parameterNonlinearMap_hasFDerivAt hp hp2 sigma hs
    ha hac heb hbN hd hσ alpha V).isLittleOTVS
  have hmap := E.symm.toContinuousLinearMap.isBigOTVS_comp
    (f := fun W : WeightedRadial params.N sigma =>
      parameterNonlinearMap hp hp2 sigma hs ha hac heb hbN hd hσ alpha W -
        parameterNonlinearMap hp hp2 sigma hs ha hac heb hbN hd hσ alpha V -
        parameterNonlinearDerivative hp hp2 sigma hs ha hac heb hbN hd hσ alpha V (W - V))
    (l := 𝓝 V)
  exact (hmap.trans_isLittleOTVS hrem).congr_left (fun W => by
    simp only [Function.comp_def, correction, correctionDerivative,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      sub_apply, one_apply_eq_self, map_sub]
    abel)

/-- Correction fixed points are exactly the literal integral fixed points. -/
theorem correction_fixed_iff
    (E : WeightedRadial params.N sigma ≃L[ℝ] WeightedRadial params.N sigma)
    (alpha : Icc c e) (V : WeightedRadial params.N sigma) :
    correction hp hp2 sigma hs ha hac heb hbN hd hσ E alpha V = V ↔
      parameterNonlinearMap hp hp2 sigma hs ha hac heb hbN hd hσ alpha V = V := by
  unfold correction
  constructor
  · intro h
    have hz : E.symm (V - parameterNonlinearMap hp hp2 sigma hs ha hac heb hbN hd hσ alpha V) = 0 :=
      sub_eq_self.mp h
    have hz' : V - parameterNonlinearMap hp hp2 sigma hs ha hac heb hbN hd hσ alpha V = 0 := by
      apply E.symm.injective
      simpa only [map_zero] using hz
    exact (sub_eq_zero.mp hz').symm
  · intro h
    simp only [h, sub_self, map_zero, sub_zero]

end Correction

/-- Exactly the uniform line-segment and Banach-ball step from source Section 5.
Every private hypothesis is paid in the actual original consumer below. -/
private theorem uniform_local_fixedPoint
    {A X : Type*} [MetricSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (R : A → X → X) (D : A → X → (X →L[ℝ] X))
    (hR : Continuous (fun z : A × X => R z.1 z.2))
    (hD : Continuous (fun z : A × X => D z.1 z.2))
    (hderiv : ∀ alpha V, HasFDerivAt (R alpha) (D alpha V) V)
    (alpha0 : A) (V0 : X) (hV0 : V0 ≠ 0)
    (hR0 : R alpha0 V0 = V0) (hD0 : D alpha0 V0 = 0) :
    ∃ delta radius : ℝ, 0 < delta ∧ 0 < radius ∧ radius < ‖V0‖ / 2 ∧
      ∀ alpha : A, dist alpha alpha0 < delta →
        ∃! V : X, ‖V - V0‖ ≤ radius ∧ R alpha V = V := by
  have hV0pos : 0 < ‖V0‖ := norm_pos_iff.mpr hV0
  have hDsmall : {z : A × X | ‖D z.1 z.2‖ < (1 : ℝ) / 2} ∈ 𝓝 (alpha0, V0) :=
    hD.continuousAt.norm.tendsto.eventually
      (gt_mem_nhds (by simp only [hD0, norm_zero]; norm_num))
  obtain ⟨eta, heta, hetaD⟩ := Metric.mem_nhds_iff.mp hDsmall
  let radius : ℝ := min (eta / 2) (‖V0‖ / 4)
  have hradius : 0 < radius := lt_min (by positivity) (by positivity)
  have hrEta : radius < eta := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrNorm : radius < ‖V0‖ / 2 := lt_of_le_of_lt (min_le_right _ _) (by nlinarith)
  have hbase : Continuous (fun alpha : A => R alpha V0 - V0) :=
    (hR.comp (continuous_id.prodMk continuous_const)).sub continuous_const
  have hRsmall : {alpha : A | ‖R alpha V0 - V0‖ < radius / 2} ∈ 𝓝 alpha0 :=
    hbase.continuousAt.norm.tendsto.eventually
      (gt_mem_nhds (by simp only [hR0, sub_self, norm_zero]; positivity))
  obtain ⟨epsilon, hepsilon, hepsilonR⟩ := Metric.mem_nhds_iff.mp hRsmall
  refine ⟨min eta epsilon, radius, lt_min heta hepsilon, hradius, hrNorm, ?_⟩
  intro alpha halpha
  have haEta : dist alpha alpha0 < eta := halpha.trans_le (min_le_left _ _)
  have haEpsilon : dist alpha alpha0 < epsilon := halpha.trans_le (min_le_right _ _)
  have hbaseBound : ‖R alpha V0 - V0‖ ≤ radius / 2 :=
    (hepsilonR (Metric.mem_ball.mpr haEpsilon)).le
  let S : Set X := Metric.closedBall V0 radius
  have hV0S : V0 ∈ S := Metric.mem_closedBall.mpr (by simpa using hradius.le)
  have hDBound : ∀ V ∈ S, ‖D alpha V‖ ≤ (1 : ℝ) / 2 := by
    intro V hV
    apply le_of_lt
    change (alpha, V) ∈ {z : A × X | ‖D z.1 z.2‖ < (1 : ℝ) / 2}
    apply hetaD
    apply Metric.mem_ball.mpr
    rw [Prod.dist_eq]
    exact max_lt_iff.mpr ⟨haEta, (Metric.mem_closedBall.mp hV).trans_lt hrEta⟩
  have hLip : ∀ V ∈ S, ∀ W ∈ S,
      ‖R alpha V - R alpha W‖ ≤ ((1 : ℝ) / 2) * ‖V - W‖ := by
    intro V hV W hW
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun Z _hZ => (hderiv alpha Z).hasFDerivWithinAt) hDBound
      (convex_closedBall V0 radius) hW hV
  have hMaps : MapsTo (R alpha) S S := by
    intro V hV
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    calc
      ‖R alpha V - V0‖ ≤ ‖R alpha V - R alpha V0‖ + ‖R alpha V0 - V0‖ :=
        by
          calc
            ‖R alpha V - V0‖ = ‖(R alpha V - R alpha V0) + (R alpha V0 - V0)‖ := by
              congr 1
              abel
            _ ≤ _ := norm_add_le _ _
      _ ≤ ((1 : ℝ) / 2) * ‖V - V0‖ + radius / 2 :=
        (add_le_add (hLip V hV V0 hV0S) hbaseBound)
      _ ≤ radius := by
        have hnorm : ‖V - V0‖ ≤ radius := by
          simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hV
        nlinarith
  let coefficient : NNReal := NNReal.mk ((1 : ℝ) / 2) (by norm_num)
  have hContract : ContractingWith coefficient (hMaps.restrict (R alpha) S S) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · apply NNReal.coe_lt_one.mp
      change ((1 : ℝ) / 2) < 1
      norm_num
    · intro V W
      change dist (R alpha V.1) (R alpha W.1) ≤ (coefficient : ℝ) * dist V.1 W.1
      simpa only [dist_eq_norm, coefficient, NNReal.coe_mk] using hLip V.1 V.2 W.1 W.2
  obtain ⟨V, hVS, hfixed, _htendsto, _hestimate⟩ := hContract.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hMaps hV0S (edist_ne_top _ _)
  refine ⟨V, ⟨?_, hfixed.eq⟩, ?_⟩
  · simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hVS
  · intro W hW
    have hWS : W ∈ S := Metric.mem_closedBall.mpr (by
      simpa only [dist_eq_norm] using hW.1)
    have hbound := hLip W hWS V hVS
    rw [hW.2, hfixed.eq] at hbound
    have hnorm : ‖W - V‖ = 0 := by nlinarith [norm_nonneg (W - V)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Original Section 5 with the Newton anchor and bounded inverse derived.
The single nonzero ball and two-sided alpha window precede all real fixed points. -/
theorem ground_newton_local_integral_branch
    {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (halpha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (sigma : ℝ) (hs : 0 < sigma)
    {a c e b : ℝ} (ha : 0 < a) (hac : a < c) (hc2 : c < 2) (h2e : 2 < e)
    (heb : e < b) (hbN : b < (params.N : ℝ))
    (hd : (params.N : ℝ) < sourceDensityExponent params * sigma)
    (hσ : sigma + b ≤ (params.N : ℝ)) :
    ∃ V2 : WeightedRadial params.N sigma,
      physical sigma V2 = potential params u ∧
      ∃ delta radius : ℝ, 0 < delta ∧ 0 < radius ∧ radius < ‖V2‖ / 2 ∧
        ∀ alpha : Icc c e, |alpha.1 - 2| < delta →
          ∃! V : WeightedRadial params.N sigma,
            ‖V - V2‖ ≤ radius ∧
              parameterNonlinearMap hu.isAdmissible hp2 sigma hs.le
                ha hac heb hbN hd hσ alpha V = V := by
  have hσ2 : sigma + 2 < (params.N : ℝ) := by linarith
  have hsm : sigma < (params.N : ℝ) - 2 := by linarith
  obtain ⟨V2, hV2, hV2ne⟩ :=
    ground_potential_weighted_exists hu hN halpha w (sigma := sigma) hs.le hsm
  obtain ⟨E, hE⟩ := ground_newton_linearization_equiv hu hN halpha w hp2 sigma hs hd hσ2 V2 hV2
  let alpha2 : Icc c e := ⟨2, hc2.le, h2e.le⟩
  have hce : c ≤ e := hc2.le.trans h2e.le
  let T := parameterNonlinearMap hu.isAdmissible hp2 sigma hs.le ha hac heb hbN hd hσ
  let D := parameterNonlinearDerivative hu.isAdmissible hp2 sigma hs.le ha hac heb hbN hd hσ
  let R := correction hu.isAdmissible hp2 sigma hs.le ha hac heb hbN hd hσ E
  let RD := correctionDerivative hu.isAdmissible hp2 sigma hs.le ha hac heb hbN hd hσ E
  have hT : Continuous (fun z : Icc c e × WeightedRadial params.N sigma => T z.1 z.2) :=
    parameterNonlinearMap_joint_continuous hu.isAdmissible hp2 sigma hs.le
      ha hac heb hbN hd hσ hce
  have hD : Continuous (fun z : Icc c e × WeightedRadial params.N sigma => D z.1 z.2) :=
    parameterNonlinearDerivative_joint_continuous hu.isAdmissible hp2 sigma hs.le
      ha hac heb hbN hd hσ hce
  have hR : Continuous (fun z : Icc c e × WeightedRadial params.N sigma => R z.1 z.2) := by
    change Continuous (fun z : Icc c e × WeightedRadial params.N sigma =>
      z.2 - E.symm (z.2 - T z.1 z.2))
    exact continuous_snd.sub (E.symm.continuous.comp (continuous_snd.sub hT))
  have hRD : Continuous (fun z : Icc c e × WeightedRadial params.N sigma => RD z.1 z.2) := by
    change Continuous (fun z : Icc c e × WeightedRadial params.N sigma =>
      1 - E.symm.toContinuousLinearMap.comp (1 - D z.1 z.2))
    exact continuous_const.sub (continuous_const.clm_comp (continuous_const.sub hD))
  have hT2 : T alpha2 V2 = V2 := by
    have h := ground_potential_isFixedPoint hu w hp2 sigma hs.le hd
      (show sigma + params.alpha ≤ (params.N : ℝ) by simpa only [halpha] using hσ2.le) V2 hV2
    simpa only [T, parameterNonlinearMap, parameterRieszMap, intervalRieszMap,
      nonlinearMap, alpha2, halpha] using h
  have hR2 : R alpha2 V2 = V2 :=
    (correction_fixed_iff hu.isAdmissible hp2 sigma hs.le ha hac heb hbN hd hσ E alpha2 V2).mpr hT2
  have hRD2 : RD alpha2 V2 = 0 := by
    apply ContinuousLinearMap.ext
    intro Z
    change Z - E.symm (Z - D alpha2 V2 Z) = 0
    have hEZ : Z - D alpha2 V2 Z = E Z := by
      simpa only [D, parameterNonlinearDerivative, parameterRieszMap, intervalRieszMap,
        nonlinearDerivative, alpha2] using (hE Z).symm
    rw [hEZ, E.symm_apply_apply, sub_self]
  have hderiv : ∀ alpha V, HasFDerivAt (R alpha) (RD alpha V) V := by
    intro alpha V
    apply HasFDerivAt.of_isLittleOTVS
    exact (correction_hasFDerivAt hu.isAdmissible hp2 sigma hs.le
      ha hac heb hbN hd hσ E alpha V).isLittleOTVS
  obtain ⟨delta, radius, hdelta, hradius, hradnorm, hbranch⟩ :=
    uniform_local_fixedPoint R RD hR hRD hderiv alpha2 V2 hV2ne hR2 hRD2
  refine ⟨V2, hV2, delta, radius, hdelta, hradius, hradnorm, ?_⟩
  intro alpha halphaNear
  have hdist : dist alpha alpha2 < delta := by
    simpa only [Subtype.dist_eq, Real.dist_eq, alpha2] using halphaNear
  obtain ⟨V, ⟨hVnorm, hRfix⟩, huniq⟩ := hbranch alpha hdist
  refine ⟨V, ⟨hVnorm, ?_⟩, ?_⟩
  · exact (correction_fixed_iff hu.isAdmissible hp2 sigma hs.le
      ha hac heb hbN hd hσ E alpha V).mp hRfix
  · intro W hW
    exact huniq W ⟨hW.1, (correction_fixed_iff hu.isAdmissible hp2 sigma hs.le
      ha hac heb hbN hd hσ E alpha W).mpr hW.2⟩

end TfcTf000.NearNewtonLocalBranch
end S01

section S02
/-!
# Both original endpoint moments are recovered by sharp equality

F043 / TF008, all-ground-state-compactness (4.3)-(4.5). The true original
normalization is independent of alpha. Its paid uniform interaction window
therefore identifies the fixed Newton quotient for EVERY ground sequence.
Positive common moments and actual quotient attainment give the limiting
sharp product identity. The fixed interaction limit then forces BOTH Fatou
bounds to be equalities. The proved variable-moment min argument supplies
strong L2/Lq. No endpoint equality, nonzero/ground limit or weighted entry
is an original-ground premise. No new existence producer is introduced.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.NearNewtonNoLoss

open TfcTf000.AlphaZero TfcTf000.RadialBoundary TfcTf000.NearNewtonParameters
  TfcTf000.NearNewtonSharpConstant TfcTf000.NearNewtonGroundMoments

def commonMomentProduct (N : ℕ) (p q alpha : ℝ) : ℝ :=
  commonMass N p q alpha ^ massExponent (nearParameters N p q alpha) *
    commonLocal N p q alpha ^ localExponent (nearParameters N p q alpha)

/-- The physical two-moment normalization, never asserted to solve the
equation, converts the paid normalized window into actual fixed quotients. -/
theorem original_ground_fixed_quotient_tendsto {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n)) :
    Tendsto (fun n => quotient (nearParameters N p q 2) (u n))
      atTop (𝓝 (sharpConstant N p q 2)) := by
  have hp2 := newton_admissible hN hpLower hq
  have huad (n : ℕ) : AdmissibleFunction (nearParameters N p q 2) (u n) :=
    (hu n).isPohozaevCompetitor.1
  have hunz (n : ℕ) : NonzeroAE (u n) := (hu n).isPohozaevCompetitor.2.1
  let U : ℕ → Profile N := fun n => normalizedProfile (nearParameters N p q 2) (u n)
  have hUad (n : ℕ) : AdmissibleFunction (nearParameters N p q 2) (U n) :=
    normalizedProfile_admissible hp2 (huad n) (hunz n)
  have hU2 (n : ℕ) : massL2 (U n) = 1 :=
    normalizedProfile_massL2 hp2 (huad n) (hunz n)
  have hUq (n : ℕ) : localLq q (U n) = 1 :=
    normalizedProfile_localLq hp2 (huad n) (hunz n)
  have hQ2 (n : ℕ) : interaction (nearParameters N p q 2) (U n) =
      quotient (nearParameters N p q 2) (u n) :=
    normalizedProfile_interaction_eq_quotient hp2 (huad n) (hunz n)
  have hQa (n : ℕ) : interaction (nearParameters N p q (alpha n)) (U n) =
      sharpConstant N p q (alpha n) := by
    have hnorm : normalizedProfile (nearParameters N p q (alpha n)) (u n) = U n := rfl
    rw [← hnorm]
    exact (normalizedProfile_interaction_eq_quotient (hu n).isAdmissible
      (hu n).isPohozaevCompetitor.1 (hunz n)).trans (ground_quotient_eq_sharpConstant (hu n))
  obtain ⟨epsilon, L, hepsilon, hL, hadm, hbound⟩ :=
    NearNewtonInteraction.exists_normalized_interaction_lipschitz_window
      hN hpLower hpUpper hq
  have hnear : ∀ᶠ n in atTop, |alpha n - 2| < epsilon := by
    simpa only [Metric.mem_ball, Real.dist_eq] using
      halpha.eventually (Metric.ball_mem_nhds (2 : ℝ) hepsilon)
  have htwo : |(2 : ℝ) - 2| < epsilon := by simpa only [sub_self, abs_zero] using hepsilon
  have hestimate : ∀ᶠ n in atTop,
      |sharpConstant N p q (alpha n) - quotient (nearParameters N p q 2) (u n)| ≤
        L * |alpha n - 2| := by
    filter_upwards [hnear] with n hn
    have h := hbound (alpha n) 2 hn htwo (U n) (hUad n) (hU2 n) (hUq n)
    simpa only [hQa n, hQ2 n] using h
  have hmajor : Tendsto (fun n => L * |alpha n - 2|) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, abs_zero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => L) atTop (𝓝 L)).mul
        (halpha.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2))).abs
  have habs := squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) hestimate hmajor
  have hdiff : Tendsto (fun n => sharpConstant N p q (alpha n) -
      quotient (nearParameters N p q 2) (u n)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq, sub_zero] using habs)
  have hC : Tendsto (fun n => sharpConstant N p q (alpha n)) atTop
      (𝓝 (sharpConstant N p q 2)) :=
    (sharpConstant_continuousAt_two hN hpLower hpUpper hq).tendsto.comp halpha
  simpa only [sub_zero, sub_sub_cancel] using hC.sub hdiff

private theorem ground_momentProducts_tendsto {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n)) :
    Tendsto (fun n => momentProduct (nearParameters N p q (alpha n)) (u n))
      atTop (𝓝 (commonMomentProduct N p q 2)) ∧
    Tendsto (fun n => momentProduct (nearParameters N p q 2) (u n))
      atTop (𝓝 (commonMomentProduct N p q 2)) := by
  have hp2 := newton_admissible hN hpLower hq
  obtain ⟨hApos, hBpos, hDpos⟩ := common_moments_pos hp2
  obtain ⟨hAc, hBc, hDc⟩ := common_moments_continuousAt_two hN hpLower hpUpper hq
  have hac : ContinuousAt (fun alpha : ℝ => massExponent (nearParameters N p q alpha)) 2 := by
    change ContinuousAt (fun alpha : ℝ =>
      (q * ((N : ℝ) + alpha) - 2 * (N : ℝ) * p) / ((N : ℝ) * (q-2))) 2
    fun_prop
  have hbc : ContinuousAt (fun alpha : ℝ => localExponent (nearParameters N p q alpha)) 2 := by
    change ContinuousAt (fun alpha : ℝ =>
      2 * ((N : ℝ) * (p-1) - alpha) / ((N : ℝ) * (q-2))) 2
    fun_prop
  have hprod : ContinuousAt (fun alpha : ℝ => commonMomentProduct N p q alpha) 2 :=
    (hAc.rpow hac (Or.inl hApos.ne')).mul (hBc.rpow hbc (Or.inl hBpos.ne'))
  have hvariable : Tendsto (fun n => momentProduct (nearParameters N p q (alpha n)) (u n))
      atTop (𝓝 (commonMomentProduct N p q 2)) := by
    apply (hprod.tendsto.comp halpha).congr'
    exact Eventually.of_forall fun n => by
      simp only [Function.comp_def, commonMomentProduct, momentProduct, nearParameters,
        (ground_moments_eq_common (hu n)).1, (ground_moments_eq_common (hu n)).2.1]
  have hMass : Tendsto (fun n => massL2 (u n)) atTop (𝓝 (commonMass N p q 2)) :=
    (hAc.tendsto.comp halpha).congr (fun n => (ground_moments_eq_common (hu n)).1.symm)
  have hLocal : Tendsto (fun n => localLq q (u n)) atTop (𝓝 (commonLocal N p q 2)) :=
    (hBc.tendsto.comp halpha).congr (fun n => (ground_moments_eq_common (hu n)).2.1.symm)
  have hfixed : Tendsto (fun n => momentProduct (nearParameters N p q 2) (u n))
      atTop (𝓝 (commonMomentProduct N p q 2)) := by
    simpa only [momentProduct, commonMomentProduct, nearParameters] using
      (hMass.rpow_const (p := massExponent (nearParameters N p q 2)) (Or.inl hApos.ne')).mul
        (hLocal.rpow_const (p := localExponent (nearParameters N p q 2)) (Or.inl hBpos.ne'))
  exact ⟨hvariable, hfixed⟩

/-- The actual supplied ground sequence identifies the source common
product limit; no separate existence or common-product oracle is required. -/
theorem original_ground_fixed_interaction_tendsto {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n)) :
    Tendsto (fun n => interaction (nearParameters N p q 2) (u n))
      atTop (𝓝 (commonInteraction N p q 2)) ∧
    commonInteraction N p q 2 = sharpConstant N p q 2 * commonMomentProduct N p q 2 := by
  have hp2 := newton_admissible hN hpLower hq
  have huad (n : ℕ) : AdmissibleFunction (nearParameters N p q 2) (u n) :=
    (hu n).isPohozaevCompetitor.1
  have hunz (n : ℕ) : NonzeroAE (u n) := (hu n).isPohozaevCompetitor.2.1
  obtain ⟨hvariable, hfixed⟩ := ground_momentProducts_tendsto hN hpLower hpUpper hq halpha hu
  have hQfixed := original_ground_fixed_quotient_tendsto hN hpLower hpUpper hq halpha hu
  have hDfixed : Tendsto (fun n => interaction (nearParameters N p q 2) (u n)) atTop
      (𝓝 (sharpConstant N p q 2 * commonMomentProduct N p q 2)) := by
    apply (hQfixed.mul hfixed).congr'
    exact Eventually.of_forall fun n => by
      exact div_mul_cancel₀ _ (momentProduct_pos (huad n) hp2.q_pos (hunz n)).ne'
  have hC : Tendsto (fun n => sharpConstant N p q (alpha n)) atTop
      (𝓝 (sharpConstant N p q 2)) :=
    (sharpConstant_continuousAt_two hN hpLower hpUpper hq).tendsto.comp halpha
  have hDvariable : Tendsto (fun n => interaction (nearParameters N p q (alpha n)) (u n)) atTop
      (𝓝 (sharpConstant N p q 2 * commonMomentProduct N p q 2)) := by
    apply (hC.mul hvariable).congr'
    exact Eventually.of_forall fun n => by
      have hcancel : quotient (nearParameters N p q (alpha n)) (u n) *
          momentProduct (nearParameters N p q (alpha n)) (u n) =
            interaction (nearParameters N p q (alpha n)) (u n) :=
        div_mul_cancel₀ _ (momentProduct_pos (hu n).isPohozaevCompetitor.1
          (hu n).isAdmissible.q_pos (hunz n)).ne'
      have hidentity : sharpConstant N p q (alpha n) *
          momentProduct (nearParameters N p q (alpha n)) (u n) =
            interaction (nearParameters N p q (alpha n)) (u n) :=
        (congrArg (fun c : ℝ => c * momentProduct (nearParameters N p q (alpha n)) (u n))
          (ground_quotient_eq_sharpConstant (hu n))).symm.trans hcancel
      exact hidentity
  have hCommon : Tendsto (fun n => interaction (nearParameters N p q (alpha n)) (u n))
      atTop (𝓝 (commonInteraction N p q 2)) :=
    ((common_moments_continuousAt_two hN hpLower hpUpper hq).2.2.tendsto.comp halpha).congr
      (fun n => (ground_moments_eq_common (hu n)).2.2.symm)
  have hidentity : commonInteraction N p q 2 =
      sharpConstant N p q 2 * commonMomentProduct N p q 2 :=
    tendsto_nhds_unique hCommon hDvariable
  rw [← hidentity] at hDfixed
  exact ⟨hDfixed, hidentity⟩

private theorem both_endpoints_recovered {A B A0 B0 a b : ℝ}
    (hApos : 0 < A) (hBpos : 0 < B) (hA0pos : 0 < A0) (hB0pos : 0 < B0)
    (ha : 0 < a) (hb : 0 < b) (hA : A ≤ A0) (hB : B ≤ B0)
    (hproduct : A ^ a * B ^ b = A0 ^ a * B0 ^ b) : A = A0 ∧ B = B0 := by
  have hAEq : A = A0 := by
    by_contra hneq
    have hAlt : A < A0 := (Ne.le_iff_lt hneq).mp hA
    have hpowA := Real.rpow_lt_rpow hApos.le hAlt ha
    have hpowB := Real.rpow_le_rpow hBpos.le hB hb.le
    have hlt : A ^ a * B ^ b < A0 ^ a * B0 ^ b := by
      calc
        _ < A0 ^ a * B ^ b := mul_lt_mul_of_pos_right hpowA (Real.rpow_pos_of_pos hBpos _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hpowB (Real.rpow_nonneg hA0pos.le _)
    exact (ne_of_lt hlt) hproduct
  refine ⟨hAEq, le_antisymm hB ?_⟩
  rw [hAEq] at hproduct
  have hpowEq : B ^ b = B0 ^ b :=
    mul_left_cancel₀ (Real.rpow_pos_of_pos hA0pos a).ne' hproduct
  exact (Real.rpow_le_rpow_iff hB0pos.le hBpos.le hb).mp hpowEq.ge

set_option maxHeartbeats 3000000 in
/-- Literal source(4.3)-(4.5) for EVERY original sequence, with no selected
ground branch and no endpoint/nonzero premise. All desired strong errors
are conclusions on the same strict subsequence. -/
theorem original_ground_no_loss_subsequence {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v, NonnegativeAE v ∧ NonzeroAE v ∧
        AEStronglyMeasurable v (lebesgue N) ∧
        (∀ᵐ x ∂lebesgue N,
          Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
        AdmissibleFunction (nearParameters N p q 2) v ∧
        massL2 v = commonMass N p q 2 ∧ localLq q v = commonLocal N p q 2 ∧
        interaction (nearParameters N p q 2) v = commonInteraction N p q 2 ∧
        Tendsto (fun n => massL2 (u (sigma n)-v)) atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun n => localLq q (u (sigma n)-v)) atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun n => eLpNorm (u (sigma n)-v) 2 (lebesgue N))
          atTop (𝓝 (0 : ℝ≥0∞)) ∧
        Tendsto (fun n => eLpNorm (u (sigma n)-v) (ENNReal.ofReal q) (lebesgue N))
          atTop (𝓝 (0 : ℝ≥0∞)) := by
  obtain ⟨sigma, hsigma, v, wv, hvn, hvmeas, hpoint, hvad, hvA, hvB, hFixed⟩ :=
    NearNewtonFixedInteraction.original_ground_fixed_interaction_subsequence
      hN hpLower hpUpper hq halpha hu w
  have hp2 := newton_admissible hN hpLower hq
  have halphaSub : Tendsto (fun n => alpha (sigma n)) atTop (𝓝 (2 : ℝ)) :=
    halpha.comp hsigma.tendsto_atTop
  obtain ⟨hDseq, hcommonProduct⟩ := original_ground_fixed_interaction_tendsto
    hN hpLower hpUpper hq halphaSub (fun n => hu (sigma n))
  have hDv : interaction (nearParameters N p q 2) v = commonInteraction N p q 2 :=
    tendsto_nhds_unique hFixed hDseq
  obtain ⟨hA0pos, hB0pos, hD0pos⟩ := common_moments_pos hp2
  have hvnz : NonzeroAE v := by
    intro hz
    have hzero := P2Mass.interaction_eq_zero_of_ae_zero hp2.p_pos hz
    rw [hDv] at hzero
    exact hD0pos.ne' hzero
  have hAvPos : 0 < massL2 v := hvad.massL2_pos hvnz
  have hBvPos : 0 < localLq q v :=
    P2Mass.localLq_pos (params := nearParameters N p q 2) hvad hp2.q_pos hvnz
  have hprodUpper : momentProduct (nearParameters N p q 2) v ≤ commonMomentProduct N p q 2 :=
    mul_le_mul (Real.rpow_le_rpow hAvPos.le hvA (massExponent_pos hp2).le)
      (Real.rpow_le_rpow hBvPos.le hvB (localExponent_pos hp2).le)
      (Real.rpow_nonneg hBvPos.le _) (Real.rpow_nonneg hA0pos.le _)
  have hsharp := admissible_interaction_le_sharpConstant hp2 hvad
  rw [hDv, hcommonProduct] at hsharp
  have hprodEq : momentProduct (nearParameters N p q 2) v = commonMomentProduct N p q 2 :=
    le_antisymm hprodUpper ((mul_le_mul_iff_of_pos_left (sharpConstant_pos hp2)).mp hsharp)
  have hRecovered := both_endpoints_recovered hAvPos hBvPos hA0pos hB0pos
    (massExponent_pos hp2) (localExponent_pos hp2) hvA hvB hprodEq
  have hAeq : massL2 v = commonMass N p q 2 := hRecovered.1
  have hBeq : localLq q v = commonLocal N p q 2 := hRecovered.2
  obtain ⟨hAc, hBc, hDc⟩ := common_moments_continuousAt_two hN hpLower hpUpper hq
  have hMass : Tendsto (fun n => massL2 (u (sigma n))) atTop (𝓝 (massL2 v)) := by
    rw [hAeq]
    exact (hAc.tendsto.comp halphaSub).congr
      (fun n => (ground_moments_eq_common (hu (sigma n))).1.symm)
  have hLocal' : Tendsto (fun n => localLq q (u (sigma n))) atTop
      (𝓝 (commonLocal N p q 2)) := by
    have heq : (fun n => commonLocal N p q (alpha (sigma n))) =
        fun n => localLq q (u (sigma n)) := by
      funext n
      exact (ground_moments_eq_common (hu (sigma n))).2.1.symm
    rw [← heq]
    exact hBc.tendsto.comp halphaSub
  have hLocal : Tendsto (fun n => localLq q (u (sigma n))) atTop (𝓝 (localLq q v)) := by
    simpa only [hBeq] using hLocal'
  have hLq2 : ∀ g : Profile N, localLq 2 g = massL2 g := by
    intro g
    simp only [localLq, absPow, massL2, Real.rpow_two]
  have hMom2 : Tendsto (fun n => localLq 2 (u (sigma n))) atTop (𝓝 (localLq 2 v)) := by
    simp only [hLq2]
    exact hMass
  have hU2 (n : ℕ) : MemLp (u (sigma n)) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    have hraw : MemLp (u (sigma n)) 2 (lebesgue N) := (hu (sigma n)).isPohozaevCompetitor.1.1
    simpa only [ENNReal.ofReal_ofNat] using hraw
  have hV2 : MemLp v (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    have hraw : MemLp v 2 (lebesgue N) := hvad.1
    simpa only [ENNReal.ofReal_ofNat] using hraw
  have hUq (n : ℕ) : MemLp (u (sigma n)) (ENNReal.ofReal q) (lebesgue N) :=
    (hu (sigma n)).isPohozaevCompetitor.1.2
  have hUn (n : ℕ) : NonnegativeAE (u (sigma n)) := (hu (sigma n)).isSolution.2.1
  have hPow2 := NearNewtonDensityConvergence.variable_power_error_tendsto
    (by norm_num : (1 : ℝ) ≤ 2) hUn hvn hU2 hV2 hMom2 hpoint
  have hq1 : 1 ≤ q := (by norm_num : (1 : ℝ) ≤ 2).trans hp2.q_gt_two.le
  have hPowq := NearNewtonDensityConvergence.variable_power_error_tendsto
    hq1 hUn hvn hUq hvad.2 hLocal hpoint
  have hL2 : Tendsto (fun n => massL2 (u (sigma n)-v)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hPow2
  have hE2raw := CriticalProfile.eLpNorm_tendsto_zero_of_power_error (by norm_num : (0 : ℝ) < 2)
    (Eventually.of_forall fun n => (hU2 n).sub hV2) hPow2
  have hE2 : Tendsto (fun n => eLpNorm (u (sigma n)-v) 2 (lebesgue N))
      atTop (𝓝 (0 : ℝ≥0∞)) := by simpa only [ENNReal.ofReal_ofNat] using hE2raw
  have hEq := CriticalProfile.eLpNorm_tendsto_zero_of_power_error hp2.q_pos
    (Eventually.of_forall fun n => (hUq n).sub hvad.2) hPowq
  exact ⟨sigma, hsigma, v, wv, hvn, hvnz, hvmeas, hpoint, hvad, hAeq, hBeq, hDv,
    hL2, hPowq, hE2, hEq⟩

end TfcTf000.NearNewtonNoLoss
end S02
