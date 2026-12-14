import Conjectures.Tfc.Tf009.NearNewtonAnchor
import Conjectures.Tfc.Tf009.P2NearNewtonLinearization
import Conjectures.Tfc.Tf009.P2NearNewtonNonlinearMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Contracting

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Actual p2 Newton anchors and the literal threshold equation

F046 / TF009, kernel-map Sections1,3-4. The generic original Newton tail
and weighted representation are reused at their exact all-p scope. The
new consumer pays only the actual p2 threshold fixed point, at every
admissible alpha. It assumes an original ground, not existence of one.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace TfcTf000.P2NearNewtonAnchor

open TfcTf000.NearNewtonSpace TfcTf000.P2NearNewtonScalar TfcTf000.P2NearNewtonNonlinearMap
open TfcTf000.RadialBoundary TfcTf000.SmallSetInteraction

/-- Every actual original p2 ground pays the real threshold fixed point.
The supplied V is only its weighted representation, not an added equation. -/
theorem ground_potential_isFixedPoint {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (sigma : ℝ) (hs : 0 < sigma) (d : ℝ)
    (hd : (params.N : ℝ) < d) (hσ : sigma + params.alpha ≤ (params.N : ℝ))
    (V : WeightedRadial params.N sigma) (hV : physical sigma V = potential params u) :
    nonlinearMap hu.isAdmissible.1 hu.isAdmissible.q_gt_two hqUpper sigma hs d
      hu.isAdmissible.alpha_pos hu.isAdmissible.alpha_lt_N hd hσ V = V := by
  apply physical_injective sigma
  rw [physical_nonlinearMap, hV]
  funext x
  unfold densityPotential potential
  apply integral_congr_ae
  filter_upwards [ground_density_ae_threshold w hu hp2] with y hy
  rw [hy]
  simp only [potential]

/-- An actual original Newton ground supplies a nonzero weighted fixed point.
There is no new weighted-bound, support-radius, or prescribed-mass premise. -/
theorem ground_newton_anchor {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (sigma : ℝ) (hs : 0 < sigma) (d : ℝ)
    (hd : (params.N : ℝ) < d) (hσ : sigma + 2 < (params.N : ℝ)) :
    ∃ V : WeightedRadial params.N sigma,
      physical sigma V = potential params u ∧ V ≠ 0 ∧
      nonlinearMap hu.isAdmissible.1 hu.isAdmissible.q_gt_two hqUpper sigma hs d
        (by norm_num : 0 < (2 : ℝ))
        (by exact_mod_cast (by omega : 2 < params.N)) hd hσ.le V = V := by
  obtain ⟨V, hV, hVne⟩ := TfcTf000.NearNewtonAnchor.ground_potential_weighted_exists
    hu hN ha w hs.le (by linarith : sigma < (params.N : ℝ)-2)
  refine ⟨V, hV, hVne, ?_⟩
  have hmargin : sigma + params.alpha ≤ (params.N : ℝ) := by
    simpa only [ha] using hσ.le
  simpa only [ha] using
    ground_potential_isFixedPoint w hu hp2 hqUpper sigma hs d hd hmargin V hV

end TfcTf000.P2NearNewtonAnchor
end
end


section

/-!
# The actual p2 local integral branch

F046 / TF009, kernel-map Section4. The p2 weighted anchor and genuine
compact-Jacobi Fredholm inverse pay the real correction-map inputs.
The complete generic closed-ball contraction is copied literally from
the accepted NearNewtonLocalBranch. Every nearby real fixed point in
one nonzero ball is covered. Original every-ground capture remains a
distinct source obligation; no branch-entry premise is inserted here.
-/

noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction

namespace TfcTf000.P2NearNewtonLocalBranch

open TfcTf000.NearNewtonSpace TfcTf000.P2NearNewtonNonlinearMap
open TfcTf000.P2NearNewtonAnchor TfcTf000.P2NearNewtonLinearization
open TfcTf000.NearNewtonRieszParameter
open TfcTf000.NearNewtonNonlinearMap (parameterRieszMap)

section Correction

variable {N : ℕ} {q : ℝ} (hN : 1 ≤ N) (hq : 2 < q) (hqUpper : q < 4)
variable (sigma : ℝ) (hs : 0 < sigma) (d : ℝ)
variable {a c e b : ℝ} (ha : 0 < a) (hac : a < c) (heb : e < b)
variable (hbN : b < (N : ℝ)) (hd : (N : ℝ) < d)
variable (hσ : sigma + b ≤ (N : ℝ))

/-- The original residual correction uses the actual real bounded inverse. -/
def correction
    (E : WeightedRadial N sigma ≃L[ℝ] WeightedRadial N sigma)
    (alpha : Icc c e) (V : WeightedRadial N sigma) : WeightedRadial N sigma :=
  V - E.symm (V - parameterNonlinearMap hN hq hqUpper sigma hs d
    ha hac heb hbN hd hσ alpha V)

/-- The derived correction derivative in the inherited weighted Banach norm. -/
def correctionDerivative
    (E : WeightedRadial N sigma ≃L[ℝ] WeightedRadial N sigma)
    (alpha : Icc c e) (V : WeightedRadial N sigma) :
    WeightedRadial N sigma →L[ℝ] WeightedRadial N sigma :=
  1 - E.symm.toContinuousLinearMap.comp
    (1 - parameterNonlinearDerivative hN hq hqUpper sigma hs d
      ha hac heb hbN hd hσ alpha V)

/-- Native TVS remainder transport derives the derivative on all real inputs. -/
theorem correction_hasFDerivAt
    (E : WeightedRadial N sigma ≃L[ℝ] WeightedRadial N sigma)
    (alpha : Icc c e) (V : WeightedRadial N sigma) :
    HasFDerivAt (correction hN hq hqUpper sigma hs d ha hac heb hbN hd hσ E alpha)
      (correctionDerivative hN hq hqUpper sigma hs d ha hac heb hbN hd hσ E alpha V) V := by
  apply HasFDerivAt.of_isLittleOTVS
  have hrem := (parameterNonlinearMap_hasFDerivAt hN hq hqUpper sigma hs d
    ha hac heb hbN hd hσ alpha V).isLittleOTVS
  have hmap := E.symm.toContinuousLinearMap.isBigOTVS_comp
    (f := fun W : WeightedRadial N sigma =>
      parameterNonlinearMap hN hq hqUpper sigma hs d ha hac heb hbN hd hσ alpha W -
        parameterNonlinearMap hN hq hqUpper sigma hs d ha hac heb hbN hd hσ alpha V -
        parameterNonlinearDerivative hN hq hqUpper sigma hs d ha hac heb hbN hd hσ alpha V (W - V))
    (l := 𝓝 V)
  exact (hmap.trans_isLittleOTVS hrem).congr_left (fun W => by
    simp only [Function.comp_def, correction, correctionDerivative,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      sub_apply, one_apply_eq_self, map_sub]
    abel)

/-- Correction fixed points are exactly the literal Gamma integral fixed points. -/
theorem correction_fixed_iff
    (E : WeightedRadial N sigma ≃L[ℝ] WeightedRadial N sigma)
    (alpha : Icc c e) (V : WeightedRadial N sigma) :
    correction hN hq hqUpper sigma hs d ha hac heb hbN hd hσ E alpha V = V ↔
      parameterNonlinearMap hN hq hqUpper sigma hs d ha hac heb hbN hd hσ alpha V = V := by
  unfold correction
  constructor
  · intro h
    have hz : E.symm (V - parameterNonlinearMap hN hq hqUpper sigma hs d
        ha hac heb hbN hd hσ alpha V) = 0 := sub_eq_self.mp h
    have hz' : V - parameterNonlinearMap hN hq hqUpper sigma hs d
        ha hac heb hbN hd hσ alpha V = 0 := by
      apply E.symm.injective
      simpa only [map_zero] using hz
    exact (sub_eq_zero.mp hz').symm
  · intro h
    simp only [h, sub_self, map_zero, sub_zero]

end Correction

/-- The literal accepted generic declaration and proof; its inputs are paid below. -/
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
      _ ≤ ((1 : ℝ) / 2) * ‖V - V0‖ + radius / 2 := by
        exact add_le_add (hLip V hV V0 hV0S) hbaseBound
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

/-- The original p2 Newton ground pays both the anchor and actual inverse.
The single nonzero ball precedes every nearby real integral fixed point. -/
theorem ground_newton_local_integral_branch
    {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (halpha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (sigma : ℝ) (hs : 0 < sigma) (d : ℝ)
    {a c e b : ℝ} (ha : 0 < a) (hac : a < c) (hc2 : c < 2) (h2e : 2 < e)
    (heb : e < b) (hbN : b < (params.N : ℝ))
    (hd : (params.N : ℝ) < d) (hσ : sigma + b ≤ (params.N : ℝ)) :
    ∃ V2 : WeightedRadial params.N sigma,
      physical sigma V2 = potential params u ∧
      ∃ delta radius : ℝ, 0 < delta ∧ 0 < radius ∧ radius < ‖V2‖ / 2 ∧
        ∀ alpha : Icc c e, |alpha.1 - 2| < delta →
          ∃! V : WeightedRadial params.N sigma,
            ‖V - V2‖ ≤ radius ∧
              parameterNonlinearMap hu.isAdmissible.1 hu.isAdmissible.q_gt_two
                hqUpper sigma hs d ha hac heb hbN hd hσ alpha V = V := by
  have hσ2 : sigma + 2 < (params.N : ℝ) := by linarith
  obtain ⟨V2, hV2, hV2ne, hV2fix⟩ :=
    ground_newton_anchor w hu hN halpha hp2 hqUpper sigma hs d hd hσ2
  obtain ⟨E, hE⟩ := ground_newton_linearization_equiv
    w hu hN halpha hp2 hqUpper sigma hs d hd hσ2 V2 hV2
  let alpha2 : Icc c e := ⟨2, hc2.le, h2e.le⟩
  have hce : c ≤ e := hc2.le.trans h2e.le
  let T := parameterNonlinearMap hu.isAdmissible.1 hu.isAdmissible.q_gt_two
    hqUpper sigma hs d ha hac heb hbN hd hσ
  let D := parameterNonlinearDerivative hu.isAdmissible.1 hu.isAdmissible.q_gt_two
    hqUpper sigma hs d ha hac heb hbN hd hσ
  let R := correction hu.isAdmissible.1 hu.isAdmissible.q_gt_two
    hqUpper sigma hs d ha hac heb hbN hd hσ E
  let RD := correctionDerivative hu.isAdmissible.1 hu.isAdmissible.q_gt_two
    hqUpper sigma hs d ha hac heb hbN hd hσ E
  have hT : Continuous (fun z : Icc c e × WeightedRadial params.N sigma => T z.1 z.2) :=
    parameterNonlinearMap_joint_continuous hu.isAdmissible.1 hu.isAdmissible.q_gt_two
      hqUpper sigma hs d ha hac heb hbN hd hσ hce
  have hD : Continuous (fun z : Icc c e × WeightedRadial params.N sigma => D z.1 z.2) :=
    parameterNonlinearDerivative_joint_continuous hu.isAdmissible.1 hu.isAdmissible.q_gt_two
      hqUpper sigma hs d ha hac heb hbN hd hσ hce
  have hR : Continuous (fun z : Icc c e × WeightedRadial params.N sigma => R z.1 z.2) := by
    change Continuous (fun z : Icc c e × WeightedRadial params.N sigma =>
      z.2 - E.symm (z.2 - T z.1 z.2))
    exact continuous_snd.sub (E.symm.continuous.comp (continuous_snd.sub hT))
  have hRD : Continuous (fun z : Icc c e × WeightedRadial params.N sigma => RD z.1 z.2) := by
    change Continuous (fun z : Icc c e × WeightedRadial params.N sigma =>
      1 - E.symm.toContinuousLinearMap.comp (1 - D z.1 z.2))
    exact continuous_const.sub (continuous_const.clm_comp (continuous_const.sub hD))
  have hT2 : T alpha2 V2 = V2 := by
    simpa only [T, parameterNonlinearMap, parameterRieszMap, intervalRieszMap,
      nonlinearMap, alpha2] using hV2fix
  have hR2 : R alpha2 V2 = V2 :=
    (correction_fixed_iff hu.isAdmissible.1 hu.isAdmissible.q_gt_two
      hqUpper sigma hs d ha hac heb hbN hd hσ E alpha2 V2).mpr hT2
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
    exact (correction_hasFDerivAt hu.isAdmissible.1 hu.isAdmissible.q_gt_two
      hqUpper sigma hs d ha hac heb hbN hd hσ E alpha V).isLittleOTVS
  obtain ⟨delta, radius, hdelta, hradius, hradnorm, hbranch⟩ :=
    uniform_local_fixedPoint R RD hR hRD hderiv alpha2 V2 hV2ne hR2 hRD2
  refine ⟨V2, hV2, delta, radius, hdelta, hradius, hradnorm, ?_⟩
  intro alpha halphaNear
  have hdist : dist alpha alpha2 < delta := by
    simpa only [Subtype.dist_eq, Real.dist_eq, alpha2] using halphaNear
  obtain ⟨V, ⟨hVnorm, hRfix⟩, huniq⟩ := hbranch alpha hdist
  refine ⟨V, ⟨hVnorm, ?_⟩, ?_⟩
  · exact (correction_fixed_iff hu.isAdmissible.1 hu.isAdmissible.q_gt_two
      hqUpper sigma hs d ha hac heb hbN hd hσ E alpha V).mp hRfix
  · intro W hW
    exact huniq W ⟨hW.1, (correction_fixed_iff hu.isAdmissible.1 hu.isAdmissible.q_gt_two
      hqUpper sigma hs d ha hac heb hbN hd hσ E alpha W).mpr hW.2⟩

end TfcTf000.P2NearNewtonLocalBranch
end
end
