import Conjectures.Tfc.Tf010.NearNewtonNemytskii
import Conjectures.Tfc.Tf010.NearNewtonRieszParameter
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Lipschitz

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# The actual signed nonlinear Gamma map and its joint derivative

F043 / TF008, weighted-map Section 3. This composes the passed signed C1
Nemytskii map with the passed literal Gamma convolution. The physical
formula and its bounded real derivative are conclusions. Only kernel alpha
varies in the parameter family; params fixes the original p and q. Joint
continuity uses the proved operator-norm parameter bound. No alpha
derivative, positive open cone or all-ground capture is assumed.
-/

noncomputable section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace TfcTf000.NearNewtonNonlinearMap

open TfcTf000.NearNewtonSpace TfcTf000.NearNewtonScalar TfcTf000.NearNewtonNemytskii
open TfcTf000.NearNewtonRieszMap TfcTf000.NearNewtonRieszParameter
open TfcTf000.NewtonSourceAsymptotics TfcTf000.SmallSetInteraction

variable {params : Parameters} (hp : params.IsAdmissible) (hp2 : params.p < 2)
variable (sigma : ℝ) (hs : 0 ≤ sigma)

section FixedAlpha

variable {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (params.N : ℝ))
variable (hd : (params.N : ℝ) < sourceDensityExponent params * sigma)
variable (hσ : sigma + alpha ≤ (params.N : ℝ))

/-- Original signed T_alpha(V)=I_alpha*F(V) in the unchanged weighted space. -/
def nonlinearMap (V : WeightedRadial params.N sigma) : WeightedRadial params.N sigma :=
  rieszMap (sigma := sigma) hp.1 ha haN hd hσ (nemytskii params hp hp2 sigma hs V)

/-- The actual real bounded derivative candidate; no differentiability premise. -/
def nonlinearDerivative (V : WeightedRadial params.N sigma) :
    WeightedRadial params.N sigma →L[ℝ] WeightedRadial params.N sigma :=
  (rieszMap (sigma := sigma) hp.1 ha haN hd hσ).comp
    (derivativeMap params hp hp2 sigma hs V)

theorem physical_nonlinearMap (V : WeightedRadial params.N sigma) :
    physical sigma (nonlinearMap hp hp2 sigma hs ha haN hd hσ V) =
      densityPotential params.N alpha (fun x => signedReaction params (physical sigma V x)) := by
  unfold nonlinearMap
  rw [physical_rieszMap]
  congr 1
  funext x
  exact physical_nemytskii hp hp2 sigma hs V x

theorem physical_nonlinearDerivative (V Z : WeightedRadial params.N sigma) :
    physical sigma (nonlinearDerivative hp hp2 sigma hs ha haN hd hσ V Z) =
      densityPotential params.N alpha
        (fun x => signedReactionDerivative params (physical sigma V x) * physical sigma Z x) := by
  change physical sigma (rieszMap (sigma := sigma) hp.1 ha haN hd hσ
    (derivativeMap params hp hp2 sigma hs V Z)) = _
  rw [physical_rieszMap]
  congr 1
  funext x
  exact physical_derivativeMap hp hp2 sigma hs V Z x

theorem nonlinearMap_hasFDerivAt (V : WeightedRadial params.N sigma) :
    HasFDerivAt (nonlinearMap hp hp2 sigma hs ha haN hd hσ)
      (nonlinearDerivative hp hp2 sigma hs ha haN hd hσ V) V := by
  apply HasFDerivAt.of_isLittleOTVS
  have hrem := (nemytskii_hasFDerivAt hp hp2 sigma hs V).isLittleOTVS
  have hmap := (rieszMap (sigma := sigma) hp.1 ha haN hd hσ).isBigOTVS_comp
    (f := fun W : WeightedRadial params.N sigma =>
      nemytskii params hp hp2 sigma hs W - nemytskii params hp hp2 sigma hs V -
        derivativeMap params hp hp2 sigma hs V (W - V)) (l := 𝓝 V)
  exact (hmap.trans_isLittleOTVS hrem).congr_left (fun W => by
    simp only [Function.comp_def, nonlinearMap, nonlinearDerivative,
      ContinuousLinearMap.comp_apply, map_sub])

/-- C1 holds on all real inputs, including zero and negative physical levels. -/
theorem nonlinearMap_contDiff_one :
    ContDiff ℝ 1 (nonlinearMap hp hp2 sigma hs ha haN hd hσ) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨nonlinearDerivative hp hp2 sigma hs ha haN hd hσ, ?_,
    nonlinearMap_hasFDerivAt hp hp2 sigma hs ha haN hd hσ⟩
  change Continuous (fun V : WeightedRadial params.N sigma =>
    (rieszMap (sigma := sigma) hp.1 ha haN hd hσ).comp
      (derivativeMap params hp hp2 sigma hs V))
  exact continuous_const.clm_comp (derivativeMap_continuous hp hp2 sigma hs)

end FixedAlpha

/-- One parameter family of the literal operators on a fixed middle interval. -/
def parameterRieszMap {N : ℕ} (hN : 1 ≤ N) {a c e b d sigma : ℝ}
    (ha : 0 < a) (hac : a < c) (heb : e < b) (hbN : b < (N : ℝ))
    (hd : (N : ℝ) < d) (hσ : sigma + b ≤ (N : ℝ))
    (alpha : Icc c e) : WeightedRadial N d →L[ℝ] WeightedRadial N sigma :=
  intervalRieszMap (sigma := sigma) hN ha hbN hd hσ alpha
    ⟨hac.le.trans alpha.property.1, alpha.property.2.trans heb.le⟩

/-- The already proved real operator-norm Lipschitz estimate pays continuity. -/
theorem parameterRieszMap_continuous {N : ℕ} (hN : 1 ≤ N) {a c e b d sigma : ℝ}
    (ha : 0 < a) (hac : a < c) (hce : c ≤ e) (heb : e < b) (hbN : b < (N : ℝ))
    (hd : (N : ℝ) < d) (hσ : sigma + b ≤ (N : ℝ)) :
    Continuous (parameterRieszMap hN ha hac heb hbN hd hσ) := by
  obtain ⟨C, hC, hbound⟩ := rieszMap_parameter_lipschitz hN ha hac hce heb hbN hd hσ
  let lipConstant : NNReal := NNReal.mk C hC
  have hLip : LipschitzWith lipConstant (parameterRieszMap hN ha hac heb hbN hd hσ) := by
    apply LipschitzWith.of_dist_le_mul
    intro alpha beta
    simpa only [lipConstant, parameterRieszMap, dist_eq_norm, Subtype.dist_eq,
      Real.dist_eq, Real.norm_eq_abs, NNReal.coe_mk] using
      hbound alpha alpha.property beta beta.property
  exact hLip.continuous

section ParameterWindow

variable {a c e b : ℝ} (ha : 0 < a) (hac : a < c) (heb : e < b)
variable (hbN : b < (params.N : ℝ))
variable (hd : (params.N : ℝ) < sourceDensityExponent params * sigma)
variable (hσ : sigma + b ≤ (params.N : ℝ))

/-- Only alpha changes; the original reaction and the shared weight are fixed. -/
def parameterNonlinearMap (alpha : Icc c e) (V : WeightedRadial params.N sigma) :
    WeightedRadial params.N sigma :=
  parameterRieszMap (sigma := sigma) hp.1 ha hac heb hbN hd hσ alpha
    (nemytskii params hp hp2 sigma hs V)

def parameterNonlinearDerivative (alpha : Icc c e) (V : WeightedRadial params.N sigma) :
    WeightedRadial params.N sigma →L[ℝ] WeightedRadial params.N sigma :=
  (parameterRieszMap (sigma := sigma) hp.1 ha hac heb hbN hd hσ alpha).comp
    (derivativeMap params hp hp2 sigma hs V)

/-- Actual joint continuity of the nonlinear map, in the original weighted norm. -/
theorem parameterNonlinearMap_joint_continuous (hce : c ≤ e) :
    Continuous (fun z : Icc c e × WeightedRadial params.N sigma =>
      parameterNonlinearMap hp hp2 sigma hs ha hac heb hbN hd hσ z.1 z.2) := by
  change Continuous (fun z : Icc c e × WeightedRadial params.N sigma =>
    parameterRieszMap (sigma := sigma) hp.1 ha hac heb hbN hd hσ z.1
      (nemytskii params hp hp2 sigma hs z.2))
  exact ((parameterRieszMap_continuous hp.1 ha hac hce heb hbN hd hσ).comp continuous_fst).clm_apply
    ((nemytskii_contDiff_one hp hp2 sigma hs).continuous.comp continuous_snd)

/-- Joint continuity is in bounded derivative norm, not merely pointwise. -/
theorem parameterNonlinearDerivative_joint_continuous (hce : c ≤ e) :
    Continuous (fun z : Icc c e × WeightedRadial params.N sigma =>
      parameterNonlinearDerivative hp hp2 sigma hs ha hac heb hbN hd hσ z.1 z.2) := by
  change Continuous (fun z : Icc c e × WeightedRadial params.N sigma =>
    (parameterRieszMap (sigma := sigma) hp.1 ha hac heb hbN hd hσ z.1).comp
      (derivativeMap params hp hp2 sigma hs z.2))
  exact ((parameterRieszMap_continuous hp.1 ha hac hce heb hbN hd hσ).comp continuous_fst).clm_comp
    ((derivativeMap_continuous hp hp2 sigma hs).comp continuous_snd)

/-- The full real unknown derivative of the exact parameter family. -/
theorem parameterNonlinearMap_hasFDerivAt (alpha : Icc c e)
    (V : WeightedRadial params.N sigma) :
    HasFDerivAt (parameterNonlinearMap hp hp2 sigma hs ha hac heb hbN hd hσ alpha)
      (parameterNonlinearDerivative hp hp2 sigma hs ha hac heb hbN hd hσ alpha V) V := by
  apply HasFDerivAt.of_isLittleOTVS
  have hrem := (nemytskii_hasFDerivAt hp hp2 sigma hs V).isLittleOTVS
  have hmap := (parameterRieszMap (sigma := sigma) hp.1 ha hac heb hbN hd hσ alpha).isBigOTVS_comp
    (f := fun W : WeightedRadial params.N sigma =>
      nemytskii params hp hp2 sigma hs W - nemytskii params hp hp2 sigma hs V -
        derivativeMap params hp hp2 sigma hs V (W - V)) (l := 𝓝 V)
  exact (hmap.trans_isLittleOTVS hrem).congr_left (fun W => by
    simp only [Function.comp_def, parameterNonlinearMap, parameterNonlinearDerivative,
      ContinuousLinearMap.comp_apply, map_sub])

end ParameterWindow

end TfcTf000.NearNewtonNonlinearMap
