import Conjectures.Tfc.Tf026.N07NewtonKernelIntegral
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

-- Adapted from Conjectures.Tfc.Tf002.* in Goldbach Proofs
-- (Apache-2.0, commit 243c7a8980cd5688cb28803d8a461ec88d290945),
-- adapted to build directly on Conjectures.Tfc.Tf007.

/-!
# Subcritical Newton ground-state uniqueness infrastructure (Part 1)

Adapted from the subcritical branch of `Conjectures.Tfc.Tf002`
(`NewtonInverseEndpoint`, `NewtonCompactIVP` box Lipschitz bound,
`NewtonInteriorIVP`, `NewtonInteriorIdentity`, `NewtonCenterUniqueness`,
and `NewtonTailUniqueness`) to build directly on `Conjectures.Tfc.Tf007`
under `namespace TF026.Subcritical`.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace TF026.Subcritical

open TfcTf000
open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal
open TfcTf000.NewtonDifferentiation TfcTf000.NewtonMonotonicity TfcTf000.NewtonCompact
open TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive TfcTf000.NewtonInverseRadius
open TfcTf000.NewtonInverseEquation TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonTail
open TfcTf000.NewtonSubcriticalTailInputs TfcTf000.OriginalPositiveInverse

/-! ## Section 1: Inverse state regularity and box Lipschitz estimate -/

/-- The literal inverse state, with its actual derivative as second coordinate. -/
def inverseState (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (t : ℝ) : ℝ × ℝ :=
  (inverseRadius params u theta t, deriv (inverseRadius params u theta) t)

/-- The source inverse vector field. -/
def inverseField (params : Parameters) (t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.2, ((params.N : ℝ) - 1) / y.1 * y.2 ^ 2 + sourceReaction params t * y.2 ^ 3)

/-- Actual C1 potential regularity pays continuity of the level speed. -/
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
strict positive level range. -/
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

/-- Actual continuity of both coordinates of the inverse state. -/
theorem ground_inverseState_continuousAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    ContinuousAt (inverseState params u theta) t := by
  exact (ground_inverseRadius_hasDerivAt hu hN ha w theta ht htA).continuousAt.prodMk
    (ground_inverseRadius_deriv_continuousAt hu hN ha w theta ht htA)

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

/-- Uniform Lipschitz regularity in the state coordinates on a compact positive-radius box. -/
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
  have hdist : dist (sourceReaction params t, x) (sourceReaction params t, y) = dist x y := by
    change max (dist (sourceReaction params t) (sourceReaction params t)) (dist x y) = dist x y
    rw [dist_self, max_eq_right dist_nonneg]
  have h := hK.dist_le_mul _ hx' _ hy'
  rw [hdist] at h
  simpa only [coefficientField, inverseField] using h

/-! ## Section 2: Interior Cauchy uniqueness for the actual inverse system -/

private theorem ground_sourceLevel_nonneg {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) : 0 ≤ sourceLevel params := by
  by_cases hp2 : params.p < 2
  · simp only [sourceLevel, hp2, ↓reduceIte, le_refl]
  · simpa only [sourceLevel, hp2, ↓reduceIte] using
      (ground_compact_level_pos hu w (le_of_not_gt hp2) theta).le

/-- Both actual inverse-state derivatives at every strictly interior level. -/
theorem ground_inverseState_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseState params u theta)
      (inverseField params t (inverseState params u theta t)) t := by
  have ht0 := (ground_sourceLevel_nonneg hu w theta).trans_lt ht
  have hr := (ground_inverseRadius_hasDerivAt hu hN ha w theta ht0 htA).differentiableAt.hasDerivAt
  exact hr.prodMk (ground_inverseRadius_hasDerivAt_deriv hu hN ha w theta ht htA)

private theorem ground_inverseState_mem_interior_box {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {a b eps U C : ℝ} (ha0 : 0 < a) (hb : b < potential params u 0)
    (heps : eps ≤ inverseRadius params u theta b)
    (hU : inverseRadius params u theta a ≤ U)
    (hC : ∀ t ∈ Icc a b, ‖inverseState params u theta t‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc a b) :
    inverseState params u theta t ∈ Icc eps U ×ˢ Icc (-C) C := by
  have ht0 := ha0.trans_le ht.1
  have haA := (ht.1.trans ht.2).trans_lt hb
  have hb0 := ha0.trans_le (ht.1.trans ht.2)
  have hlo := (ground_inverseRadius_strictAntiOn hu hN ha w theta).antitoneOn
    (show t ∈ Ioc (0 : ℝ) (potential params u 0) from ⟨ht0, (ht.2.trans_lt hb).le⟩)
    (show b ∈ Ioc (0 : ℝ) (potential params u 0) from ⟨hb0, hb.le⟩) ht.2
  have hhi := (ground_inverseRadius_strictAntiOn hu hN ha w theta).antitoneOn
    (show a ∈ Ioc (0 : ℝ) (potential params u 0) from ⟨ha0, haA.le⟩)
    (show t ∈ Ioc (0 : ℝ) (potential params u 0) from ⟨ht0, (ht.2.trans_lt hb).le⟩) ht.1
  have hz : ‖(inverseState params u theta t).2‖ ≤ C :=
    (norm_snd_le (inverseState params u theta t)).trans (hC t ht)
  exact ⟨⟨heps.trans hlo, hhi.trans hU⟩,
    abs_le.mp (by simpa only [Real.norm_eq_abs] using hz)⟩

private theorem ground_inverseState_eqOn_Icc_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {a b c : ℝ}
    (ha1 : sourceLevel params < a) (hb1 : b < potential params u1 0)
    (hb2 : b < potential params u2 0) (hc : c ∈ Ioo a b)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    EqOn (inverseState params u1 theta1) (inverseState params u2 theta2) (Icc a b) := by
  have ha0 := (ground_sourceLevel_nonneg hu1 w1 theta1).trans_lt ha1
  have hc1 : ContinuousOn (inverseState params u1 theta1) (Icc a b) := by
    intro t ht
    exact (ground_inverseState_continuousAt hu1 hN ha w1 theta1 (ha0.trans_le ht.1)
      (ht.2.trans_lt hb1)).continuousWithinAt
  have hc2 : ContinuousOn (inverseState params u2 theta2) (Icc a b) := by
    intro t ht
    exact (ground_inverseState_continuousAt hu2 hN ha w2 theta2 (ha0.trans_le ht.1)
      (ht.2.trans_lt hb2)).continuousWithinAt
  have hF : ContinuousOn (sourceReaction params) (Icc a b) :=
    (sourceReaction_continuousOn hu1.isAdmissible).mono
      (fun _ ht => mem_Ici.mpr (ha1.le.trans ht.1))
  obtain ⟨CF, hCF⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  let C : ℝ := max (max CF C1) (max C2 1)
  have hFbound : ∀ t ∈ Icc a b, ‖sourceReaction params t‖ ≤ C :=
    fun t ht => (hCF t ht).trans ((le_max_left CF C1).trans (le_max_left _ _))
  have h1bound : ∀ t ∈ Icc a b, ‖inverseState params u1 theta1 t‖ ≤ C :=
    fun t ht => (hC1 t ht).trans ((le_max_right CF C1).trans (le_max_left _ _))
  have h2bound : ∀ t ∈ Icc a b, ‖inverseState params u2 theta2 t‖ ≤ C :=
    fun t ht => (hC2 t ht).trans ((le_max_left C2 1).trans (le_max_right _ _))
  let eps : ℝ := min (inverseRadius params u1 theta1 b) (inverseRadius params u2 theta2 b)
  have hb0 := ha0.trans (hc.1.trans hc.2)
  have heps : 0 < eps := lt_min
    (ground_inverseRadius_pos hu1 w1 theta1 hb0 hb1)
    (ground_inverseRadius_pos hu2 w2 theta2 hb0 hb2)
  let U : ℝ := max (inverseRadius params u1 theta1 a) (inverseRadius params u2 theta2 a)
  obtain ⟨K, hK⟩ := inverseField_lipschitzOnWith_on_box params (U := U) (C := C) heps
  have hstate1 : ∀ t ∈ Icc a b,
      inverseState params u1 theta1 t ∈ Icc eps U ×ˢ Icc (-C) C := fun t ht =>
    ground_inverseState_mem_interior_box hu1 hN ha w1 theta1 ha0 hb1 (min_le_left _ _)
      (le_max_left _ _) h1bound ht
  have hstate2 : ∀ t ∈ Icc a b,
      inverseState params u2 theta2 t ∈ Icc eps U ×ˢ Icc (-C) C := fun t ht =>
    ground_inverseState_mem_interior_box hu2 hN ha w2 theta2 ha0 hb2 (min_le_right _ _)
      (le_max_right _ _) h2bound ht
  exact ODE_solution_unique_of_mem_Icc
    (s := fun _ => Icc eps U ×ˢ Icc (-C) C)
    (fun t ht => hK t (hFbound t ⟨ht.1.le, ht.2.le⟩)) hc hc1
    (fun t ht => ground_inverseState_hasDerivAt hu1 hN ha w1 theta1 (ha1.trans ht.1)
      (ht.2.trans hb1)) (fun t ht => hstate1 t ⟨ht.1.le, ht.2.le⟩) hc2
    (fun t ht => ground_inverseState_hasDerivAt hu2 hN ha w2 theta2 (ha1.trans ht.1)
      (ht.2.trans hb2)) (fun t ht => hstate2 t ⟨ht.1.le, ht.2.le⟩) heq

/-- Actual interior Cauchy data determine the whole actual inverse state on
the common strict level range. -/
theorem ground_inverseState_eqOn_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    EqOn (inverseState params u1 theta1) (inverseState params u2 theta2)
      (Ioo (sourceLevel params) (min (potential params u1 0) (potential params u2 0))) := by
  intro t ht
  let a : ℝ := (sourceLevel params + min c t) / 2
  let b : ℝ := (max c t + min (potential params u1 0) (potential params u2 0)) / 2
  have hmin : sourceLevel params < min c t := lt_min hc0 ht.1
  have hmax : max c t < min (potential params u1 0) (potential params u2 0) :=
    max_lt (lt_min hc1 hc2) ht.2
  have ha' : sourceLevel params < a := by dsimp only [a]; linarith
  have hac : a < c := by dsimp only [a]; linarith [min_le_left c t]
  have hat : a < t := by dsimp only [a]; linarith [min_le_right c t]
  have hbc : c < b := by dsimp only [b]; linarith [le_max_left c t]
  have hbt : t < b := by dsimp only [b]; linarith [le_max_right c t]
  have hb' : b < min (potential params u1 0) (potential params u2 0) := by
    dsimp only [b]; linarith
  exact ground_inverseState_eqOn_Icc_of_interior_data hu1 hu2 hN ha w1 w2 theta1 theta2
    ha' (hb'.trans_le (min_le_left _ _)) (hb'.trans_le (min_le_right _ _))
    ⟨hac, hbc⟩ heq ⟨hat.le, hbt.le⟩

private theorem ground_center_not_lt_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c)
    (hA : potential params u1 0 < potential params u2 0) : False := by
  have hstate := ground_inverseState_eqOn_of_interior_data hu1 hu2 hN ha w1 w2 theta1 theta2
    hc0 hc1 hc2 heq
  have hbeta := ground_center_above_sourceLevel hu1 hN ha w1 theta1
  have ht0 := hu1.isSolution.potential_pos hu1.isAdmissible (0 : Space params.N)
  have hsame : inverseRadius params u1 theta1 =ᶠ[𝓝[<] potential params u1 0]
      inverseRadius params u2 theta2 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hbeta).filter_mono nhdsWithin_le_nhds] with t ht hbt
    apply congrArg Prod.fst (hstate (x := t) _)
    exact ⟨hbt, by simpa only [min_eq_left hA.le] using mem_Iio.mp ht⟩
  have hz : Tendsto (inverseRadius params u2 theta2) (𝓝[<] potential params u1 0) (𝓝 0) :=
    (ground_inverseRadius_tendsto_center hu1 hN ha w1 theta1).congr' hsame
  have hv : Tendsto (inverseRadius params u2 theta2) (𝓝[<] potential params u1 0)
      (𝓝 (inverseRadius params u2 theta2 (potential params u1 0))) :=
    (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 hA).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  exact (ground_inverseRadius_pos hu2 w2 theta2 ht0 hA).ne' (tendsto_nhds_unique hv hz)

/-- Equal actual interior radius/slope data also force the actual center heights to coincide. -/
theorem ground_center_eq_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    potential params u1 0 = potential params u2 0 := by
  exact le_antisymm
    (le_of_not_gt (fun h => ground_center_not_lt_of_interior_data hu2 hu1 hN ha w2 w1
      theta2 theta1 hc0 hc2 hc1 heq.symm h))
    (le_of_not_gt (fun h => ground_center_not_lt_of_interior_data hu1 hu2 hN ha w1 w2
      theta1 theta2 hc0 hc1 hc2 heq h))

/-! ## Section 3: Subcritical interior identity and transversality -/

private theorem potential_at_norm_ray {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    (x : Space params.N) : potential params u x = rayPotential params u theta ‖x‖ := by
  by_cases hx : x = 0
  · simp only [hx, norm_zero, rayPotential, zero_smul]
  · have hn := norm_pos_iff.mpr hx
    have hline : ‖x‖ • theta.1 ≠ 0 := norm_pos_iff.mp (by
      rw [norm_positive_smul_sphere theta hn]
      exact hn)
    rw [solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx,
      rayPotential, solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hline,
      norm_positive_smul_sphere theta hn]

private theorem ground_potential_eq_subcritical_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N) {c : ℝ}
    (hc0 : sourceLevel params < c) (hc1 : c < potential params u1 0)
    (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    potential params u1 = potential params u2 := by
  have hstate := ground_inverseState_eqOn_of_interior_data hu1 hu2 hN ha w1 w2
    theta1 theta2 hc0 hc1 hc2 heq
  have hA := ground_center_eq_of_interior_data hu1 hu2 hN ha w1 w2
    theta1 theta2 hc0 hc1 hc2 heq
  funext x
  by_cases hx : x = 0
  · simpa only [hx] using hA
  · let t := potential params u1 x
    have hn := norm_pos_iff.mpr hx
    have hfull1 := potential_at_norm_ray hu1 hN ha w1 theta1 x
    have hfull2 := potential_at_norm_ray hu2 hN ha w2 theta2 x
    have ht0 : 0 < t := hu1.isSolution.potential_pos hu1.isAdmissible x
    have ht : sourceLevel params < t := by
      simpa only [sourceLevel, hp2, ↓reduceIte] using ht0
    have htA : t < potential params u1 0 := by
      change potential params u1 x < _
      rw [hfull1]
      exact ground_potential_center_gt hu1 hN ha w1 theta1 hn
    have htA2 : t < potential params u2 0 := by simpa only [hA] using htA
    have hi := congrArg Prod.fst (hstate (x := t) ⟨ht, by simpa only [hA, min_self] using htA⟩)
    change inverseRadius params u1 theta1 t = inverseRadius params u2 theta2 t at hi
    have hl : inverseRadius params u1 theta1 t = ‖x‖ := by
      change inverseRadius params u1 theta1 (potential params u1 x) = _
      rw [hfull1]
      exact ground_inverseRadius_left hu1 hN ha w1 theta1 hn.le
    have hr2 : inverseRadius params u2 theta2 t = ‖x‖ := hi.symm.trans hl
    have hv := (ground_inverseRadius_mem_and_right hu2 w2 theta2 ht0 htA2.le).2
    rw [hr2] at hv
    exact hv.symm.trans hfull2.symm

/-- In the subcritical sector, equal actual interior inverse radius/slope data
imply equality of the original ground functions a.e. -/
theorem ground_eq_ae_subcritical_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N) {c : ℝ}
    (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  have hV := ground_potential_eq_subcritical_of_interior_data hu1 hu2 hN ha w1 w2 hp2
    theta1 theta2 hc0 hc1 hc2 heq
  have h1 := (ground_canonical_p_lt_two w1 hu1 hp2).1
  have h2 := (ground_canonical_p_lt_two w2 hu2 hp2).1
  have hrep : positiveGroundRepresentative params u1 = positiveGroundRepresentative params u2 := by
    funext x
    change branchInverse params.p params.q 0 (potential params u1 x) =
      branchInverse params.p params.q 0 (potential params u2 x)
    rw [hV]
  rw [hrep] at h1
  exact h1.trans h2.symm

/-- A zero of the radius difference with zero derivative is equal interior
Cauchy data, hence gives the original a.e. profile identity in `p < 2`. -/
theorem ground_eq_ae_subcritical_of_critical_inverseRadius_zero {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N) {c : ℝ}
    (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (hr : inverseRadius params u1 theta1 c = inverseRadius params u2 theta2 c)
    (hd : deriv (fun t : ℝ => inverseRadius params u1 theta1 t -
      inverseRadius params u2 theta2 t) c = 0) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  have hD1 : HasDerivAt (inverseRadius params u1 theta1)
      (deriv (inverseRadius params u1 theta1) c) c :=
    (ground_inverseState_hasDerivAt hu1 hN ha w1 theta1 hc0 hc1).differentiableAt.fst.hasDerivAt
  have hD2 : HasDerivAt (inverseRadius params u2 theta2)
      (deriv (inverseRadius params u2 theta2) c) c :=
    (ground_inverseState_hasDerivAt hu2 hN ha w2 theta2 hc0 hc2).differentiableAt.fst.hasDerivAt
  have hdz : deriv (inverseRadius params u1 theta1) c -
      deriv (inverseRadius params u2 theta2) c = 0 := by
    rw [← (hD1.sub hD2).deriv]
    exact hd
  exact ground_eq_ae_subcritical_of_interior_data hu1 hu2 hN ha w1 w2 hp2 theta1 theta2
    hc0 hc1 hc2 (Prod.ext hr (sub_eq_zero.mp hdz))

/-- Every actual interior radius zero between distinct subcritical original grounds is
transverse. -/
theorem ground_inverseRadius_zero_transverse_subcritical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N) {c : ℝ}
    (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2)
    (hr : inverseRadius params u1 theta1 c = inverseRadius params u2 theta2 c) :
    deriv (fun t : ℝ => inverseRadius params u1 theta1 t -
      inverseRadius params u2 theta2 t) c ≠ 0 := by
  intro hd
  exact hne (ground_eq_ae_subcritical_of_critical_inverseRadius_zero hu1 hu2 hN ha w1 w2 hp2
    theta1 theta2 hc0 hc1 hc2 hr hd)

/-! ## Section 4: Equal center heights imply a.e. equality (subcritical) -/

private theorem radial_integral_contraction {N : ℕ} (hN : 1 ≤ N)
    {F V1 V2 D1 D2 : ℝ → ℝ} {S : Set ℝ} {K : ℝ≥0} {R : ℝ} (hR : 0 < R)
    (hF : LipschitzOnWith K F S)
    (hc1 : ContinuousOn V1 (Icc 0 R)) (hc2 : ContinuousOn V2 (Icc 0 R))
    (hD1 : ContinuousOn D1 (Icc 0 R)) (hD2 : ContinuousOn D2 (Icc 0 R))
    (hm1 : MapsTo V1 (Icc 0 R) S) (hm2 : MapsTo V2 (Icc 0 R) S)
    (hd1 : ∀ r ∈ Ioo 0 R, HasDerivAt V1 (D1 r) r)
    (hd2 : ∀ r ∈ Ioo 0 R, HasDerivAt V2 (D2 r) r)
    (hi1 : ∀ r ∈ Ioc 0 R,
      D1 r = -(∫ s in (0 : ℝ)..r, s ^ (N - 1) * F (V1 s)) / r ^ (N - 1))
    (hi2 : ∀ r ∈ Ioc 0 R,
      D2 r = -(∫ s in (0 : ℝ)..r, s ^ (N - 1) * F (V2 s)) / r ^ (N - 1))
    (hcenter : V1 0 = V2 0) (hcon : (K : ℝ) * R ^ 2 / (2 * (N : ℝ)) < 1) :
    EqOn V1 V2 (Icc 0 R) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hden : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hsucc
  have hpow (r : ℝ) : (∫ s in (0 : ℝ)..r, s ^ (N - 1)) = r ^ N / (N : ℝ) := by
    simpa only [hsucc, hden, zero_pow (by omega : N ≠ 0), sub_zero] using
      (integral_pow (a := (0 : ℝ)) (b := r) (N - 1))
  obtain ⟨rMax, hrMax, hMax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hR.le) (hc1.sub hc2).norm
  let M : ℝ := ‖V1 rMax - V2 rMax‖
  have hM : 0 ≤ M := norm_nonneg _
  have hbound : ∀ r ∈ Icc 0 R, ‖V1 r - V2 r‖ ≤ M := fun _ hr => hMax hr
  have hFc1 : ContinuousOn (fun r => F (V1 r)) (Icc 0 R) := hF.continuousOn.comp hc1 hm1
  have hFc2 : ContinuousOn (fun r => F (V2 r)) (Icc 0 R) := hF.continuousOn.comp hc2 hm2
  have hweight : Continuous (fun s : ℝ => s ^ (N - 1)) := by fun_prop
  have hdbound : ∀ r ∈ Ioc 0 R, ‖D1 r - D2 r‖ ≤ (K : ℝ) * M * r / (N : ℝ) := by
    intro r hr
    have hw := pow_pos hr.1 (N - 1)
    have hiF1 : IntervalIntegrable (fun s : ℝ => s ^ (N - 1) * F (V1 s)) volume 0 r :=
      ((hweight.continuousOn.mul hFc1).mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc
        hr.1.le
    have hiF2 : IntervalIntegrable (fun s : ℝ => s ^ (N - 1) * F (V2 s)) volume 0 r :=
      ((hweight.continuousOn.mul hFc2).mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc
        hr.1.le
    have hsubtract : (∫ s in (0 : ℝ)..r, s ^ (N - 1) * (F (V1 s) - F (V2 s))) =
        (∫ s in (0 : ℝ)..r, s ^ (N - 1) * F (V1 s)) -
        (∫ s in (0 : ℝ)..r, s ^ (N - 1) * F (V2 s)) := by
      simp only [mul_sub]
      exact intervalIntegral.integral_sub hiF1 hiF2
    have heq : D1 r - D2 r =
        -(∫ s in (0 : ℝ)..r, s ^ (N - 1) * (F (V1 s) - F (V2 s))) / r ^ (N - 1) := by
      rw [hi1 r hr, hi2 r hr, hsubtract]
      ring
    have hJ : ‖(∫ s in (0 : ℝ)..r, s ^ (N - 1) * (F (V1 s) - F (V2 s)))‖ ≤
        (K : ℝ) * M * (r ^ N / (N : ℝ)) := by
      have hb : ∀ᵐ s : ℝ ∂volume, s ∈ Ioc 0 r →
          ‖s ^ (N - 1) * (F (V1 s) - F (V2 s))‖ ≤ (K : ℝ) * M * s ^ (N - 1) := by
        apply Eventually.of_forall
        intro s hs
        have hsR : s ∈ Icc 0 R := ⟨hs.1.le, hs.2.trans hr.2⟩
        have hLip : ‖F (V1 s) - F (V2 s)‖ ≤ (K : ℝ) * ‖V1 s - V2 s‖ := by
          simpa only [dist_eq_norm] using hF.dist_le_mul _ (hm1 hsR) _ (hm2 hsR)
        have hLs := hLip.trans (mul_le_mul_of_nonneg_left (hbound s hsR) K.coe_nonneg)
        calc
          _ = s ^ (N - 1) * ‖F (V1 s) - F (V2 s)‖ := by
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1.le _)]
          _ ≤ s ^ (N - 1) * ((K : ℝ) * M) := mul_le_mul_of_nonneg_left hLs (pow_nonneg hs.1.le _)
          _ = _ := by ring
      have hib : IntervalIntegrable (fun s : ℝ => (K : ℝ) * M * s ^ (N - 1)) volume 0 r :=
        (continuous_const.mul hweight).intervalIntegrable 0 r
      have h := intervalIntegral.norm_integral_le_of_norm_le hr.1.le hb hib
      rwa [intervalIntegral.integral_const_mul, hpow r] at h
    have hp : r ^ N = r ^ (N - 1) * r :=
      (congrArg (fun n : ℕ => r ^ n) hsucc).symm.trans (pow_succ r (N - 1))
    calc
      _ = ‖(∫ s in (0 : ℝ)..r, s ^ (N - 1) * (F (V1 s) - F (V2 s)))‖ / r ^ (N - 1) := by
        simp only [heq, norm_div, norm_neg, Real.norm_eq_abs, abs_of_pos hw]
      _ ≤ ((K : ℝ) * M * (r ^ N / (N : ℝ))) / r ^ (N - 1) :=
        div_le_div_of_nonneg_right hJ hw.le
      _ = _ := by rw [hp]; field_simp [hw.ne', hn.ne']
  have hVbound : ∀ r ∈ Icc 0 R, ‖V1 r - V2 r‖ ≤ (K : ℝ) * M * r ^ 2 / (2 * (N : ℝ)) := by
    intro r hr
    by_cases hz : r = 0
    · subst r
      simp only [hcenter, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
        zero_div, le_refl]
    · have hiD : IntervalIntegrable (fun s => D1 s - D2 s) volume 0 r :=
        ((hD1.sub hD2).mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1
      have hFTC : (∫ s in (0 : ℝ)..r, D1 s - D2 s) = V1 r - V2 r := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
          ((hc1.sub hc2).mono (Icc_subset_Icc le_rfl hr.2))
          (fun s hs => (hd1 s ⟨hs.1, hs.2.trans_le hr.2⟩).sub
            (hd2 s ⟨hs.1, hs.2.trans_le hr.2⟩)) hiD
        dsimp only [Pi.sub_apply] at h
        rw [hcenter, sub_self, sub_zero] at h
        exact h
      have hb : ∀ᵐ s : ℝ ∂volume, s ∈ Ioc 0 r →
          ‖D1 s - D2 s‖ ≤ ((K : ℝ) * M / (N : ℝ)) * s :=
        Eventually.of_forall (fun s hs => by
          have h := hdbound s ⟨hs.1, hs.2.trans hr.2⟩
          convert h using 1; ring)
      have hib : IntervalIntegrable (fun s : ℝ => ((K : ℝ) * M / (N : ℝ)) * s) volume 0 r :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 r
      calc
        _ = ‖(∫ s in (0 : ℝ)..r, D1 s - D2 s)‖ := congrArg norm hFTC.symm
        _ ≤ ∫ s in (0 : ℝ)..r, ((K : ℝ) * M / (N : ℝ)) * s :=
          intervalIntegral.norm_integral_le_of_norm_le hr.1 hb hib
        _ = _ := by
          rw [intervalIntegral.integral_const_mul, integral_id]
          simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
          field_simp [hn.ne']
  have hsquare : rMax ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hrMax.1 hR.le).mpr hrMax.2
  have hmcon : M ≤ ((K : ℝ) * R ^ 2 / (2 * (N : ℝ))) * M := by
    calc
      _ ≤ (K : ℝ) * M * rMax ^ 2 / (2 * (N : ℝ)) := hVbound rMax hrMax
      _ ≤ (K : ℝ) * M * R ^ 2 / (2 * (N : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsquare (mul_nonneg K.coe_nonneg hM))
          (mul_nonneg (by norm_num) hn.le)
      _ = _ := by ring
  have hMzero : M = 0 := by
    by_contra hz
    have hp : 0 < M := lt_of_le_of_ne hM (Ne.symm hz)
    have hlt := mul_lt_mul_of_pos_right hcon hp
    rw [one_mul] at hlt
    exact (hmcon.trans_lt hlt).false
  intro r hr
  have hnorm : ‖V1 r - V2 r‖ = 0 := le_antisymm
    (by simpa only [hMzero] using hbound r hr) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

private theorem ground_ray_continuous {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (theta : UnitSphere params.N) :
    Continuous (rayPotential params u theta) := by
  have hray : Continuous (fun r : ℝ => r • theta.1) := by fun_prop
  change Continuous (fun r : ℝ => potential params u (r • theta.1))
  exact (hu.isSolution.potential_continuous hu.isAdmissible).comp hray

private theorem ground_ray_deriv_continuousOn_nonneg {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    ContinuousOn (deriv (rayPotential params u theta)) (Ici (0 : ℝ)) := by
  intro r hr
  change ContinuousWithinAt (deriv (fun s : ℝ => potential params u (s • theta.1))) (Ici (0 : ℝ)) r
  by_cases hz : r = 0
  · subst r
    exact (ground_hasDerivAt_deriv_center_reaction hu hN ha w theta).continuousAt.continuousWithinAt
  · exact (solution_potential_deriv_continuousAt hu.isSolution hu.isAdmissible hN ha w theta
      (lt_of_le_of_ne (mem_Ici.mp hr) (Ne.symm hz))).continuousWithinAt

private theorem ground_ray_deriv_eq_source_mass {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) (hp2 : params.p < 2) :
    deriv (rayPotential params u theta) r =
      -(∫ s in (0 : ℝ)..r,
          s ^ (params.N - 1) * sourceReaction params (rayPotential params u theta s)) /
        r ^ (params.N - 1) := by
  have hcast : ((params.N - 1 : ℕ) : ℝ) = (params.N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ params.N), Nat.cast_one]
  change deriv (fun s : ℝ => potential params u (s • theta.1)) r = _
  rw [solution_potential_deriv hu.isSolution hu.isAdmissible hN ha w theta hr, radialMass]
  simp only [← hcast, Real.rpow_natCast]
  have heq : (∫ s in (0 : ℝ)..r, s ^ (params.N - 1) * (|w.radial s| ^ params.p)) =
      (∫ s in (0 : ℝ)..r,
        s ^ (params.N - 1) * sourceReaction params (rayPotential params u theta s)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hr.le
    intro s hs
    change s ^ (params.N - 1) * (|w.radial s| ^ params.p) =
      s ^ (params.N - 1) * sourceReaction params (potential params u (s • theta.1))
    rw [ground_density_eq_reaction hu w theta hs.1 (Or.inl hp2)]
  rw [heq]

/-- The actual radial mass formula and local smooth inverse reaction give
identity near the singular center when the actual center heights coincide. -/
theorem ground_ray_eqOn_near_center_of_center_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (heq : potential params u1 0 = potential params u2 0) :
    ∃ R : ℝ, 0 < R ∧
      EqOn (rayPotential params u1 theta1) (rayPotential params u2 theta2) (Icc 0 R) := by
  have hA := ground_center_above_sourceLevel hu1 hN ha w1 theta1
  have hF : ContDiffAt ℝ 1 (sourceReaction params) (potential params u1 0) :=
    (sourceReaction_contDiffAt hu1.isAdmissible hA).of_le (by simp)
  obtain ⟨K, S, hS, hLip⟩ := hF.exists_lipschitzOnWith
  have hc1 := ground_ray_continuous hu1 theta1
  have hc2 := ground_ray_continuous hu2 theta2
  have ht1 : Tendsto (rayPotential params u1 theta1) (𝓝 (0 : ℝ)) (𝓝 (potential params u1 0)) := by
    simpa only [rayPotential, zero_smul] using hc1.tendsto 0
  have ht2 : Tendsto (rayPotential params u2 theta2) (𝓝 (0 : ℝ)) (𝓝 (potential params u1 0)) := by
    simpa only [rayPotential, zero_smul, ← heq] using hc2.tendsto 0
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), rayPotential params u1 theta1 r ∈ S := ht1.eventually hS
  have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), rayPotential params u2 theta2 r ∈ S := ht2.eventually hS
  have hc : Continuous (fun r : ℝ => (K : ℝ) * r ^ 2 / (2 * (params.N : ℝ))) := by fun_prop
  have htC : Tendsto (fun r : ℝ => (K : ℝ) * r ^ 2 / (2 * (params.N : ℝ)))
      (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div] using hc.tendsto 0
  have hcon : ∀ᶠ r in 𝓝 (0 : ℝ), (K : ℝ) * r ^ 2 / (2 * (params.N : ℝ)) < 1 :=
    htC.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  have hpack : ∀ᶠ r in 𝓝 (0 : ℝ), rayPotential params u1 theta1 r ∈ S ∧
      rayPotential params u2 theta2 r ∈ S ∧ (K : ℝ) * r ^ 2 / (2 * (params.N : ℝ)) < 1 := by
    filter_upwards [h1, h2, hcon] with r hr1 hr2 hcr
    exact ⟨hr1, hr2, hcr⟩
  obtain ⟨eps, heps, hball⟩ := Metric.eventually_nhds_iff.mp hpack
  let R : ℝ := eps / 2
  have hR : 0 < R := half_pos heps
  have hhalf : R < eps := half_lt_self heps
  have hgood : ∀ r ∈ Icc 0 R, rayPotential params u1 theta1 r ∈ S ∧
      rayPotential params u2 theta2 r ∈ S ∧ (K : ℝ) * r ^ 2 / (2 * (params.N : ℝ)) < 1 := by
    intro r hr
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    exact hr.2.trans_lt hhalf
  refine ⟨R, hR, radial_integral_contraction (by omega : 1 ≤ params.N) hR hLip
    hc1.continuousOn hc2.continuousOn
    ((ground_ray_deriv_continuousOn_nonneg hu1 hN ha w1 theta1).mono (fun _ ht => ht.1))
    ((ground_ray_deriv_continuousOn_nonneg hu2 hN ha w2 theta2).mono (fun _ ht => ht.1))
    (fun _ ht => (hgood _ ht).1) (fun _ ht => (hgood _ ht).2.1) ?_ ?_ ?_ ?_ ?_
    (hgood R ⟨hR.le, le_rfl⟩).2.2⟩
  · intro r hr
    change HasDerivAt (fun s : ℝ => potential params u1 (s • theta1.1))
      (deriv (fun s : ℝ => potential params u1 (s • theta1.1)) r) r
    exact (solution_potential_hasDerivAt hu1.isSolution hu1.isAdmissible hN ha w1 theta1
      hr.1).differentiableAt.hasDerivAt
  · intro r hr
    change HasDerivAt (fun s : ℝ => potential params u2 (s • theta2.1))
      (deriv (fun s : ℝ => potential params u2 (s • theta2.1)) r) r
    exact (solution_potential_hasDerivAt hu2.isSolution hu2.isAdmissible hN ha w2 theta2
      hr.1).differentiableAt.hasDerivAt
  · intro r hr
    exact ground_ray_deriv_eq_source_mass hu1 hN ha w1 theta1 hr.1 hp2
  · intro r hr
    exact ground_ray_deriv_eq_source_mass hu2 hN ha w2 theta2 hr.1 hp2
  · simpa only [rayPotential, zero_smul] using heq

/-- Equal actual center heights determine the subcritical original ground function a.e. -/
theorem ground_eq_ae_subcritical_of_center_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (heq : potential params u1 0 = potential params u2 0) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  obtain ⟨R, hR, hlocal⟩ :=
    ground_ray_eqOn_near_center_of_center_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 heq
  have hA := ground_center_above_sourceLevel hu1 hN ha w1 theta1
  have ht : Tendsto (rayPotential params u1 theta1) (𝓝[>] (0 : ℝ))
      (𝓝 (potential params u1 0)) := by
    simpa only [rayPotential, zero_smul] using
      ((ground_ray_continuous hu1 theta1).tendsto 0).mono_left nhdsWithin_le_nhds
  have hg : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < r ∧ r < R ∧ sourceLevel params < rayPotential params u1 theta1 r := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds,
      ht.eventually (eventually_gt_nhds hA)] with r hr0 hrR hrV
    exact ⟨mem_Ioi.mp hr0, hrR, hrV⟩
  obtain ⟨r, hr0, hrR, hrV⟩ := hg.exists
  have hval : rayPotential params u1 theta1 r = rayPotential params u2 theta2 r :=
    hlocal ⟨hr0.le, hrR.le⟩
  have hevent : rayPotential params u1 theta1 =ᶠ[𝓝 r] rayPotential params u2 theta2 := by
    filter_upwards [Icc_mem_nhds hr0 hrR] with s hs
    exact hlocal hs
  have hd : deriv (rayPotential params u1 theta1) r = deriv (rayPotential params u2 theta2) r :=
    hevent.deriv_eq
  have ht0 : 0 < rayPotential params u1 theta1 r := hu1.isSolution.potential_pos hu1.isAdmissible _
  have ht1 : rayPotential params u1 theta1 r < potential params u1 0 :=
    ground_potential_center_gt hu1 hN ha w1 theta1 hr0
  have ht2 : rayPotential params u1 theta1 r < potential params u2 0 := by
    rw [hval]
    exact ground_potential_center_gt hu2 hN ha w2 theta2 hr0
  have hleft1 := ground_inverseRadius_left hu1 hN ha w1 theta1 hr0.le
  have hleft2 : inverseRadius params u2 theta2 (rayPotential params u1 theta1 r) = r := by
    rw [hval]
    exact ground_inverseRadius_left hu2 hN ha w2 theta2 hr0.le
  have hspeed : inverseSpeed params u1 theta1 (rayPotential params u1 theta1 r) =
      inverseSpeed params u2 theta2 (rayPotential params u1 theta1 r) := by
    change -deriv (rayPotential params u1 theta1)
        (inverseRadius params u1 theta1 (rayPotential params u1 theta1 r)) =
      -deriv (rayPotential params u2 theta2)
        (inverseRadius params u2 theta2 (rayPotential params u1 theta1 r))
    rw [hleft1, hleft2, hd]
  have hstate : inverseState params u1 theta1 (rayPotential params u1 theta1 r) =
      inverseState params u2 theta2 (rayPotential params u1 theta1 r) := by
    apply Prod.ext
    · change inverseRadius params u1 theta1 (rayPotential params u1 theta1 r) =
        inverseRadius params u2 theta2 (rayPotential params u1 theta1 r)
      rw [hleft1, hleft2]
    · change deriv (inverseRadius params u1 theta1) (rayPotential params u1 theta1 r) =
        deriv (inverseRadius params u2 theta2) (rayPotential params u1 theta1 r)
      rw [(ground_inverseRadius_hasDerivAt hu1 hN ha w1 theta1 ht0 ht1).deriv,
        (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 ht2).deriv, hspeed]
  exact ground_eq_ae_subcritical_of_interior_data hu1 hu2 hN ha w1 w2 hp2 theta1 theta2
    hrV ht1 ht2 hstate

/-! ## Section 5: Equal Newton tail coefficients imply a.e. equality (subcritical) -/

private theorem tail_kernel_nonneg {n r s : ℝ} (hn : 2 < n)
    (hr : 0 < r) (hrs : r ≤ s) :
    0 ≤ r ^ (2 - n) * s ^ (n - 1) - s := by
  have hs : 0 < s := hr.trans_le hrs
  have hpow := Real.rpow_le_rpow hr.le hrs (sub_pos.mpr hn).le
  have hpi : r ^ (2 - n) * r ^ (n - 2) = 1 := by
    rw [← Real.rpow_add hr, show 2 - n + (n - 2) = 0 by ring, Real.rpow_zero]
  have hrat : 1 ≤ r ^ (2 - n) * s ^ (n - 2) := by
    rw [← hpi]
    exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hr.le _)
  have hsrow : s ^ (n - 1) = s ^ (n - 2) * s := by
    calc
      _ = s ^ ((n - 2) + 1) := by congr 1; ring
      _ = s ^ (n - 2) * s ^ (1 : ℝ) := Real.rpow_add hs _ _
      _ = _ := by rw [Real.rpow_one]
  rw [hsrow]
  nlinarith

private theorem tail_kernel_power {n a r : ℝ} (hn : 2 < n)
    (ha : n < a) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) (Ioi r) ∧
      r ^ (n - 2) / (n - 2) *
        (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) =
          r ^ (n - a) / ((a - n) * (a - 2)) := by
  have hna : n - 1 - a < -1 := by linarith
  have h2a : 1 - a < -1 := by linarith
  have hI1 := integrableOn_Ioi_rpow_of_lt hna hr
  have hI2 := integrableOn_Ioi_rpow_of_lt h2a hr
  have heq : EqOn (fun s : ℝ => (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a))
      (fun s : ℝ => r ^ (2 - n) * s ^ (n - 1 - a) - s ^ (1 - a)) (Ioi r) := by
    intro s hs
    have hs0 := hr.trans (mem_Ioi.mp hs)
    calc
      _ = r ^ (2 - n) * (s ^ (n - 1) * s ^ (-a)) - s ^ (1 : ℝ) * s ^ (-a) := by
        rw [Real.rpow_one]
        ring
      _ = _ := by
        rw [← Real.rpow_add hs0, ← Real.rpow_add hs0,
          show n - 1 + -a = n - 1 - a by ring, show (1 : ℝ) + -a = 1 - a by ring]
  have hI : IntegrableOn (fun s : ℝ => (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) (Ioi r) :=
    IntegrableOn.congr_fun ((hI1.const_mul (r ^ (2 - n))).sub hI2) heq.symm measurableSet_Ioi
  refine ⟨hI, ?_⟩
  have hInt : (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) =
      r ^ (2 - n) * (-r ^ (n - a) / (n - a)) - (-r ^ (2 - a) / (2 - a)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => heq hs),
      integral_sub (hI1.const_mul _) hI2, integral_const_mul,
      integral_Ioi_rpow_of_lt hna hr, integral_Ioi_rpow_of_lt h2a hr,
      show n - 1 - a + 1 = n - a by ring, show (1 : ℝ) - a + 1 = 2 - a by ring]
  have hpi : r ^ (n - 2) * r ^ (2 - n) = 1 := by
    rw [← Real.rpow_add hr, show n - 2 + (2 - n) = 0 by ring, Real.rpow_zero]
  have hpa : r ^ (n - 2) * r ^ (2 - a) = r ^ (n - a) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  rw [hInt]
  calc
    _ = (-(r ^ (n - 2) * r ^ (2 - n)) * r ^ (n - a) / (n - a) +
        (r ^ (n - 2) * r ^ (2 - a)) / (2 - a)) / (n - 2) := by ring
    _ = (-r ^ (n - a) / (n - a) + r ^ (n - a) / (2 - a)) / (n - 2) := by
      rw [hpi, hpa]
      ring
    _ = _ := by
      field_simp [(sub_pos.mpr hn).ne', (sub_pos.mpr ha).ne',
        (sub_neg.mpr ha).ne, (sub_neg.mpr (hn.trans ha)).ne,
        (sub_pos.mpr (hn.trans ha)).ne']
      ring

private theorem ground_pair_tail_bound {params : Parameters} {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) :
    ∃ C0 R0 : ℝ, 0 < C0 ∧ 0 < R0 ∧ ∀ r ≥ R0,
      0 < rayPotential params u1 theta1 r ∧ 0 < rayPotential params u2 theta2 r ∧
      rayPotential params u1 theta1 r ≤ C0 * r ^ (2 - (params.N : ℝ)) ∧
      rayPotential params u2 theta2 r ≤ C0 * r ^ (2 - (params.N : ℝ)) := by
  let C0 : ℝ := max (tailCoefficient params u1) (tailCoefficient params u2) + 1
  have hC0 : 0 < C0 := by
    dsimp only [C0]
    linarith [solution_tailCoefficient_pos hu1.isSolution hu1.isAdmissible hN,
      le_max_left (tailCoefficient params u1) (tailCoefficient params u2)]
  have hC1 : tailCoefficient params u1 < C0 := by
    dsimp only [C0]
    linarith [le_max_left (tailCoefficient params u1) (tailCoefficient params u2)]
  have hC2 : tailCoefficient params u2 < C0 := by
    dsimp only [C0]
    linarith [le_max_right (tailCoefficient params u1) (tailCoefficient params u2)]
  have he1 := (solution_potential_scaled_tendsto hu1.isSolution hu1.isAdmissible hN ha w1
    theta1).eventually (eventually_lt_nhds hC1)
  have he2 := (solution_potential_scaled_tendsto hu2.isSolution hu2.isAdmissible hN ha w2
    theta2).eventually (eventually_lt_nhds hC2)
  have he : ∀ᶠ r : ℝ in atTop, 0 < r ∧
      r ^ ((params.N : ℝ) - 2) * rayPotential params u1 theta1 r < C0 ∧
      r ^ ((params.N : ℝ) - 2) * rayPotential params u2 theta2 r < C0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), he1, he2] with r hr h1 h2
    exact ⟨hr, h1, h2⟩
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp he
  refine ⟨C0, R0, hC0, (hR0 R0 le_rfl).1, ?_⟩
  intro r hr
  have h := hR0 r hr
  have hpi : r ^ (2 - (params.N : ℝ)) * r ^ ((params.N : ℝ) - 2) = 1 := by
    rw [← Real.rpow_add h.1, show 2 - (params.N : ℝ) + ((params.N : ℝ) - 2) = 0 by ring,
      Real.rpow_zero]
  have hB1 := mul_le_mul_of_nonneg_left h.2.1.le (Real.rpow_nonneg h.1.le (2 - (params.N : ℝ)))
  have hB2 := mul_le_mul_of_nonneg_left h.2.2.le (Real.rpow_nonneg h.1.le (2 - (params.N : ℝ)))
  rw [← mul_assoc, hpi, one_mul] at hB1 hB2
  exact ⟨hu1.isSolution.potential_pos hu1.isAdmissible _,
    hu2.isSolution.potential_pos hu2.isAdmissible _,
    by simpa only [mul_comm] using hB1, by simpa only [mul_comm] using hB2⟩

/-- Same actual positive tail coefficient gives equality of the actual
potential rays on a genuine complete tail. -/
theorem ground_ray_eqOn_tail_of_tailCoefficient_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (hell : tailCoefficient params u1 = tailCoefficient params u2) :
    ∃ R : ℝ, 0 < R ∧
      EqOn (rayPotential params u1 theta1) (rayPotential params u2 theta2) (Ici R) := by
  let n : ℝ := params.N
  let k : ℝ := sourceDensityExponent params
  let a : ℝ := (n - 2) * k
  have hn : 2 < n := by dsimp only [n]; exact_mod_cast (by omega : 2 < params.N)
  have hk : 1 < k := (sourceDensityExponent_subcritical_bounds hu1.isAdmissible hN ha hp2).1
  have hna : n < a := by
    have h := (sourceDensityExponent_subcritical_bounds hu1.isAdmissible hN ha hp2).2
    change n + 2 < a at h
    linarith
  have hden : 0 < (a - n) * (a - 2) := mul_pos (sub_pos.mpr hna) (sub_pos.mpr (hn.trans hna))
  obtain ⟨C0, R0, hC0, hR0, hB⟩ := ground_pair_tail_bound hu1 hu2 hN ha w1 w2 theta1 theta2
  let L : ℝ := k * C0 ^ (k - 1)
  have hL : 0 < L := mul_pos (zero_lt_one.trans hk) (Real.rpow_pos_of_pos hC0 _)
  have ht : Tendsto (fun r : ℝ => L * r ^ (n - a) / ((a - n) * (a - 2))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hna)).const_mul L |>.div_const ((a - n) * (a - 2))
    simpa only [neg_sub, mul_zero, zero_div] using h
  have he : ∀ᶠ r : ℝ in atTop, R0 ≤ r ∧ L * r ^ (n - a) / ((a - n) * (a - 2)) < 1 := by
    filter_upwards [eventually_ge_atTop R0, ht.eventually (eventually_lt_nhds zero_lt_one)] with
      r hR hcon
    exact ⟨hR, hcon⟩
  obtain ⟨R, hRR, hcon⟩ := he.exists
  have hR : 0 < R := hR0.trans_le hRR
  let S : Set ℝ :=
    (fun r : ℝ => r ^ (n - 2) *
      ‖rayPotential params u1 theta1 r - rayPotential params u2 theta2 r‖) '' Ici R
  have hS : S.Nonempty := ⟨_, ⟨R, mem_Ici.mpr le_rfl, rfl⟩⟩
  have hSb : BddAbove S := by
    refine ⟨2 * C0, ?_⟩
    rintro b ⟨r, hr, rfl⟩
    have hr0 := hR.trans_le hr
    have hBr := hB r (hRR.trans hr)
    have hpi : r ^ (n - 2) * r ^ (2 - n) = 1 := by
      rw [← Real.rpow_add hr0, show n - 2 + (2 - n) = 0 by ring, Real.rpow_zero]
    have hsum := norm_sub_le (rayPotential params u1 theta1 r) (rayPotential params u2 theta2 r)
    rw [Real.norm_of_nonneg hBr.1.le, Real.norm_of_nonneg hBr.2.1.le] at hsum
    calc
      _ ≤ r ^ (n - 2) * (rayPotential params u1 theta1 r + rayPotential params u2 theta2 r) :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hr0.le _)
      _ ≤ r ^ (n - 2) * (C0 * r ^ (2 - n) + C0 * r ^ (2 - n)) :=
        mul_le_mul_of_nonneg_left (add_le_add hBr.2.2.1 hBr.2.2.2) (Real.rpow_nonneg hr0.le _)
      _ = 2 * C0 := by
        calc
          _ = 2 * C0 * (r ^ (n - 2) * r ^ (2 - n)) := by ring
          _ = _ := by rw [hpi]; ring
  let M : ℝ := sSup S
  have hMb : ∀ r ≥ R,
      r ^ (n - 2) * ‖rayPotential params u1 theta1 r - rayPotential params u2 theta2 r‖ ≤ M :=
    fun r hr => le_csSup hSb ⟨r, hr, rfl⟩
  have hM : 0 ≤ M := (mul_nonneg (Real.rpow_nonneg hR.le _) (norm_nonneg _)).trans (hMb R le_rfl)
  have hF : ∀ s ≥ R,
      ‖sourceReaction params (rayPotential params u1 theta1 s) -
          sourceReaction params (rayPotential params u2 theta2 s)‖ ≤
        L * M * s ^ (-a) := by
    intro s hs
    have hs0 := hR.trans_le hs
    have hBs := hB s (hRR.trans hs)
    have hpi : s ^ (2 - n) * s ^ (n - 2) = 1 := by
      rw [← Real.rpow_add hs0, show 2 - n + (n - 2) = 0 by ring, Real.rpow_zero]
    have hD := mul_le_mul_of_nonneg_left (hMb s hs) (Real.rpow_nonneg hs0.le (2 - n))
    rw [← mul_assoc, hpi, one_mul] at hD
    have hD' : ‖rayPotential params u1 theta1 s - rayPotential params u2 theta2 s‖ ≤
        M * s ^ (2 - n) := by
      simpa only [mul_comm] using hD
    have hpow : (s ^ (2 - n)) ^ (k - 1) * s ^ (2 - n) = s ^ (-a) := by
      rw [← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]
      congr 1
      dsimp only [a]
      ring
    have hLF :=
      sourceReaction_norm_sub_le_power hu1.isAdmissible hp2 hBs.1 hBs.2.1 hBs.2.2.1 hBs.2.2.2
    calc
      _ ≤ (k * (C0 * s ^ (2 - n)) ^ (k - 1)) *
          ‖rayPotential params u1 theta1 s - rayPotential params u2 theta2 s‖ := hLF
      _ ≤ (k * (C0 * s ^ (2 - n)) ^ (k - 1)) * (M * s ^ (2 - n)) :=
        mul_le_mul_of_nonneg_left hD' (mul_nonneg (zero_lt_one.trans hk).le
          (Real.rpow_nonneg (mul_nonneg hC0.le (Real.rpow_nonneg hs0.le _)) _))
      _ = L * M * s ^ (-a) := by
        rw [Real.mul_rpow hC0.le (Real.rpow_nonneg hs0.le _)]
        dsimp only [L]
        calc
          _ = k * C0 ^ (k - 1) * M * ((s ^ (2 - n)) ^ (k - 1) * s ^ (2 - n)) := by ring
          _ = _ := by rw [hpow]
  have hcontract : ∀ r ≥ R,
      r ^ (n - 2) * ‖rayPotential params u1 theta1 r - rayPotential params u2 theta2 r‖ ≤
        (L * R ^ (n - a) / ((a - n) * (a - 2))) * M := by
    intro r hr
    have hr0 := hR.trans_le hr
    have hi1 := ground_subcritical_volterra hu1 hN ha w1 hp2 theta1 hr0
    have hi2 := ground_subcritical_volterra hu2 hN ha w2 hp2 theta2 hr0
    have hpower := tail_kernel_power hn hna hr0
    have hdiff : (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) *
        (sourceReaction params (rayPotential params u1 theta1 s) -
          sourceReaction params (rayPotential params u2 theta2 s))) =
        (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) *
          sourceReaction params (rayPotential params u1 theta1 s)) -
        (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) *
          sourceReaction params (rayPotential params u2 theta2 s)) := by
      simp only [mul_sub]
      exact integral_sub hi1.1 hi2.1
    have hV : rayPotential params u1 theta1 r - rayPotential params u2 theta2 r =
        -(∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) *
          (sourceReaction params (rayPotential params u1 theta1 s) -
            sourceReaction params (rayPotential params u2 theta2 s))) / (n - 2) := by
      rw [hi1.2, hi2.2, hell, hdiff]
      ring
    have hmajor : IntegrableOn
        (fun s : ℝ => L * M * ((r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a))) (Ioi r) :=
      hpower.1.const_mul (L * M)
    have hJ : ‖(∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) *
          (sourceReaction params (rayPotential params u1 theta1 s) -
            sourceReaction params (rayPotential params u2 theta2 s)))‖ ≤
        ∫ s in Ioi r, L * M * ((r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) := by
      apply norm_integral_le_of_norm_le hmajor
      apply (ae_restrict_iff' measurableSet_Ioi).mpr
      apply Eventually.of_forall
      intro s hs
      have hsr := mem_Ioi.mp hs
      have hker := tail_kernel_nonneg hn hr0 hsr.le
      calc
        _ = (r ^ (2 - n) * s ^ (n - 1) - s) *
          ‖sourceReaction params (rayPotential params u1 theta1 s) -
            sourceReaction params (rayPotential params u2 theta2 s)‖ := by
          rw [norm_mul, Real.norm_of_nonneg hker]
        _ ≤ (r ^ (2 - n) * s ^ (n - 1) - s) * (L * M * s ^ (-a)) :=
          mul_le_mul_of_nonneg_left (hF s (hr.trans hsr.le)) hker
        _ = _ := by ring
    have hpowR : r ^ (n - a) ≤ R ^ (n - a) :=
      Real.rpow_le_rpow_of_nonpos hR hr (sub_neg.mpr hna).le
    calc
      _ = (r ^ (n - 2) / (n - 2)) * ‖(∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) *
          (sourceReaction params (rayPotential params u1 theta1 s) -
            sourceReaction params (rayPotential params u2 theta2 s)))‖ := by
        rw [hV, norm_div, norm_neg, Real.norm_of_nonneg (sub_pos.mpr hn).le]
        ring
      _ ≤ (r ^ (n - 2) / (n - 2)) *
          (∫ s in Ioi r, L * M * ((r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a))) :=
        mul_le_mul_of_nonneg_left hJ (div_nonneg (Real.rpow_nonneg hr0.le _) (sub_pos.mpr hn).le)
      _ = L * M * ((r ^ (n - 2) / (n - 2)) *
          (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a))) := by
        rw [integral_const_mul]
        ring
      _ = L * M * (r ^ (n - a) / ((a - n) * (a - 2))) := by rw [hpower.2]
      _ ≤ L * M * (R ^ (n - a) / ((a - n) * (a - 2))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpowR hden.le) (mul_nonneg hL.le hM)
      _ = _ := by ring
  have hMc : M ≤ (L * R ^ (n - a) / ((a - n) * (a - 2))) * M := by
    apply csSup_le hS
    rintro b ⟨r, hr, rfl⟩
    exact hcontract r hr
  have hMz : M = 0 := by nlinarith
  refine ⟨R, hR, ?_⟩
  intro r hr
  have hw := Real.rpow_pos_of_pos (hR.trans_le hr) (n - 2)
  have hnorm : ‖rayPotential params u1 theta1 r - rayPotential params u2 theta2 r‖ = 0 := by
    have h := hMb r hr
    rw [hMz] at h
    nlinarith [norm_nonneg (rayPotential params u1 theta1 r - rayPotential params u2 theta2 r)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Exact original prescribed-tail uniqueness in the subcritical sector. -/
theorem ground_eq_ae_subcritical_of_tailCoefficient_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (hell : tailCoefficient params u1 = tailCoefficient params u2) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  obtain ⟨R, hR, hsame⟩ :=
    ground_ray_eqOn_tail_of_tailCoefficient_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hell
  let r : ℝ := R + 1
  have hr : 0 < r := by dsimp only [r]; linarith
  have hrR : R < r := by dsimp only [r]; linarith
  have hval : rayPotential params u1 theta1 r = rayPotential params u2 theta2 r := hsame hrR.le
  have hevent : rayPotential params u1 theta1 =ᶠ[𝓝 r] rayPotential params u2 theta2 := by
    filter_upwards [Ioi_mem_nhds hrR] with s hs
    exact hsame (mem_Ioi.mp hs).le
  have hd : deriv (rayPotential params u1 theta1) r = deriv (rayPotential params u2 theta2) r :=
    hevent.deriv_eq
  have ht0 : 0 < rayPotential params u1 theta1 r := hu1.isSolution.potential_pos hu1.isAdmissible _
  have ht : sourceLevel params < rayPotential params u1 theta1 r := by
    simpa only [sourceLevel, hp2, ↓reduceIte] using ht0
  have ht1 : rayPotential params u1 theta1 r < potential params u1 0 :=
    ground_potential_center_gt hu1 hN ha w1 theta1 hr
  have ht2 : rayPotential params u1 theta1 r < potential params u2 0 := by
    rw [hval]
    exact ground_potential_center_gt hu2 hN ha w2 theta2 hr
  have hleft1 := ground_inverseRadius_left hu1 hN ha w1 theta1 hr.le
  have hleft2 : inverseRadius params u2 theta2 (rayPotential params u1 theta1 r) = r := by
    rw [hval]
    exact ground_inverseRadius_left hu2 hN ha w2 theta2 hr.le
  have hspeed : inverseSpeed params u1 theta1 (rayPotential params u1 theta1 r) =
      inverseSpeed params u2 theta2 (rayPotential params u1 theta1 r) := by
    change -deriv (rayPotential params u1 theta1)
        (inverseRadius params u1 theta1 (rayPotential params u1 theta1 r)) =
      -deriv (rayPotential params u2 theta2)
        (inverseRadius params u2 theta2 (rayPotential params u1 theta1 r))
    rw [hleft1, hleft2, hd]
  have hstate : inverseState params u1 theta1 (rayPotential params u1 theta1 r) =
      inverseState params u2 theta2 (rayPotential params u1 theta1 r) := by
    apply Prod.ext
    · change inverseRadius params u1 theta1 (rayPotential params u1 theta1 r) =
        inverseRadius params u2 theta2 (rayPotential params u1 theta1 r)
      rw [hleft1, hleft2]
    · change deriv (inverseRadius params u1 theta1) (rayPotential params u1 theta1 r) =
        deriv (inverseRadius params u2 theta2) (rayPotential params u1 theta1 r)
      rw [(ground_inverseRadius_hasDerivAt hu1 hN ha w1 theta1 ht0 ht1).deriv,
        (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 ht2).deriv, hspeed]
  exact ground_eq_ae_subcritical_of_interior_data hu1 hu2 hN ha w1 w2 hp2 theta1 theta2
    ht ht1 ht2 hstate

end TF026.Subcritical
