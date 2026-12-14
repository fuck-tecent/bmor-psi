import Conjectures.Tfc.Tf009.NewtonInverseEndpoint
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Actual compact Newton profiles with equal support radii

F027 / G4b. A smooth coefficient-state map gives a uniform state Lipschitz
bound on each compact positive-radius box. Actual inverse states supply
all box bounds and the endpoint derivatives. Gronwall then gives equality
below the smaller center; the actual center inverse limit forces the center
heights to agree. This is IVP uniqueness for proved common endpoint data.
-/

noncomputable section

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
