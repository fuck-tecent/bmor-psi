import Conjectures.Tfc.Tf004.OriginalRepresentatives
import Conjectures.Tfc.Tf009.NewtonCompactIVP
import Conjectures.Tfc.Tf009.NewtonOriginal
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Interior Cauchy uniqueness for the actual original inverse system

F027 / G5 prerequisite. This concerns equal actual radius/slope data at a
strictly interior level in all original p regimes. Actual continuity and
strict inverse monotonicity pay the compact-box bounds. No critical-zero
exclusion, prescribed inverse profile, or shooting uniqueness is assumed.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInteriorIVP

open TfcTf000.NewtonRepresentation TfcTf000.NewtonCompact TfcTf000.NewtonReaction
open TfcTf000.NewtonPrimitive TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation
open TfcTf000.NewtonInverseEndpoint TfcTf000.NewtonCompactIVP

private theorem ground_sourceLevel_nonneg {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) : 0 ≤ sourceLevel params := by
  by_cases hp2 : params.p < 2
  · simp only [sourceLevel, if_pos hp2, le_refl]
  · simpa only [sourceLevel, if_neg hp2] using
      (ground_compact_level_pos hu w (le_of_not_gt hp2) theta).le

/-- Both actual inverse-state derivatives at every strictly interior level,
with the literal G4.2 field and no additional function-space assumption. -/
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
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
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
the common strict level range in all original p sectors. -/
theorem ground_inverseState_eqOn_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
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
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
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
    (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 hA).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact (ground_inverseRadius_pos hu2 w2 theta2 ht0 hA).ne' (tendsto_nhds_unique hv hz)

/-- Equal actual interior radius/slope data also force the actual center
heights to coincide. This conclusion does not assume center IVP uniqueness. -/
theorem ground_center_eq_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    potential params u1 0 = potential params u2 0 := by
  exact le_antisymm
    (le_of_not_gt (fun h => ground_center_not_lt_of_interior_data hu2 hu1 hN ha w2 w1
      theta2 theta1 hc0 hc2 hc1 heq.symm h))
    (le_of_not_gt (fun h => ground_center_not_lt_of_interior_data hu1 hu2 hN ha w1 w2
      theta1 theta2 hc0 hc1 hc2 heq h))

end TfcTf000.NewtonInteriorIVP
end
end


section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Return from the compact Newton IVP to the original functions

F027 / G4b. Same actual support radius gives equal ray potentials by the
proved IVP argument. The literal Newton formula gives full-space potential
equality; the frozen original branch representatives give equality of the
original ground functions almost everywhere. No assigned witness value at
zero or at its support radius is used.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonCompactIdentity

open TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal TfcTf000.NewtonInverseRadius
open TfcTf000.NewtonCompactIVP TfcTf000.OriginalPositiveInverse

private theorem solution_potential_eq_ray {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    (x : Space params.N) :
    potential params u x = rayPotential params u theta ‖x‖ := by
  by_cases hx : x = 0
  · simp only [hx, norm_zero, rayPotential, zero_smul]
  · have hn := norm_pos_iff.mpr hx
    have hline : ‖x‖ • theta.1 ≠ 0 := norm_pos_iff.mp (by
      rw [norm_positive_smul_sphere theta hn]
      exact hn)
    rw [solution_potential_eq_newton hu hp hN ha w hx, rayPotential,
      solution_potential_eq_newton hu hp hN ha w hline,
      norm_positive_smul_sphere theta hn]

/-- The unchanged full-space Gamma potentials are equal, not just their
values along the chosen rays. -/
theorem ground_potential_eq_of_supportRadius_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hR : w1.supportRadius = w2.supportRadius) :
    potential params u1 = potential params u2 := by
  funext x
  calc
    potential params u1 x = rayPotential params u1 theta1 ‖x‖ :=
      solution_potential_eq_ray hu1.isSolution hu1.isAdmissible hN ha w1 theta1 x
    _ = rayPotential params u2 theta2 ‖x‖ :=
      ground_rayPotential_eq_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hR
        (norm_nonneg x)
    _ = potential params u2 x :=
      (solution_potential_eq_ray hu2.isSolution hu2.isAdmissible hN ha w2 theta2 x).symm

/-- G4b's original compact-profile conclusion. The same actual radius
determines one original ground function almost everywhere in both compact
p sectors, by the original proved branch selection. -/
theorem ground_eq_ae_of_supportRadius_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hR : w1.supportRadius = w2.supportRadius) : u1 =ᵐ[lebesgue params.N] u2 := by
  have hV := ground_potential_eq_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hR
  rcases eq_or_lt_of_le hp2 with hp | hp
  · have h1 := (ground_canonical_p_eq_two w1 hu1 hp.symm).1
    have h2 := (ground_canonical_p_eq_two w2 hu2 hp.symm).1
    have hrep : quadraticGroundRepresentative (params := params) w1 =
        quadraticGroundRepresentative (params := params) w2 := by
      simp only [quadraticGroundRepresentative, hR, hV]
    rw [hrep] at h1
    exact h1.trans h2.symm
  · have h1 := (ground_canonical_p_gt_two w1 hu1 hp).1
    have h2 := (ground_canonical_p_gt_two w2 hu2 hp).1
    have hrep : jumpGroundRepresentative (params := params) w1 =
        jumpGroundRepresentative (params := params) w2 := by
      simp only [jumpGroundRepresentative, hR, hV]
    rw [hrep] at h1
    exact h1.trans h2.symm

/-- Distinct compact original ground functions therefore have different
actual support radii. This is the exact G4b exclusion used later in G5. -/
theorem ground_supportRadius_ne_of_distinct {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) : w1.supportRadius ≠ w2.supportRadius := by
  intro hR
  exact hne (ground_eq_ae_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hR)

end TfcTf000.NewtonCompactIdentity
end
end


section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Actual interior inverse data determine the original ground function

F027 / G5. The proved interior IVP result returns to the original functions:
compact inverse limits give equal actual support radii; subcritical inverse
identities give equal full potentials and the original positive branch.
This pays the exclusion of a nontransverse interior inverse-radius zero.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInteriorIdentity

open TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal TfcTf000.NewtonMonotonicity
open TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonInverseRadius
open TfcTf000.NewtonInverseEndpoint TfcTf000.NewtonInteriorIVP TfcTf000.NewtonCompactIdentity
open TfcTf000.OriginalPositiveInverse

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

/-- Compact endpoint limits turn the actual interior Cauchy identity into
equality of the ACTUAL original support radii. -/
theorem ground_supportRadius_eq_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N) {c : ℝ}
    (hc0 : sourceLevel params < c) (hc1 : c < potential params u1 0)
    (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    w1.supportRadius = w2.supportRadius := by
  have hstate := ground_inverseState_eqOn_of_interior_data hu1 hu2 hN ha w1 w2
    theta1 theta2 hc0 hc1 hc2 heq
  have hbeta : compactLevel params < min (potential params u1 0) (potential params u2 0) :=
    lt_min (ground_compact_center_gt_level hu1 hN ha w1 hp2 theta1)
      (ground_compact_center_gt_level hu2 hN ha w2 hp2 theta2)
  have hsame : inverseRadius params u1 theta1 =ᶠ[𝓝[>] compactLevel params]
      inverseRadius params u2 theta2 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hbeta).filter_mono nhdsWithin_le_nhds] with t ht htA
    apply congrArg Prod.fst (hstate (x := t) _)
    exact ⟨by simpa only [sourceLevel, if_neg (not_lt_of_ge hp2)] using mem_Ioi.mp ht, htA⟩
  exact tendsto_nhds_unique
    ((ground_inverseRadius_tendsto_compact_boundary hu1 hN ha w1 hp2 theta1).congr' hsame)
    (ground_inverseRadius_tendsto_compact_boundary hu2 hN ha w2 hp2 theta2)

private theorem ground_potential_eq_subcritical_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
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
      simpa only [sourceLevel, if_pos hp2] using ht0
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

/-- In all original admissible p sectors, equal actual interior inverse
radius/slope data imply equality of the original ground functions a.e. -/
theorem ground_eq_ae_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  rcases lt_or_ge params.p 2 with hp2 | hp2
  · have hV := ground_potential_eq_subcritical_of_interior_data hu1 hu2 hN ha w1 w2 hp2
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
  · exact ground_eq_ae_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2
      (ground_supportRadius_eq_of_interior_data hu1 hu2 hN ha w1 w2 hp2 theta1 theta2
        hc0 hc1 hc2 heq)

/-- A zero of the radius difference with zero derivative is genuine equal
interior Cauchy data, hence gives the original a.e. profile identity. -/
theorem ground_eq_ae_of_critical_inverseRadius_zero {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (hr : inverseRadius params u1 theta1 c = inverseRadius params u2 theta2 c)
    (hd : deriv (fun t : ℝ => inverseRadius params u1 theta1 t - inverseRadius params u2 theta2 t) c = 0) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  have hD1 : HasDerivAt (inverseRadius params u1 theta1)
      (deriv (inverseRadius params u1 theta1) c) c :=
    (ground_inverseState_hasDerivAt hu1 hN ha w1 theta1 hc0 hc1).differentiableAt.fst.hasDerivAt
  have hD2 : HasDerivAt (inverseRadius params u2 theta2)
      (deriv (inverseRadius params u2 theta2) c) c :=
    (ground_inverseState_hasDerivAt hu2 hN ha w2 theta2 hc0 hc2).differentiableAt.fst.hasDerivAt
  have hdz : deriv (inverseRadius params u1 theta1) c - deriv (inverseRadius params u2 theta2) c = 0 := by
    rw [← (hD1.sub hD2).deriv]
    exact hd
  exact ground_eq_ae_of_interior_data hu1 hu2 hN ha w1 w2 theta1 theta2 hc0 hc1 hc2
    (Prod.ext hr (sub_eq_zero.mp hdz))

/-- Every actual interior radius zero between distinct original grounds is
transverse. No such exclusion is an input to this original consumer. -/
theorem ground_inverseRadius_zero_transverse {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2)
    (hr : inverseRadius params u1 theta1 c = inverseRadius params u2 theta2 c) :
    deriv (fun t : ℝ => inverseRadius params u1 theta1 t - inverseRadius params u2 theta2 t) c ≠ 0 := by
  intro hd
  exact hne (ground_eq_ae_of_critical_inverseRadius_zero hu1 hu2 hN ha w1 w2 theta1 theta2
    hc0 hc1 hc2 hr hd)

end TfcTf000.NewtonInteriorIdentity
end
end
