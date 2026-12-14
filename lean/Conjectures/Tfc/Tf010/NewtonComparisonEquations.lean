import Conjectures.Tfc.Tf010.NewtonLevelPohozaev
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Actual inverse-radius and Pohozaev differences in G5

F027 / G5.1--G5.3. Every differential input comes from the literal original
Gamma potential and its proved inverse equation. The conditional critical
point statements concern actual radius differences, not a prescribed ODE
solution. No positivity, crossing configuration, or uniqueness is assumed.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace TfcTf000.NewtonComparisonEquations

open TfcTf000.NewtonRepresentation TfcTf000.NewtonCompact TfcTf000.NewtonReaction
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonPrimitive
open TfcTf000.NewtonPohozaev TfcTf000.NewtonLevelPohozaev

def radiusDifference (params : Parameters) (u1 u2 : Profile params.N)
    (theta1 theta2 : UnitSphere params.N) (t : ℝ) : ℝ :=
  inverseRadius params u1 theta1 t - inverseRadius params u2 theta2 t

def pohozaevDifference (params : Parameters) (u1 u2 : Profile params.N)
    (theta1 theta2 : UnitSphere params.N) (t : ℝ) : ℝ :=
  actualInverseY params u1 theta1 t - actualInverseY params u2 theta2 t

private theorem ground_level_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {t : ℝ} (ht : sourceLevel params < t) : 0 < t := by
  by_cases hp2 : params.p < 2
  · simpa only [sourceLevel, if_pos hp2] using ht
  · have hbeta := ground_compact_level_pos hu w (le_of_not_gt hp2) theta
    exact hbeta.trans (by simpa only [sourceLevel, if_neg hp2] using ht)

/-- The actual d'= -1/w1 + 1/w2 identity, on the common interior. -/
theorem ground_radiusDifference_hasDerivAt {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0) :
    HasDerivAt (radiusDifference params u1 u2 theta1 theta2)
      (-1 / inverseSpeed params u1 theta1 t - (-1 / inverseSpeed params u2 theta2 t)) t := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  exact (ground_inverseRadius_hasDerivAt hu1 hN ha w1 theta1 ht0 ht1).sub
    (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 ht2)

/-- The literal derivative is also the difference of the actual inverse derivatives. -/
theorem ground_radiusDifference_deriv_eq_sub {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0) :
    deriv (radiusDifference params u1 u2 theta1 theta2) t =
      deriv (inverseRadius params u1 theta1) t - deriv (inverseRadius params u2 theta2) t := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  rw [(ground_radiusDifference_hasDerivAt hu1 hu2 hN ha w1 w2 theta1 theta2 ht ht1 ht2).deriv,
    (ground_inverseRadius_hasDerivAt hu1 hN ha w1 theta1 ht0 ht1).deriv,
    (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 ht2).deriv]

/-- Positive actual speeds factor d' without adding a sign premise. -/
theorem ground_radiusDifference_deriv_eq_ratio {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0) :
    deriv (radiusDifference params u1 u2 theta1 theta2) t =
      (inverseSpeed params u1 theta1 t - inverseSpeed params u2 theta2 t) /
        (inverseSpeed params u1 theta1 t * inverseSpeed params u2 theta2 t) := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  have hw1 := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 ht1
  have hw2 := ground_inverseSpeed_pos hu2 hN ha w2 theta2 ht0 ht2
  rw [(ground_radiusDifference_hasDerivAt hu1 hu2 hN ha w1 w2 theta1 theta2 ht ht1 ht2).deriv]
  field_simp [hw1.ne', hw2.ne'] <;> ring

/-- G5's speed ordering follows from the genuine d' equation. -/
theorem ground_radiusDifference_deriv_neg_iff {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0) :
    deriv (radiusDifference params u1 u2 theta1 theta2) t < 0 ↔
      inverseSpeed params u1 theta1 t < inverseSpeed params u2 theta2 t := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  have hw1 := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 ht1
  have hw2 := ground_inverseSpeed_pos hu2 hN ha w2 theta2 ht0 ht2
  rw [ground_radiusDifference_deriv_eq_ratio hu1 hu2 hN ha w1 w2 theta1 theta2 ht ht1 ht2,
    div_lt_iff₀ (mul_pos hw1 hw2), zero_mul, sub_neg]

/-- At an actual critical point the original speeds coincide. -/
theorem ground_inverseSpeed_eq_at_radiusDifference_critical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0)
    (hc : deriv (radiusDifference params u1 u2 theta1 theta2) t = 0) :
    inverseSpeed params u1 theta1 t = inverseSpeed params u2 theta2 t := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  have hw1 := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 ht1
  have hw2 := ground_inverseSpeed_pos hu2 hN ha w2 theta2 ht0 ht2
  have hzero := (ground_radiusDifference_deriv_eq_ratio hu1 hu2 hN ha w1 w2 theta1 theta2
    ht ht1 ht2).symm.trans hc
  have hnum := (div_eq_iff (mul_ne_zero hw1.ne' hw2.ne')).mp hzero
  exact sub_eq_zero.mp (by simpa only [zero_mul] using hnum)

/-- Actual G5.1, proved by subtracting the two original inverse second equations. -/
theorem ground_radiusDifference_hasDerivAt_deriv_at_critical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0)
    (hc : deriv (radiusDifference params u1 u2 theta1 theta2) t = 0) :
    HasDerivAt (deriv (radiusDifference params u1 u2 theta1 theta2))
      (((params.N : ℝ) - 1) *
        (1 / inverseRadius params u1 theta1 t - 1 / inverseRadius params u2 theta2 t) *
        (deriv (inverseRadius params u1 theta1) t) ^ 2) t := by
  have hsame : deriv (inverseRadius params u1 theta1) t =
      deriv (inverseRadius params u2 theta2) t := by
    have h := ground_radiusDifference_deriv_eq_sub hu1 hu2 hN ha w1 w2 theta1 theta2 ht ht1 ht2
    rw [hc] at h
    exact sub_eq_zero.mp h.symm
  have h : HasDerivAt (fun s : ℝ => deriv (inverseRadius params u1 theta1) s -
      deriv (inverseRadius params u2 theta2) s)
      (((params.N : ℝ) - 1) *
        (1 / inverseRadius params u1 theta1 t - 1 / inverseRadius params u2 theta2 t) *
        (deriv (inverseRadius params u1 theta1) t) ^ 2) t := by
    apply ((ground_inverseRadius_hasDerivAt_deriv hu1 hN ha w1 theta1 ht ht1).sub
      (ground_inverseRadius_hasDerivAt_deriv hu2 hN ha w2 theta2 ht ht2)).congr_deriv
    rw [← hsame]
    ring
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht, Iio_mem_nhds ht1, Iio_mem_nhds ht2] with s hs hs1 hs2
  exact ground_radiusDifference_deriv_eq_sub hu1 hu2 hN ha w1 w2 theta1 theta2
    (mem_Ioi.mp hs) (mem_Iio.mp hs1) (mem_Iio.mp hs2)

/-- Every actual negative critical radius difference has positive second derivative. -/
theorem ground_radiusDifference_second_deriv_pos_at_negative_critical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0)
    (hc : deriv (radiusDifference params u1 u2 theta1 theta2) t = 0)
    (hd : radiusDifference params u1 u2 theta1 theta2 t < 0) :
    0 < deriv (deriv (radiusDifference params u1 u2 theta1 theta2)) t := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  have hr1 := ground_inverseRadius_pos hu1 w1 theta1 ht0 ht1
  have hw1 := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 ht1
  have hz : deriv (inverseRadius params u1 theta1) t < 0 := by
    rw [(ground_inverseRadius_hasDerivAt hu1 hN ha w1 theta1 ht0 ht1).deriv]
    exact div_neg_of_neg_of_pos (by norm_num) hw1
  have hn : (1 : ℝ) < params.N := by exact_mod_cast (by omega : 1 < params.N)
  have hlt : inverseRadius params u1 theta1 t < inverseRadius params u2 theta2 t := sub_neg.mp hd
  rw [(ground_radiusDifference_hasDerivAt_deriv_at_critical hu1 hu2 hN ha w1 w2
    theta1 theta2 ht ht1 ht2 hc).deriv]
  exact mul_pos (mul_pos (sub_pos.mpr hn) (sub_pos.mpr (one_div_lt_one_div_of_lt hr1 hlt)))
    (sq_pos_of_ne_zero hz.ne)

/-- Every actual positive critical radius difference has negative second derivative. -/
theorem ground_radiusDifference_second_deriv_neg_at_positive_critical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0)
    (hc : deriv (radiusDifference params u1 u2 theta1 theta2) t = 0)
    (hd : 0 < radiusDifference params u1 u2 theta1 theta2 t) :
    deriv (deriv (radiusDifference params u1 u2 theta1 theta2)) t < 0 := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  have hr2 := ground_inverseRadius_pos hu2 w2 theta2 ht0 ht2
  have hw1 := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 ht1
  have hz : deriv (inverseRadius params u1 theta1) t < 0 := by
    rw [(ground_inverseRadius_hasDerivAt hu1 hN ha w1 theta1 ht0 ht1).deriv]
    exact div_neg_of_neg_of_pos (by norm_num) hw1
  have hn : (1 : ℝ) < params.N := by exact_mod_cast (by omega : 1 < params.N)
  have hlt : inverseRadius params u2 theta2 t < inverseRadius params u1 theta1 t := sub_pos.mp hd
  rw [(ground_radiusDifference_hasDerivAt_deriv_at_critical hu1 hu2 hN ha w1 w2
    theta1 theta2 ht ht1 ht2 hc).deriv]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sub_pos.mpr hn) (sub_neg.mpr (one_div_lt_one_div_of_lt hr2 hlt)))
    (sq_pos_of_ne_zero hz.ne)

/-- Actual G5.2 retains and cancels exactly the shared K term. -/
theorem ground_pohozaevDifference_eq_at_critical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0)
    (hc : deriv (radiusDifference params u1 u2 theta1 theta2) t = 0) :
    pohozaevDifference params u1 u2 theta1 theta2 t =
      radiusDifference params u1 u2 theta1 theta2 t *
        (inverseSpeed params u1 theta1 t / 2 + sourcePrimitive params t / inverseSpeed params u1 theta1 t) := by
  have hsame := ground_inverseSpeed_eq_at_radiusDifference_critical hu1 hu2 hN ha w1 w2
    theta1 theta2 ht ht1 ht2 hc
  simp only [pohozaevDifference, actualInverseY, levelY, radiusDifference, ← hsame]
  ring

/-- Actual G5.3 consumes both proved original Y equations without introducing
an independent difference equation or dropping the common Phi term. -/
theorem ground_pohozaevDifference_hasDerivAt {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0) :
    HasDerivAt (pohozaevDifference params u1 u2 theta1 theta2)
      (sourceReaction params t / (inverseSpeed params u1 theta1 t) ^ 2 *
        pohozaevDifference params u1 u2 theta1 theta2 t +
       sourceReaction params t * actualInverseY params u2 theta2 t *
        (1 / (inverseSpeed params u1 theta1 t) ^ 2 - 1 / (inverseSpeed params u2 theta2 t) ^ 2)) t := by
  exact level_difference_hasDerivAt
    (ground_inverseY_hasDerivAt hu1 hN ha w1 theta1 ht ht1)
    (ground_inverseY_hasDerivAt hu2 hN ha w2 theta2 ht ht2)

end TfcTf000.NewtonComparisonEquations
