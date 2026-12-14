import Conjectures.Tfc.Tf026.N07NewtonComparisonEquations
import Conjectures.Tfc.Tf026.N07NewtonSecondTail
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Original inverse-level second tails with the full common K retained

F027 / G4c, G4.4 and the endpoint input of G5a. Every inverse substitution
uses the actual inverse and its proved right identity. The second flux is
supplied by the actual Newton integral. No rate for K is assumed: the full
literal sourceRatio cancels exactly only in the actual two-profile difference.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInverseSecondTail

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive TfcTf000.NewtonSourceAsymptotics
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonTail
open TfcTf000.NewtonSecondTail TfcTf000.NewtonSubcriticalTailInputs
open TfcTf000.NewtonPohozaev TfcTf000.NewtonLevelPohozaev TfcTf000.NewtonComparisonEquations

private theorem ground_inverse_scaled_level_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => (inverseRadius params u theta t) ^ ((params.N : ℝ) - 2) * t)
      (𝓝[>] 0) (𝓝 (tailCoefficient params u)) := by
  have h := (solution_potential_scaled_tendsto hu.isSolution hu.isAdmissible hN ha w theta).comp
    (ground_inverseRadius_tendsto_zero hu hN ha w theta)
  apply h.congr'
  have hA : 0 < potential params u 0 := hu.isSolution.potential_pos hu.isAdmissible _
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
  change (inverseRadius params u theta t) ^ ((params.N : ℝ) - 2) *
    rayPotential params u theta (inverseRadius params u theta t) = _
  rw [(ground_inverseRadius_mem_and_right hu w theta (mem_Ioi.mp ht) htA.le).2]

/-- The exact actual inverse first-tail powers, including the two radius
powers required by G4c. This is an actual inverse substitution. -/
theorem ground_inverse_radius_power_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) (b : ℝ) :
    Tendsto (fun t : ℝ => (inverseRadius params u theta t) ^ b * t ^ (b / ((params.N : ℝ) - 2)))
      (𝓝[>] 0) (𝓝 ((tailCoefficient params u) ^ (b / ((params.N : ℝ) - 2)))) := by
  have hn : 0 < (params.N : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have h := (ground_inverse_scaled_level_tendsto hu hN ha w theta).rpow_const
    (p := b / ((params.N : ℝ) - 2)) (Or.inl (solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN).ne')
  apply h.congr'
  have hA : 0 < potential params u 0 := hu.isSolution.potential_pos hu.isAdmissible _
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
  have hr := ground_inverseRadius_pos hu w theta (mem_Ioi.mp ht) htA
  rw [Real.mul_rpow (Real.rpow_nonneg hr.le _) (mem_Ioi.mp ht).le, ← Real.rpow_mul hr.le,
    show ((params.N : ℝ) - 2) * (b / ((params.N : ℝ) - 2)) = b by field_simp [hn.ne']]

private theorem ground_radial_flux_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => r ^ ((params.N : ℝ) - 2) * (r * (-deriv (rayPotential params u theta) r)))
      atTop (𝓝 (((params.N : ℝ) - 2) * tailCoefficient params u)) := by
  have h := solution_potential_flux_tendsto hu.isSolution hu.isAdmissible hN ha w theta
  have hm : (params.N : ℝ) - 2 ≠ 0 := (sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))).ne'
  have hw := (angularFactor_pos hN).ne'
  have hcoeff : ((∫ y, absPow params.p u y ∂lebesgue params.N) / angularFactor params.N) =
      ((params.N : ℝ) - 2) * tailCoefficient params u := by
    unfold tailCoefficient
    field_simp [hm, hw] <;> ring
  rw [hcoeff] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hpow : r ^ ((params.N : ℝ) - 2) * r = r ^ ((params.N : ℝ) - 1) := by
    calc
      _ = r ^ ((params.N : ℝ) - 2) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr]; congr 1; ring
  change -r ^ ((params.N : ℝ) - 1) * deriv (rayPotential params u theta) r = _
  rw [← hpow]
  ring

/-- The actual level flux has its first ratio m; no asymptotic derivative
of an assumed expansion is used. -/
theorem ground_inverse_rw_div_level_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => inverseRadius params u theta t * inverseSpeed params u theta t / t)
      (𝓝[>] 0) (𝓝 ((params.N : ℝ) - 2)) := by
  have h := ((ground_radial_flux_scaled_tendsto hu hN ha w theta).comp
    (ground_inverseRadius_tendsto_zero hu hN ha w theta)).div
      (ground_inverse_scaled_level_tendsto hu hN ha w theta)
      (solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN).ne'
  rw [mul_div_cancel_right₀ _ (solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN).ne'] at h
  apply h.congr'
  have hA : 0 < potential params u 0 := hu.isSolution.potential_pos hu.isAdmissible _
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
  have hr := ground_inverseRadius_pos hu w theta (mem_Ioi.mp ht) htA
  change ((inverseRadius params u theta t) ^ ((params.N : ℝ) - 2) *
    (inverseRadius params u theta t * (-deriv (rayPotential params u theta) (inverseRadius params u theta t)))) /
      ((inverseRadius params u theta t) ^ ((params.N : ℝ) - 2) * t) =
        inverseRadius params u theta t * (-deriv (rayPotential params u theta) (inverseRadius params u theta t)) / t
  field_simp [(Real.rpow_pos_of_pos hr ((params.N : ℝ) - 2)).ne', (mem_Ioi.mp ht).ne'] <;> ring

/-- The actual second flux coefficient after the original inverse substitution. -/
theorem ground_inverse_flux_second_tail_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => (((params.N : ℝ) - 2) * t -
      inverseRadius params u theta t * inverseSpeed params u theta t) /
        t ^ (sourceDensityExponent params - 2 / ((params.N : ℝ) - 2)))
      (𝓝[>] 0) (𝓝 ((tailCoefficient params u) ^ (2 / ((params.N : ℝ) - 2)) /
        (((params.N : ℝ) - 2) * sourceDensityExponent params - 2))) := by
  let m : ℝ := (params.N : ℝ) - 2
  let k : ℝ := sourceDensityExponent params
  let ell : ℝ := tailCoefficient params u
  let e : ℝ := k - 2 / m
  have hm : 0 < m := by
    dsimp only [m]
    exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hell : 0 < ell := solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN
  have hden := (ground_inverse_scaled_level_tendsto hu hN ha w theta).rpow_const
    (p := e) (Or.inl hell.ne')
  have h := ((ground_flux_second_tail_tendsto hu hN ha w hp2 theta).comp
    (ground_inverseRadius_tendsto_zero hu hN ha w theta)).div hden (Real.rpow_pos_of_pos hell e).ne'
  have hcoeff : ell ^ k / (m * k - 2) / ell ^ e = ell ^ (2 / m) / (m * k - 2) := by
    calc
      _ = (ell ^ k / ell ^ e) / (m * k - 2) := by ring
      _ = ell ^ (k - e) / (m * k - 2) :=
        congrArg (fun x : ℝ => x / (m * k - 2)) (Real.rpow_sub hell k e).symm
      _ = _ := by rw [show k - e = 2 / m by dsimp only [e]; ring]
  change Tendsto _ (𝓝[>] 0) (𝓝 (ell ^ k / (m * k - 2) / ell ^ e)) at h
  rw [hcoeff] at h
  apply h.congr'
  have hA : 0 < potential params u 0 := hu.isSolution.potential_pos hu.isAdmissible _
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
  have ht0 := mem_Ioi.mp ht
  have hr := ground_inverseRadius_pos hu w theta ht0 htA
  have hv := (ground_inverseRadius_mem_and_right hu w theta ht0 htA.le).2
  have he : m * e = m * k - 2 := by dsimp only [e]; field_simp [hm.ne'] <;> ring
  have hpow : ((inverseRadius params u theta t) ^ m * t) ^ e =
      (inverseRadius params u theta t) ^ (m * k - 2) * t ^ e := by
    rw [Real.mul_rpow (Real.rpow_nonneg hr.le _) ht0.le, ← Real.rpow_mul hr.le, he]
  dsimp only [Function.comp_def]
  change ((inverseRadius params u theta t) ^ (m * k - 2) *
      (inverseRadius params u theta t * deriv (rayPotential params u theta) (inverseRadius params u theta t) +
        m * rayPotential params u theta (inverseRadius params u theta t))) /
        ((inverseRadius params u theta t) ^ m * t) ^ e = _
  rw [hv, hpow]
  change _ = (m * t - inverseRadius params u theta t * (-deriv (rayPotential params u theta) (inverseRadius params u theta t))) / t ^ e
  field_simp [(Real.rpow_pos_of_pos hr (m * k - 2)).ne', (Real.rpow_pos_of_pos ht0 e).ne'] <;> ring

/-- The actual inverse primitive term has the source's coefficient; the
common K still has not been approximated. -/
theorem ground_inverse_primitive_second_tail_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => (inverseRadius params u theta t * sourcePrimitive params t /
      inverseSpeed params u theta t) / t ^ (sourceDensityExponent params - 2 / ((params.N : ℝ) - 2)))
      (𝓝[>] 0) (𝓝 ((tailCoefficient params u) ^ (2 / ((params.N : ℝ) - 2)) /
        (((params.N : ℝ) - 2) * (sourceDensityExponent params + 1)))) := by
  let m : ℝ := (params.N : ℝ) - 2
  let k : ℝ := sourceDensityExponent params
  let e : ℝ := k - 2 / m
  have hm : 0 < m := by
    dsimp only [m]
    exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hH : Tendsto (fun t : ℝ => sourcePrimitive params t / t ^ (k + 1))
      (𝓝[>] 0) (𝓝 (1 / (k + 1))) := by
    have h := sourcePrimitive_scaled_tendsto_zero hu.isAdmissible hp2
    rw [sourcePrimitiveExponent_eq_density_add_one hp2] at h
    have hc : (2 - params.p) / 2 = 1 / (k + 1) := by
      dsimp only [k, sourceDensityExponent]
      field_simp [(sub_pos.mpr hp2).ne'] <;> ring
    rwa [hc] at h
  have hR2 := ground_inverse_radius_power_scaled_tendsto hu hN ha w theta (2 : ℝ)
  have h := (hR2.mul hH).div (ground_inverse_rw_div_level_tendsto hu hN ha w theta) hm.ne'
  have hcoeff : (tailCoefficient params u) ^ (2 / m) * (1 / (k + 1)) / m =
      (tailCoefficient params u) ^ (2 / m) / (m * (k + 1)) := by
    simp only [div_eq_mul_inv, one_div, mul_inv_rev]
    ring
  change Tendsto _ (𝓝[>] 0) (𝓝 ((tailCoefficient params u) ^ (2 / m) * (1 / (k + 1)) / m)) at h
  rw [hcoeff] at h
  apply h.congr'
  have hA : 0 < potential params u 0 := hu.isSolution.potential_pos hu.isAdmissible _
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
  have ht0 := mem_Ioi.mp ht
  have hr := ground_inverseRadius_pos hu w theta ht0 htA
  have hw := ground_inverseSpeed_pos hu hN ha w theta ht0 htA
  have hpow : t ^ e * t ^ (2 / m) * t = t ^ (k + 1) := by
    calc
      _ = t ^ (e + 2 / m) * t ^ (1 : ℝ) := by rw [← Real.rpow_add ht0, Real.rpow_one]
      _ = t ^ (k + 1) := by rw [← Real.rpow_add ht0]; congr 1; dsimp only [e]; ring
  change ((inverseRadius params u theta t) ^ (2 : ℝ) * t ^ (2 / m)) *
    (sourcePrimitive params t / t ^ (k + 1)) /
      (inverseRadius params u theta t * inverseSpeed params u theta t / t) = _
  rw [Real.rpow_two, ← hpow]
  field_simp [hr.ne', hw.ne', ht0.ne', (Real.rpow_pos_of_pos ht0 e).ne',
    (Real.rpow_pos_of_pos ht0 (2 / m)).ne'] <;> ring

/-- Actual positivity of the coefficient c/(m(mk-2)) in the unchanged
strict admissible source range, including all N>=3. -/
theorem source_second_pohozaev_coefficient_pos {params : Parameters}
    (hp : params.IsAdmissible) (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p < 2) :
    0 < (((params.N : ℝ) - 2) / 2 - (params.N : ℝ) / (sourceDensityExponent params + 1)) /
      (((params.N : ℝ) - 2) * (((params.N : ℝ) - 2) * sourceDensityExponent params - 2)) := by
  have hn : 2 < (params.N : ℝ) := by exact_mod_cast (by omega : 2 < params.N)
  have hk := (sourceDensityExponent_subcritical_bounds hp hN ha hp2).1
  have hb := (sourceDensityExponent_subcritical_bounds hp hN ha hp2).2
  have he : 0 < sourceDensityExponent params + 1 := by linarith
  have hc : (params.N : ℝ) / (sourceDensityExponent params + 1) < ((params.N : ℝ) - 2) / 2 := by
    apply (div_lt_iff₀ he).mpr
    nlinarith
  exact div_pos (sub_pos.mpr hc) (mul_pos (sub_pos.mpr hn) (by linarith))

/-- G4.4 in its precise common-K-retaining form. Neither K nor any of its
higher source terms is discarded into the mass-order remainder. -/
theorem ground_inverseY_second_tail_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => (actualInverseY params u theta t - ((params.N : ℝ) - 2) * t / 2 +
      (params.N : ℝ) * sourceRatio params t) /
        t ^ (sourceDensityExponent params - 2 / ((params.N : ℝ) - 2)))
      (𝓝[>] 0) (𝓝 (((((params.N : ℝ) - 2) / 2 - (params.N : ℝ) / (sourceDensityExponent params + 1)) /
        (((params.N : ℝ) - 2) * (((params.N : ℝ) - 2) * sourceDensityExponent params - 2))) *
          (tailCoefficient params u) ^ (2 / ((params.N : ℝ) - 2)))) := by
  let n : ℝ := params.N
  let m : ℝ := n - 2
  let k : ℝ := sourceDensityExponent params
  let ell : ℝ := tailCoefficient params u
  have hm : 0 < m := by
    dsimp only [m, n]
    exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hk : 0 < k + 1 := by have h := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).1; dsimp only [k]; linarith
  have ha2 : 0 < m * k - 2 := by
    have h := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
    change n + 2 < m * k at h
    have hn : 2 < n := by dsimp only [n]; exact_mod_cast (by omega : 2 < params.N)
    linarith
  have h := ((ground_inverse_flux_second_tail_tendsto hu hN ha w hp2 theta).neg.div_const 2).add
    (ground_inverse_primitive_second_tail_tendsto hu hN ha w hp2 theta)
  have hcoeff : -(ell ^ (2 / m) / (m * k - 2)) / 2 + ell ^ (2 / m) / (m * (k + 1)) =
      (m / 2 - n / (k + 1)) / (m * (m * k - 2)) * ell ^ (2 / m) := by
    rw [show n = m + 2 by dsimp only [m]; ring]
    field_simp [hm.ne', hk.ne', ha2.ne'] <;> ring
  change Tendsto _ (𝓝[>] 0) (𝓝 (-(ell ^ (2 / m) / (m * k - 2)) / 2 + ell ^ (2 / m) / (m * (k + 1)))) at h
  rw [hcoeff] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (-((m * t - inverseRadius params u theta t * inverseSpeed params u theta t) /
      t ^ (k - 2 / m))) / 2 +
        (inverseRadius params u theta t * sourcePrimitive params t / inverseSpeed params u theta t) /
          t ^ (k - 2 / m) = _
  dsimp only [actualInverseY, levelY]
  ring

/-- The full shared K cancels exactly in the actual difference. This is
the literal mass-dependent endpoint coefficient used by G5a. -/
theorem ground_pohozaevDifference_second_tail_tendsto {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N) :
    Tendsto (fun t : ℝ => pohozaevDifference params u1 u2 theta1 theta2 t /
      t ^ (sourceDensityExponent params - 2 / ((params.N : ℝ) - 2)))
      (𝓝[>] 0) (𝓝 (((((params.N : ℝ) - 2) / 2 - (params.N : ℝ) / (sourceDensityExponent params + 1)) /
        (((params.N : ℝ) - 2) * (((params.N : ℝ) - 2) * sourceDensityExponent params - 2))) *
          ((tailCoefficient params u1) ^ (2 / ((params.N : ℝ) - 2)) -
            (tailCoefficient params u2) ^ (2 / ((params.N : ℝ) - 2))))) := by
  have h := (ground_inverseY_second_tail_tendsto hu1 hN ha w1 hp2 theta1).sub
    (ground_inverseY_second_tail_tendsto hu2 hN ha w2 hp2 theta2)
  rw [← mul_sub] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  dsimp only [pohozaevDifference]
  ring

end TfcTf000.NewtonInverseSecondTail
