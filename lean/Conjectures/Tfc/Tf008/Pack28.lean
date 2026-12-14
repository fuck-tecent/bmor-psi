import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Conjectures.Tfc.Tf008.Pack06
import Conjectures.Tfc.Tf008.Pack13
import Conjectures.Tfc.Tf008.Pack24
import Conjectures.Tfc.Tf008.Pack25
import Conjectures.Tfc.Tf008.Pack26

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Original inverse-level second tails with the full common K retained

F027 / G4c, G4.4 and the endpoint input of G5a. Every inverse substitution
uses the actual inverse and its proved right identity. The second flux is
supplied by the actual Newton integral. No rate for K is assumed: the full
literal sourceRatio cancels exactly only in the actual two-profile difference.
-/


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
end S01

section S02
/-!
# Actual signed Jacobi density integrability

F041 / D1 and the weaker integral-space corollary. All density moment,
whole-space and convolution-row integrability inputs are paid by the literal
coefficient and the stated function weight. No derivative, representation,
sign or leading variation coefficient is assumed in this bridge.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelDensity

open TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal TfcTf000.NewtonReaction
open TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonKernelCoefficient TfcTf000.NewtonKernelSpaces
open TfcTf000.NewtonInverseRadius

/-- The physical signed density, with the actual coefficient at the actual ray. -/
def signedRadialDensity (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (Z : ℝ → ℝ) (r : ℝ) : ℝ :=
  radialJacobiCoefficient params u theta r * Z r

/-- The literal original-space Jacobi source; its sign is unrestricted. -/
def signedSpatialDensity (params : Parameters) (u : Profile params.N)
    (Z : ℝ → ℝ) (x : Space params.N) : ℝ :=
  deriv (sourceReaction params) (potential params u x) * Z ‖x‖

private theorem moment_integrable_of_power_tail {rho : ℝ → ℝ} {d gamma : ℝ}
    (hc : ContinuousOn rho (Ici (0 : ℝ))) (hd : 0 ≤ d) (hg : d + 1 < gamma)
    (hb : ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ r ≥ R, ‖rho r‖ ≤ C * r ^ (-gamma)) :
    IntegrableOn (fun r : ℝ => r ^ d * rho r) (Ioi (0 : ℝ)) := by
  obtain ⟨C, R, hC, hR, hbound⟩ := hb
  have hcont : ContinuousOn (fun r : ℝ => r ^ d * rho r) (Ici (0 : ℝ)) :=
    (Real.continuous_rpow_const hd).continuousOn.mul hc
  have hlocal : IntegrableOn (fun r : ℝ => r ^ d * rho r) (Icc (0 : ℝ) R) :=
    (hcont.mono (t := Icc (0 : ℝ) R) (fun _ hr => mem_Ici.mpr hr.1)).integrableOn_Icc
  have hpower : IntegrableOn (fun r : ℝ => r ^ (d - gamma)) (Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hR
  have htail : IntegrableOn (fun r : ℝ => r ^ d * rho r) (Ioi R) := by
    apply (hpower.const_mul C).mono'
      ((hcont.mono (fun r hr => mem_Ici.mpr (hR.trans hr).le)).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hR.trans hr
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
    calc
      r ^ d * ‖rho r‖ ≤ r ^ d * (C * r ^ (-gamma)) :=
        mul_le_mul_of_nonneg_left (hbound r hr.le) (Real.rpow_nonneg hr0.le _)
      _ = C * r ^ (d - gamma) := by
        rw [show d - gamma = d + (-gamma) by ring, Real.rpow_add hr0]
        ring
  apply (hlocal.union htail).mono_set
  intro r hr
  by_cases hrR : r ≤ R
  · exact Or.inl ⟨hr.le, hrR⟩
  · exact Or.inr (lt_of_not_ge hrR)

/-- Only the source corollary's actual continuity is needed for its radial density. -/
theorem signedRadialDensity_continuousOn {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p < 2) (theta : UnitSphere params.N)
    {sigma : ℝ} {Z : ℝ → ℝ} (hZ : WeightedContinuousVariation sigma Z) :
    ContinuousOn (signedRadialDensity params u theta Z) (Ici (0 : ℝ)) :=
  (radialJacobiCoefficient_continuous hu hp2 theta).continuousOn.mul hZ.continuous

/-- The weak function weight and paid coefficient rate give the literal signed
source rate, with no density-tail premise. -/
theorem signedRadialDensity_tail_bound {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 ≤ sigma) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ r ≥ R,
      ‖signedRadialDensity params u theta Z r‖ ≤
        C * r ^ (-(sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))) := by
  obtain ⟨Ca, Ra, hCa, hRa, haBound⟩ :=
    ground_radialJacobiCoefficient_tail_bound hu hN ha w hp2 theta
  obtain ⟨Cz, hCz, hzBound⟩ := hZ.bounded
  have hCzp : 0 < Cz + 1 := by linarith
  refine ⟨Ca * (Cz + 1), max Ra 1, mul_pos hCa hCzp,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro r hr
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_right Ra 1).trans hr)
  have haBoundr := haBound r ((le_max_left Ra 1).trans hr)
  have hzBoundr : ‖Z r‖ ≤ (Cz + 1) * r ^ (-sigma) :=
    weighted_bound_norm_le_rpow hsigma ((hzBound r hr0.le).trans (by linarith)) hr0
  rw [signedRadialDensity, norm_mul]
  calc
    _ ≤ (Ca * r ^ (-(((params.N : ℝ) - 2) * (sourceDensityExponent params - 1)))) *
        ((Cz + 1) * r ^ (-sigma)) :=
      mul_le_mul haBoundr hzBoundr (norm_nonneg _)
        (mul_nonneg hCa.le (Real.rpow_nonneg hr0.le _))
    _ = _ := by
      rw [show -(sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1)) =
        -(((params.N : ℝ) - 2) * (sourceDensityExponent params - 1)) + (-sigma) by ring,
        Real.rpow_add hr0]
      ring

/-- Every needed scalar absolute moment follows from the actual source rate. -/
theorem signedRadialDensity_moment_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 ≤ sigma)
    {d : ℝ} (hd : 0 ≤ d)
    (hgamma : d + 1 < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1)) :
    IntegrableOn (fun r : ℝ => r ^ d * signedRadialDensity params u theta Z r) (Ioi (0 : ℝ)) := by
  apply moment_integrable_of_power_tail
    (signedRadialDensity_continuousOn hu hp2 theta hZ) hd hgamma
  obtain ⟨C, R, hC, hR, hb⟩ := signedRadialDensity_tail_bound hu hN ha w hp2 theta hZ hsigma
  exact ⟨C, R, hC.le, hR, hb⟩

/-- Actual original Newton radiality at all norms, including the center. -/
theorem ground_potential_eq_ray_norm {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    (x : Space params.N) : potential params u x = rayPotential params u theta ‖x‖ := by
  by_cases hx : x = 0
  · subst x
    simp only [rayPotential, norm_zero, zero_smul]
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hxray : ‖x‖ • theta.1 ≠ 0 := by
      apply norm_pos_iff.mp
      simpa only [norm_positive_smul_sphere theta hr] using hr
    change potential params u x = potential params u (‖x‖ • theta.1)
    rw [solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx,
      solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hxray,
      norm_positive_smul_sphere theta hr]

/-- The radial signed density equals the literal spatial Jacobi source. -/
theorem signedSpatialDensity_eq_radial {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    (Z : ℝ → ℝ) :
    signedSpatialDensity params u Z = fun x => signedRadialDensity params u theta Z ‖x‖ := by
  funext x
  simp only [signedSpatialDensity, signedRadialDensity, radialJacobiCoefficient,
    ground_potential_eq_ray_norm hu hN ha w theta x]

/-- Polar integrability is paid from the weaker source weight gamma>N. -/
theorem signedSpatialDensity_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 ≤ sigma)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1)) :
    Integrable (signedSpatialDensity params u Z) (lebesgue params.N) := by
  letI : Nonempty (Fin params.N) := ⟨⟨0, by omega⟩⟩
  letI : (lebesgue params.N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hn : (0 : ℝ) ≤ (params.N : ℝ) - 1 := by
    have hn3 : (3 : ℝ) ≤ params.N := by exact_mod_cast hN
    linarith
  have hi := signedRadialDensity_moment_integrable hu hN ha w hp2 theta hZ hsigma hn
    (by linarith : ((params.N : ℝ) - 1) + 1 <
      sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
  have hnat : IntegrableOn (fun r : ℝ => r ^ (params.N - 1) *
      signedRadialDensity params u theta Z r) (Ioi (0 : ℝ)) := by
    apply IntegrableOn.congr_fun hi _ measurableSet_Ioi
    intro r hr
    change r ^ ((params.N : ℝ) - 1) * signedRadialDensity params u theta Z r =
      r ^ (params.N - 1) * signedRadialDensity params u theta Z r
    rw [← Real.rpow_natCast r (params.N - 1),
      Nat.cast_sub (by omega : 1 ≤ params.N), Nat.cast_one]
  have hspace : Integrable (fun x : Space params.N => signedRadialDensity params u theta Z ‖x‖)
      (lebesgue params.N) :=
    (integrable_fun_norm_addHaar (lebesgue params.N)).2
      (by simpa [Space, smul_eq_mul] using hnat)
  rw [signedSpatialDensity_eq_radial hu hN ha w theta Z]
  exact hspace

/-- Continuity of the literal signed spatial source uses only the stated
continuous radial input and paid actual coefficient continuity. -/
theorem signedSpatialDensity_continuous {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) :
    Continuous (signedSpatialDensity params u Z) := by
  rw [signedSpatialDensity_eq_radial hu hN ha w theta Z]
  exact (signedRadialDensity_continuousOn hu hp2 theta hZ).comp_continuous continuous_norm
    (fun x => mem_Ici.mpr (norm_nonneg x))

/-- Every convolution observation point has a genuine local density bound. -/
theorem signedSpatialDensity_locally_bounded {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (x : Space params.N) :
    ∃ R > 0, ∃ K ≥ 0, ∀ᵐ y ∂lebesgue params.N,
      y ∈ Metric.ball x R → ‖signedSpatialDensity params u Z y‖ ≤ K := by
  have hc : ContinuousAt (fun y : Space params.N => ‖signedSpatialDensity params u Z y‖) x :=
    (signedSpatialDensity_continuous hu hN ha w hp2 theta hZ).norm.continuousAt
  have he : ∀ᶠ y in 𝓝 x, ‖signedSpatialDensity params u Z y‖ <
      ‖signedSpatialDensity params u Z x‖ + 1 :=
    hc.tendsto.eventually (eventually_lt_nhds (lt_add_one _))
  obtain ⟨R, hR, hb⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine ⟨R, hR, ‖signedSpatialDensity params u Z x‖ + 1,
    by linarith [norm_nonneg (signedSpatialDensity params u Z x)], ?_⟩
  exact Eventually.of_forall (fun y hy => (hb y hy).le)

end TfcTf000.NewtonKernelDensity
end S02

section S03
/-!
# Signed physical Jacobi flux from the regular origin

F041 / D1. The flux is obtained by differentiating the actual physical
Jacobi equation and integrating from the regular origin. No signed mass,
representation, derivative limit or asymptotic coefficient is an input.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelFlux

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonKernelSpaces
open TfcTf000.NewtonKernelCoefficient

def physicalFlux (N : ℕ) (z : ℝ → ℝ) (r : ℝ) : ℝ :=
  -r ^ (N - 1) * deriv z r

/-- Direct signed flux differentiation of the physical Jacobi equation. -/
theorem jacobi_flux_hasDerivAt {N : ℕ} (hN : 3 ≤ N) {a z : ℝ → ℝ}
    (hz : ContDiff ℝ 2 z) (hODE : JacobiEquation (N : ℝ) a z)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (physicalFlux N z) (r ^ (N - 1) * (a r * z r)) r := by
  have hn : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hp : r ^ (N - 1) = r ^ (N - 1 - 1) * r := by
    have hnat : (N - 1 - 1) + 1 = N - 1 := by omega
    exact (congrArg (fun n : ℕ => r ^ n) hnat).symm.trans (pow_succ r (N - 1 - 1))
  have hEq : r * deriv (deriv z) r + ((N : ℝ) - 1) * deriv z r +
      r * (a r * z r) = 0 := by
    calc
      _ = r * (deriv (deriv z) r + ((N : ℝ) - 1) * deriv z r / r + a r * z r) := by
        field_simp [hr.ne'] <;> ring
      _ = 0 := by rw [hODE r hr, mul_zero]
  have h := (((hasDerivAt_id r).pow (N - 1)).neg.mul
    (hz.differentiable_deriv_two r).hasDerivAt)
  change HasDerivAt (physicalFlux N z) _ r at h
  apply h.congr_deriv
  simp only [Pi.neg_apply, Pi.pow_apply, id_eq, mul_one, hn]
  rw [hp]
  linear_combination -(r ^ (N - 1 - 1)) * hEq

/-- The exact regular-origin integral of the signed Jacobi density. -/
theorem jacobi_flux_eq_mass {N : ℕ} (hN : 3 ≤ N) {a z : ℝ → ℝ}
    (hz : ContDiff ℝ 2 z) (hODE : JacobiEquation (N : ℝ) a z)
    (ha : ContinuousOn a (Ici (0 : ℝ))) {r : ℝ} (hr : 0 ≤ r) :
    physicalFlux N z r = radialMass N (fun s => a s * z s) r := by
  have hpow : Continuous (fun s : ℝ => s ^ (N - 1)) := by fun_prop
  have hcont : Continuous (physicalFlux N z) :=
    hpow.neg.mul (hz.continuous_deriv (by norm_num))
  have hsource : ContinuousOn (fun s : ℝ => s ^ (N - 1) * (a s * z s))
      (Icc (0 : ℝ) r) :=
    (hpow.continuousOn.mul (ha.mul hz.continuous.continuousOn)).mono
      (fun _ hs => mem_Ici.mpr hs.1)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hcont.continuousOn
    (fun s hs => jacobi_flux_hasDerivAt hN hz hODE hs.1)
    (hsource.intervalIntegrable_of_Icc hr)
  have hzero : physicalFlux N z 0 = 0 := by
    simp only [physicalFlux, zero_pow (by omega : N - 1 ≠ 0), neg_zero, zero_mul]
  have hn : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [radialMass, ← hn]
  simp_rw [Real.rpow_natCast]
  simpa only [hzero, sub_zero] using hFTC.symm

/-- The literal Newton slope is derived from the actual equation and regular
origin, before any integrability or representation assertion. -/
theorem jacobi_deriv_eq_radialSlope {N : ℕ} (hN : 3 ≤ N) {a z : ℝ → ℝ}
    (hz : ContDiff ℝ 2 z) (hODE : JacobiEquation (N : ℝ) a z)
    (ha : ContinuousOn a (Ici (0 : ℝ))) {r : ℝ} (hr : 0 < r) :
    deriv z r = radialSlope N (fun s => a s * z s) r := by
  have hn : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [radialSlope_eq_quotient hr, ← jacobi_flux_eq_mass hN hz hODE ha hr.le,
    physicalFlux, ← hn, Real.rpow_natCast]
  field_simp [(pow_pos hr (N - 1)).ne'] <;> ring

/-- D1's exact physical flux for an original ground and a member of the
actual weighted variation class. No flux or moment premise is inserted. -/
theorem ground_jacobi_flux_eq_mass {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (hp2 : params.p < 2) (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {r : ℝ} (hr : 0 ≤ r) :
    -r ^ (params.N - 1) * deriv z r =
      radialMass params.N (fun s => radialJacobiCoefficient params u theta s * z s) r :=
  jacobi_flux_eq_mass hN hz.regular hODE
    (radialJacobiCoefficient_continuous hu hp2 theta).continuousOn hr

end TfcTf000.NewtonKernelFlux
end S03

section S04
/-!
# Actual fixed-level inverse Jacobi variation

F041 / D2. The inverse radius/speed are the already constructed original
ground objects. Their genuine derivatives and the physical Jacobi equation
pay both level derivatives of the actual variation. The fixed nonlinear
source derivative cancels algebraically. No family of ground states or
inverse-variation ODE is an input to the original consumers.
-/


open Set Filter
open scoped Topology

namespace TfcTf000.NewtonKernelInverse

open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonInverseRadius TfcTf000.NewtonPrimitive
open TfcTf000.NewtonInverseEquation TfcTf000.NewtonKernelCoefficient TfcTf000.NewtonKernelSpaces

/-- The literal derivative expression of a fixed-level Jacobi variation. -/
def inverseJacobiSlope (n : ℝ) (R W F Z D : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(D t + Z t * ((n - 1) / R t - F t / W t)) / (W t) ^ 2

/-- Direct quotient differentiation, before any second-order identity. -/
theorem quotient_variation_hasDerivAt {n t : ℝ} {R W F Z D : ℝ → ℝ}
    (hW0 : W t ≠ 0)
    (hW : HasDerivAt W ((n - 1) / R t - F t / W t) t)
    (hZ : HasDerivAt Z (-D t / W t) t) :
    HasDerivAt (fun s => Z s / W s) (inverseJacobiSlope n R W F Z D t) t := by
  have h := hZ.div hW hW0
  change HasDerivAt (fun s => Z s / W s) _ t at h
  apply h.congr_deriv
  dsimp only [inverseJacobiSlope]
  field_simp [hW0] <;> ring

/-- The source's exact inverse Jacobi equation is differentiated from the
physical state derivatives, with no assumed inverse operator equation. -/
theorem inverseJacobiSlope_hasDerivAt {n t Fp : ℝ} {R W F Z D : ℝ → ℝ}
    (hR0 : R t ≠ 0) (hW0 : W t ≠ 0)
    (hR : HasDerivAt R (-1 / W t) t)
    (hW : HasDerivAt W ((n - 1) / R t - F t / W t) t)
    (hF : HasDerivAt F Fp t)
    (hZ : HasDerivAt Z (-D t / W t) t)
    (hD : HasDerivAt D (((n - 1) / R t * D t + Fp * Z t) / W t) t) :
    HasDerivAt (inverseJacobiSlope n R W F Z D)
      ((-2 * (n - 1) / (R t * W t) + 3 * F t / (W t) ^ 2) *
        inverseJacobiSlope n R W F Z D t -
        (n - 1) * (Z t / W t) / ((R t) ^ 2 * (W t) ^ 2)) t := by
  have hB := ((hasDerivAt_const t (n - 1)).div hR hR0).sub (hF.div hW hW0)
  have hnum := (hD.add (hZ.mul hB)).neg
  have h := hnum.div (hW.pow 2) (pow_ne_zero 2 hW0)
  change HasDerivAt (inverseJacobiSlope n R W F Z D) _ t at h
  apply h.congr_deriv
  dsimp only [inverseJacobiSlope, Pi.neg_apply, Pi.add_apply, Pi.sub_apply,
    Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  field_simp [hR0, hW0] <;> ring

/-- Actual fixed-level inverse-radius variation; no parameter family. -/
def inverseVariation (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (z : ℝ → ℝ) (t : ℝ) : ℝ :=
  z (inverseRadius params u theta t) / inverseSpeed params u theta t

/-- An explicit level derivative of the actual variation. -/
def inverseVariationSlope (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (z : ℝ → ℝ) : ℝ → ℝ :=
  inverseJacobiSlope (params.N : ℝ) (inverseRadius params u theta)
    (inverseSpeed params u theta) (sourceReaction params)
    (fun t => z (inverseRadius params u theta t))
    (fun t => deriv z (inverseRadius params u theta t))

private theorem actual_inverseVariation_inputs {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseRadius params u theta) (-1 / inverseSpeed params u theta t) t ∧
    HasDerivAt (inverseSpeed params u theta)
      (((params.N : ℝ) - 1) / inverseRadius params u theta t -
        sourceReaction params t / inverseSpeed params u theta t) t ∧
    HasDerivAt (sourceReaction params) (deriv (sourceReaction params) t) t ∧
    HasDerivAt (fun s => z (inverseRadius params u theta s))
      (-deriv z (inverseRadius params u theta t) / inverseSpeed params u theta t) t ∧
    HasDerivAt (fun s => deriv z (inverseRadius params u theta s))
      ((((params.N : ℝ) - 1) / inverseRadius params u theta t *
        deriv z (inverseRadius params u theta t) +
        deriv (sourceReaction params) t * z (inverseRadius params u theta t)) /
        inverseSpeed params u theta t) t := by
  have hsl : sourceLevel params < t := by simpa only [sourceLevel, if_pos hp2] using ht
  have hR := ground_inverseRadius_hasDerivAt hu hN ha w theta ht htA
  have hW := ground_inverseSpeed_hasDerivAt hu hN ha w theta hsl htA
  have hF := (sourceReaction_hasDerivAt hu.isAdmissible hsl).differentiableAt.hasDerivAt
  have hr : 0 < inverseRadius params u theta t := ground_inverseRadius_pos hu w theta ht htA
  have heq : rayPotential params u theta (inverseRadius params u theta t) = t :=
    (ground_inverseRadius_mem_and_right hu w theta ht htA.le).2
  have hj := hODE (inverseRadius params u theta t) hr
  change deriv (deriv z) (inverseRadius params u theta t) +
    ((params.N : ℝ) - 1) * deriv z (inverseRadius params u theta t) /
      inverseRadius params u theta t +
    deriv (sourceReaction params) (rayPotential params u theta (inverseRadius params u theta t)) *
      z (inverseRadius params u theta t) = 0 at hj
  rw [heq] at hj
  refine ⟨hR, hW, hF, ?_, ?_⟩
  · have h := ((hz.regular.differentiable (by norm_num)
      (inverseRadius params u theta t)).hasDerivAt).comp t hR
    change HasDerivAt (fun s => z (inverseRadius params u theta s)) _ t at h
    apply h.congr_deriv
    ring
  · have h := ((hz.regular.differentiable_deriv_two
      (inverseRadius params u theta t)).hasDerivAt).comp t hR
    change HasDerivAt (fun s => deriv z (inverseRadius params u theta s)) _ t at h
    apply h.congr_deriv
    linear_combination (-1 / inverseSpeed params u theta t) * hj

/-- First level derivative of the actual fixed-level variation, paid from
original physical data and the frozen constructed inverse. -/
theorem ground_inverseVariation_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseVariation params u theta z) (inverseVariationSlope params u theta z t) t := by
  obtain ⟨hR, hW, hF, hZ, hD⟩ := actual_inverseVariation_inputs hu hN ha w hp2 theta hz hODE ht htA
  exact quotient_variation_hasDerivAt (ground_inverseSpeed_pos hu hN ha w theta ht htA).ne' hW hZ

/-- The genuine second level derivative expression of the actual variation. -/
theorem ground_inverseVariationSlope_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseVariationSlope params u theta z)
      ((-2 * ((params.N : ℝ) - 1) /
          (inverseRadius params u theta t * inverseSpeed params u theta t) +
        3 * sourceReaction params t / (inverseSpeed params u theta t) ^ 2) *
          inverseVariationSlope params u theta z t -
        ((params.N : ℝ) - 1) * inverseVariation params u theta z t /
          ((inverseRadius params u theta t) ^ 2 * (inverseSpeed params u theta t) ^ 2)) t := by
  obtain ⟨hR, hW, hF, hZ, hD⟩ := actual_inverseVariation_inputs hu hN ha w hp2 theta hz hODE ht htA
  exact inverseJacobiSlope_hasDerivAt (ground_inverseRadius_pos hu w theta ht htA).ne'
    (ground_inverseSpeed_pos hu hN ha w theta ht htA).ne' hR hW hF hZ hD

/-- Literal D2.1 for the derivative of the actual inverse-radius variation.
Neither h' nor h'' is a supplied operator datum. -/
theorem ground_inverseVariation_hasDerivAt_deriv {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    HasDerivAt (deriv (inverseVariation params u theta z))
      ((2 * ((params.N : ℝ) - 1) * deriv (inverseRadius params u theta) t /
          inverseRadius params u theta t +
        3 * sourceReaction params t * (deriv (inverseRadius params u theta) t) ^ 2) *
          deriv (inverseVariation params u theta z) t -
        ((params.N : ℝ) - 1) * (deriv (inverseRadius params u theta) t) ^ 2 *
          inverseVariation params u theta z t / (inverseRadius params u theta t) ^ 2) t := by
  have h := ground_inverseVariationSlope_hasDerivAt hu hN ha w hp2 theta hz hODE ht htA
  have heq : deriv (inverseVariation params u theta z) =ᶠ[𝓝 t]
      inverseVariationSlope params u theta z := by
    filter_upwards [Ioo_mem_nhds ht htA] with s hs
    exact (ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE hs.1 hs.2).deriv
  have hw := (ground_inverseSpeed_pos hu hN ha w theta ht htA).ne'
  have hr := (ground_inverseRadius_pos hu w theta ht htA).ne'
  apply (h.congr_deriv _).congr_of_eventuallyEq heq
  rw [(ground_inverseRadius_hasDerivAt hu hN ha w theta ht htA).deriv,
    (ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE ht htA).deriv]
  field_simp [hw, hr] <;> ring

end TfcTf000.NewtonKernelInverse
end S04

section S05
/-!
# Actual subcritical J/Y positivity

F027 / the p<2 part of G3. The actual J has zero physical endpoints and the
actual Phi has a single source-level sign change. This proves that the center
is above the crossing, and then J and its actual positive mass quotient Y
are positive. No sign-pattern or J/Y positivity hypothesis is added.
-/


open Set Filter
open scoped Topology

namespace TfcTf000.NewtonSubcriticalPohozaev

open TfcTf000.NewtonRepresentation TfcTf000.NewtonMonotonicity TfcTf000.NewtonReaction
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonPrimitive
open TfcTf000.NewtonSourceSigns TfcTf000.NewtonLevelPohozaev TfcTf000.NewtonCompactPohozaev TfcTf000.NewtonPohozaevTail

private theorem pos_of_strictAnti_tendsto_zero {f : ℝ → ℝ} {a r : ℝ}
    (hf : StrictAntiOn f (Ici a)) (ht : Tendsto f atTop (𝓝 0)) (hr : a ≤ r) : 0 < f r := by
  have hzero : 0 ≤ f (r + 1) := by
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop (r + 1)] with s hs
    exact hf.antitoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hs
  exact hzero.trans_lt (hf (mem_Ici.mpr hr) (mem_Ici.mpr (by linarith)) (by linarith))

private theorem radialJ_continuousOn_nonneg {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) : ContinuousOn (actualRadialJ params u theta) (Ici (0 : ℝ)) := by
  intro r hr
  by_cases hz : r = 0
  · subst r
    exact (ground_radialJ_continuousAt_center hu hN ha w theta).continuousWithinAt
  · have hr0 : 0 < r := lt_of_le_of_ne (mem_Ici.mp hr) (Ne.symm hz)
    exact (ground_radialJ_hasDerivAt hu hN ha w theta hr0 (Or.inl hp2)).continuousAt.continuousWithinAt

private theorem radial_J_factor_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) :
    0 < (params.N : ℝ) * r ^ ((params.N : ℝ) - 1) * (radialSpeed params u theta r) ^ 2 := by
  have hw : 0 < radialSpeed params u theta r :=
    neg_pos.mpr (ground_potential_deriv_neg hu hN ha w theta hr)
  exact mul_pos (mul_pos hu.isAdmissible.N_pos_real (Real.rpow_pos_of_pos hr _)) (pow_pos hw 2)

/-- A source center at or below the crossing would make actual J strictly
decrease from zero while retaining zero at infinity, a contradiction. -/
theorem ground_center_above_crossingLevel {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) : sourceCrossingLevel params < potential params u 0 := by
  by_contra hn
  have hA : potential params u 0 ≤ sourceCrossingLevel params := le_of_not_gt hn
  have hm : StrictAntiOn (actualRadialJ params u theta) (Ici (0 : ℝ)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (radialJ_continuousOn_nonneg hu hN ha w hp2 theta)
    intro r hr
    have hr0 : 0 < r := by simpa only [interior_Ici, mem_Ioi] using hr
    rw [(ground_radialJ_hasDerivAt hu hN ha w theta hr0 (Or.inl hp2)).deriv]
    have hPhi : sourcePhi params (rayPotential params u theta r) < 0 :=
      (sourcePhi_subcritical_neg_iff hu.isAdmissible ha hp2
        (ground_potential_above_sourceLevel hu hN ha w theta hr0 (Or.inl hp2))).mpr
          ((ground_potential_center_gt hu hN ha w theta hr0).trans_le hA)
    exact mul_neg_of_pos_of_neg (radial_J_factor_pos hu hN ha w theta hr0) hPhi
  have h := pos_of_strictAnti_tendsto_zero hm
    (ground_radialJ_tendsto_atTop_zero hu hN ha w hp2 theta) (show (0 : ℝ) ≤ 0 from le_rfl)
  rw [ground_radialJ_center hu hN theta] at h
  exact lt_irrefl _ h

/-- Actual radial J is positive in the full subcritical physical interior.
Its increasing and decreasing regions come from the ACTUAL threshold radius. -/
theorem ground_radialJ_subcritical_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) : 0 < actualRadialJ params u theta r := by
  let R := inverseRadius params u theta (sourceCrossingLevel params)
  have ht := sourceCrossingLevel_pos hu.isAdmissible ha hp2
  have htA := ground_center_above_crossingLevel hu hN ha w hp2 theta
  have hR : 0 < R := ground_inverseRadius_pos hu w theta ht htA
  have hVR : rayPotential params u theta R = sourceCrossingLevel params :=
    (ground_inverseRadius_mem_and_right hu w theta ht htA.le).2
  have hc := radialJ_continuousOn_nonneg hu hN ha w hp2 theta
  have hm : StrictMonoOn (actualRadialJ params u theta) (Icc (0 : ℝ) R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono (fun _ hx => mem_Ici.mpr hx.1))
    intro s hs
    have hsi : 0 < s ∧ s < R := by simpa only [interior_Icc, mem_Ioo] using hs
    rw [(ground_radialJ_hasDerivAt hu hN ha w theta hsi.1 (Or.inl hp2)).deriv]
    have hV : sourceCrossingLevel params < rayPotential params u theta s := by
      rw [← hVR]
      exact (ground_potential_strictAntiOn hu hN ha w theta) hsi.1.le hR.le hsi.2
    exact mul_pos (radial_J_factor_pos hu hN ha w theta hsi.1)
      ((sourcePhi_subcritical_pos_iff hu.isAdmissible ha hp2
        (ground_potential_above_sourceLevel hu hN ha w theta hsi.1 (Or.inl hp2))).mpr hV)
  have hd : StrictAntiOn (actualRadialJ params u theta) (Ici R) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (hc.mono (fun _ hx => mem_Ici.mpr (hR.le.trans hx)))
    intro s hs
    have hsR : R < s := by simpa only [interior_Ici, mem_Ioi] using hs
    have hs0 := hR.trans hsR
    rw [(ground_radialJ_hasDerivAt hu hN ha w theta hs0 (Or.inl hp2)).deriv]
    have hV : rayPotential params u theta s < sourceCrossingLevel params := by
      rw [← hVR]
      exact (ground_potential_strictAntiOn hu hN ha w theta) hR.le hs0.le hsR
    exact mul_neg_of_pos_of_neg (radial_J_factor_pos hu hN ha w theta hs0)
      ((sourcePhi_subcritical_neg_iff hu.isAdmissible ha hp2
        (ground_potential_above_sourceLevel hu hN ha w theta hs0 (Or.inl hp2))).mpr hV)
  by_cases hrR : r ≤ R
  · have h := hm (show (0 : ℝ) ∈ Icc (0 : ℝ) R from ⟨le_rfl, hR.le⟩)
      (show r ∈ Icc (0 : ℝ) R from ⟨hr.le, hrR⟩) hr
    simpa only [ground_radialJ_center hu hN theta] using h
  · exact pos_of_strictAnti_tendsto_zero hd
      (ground_radialJ_tendsto_atTop_zero hu hN ha w hp2 theta) (le_of_lt (lt_of_not_ge hrR))

/-- The actual positive original integrated mass pays subcritical Y>0. -/
theorem ground_inverseY_subcritical_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    0 < actualInverseY params u theta t := by
  have ht0 : 0 < t := by simpa only [sourceLevel, if_pos hp2] using ht
  rw [← ground_inverseJ_div_mass hu hN ha w theta ht htA]
  exact div_pos (ground_radialJ_subcritical_pos hu hN ha w hp2 theta
    (ground_inverseRadius_pos hu w theta ht0 htA)) (ground_inverseMass_pos hu hN ha w theta ht0 htA)

/-- Actual G3 Y positivity in ALL original admissible p sectors. -/
theorem ground_inverseY_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    0 < actualInverseY params u theta t := by
  rcases lt_or_ge params.p 2 with hp2 | hp2
  · exact ground_inverseY_subcritical_pos hu hN ha w hp2 theta ht htA
  · exact ground_inverseY_compact_pos hu hN ha w hp2 theta ht htA

end TfcTf000.NewtonSubcriticalPohozaev
end S05
