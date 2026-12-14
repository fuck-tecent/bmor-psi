import Mathlib.Tactic
import Conjectures.Tfc.Tf008.Pack28
import Conjectures.Tfc.Tf008.Pack30
import Conjectures.Tfc.Tf008.Pack35

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Actual fixed-level Jacobi tail endpoint

F041 / D4. Every limit below is consumed from the signed Newton flux and
the original base-potential tails. The literal fixed-level T has no K
variation. No derivative of an asymptotic remainder or parameter family
is used, and its tail coefficient is not an input.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelTailEndpoint

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonSourceAsymptotics
open TfcTf000.NewtonTail TfcTf000.NewtonSubcriticalTailInputs TfcTf000.NewtonInverseSecondTail
open TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelCoefficient TfcTf000.NewtonKernelDensity
open TfcTf000.NewtonKernelRepresentation TfcTf000.NewtonKernelSecondTail TfcTf000.NewtonKernelInverse
open TfcTf000.NewtonKernelPohozaev

private theorem inverse_scaled_level_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => (inverseRadius params u theta t) ^ ((params.N : ℝ) - 2) * t)
      (𝓝[>] 0) (𝓝 (tailCoefficient params u)) := by
  have hm : (params.N : ℝ) - 2 ≠ 0 :=
    (sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))).ne'
  have h := ground_inverse_radius_power_scaled_tendsto hu hN ha w theta ((params.N : ℝ) - 2)
  simpa only [div_self hm, Real.rpow_one] using h

/-- The actual fixed-level variation divided by its radius has the signed
leading coefficient in D4. This does not assume its eventual sign. -/
theorem ground_inverseVariation_div_radius_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    Tendsto (fun t : ℝ => inverseVariation params u theta z t / inverseRadius params u theta t)
      (𝓝[>] 0) (𝓝 (variationTailCoefficient params u theta z /
        (((params.N : ℝ) - 2) * tailCoefficient params u))) := by
  let m : ℝ := (params.N : ℝ) - 2
  have hm : 0 < m := by
    dsimp only [m]
    exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hell := solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN
  have hden := (inverse_scaled_level_tendsto hu hN ha w theta).mul
    (ground_inverse_rw_div_level_tendsto hu hN ha w theta)
  have hdenlim : tailCoefficient params u * m = m * tailCoefficient params u := by ring
  change Tendsto _ (𝓝[>] 0) (𝓝 (tailCoefficient params u * m)) at hden
  rw [hdenlim] at hden
  have hd := ((ground_jacobi_scaled_tendsto hu hN ha w hp2 theta hz hODE).comp
    (ground_inverseRadius_tendsto_zero hu hN ha w theta)).div hden
      (mul_pos hm hell).ne'
  apply hd.congr'
  have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
  have ht0 := mem_Ioi.mp ht
  have hr := ground_inverseRadius_pos hu w theta ht0 htA
  have hw := ground_inverseSpeed_pos hu hN ha w theta ht0 htA
  change ((inverseRadius params u theta t) ^ m * z (inverseRadius params u theta t)) /
      (((inverseRadius params u theta t) ^ m * t) *
        (inverseRadius params u theta t * inverseSpeed params u theta t / t)) =
    (z (inverseRadius params u theta t) / inverseSpeed params u theta t) /
      inverseRadius params u theta t
  field_simp [ht0.ne', hr.ne', hw.ne', (Real.rpow_pos_of_pos hr m).ne'] <;> ring

/-- Literal fixed-level variation of r*w from the physical Jacobi state. -/
def inverseVariationFlux (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (z : ℝ → ℝ) (t : ℝ) : ℝ :=
  -((params.N : ℝ) - 2) * z (inverseRadius params u theta t) -
    inverseRadius params u theta t * deriv z (inverseRadius params u theta t) +
    inverseRadius params u theta t * sourceReaction params t *
      z (inverseRadius params u theta t) / inverseSpeed params u theta t

/-- The exact signed flux pays the first D4 fixed-level second-tail
coefficient. No signed density or derivative asymptotic is prescribed. -/
theorem ground_inverseVariationFlux_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    Tendsto (fun t : ℝ => inverseVariationFlux params u theta z t /
      t ^ (sourceDensityExponent params - 2 / ((params.N : ℝ) - 2))) (𝓝[>] 0)
      (𝓝 (-2 * (tailCoefficient params u) ^ (2 / ((params.N : ℝ) - 2) - 1) *
        variationTailCoefficient params u theta z /
        (((params.N : ℝ) - 2) * (((params.N : ℝ) - 2) * sourceDensityExponent params - 2)))) := by
  let m : ℝ := (params.N : ℝ) - 2
  let k : ℝ := sourceDensityExponent params
  let e : ℝ := k - 2 / m
  let ell : ℝ := tailCoefficient params u
  let d : ℝ := variationTailCoefficient params u theta z
  have hm : 0 < m := by
    dsimp only [m]
    exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hell : 0 < ell := solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN
  have hgap := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
  have hn := hu.isAdmissible.N_pos_real
  have ha2 : 0 < m * k - 2 := by
    change (params.N : ℝ) + 2 < m * k at hgap
    linarith
  have hden := (inverse_scaled_level_tendsto hu hN ha w theta).rpow_const
    (p := e) (Or.inl hell.ne')
  have hflux := ((ground_jacobi_flux_combination_scaled_tendsto hu hN ha w hp2 theta hz hODE).comp
    (ground_inverseRadius_tendsto_zero hu hN ha w theta)).div hden
      (Real.rpow_pos_of_pos hell e).ne'
  have hfluxcoeff : (k * ell ^ (k - 1) * d / (m * k - 2)) / ell ^ e =
      k * ell ^ (2 / m - 1) * d / (m * k - 2) := by
    calc
      _ = k * (ell ^ (k - 1) / ell ^ e) * d / (m * k - 2) := by ring
      _ = k * ell ^ ((k - 1) - e) * d / (m * k - 2) := by
        rw [← Real.rpow_sub hell]
      _ = _ := by rw [show (k - 1) - e = 2 / m - 1 by dsimp only [e]; ring]
  change Tendsto _ (𝓝[>] 0) (𝓝 ((k * ell ^ (k - 1) * d / (m * k - 2)) / ell ^ e)) at hflux
  rw [hfluxcoeff] at hflux
  have hcombo : Tendsto (fun t : ℝ =>
      (inverseRadius params u theta t * deriv z (inverseRadius params u theta t) +
        m * z (inverseRadius params u theta t)) / t ^ e) (𝓝[>] 0)
      (𝓝 (k * ell ^ (2 / m - 1) * d / (m * k - 2))) := by
    apply hflux.congr'
    have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
    have ht0 := mem_Ioi.mp ht
    have hr := ground_inverseRadius_pos hu w theta ht0 htA
    have he : m * e = m * k - 2 := by dsimp only [e]; field_simp [hm.ne'] <;> ring
    have hp : ((inverseRadius params u theta t) ^ m * t) ^ e =
        (inverseRadius params u theta t) ^ (m * k - 2) * t ^ e := by
      rw [Real.mul_rpow (Real.rpow_nonneg hr.le _) ht0.le, ← Real.rpow_mul hr.le, he]
    change ((inverseRadius params u theta t) ^ (m * k - 2) *
      (inverseRadius params u theta t * deriv z (inverseRadius params u theta t) +
        m * z (inverseRadius params u theta t))) /
      ((inverseRadius params u theta t) ^ m * t) ^ e = _
    rw [hp]
    field_simp [(Real.rpow_pos_of_pos hr (m * k - 2)).ne',
      (Real.rpow_pos_of_pos ht0 e).ne']
  have hprod := ((sourceReaction_scaled_tendsto_zero hu.isAdmissible hp2).mul
    (ground_inverseVariation_div_radius_tendsto hu hN ha w hp2 theta hz hODE)).mul
      (ground_inverse_radius_power_scaled_tendsto hu hN ha w theta (2 : ℝ))
  have hellpow : ell ^ (2 / m) / ell = ell ^ (2 / m - 1) := by
    simpa only [Real.rpow_one] using (Real.rpow_sub hell (2 / m) 1).symm
  have hprodcoeff : (1 * (d / (m * ell))) * ell ^ (2 / m) =
      ell ^ (2 / m - 1) * d / m := by
    calc
      _ = (ell ^ (2 / m) / ell) * d / m := by ring
      _ = _ := by rw [hellpow]
  change Tendsto _ (𝓝[>] 0) (𝓝 ((1 * (d / (m * ell))) * ell ^ (2 / m))) at hprod
  rw [hprodcoeff] at hprod
  have hterm : Tendsto (fun t : ℝ =>
      (inverseRadius params u theta t * sourceReaction params t * z (inverseRadius params u theta t) /
        inverseSpeed params u theta t) / t ^ e) (𝓝[>] 0)
      (𝓝 (ell ^ (2 / m - 1) * d / m)) := by
    apply hprod.congr'
    have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
    have ht0 := mem_Ioi.mp ht
    have hr := ground_inverseRadius_pos hu w theta ht0 htA
    have hw := ground_inverseSpeed_pos hu hN ha w theta ht0 htA
    have hp : t ^ k = t ^ e * t ^ (2 / m) := by
      rw [← Real.rpow_add ht0]
      congr 1
      dsimp only [e]
      ring
    change ((sourceReaction params t / t ^ k) *
      ((z (inverseRadius params u theta t) / inverseSpeed params u theta t) /
        inverseRadius params u theta t)) *
      ((inverseRadius params u theta t) ^ (2 : ℝ) * t ^ (2 / m)) = _
    rw [hp, Real.rpow_two]
    field_simp [hr.ne', hw.ne', (Real.rpow_pos_of_pos ht0 e).ne',
      (Real.rpow_pos_of_pos ht0 (2 / m)).ne'] <;> ring
  have hd := hterm.sub hcombo
  have hc : ell ^ (2 / m - 1) * d / m -
      k * ell ^ (2 / m - 1) * d / (m * k - 2) =
      -2 * ell ^ (2 / m - 1) * d / (m * (m * k - 2)) := by
    field_simp [hm.ne', ha2.ne'] <;> ring
  rw [hc] at hd
  apply hd.congr'
  apply Eventually.of_forall
  intro t
  dsimp only [inverseVariationFlux, m, Pi.sub_apply]
  ring

private theorem levelJacobiPohozaev_eq_flux {n t : ℝ} {R W F H Z D : ℝ → ℝ}
    (hr : R t ≠ 0) (hw : W t ≠ 0) :
    levelJacobiPohozaev R W H (fun s => Z s / W s) (inverseJacobiSlope n R W F Z D) t =
      (-(n - 2) * Z t - R t * D t + R t * F t * Z t / W t) / 2 +
        (R t * H t / W t) *
          (2 * ((Z t / W t) / R t) -
            (-(n - 2) * Z t - R t * D t + R t * F t * Z t / W t) / (R t * W t)) := by
  dsimp only [levelJacobiPohozaev, inverseJacobiSlope]
  field_simp [hr, hw] <;> ring

/-- The original D4.2 coefficient of literal T is derived from the actual
signed flux and primitive tails, with fixed K identically absent. -/
theorem ground_inverseVariationPohozaev_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    Tendsto (fun t : ℝ => inverseVariationPohozaev params u theta z t /
      t ^ (sourceDensityExponent params - 2 / ((params.N : ℝ) - 2))) (𝓝[>] 0)
      (𝓝 ((2 * (((params.N : ℝ) - 2) / 2 -
          (params.N : ℝ) / (sourceDensityExponent params + 1)) /
        (((params.N : ℝ) - 2) ^ 2 * (((params.N : ℝ) - 2) * sourceDensityExponent params - 2))) *
        (tailCoefficient params u) ^ (2 / ((params.N : ℝ) - 2) - 1) *
        variationTailCoefficient params u theta z)) := by
  let n : ℝ := params.N
  let m : ℝ := n - 2
  let k : ℝ := sourceDensityExponent params
  let e : ℝ := k - 2 / m
  let ell : ℝ := tailCoefficient params u
  let d : ℝ := variationTailCoefficient params u theta z
  have hm : 0 < m := by
    dsimp only [m, n]
    exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hn : 2 < n := by dsimp only [n]; exact_mod_cast (by omega : 2 < params.N)
  have hnm : n = m + 2 := by dsimp only [m]; ring
  have hell : 0 < ell := solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN
  have hk : 0 < k + 1 := by
    have hk := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).1
    change 1 < k at hk
    linarith
  have hgap := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
  change n + 2 < m * k at hgap
  have ha2 : 0 < m * k - 2 := by linarith
  have hme : m * e = m * k - 2 := by dsimp only [e]; field_simp [hm.ne'] <;> ring
  have he1 : 0 < e - 1 := by nlinarith
  have hdelta := ground_inverseVariationFlux_scaled_tendsto hu hN ha w hp2 theta hz hODE
  change Tendsto (fun t : ℝ => inverseVariationFlux params u theta z t / t ^ e) (𝓝[>] 0)
    (𝓝 (-2 * ell ^ (2 / m - 1) * d / (m * (m * k - 2)))) at hdelta
  have ht0 : Tendsto (fun t : ℝ => t ^ (e - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => t ^ (e - 1)) 0 :=
      continuousAt_id.rpow_const (Or.inr he1.le)
    simpa only [Real.zero_rpow he1.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsmall := (hdelta.mul ht0).div (ground_inverse_rw_div_level_tendsto hu hN ha w theta) hm.ne'
  simp only [mul_zero, zero_div] at hsmall
  have hsmall' : Tendsto (fun t : ℝ => inverseVariationFlux params u theta z t /
      (inverseRadius params u theta t * inverseSpeed params u theta t)) (𝓝[>] 0) (𝓝 0) := by
    apply hsmall.congr'
    have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
    have htp := mem_Ioi.mp ht
    have hr := ground_inverseRadius_pos hu w theta htp htA
    have hw := ground_inverseSpeed_pos hu hN ha w theta htp htA
    have hp : t ^ e = t ^ (e - 1) * t := by
      calc
        _ = t ^ ((e - 1) + 1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add htp, Real.rpow_one]
    change ((inverseVariationFlux params u theta z t / t ^ e) * t ^ (e - 1)) /
      (inverseRadius params u theta t * inverseSpeed params u theta t / t) = _
    rw [hp]
    field_simp [htp.ne', hr.ne', hw.ne', (Real.rpow_pos_of_pos htp (e - 1)).ne']
  have hh := ground_inverseVariation_div_radius_tendsto hu hN ha w hp2 theta hz hODE
  have hH := ground_inverse_primitive_second_tail_tendsto hu hN ha w hp2 theta
  have hd := (hdelta.div_const 2).add (hH.mul ((hh.const_mul 2).sub hsmall'))
  have hellpow : ell ^ (2 / m) = ell ^ (2 / m - 1) * ell := by
    calc
      _ = ell ^ ((2 / m - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hell, Real.rpow_one]
  have hc : (-2 * ell ^ (2 / m - 1) * d / (m * (m * k - 2))) / 2 +
      (ell ^ (2 / m) / (m * (k + 1))) * (2 * (d / (m * ell)) - 0) =
      (2 * (m / 2 - n / (k + 1)) / (m ^ 2 * (m * k - 2))) * ell ^ (2 / m - 1) * d := by
    rw [hellpow, hnm]
    field_simp [hm.ne', hk.ne', hell.ne', ha2.ne'] <;> ring
  change Tendsto _ (𝓝[>] 0) (𝓝 ((-2 * ell ^ (2 / m - 1) * d / (m * (m * k - 2))) / 2 +
    (ell ^ (2 / m) / (m * (k + 1))) * (2 * (d / (m * ell)) - 0))) at hd
  rw [hc] at hd
  apply hd.congr'
  have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht htA
  have htp := mem_Ioi.mp ht
  have hr := (ground_inverseRadius_pos hu w theta htp htA).ne'
  have hw := (ground_inverseSpeed_pos hu hN ha w theta htp htA).ne'
  have hT := levelJacobiPohozaev_eq_flux (n := n)
    (R := inverseRadius params u theta) (W := inverseSpeed params u theta)
    (F := sourceReaction params) (H := sourcePrimitive params)
    (Z := fun s => z (inverseRadius params u theta s))
    (D := fun s => deriv z (inverseRadius params u theta s)) hr hw
  change (inverseVariationFlux params u theta z t / t ^ e) / 2 +
    ((inverseRadius params u theta t * sourcePrimitive params t / inverseSpeed params u theta t) / t ^ e) *
      (2 * (inverseVariation params u theta z t / inverseRadius params u theta t) -
        inverseVariationFlux params u theta z t /
          (inverseRadius params u theta t * inverseSpeed params u theta t)) = _
  change _ = levelJacobiPohozaev (inverseRadius params u theta) (inverseSpeed params u theta)
    (sourcePrimitive params) (fun s => z (inverseRadius params u theta s) / inverseSpeed params u theta s)
    (inverseJacobiSlope n (inverseRadius params u theta) (inverseSpeed params u theta) (sourceReaction params)
      (fun s => z (inverseRadius params u theta s)) (fun s => deriv z (inverseRadius params u theta s))) t / t ^ e
  rw [hT]
  dsimp only [inverseVariationFlux, inverseVariation, n, m]
  ring

/-- D4's negative tail sign follows from its paid coefficient when the
actual signed tail coefficient is negative. -/
theorem ground_inverseVariationPohozaev_eventually_neg_tail {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hd : variationTailCoefficient params u theta z < 0) :
    ∀ᶠ t in 𝓝[>] 0, inverseVariationPohozaev params u theta z t < 0 := by
  let m : ℝ := (params.N : ℝ) - 2
  let k : ℝ := sourceDensityExponent params
  let c : ℝ := m / 2 - (params.N : ℝ) / (k + 1)
  have hm : 0 < m := by
    dsimp only [m]
    exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hbase : 0 < c / (m * (m * k - 2)) :=
    source_second_pohozaev_coefficient_pos hu.isAdmissible hN ha hp2
  have hc : 0 < 2 * c / (m ^ 2 * (m * k - 2)) := by
    have he : 2 * c / (m ^ 2 * (m * k - 2)) =
        (2 / m) * (c / (m * (m * k - 2))) := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
      ring
    rw [he]
    exact mul_pos (div_pos (by norm_num) hm) hbase
  have hell := solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN
  have hneg : (2 * c / (m ^ 2 * (m * k - 2))) *
      (tailCoefficient params u) ^ (2 / m - 1) * variationTailCoefficient params u theta z < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hc (Real.rpow_pos_of_pos hell _)) hd
  have htail := (ground_inverseVariationPohozaev_scaled_tendsto hu hN ha w hp2 theta hz hODE).eventually
    (Iio_mem_nhds hneg)
  filter_upwards [htail, self_mem_nhdsWithin] with t ht ht0
  simpa only [zero_mul] using (div_lt_iff₀ (Real.rpow_pos_of_pos (mem_Ioi.mp ht0) _)).mp ht

end TfcTf000.NewtonKernelTailEndpoint
end S01
