import Conjectures.Tfc.Tf028.CriticalLogComplementarity
import Conjectures.Tfc.Tf028.CriticalLogGroundNormalization
import Conjectures.Tfc.Tf028.CriticalLogUniformForm
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Literal raw potentials and the actual every-original-ground density law

F045 / TF028, original Section 2, (2.1)-(2.2). The same original Gamma
factor is removed by a genuine integral identity, not a convention about
the potential. Existing all-space Holder rows and the actual L1 bound
pay every near/far row and the raw row. Positive-dimensional singleton
nullity pays the point diagonal. The true source split and fixed near
majorant then give the pointwise upper bound with no support premise.

The paid measurable representative and energy AE law transport actual
complementarity back to the entire original AE density class. No
measurable-ground, height, compact support, finite log moment, radiality,
zero law or potential estimate is assumed. Every fixed beta>1 remains.
See raw-potential-reuse-interfaces-v1.md for the complete prebody map.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

local instance (N : ℕ) : SFinite (lebesgue N) := by unfold lebesgue; infer_instance

def rawDensityPotential (N : ℕ) (epsilon : ℝ) (rho : Profile N) : Profile N :=
  fun x => ∫ y, rawRieszKernel N epsilon (x-y) * rho y ∂lebesgue N

def nearDifferencePotential (N : ℕ) (epsilon : ℝ) (rho : Profile N) : Profile N :=
  fun x => ∫ y, nearDifferenceKernel N epsilon (x-y) * rho y ∂lebesgue N

def farDifferencePotential (N : ℕ) (epsilon : ℝ) (rho : Profile N) : Profile N :=
  fun x => ∫ y, farDifferenceKernel N epsilon (x-y) * rho y ∂lebesgue N

/-- The potential itself is preserved at every x under the actual density AE law. -/
theorem rawDensityPotential_congr_ae {N : ℕ} {rho eta : Profile N}
    (h : rho =ᵐ[lebesgue N] eta) (epsilon : ℝ) (x : Space N) :
    rawDensityPotential N epsilon rho x = rawDensityPotential N epsilon eta x := by
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy]

/-- A literal pointwise kernel identity pays the SAME original factor in each row. -/
theorem densityPotential_eq_gamma_raw (N : ℕ) (epsilon : ℝ)
    (rho : Profile N) (x : Space N) :
    SmallSetInteraction.densityPotential N ((N : ℝ)-epsilon) rho x =
      rieszConstant N ((N : ℝ)-epsilon) * rawDensityPotential N epsilon rho x := by
  change (∫ y, rieszKernel N ((N : ℝ)-epsilon) (x-y) * rho y ∂lebesgue N) = _
  calc
    _ = ∫ y, rieszConstant N ((N : ℝ)-epsilon) *
        (rawRieszKernel N epsilon (x-y) * rho y) ∂lebesgue N := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        change rieszKernel N ((N : ℝ)-epsilon) (x-y) * rho y =
          rieszConstant N ((N : ℝ)-epsilon) * (rawRieszKernel N epsilon (x-y) * rho y)
        rw [rieszKernel_eq_gamma_raw]
        ring
    _ = _ := integral_const_mul _ _

/-- True all-space rows and the exact source split; the diagonal is actually null. -/
theorem DensityClass.raw_potential_rows_data {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hrho : DensityClass N beta rho) :
    ∀ x : Space N,
      Integrable (fun y => rawRieszKernel N epsilon (x-y) * rho y) (lebesgue N) ∧
      rawDensityPotential N epsilon rho x =
        1 + epsilon * (nearDifferencePotential N epsilon rho x -
          farDifferencePotential N epsilon rho x) ∧
      0 ≤ farDifferencePotential N epsilon rho x ∧
      |nearDifferencePotential N epsilon rho x| ≤
        kernelRowConstant beta (nearDifferenceKernel N epsilon) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hK := nearDifferenceKernel_memLp hN he he le_rfl
    (zero_lt_one.trans (dualExponent_gt_one hb)) hedual
  have hrows := kernel_rows_unit_beta hb hK hrho.memLp_beta hrho.beta_moment
  have hm : Integrable rho (lebesgue N) := memLp_one_iff_integrable.mp hrho.memLp_one
  intro x
  have hn : Integrable (fun y => nearDifferenceKernel N epsilon (x-y) * rho y)
      (lebesgue N) := (hrows x).1
  have hf : Integrable (fun y => farDifferenceKernel N epsilon (x-y) * rho y)
      (lebesgue N) := by
    have hmajor : Integrable (fun y : Space N => epsilon⁻¹ * ‖rho y‖) (lebesgue N) :=
      hm.norm.const_mul epsilon⁻¹
    have hmeas : AEStronglyMeasurable
        (fun y : Space N => farDifferenceKernel N epsilon (x-y) * rho y) (lebesgue N) :=
      (((farDifferenceKernel_measurable N epsilon).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable).mul hrho.memLp_one.aestronglyMeasurable
    apply hmajor.mono' hmeas
    exact Eventually.of_forall fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (farDifferenceKernel_norm_le N he (x-y)) (norm_nonneg _)
  have hsub : Integrable (fun y : Space N =>
      nearDifferenceKernel N epsilon (x-y) * rho y -
        farDifferenceKernel N epsilon (x-y) * rho y) (lebesgue N) :=
    (hn.sub hf).congr (Eventually.of_forall fun y => rfl)
  have hscaled : Integrable (fun y : Space N => epsilon *
      (nearDifferenceKernel N epsilon (x-y) * rho y -
        farDifferenceKernel N epsilon (x-y) * rho y)) (lebesgue N) := hsub.const_mul epsilon
  have hdiag : ∀ᵐ y ∂lebesgue N, y ≠ x := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne x
  have hpoint : (fun y : Space N => rawRieszKernel N epsilon (x-y) * rho y) =ᵐ[lebesgue N]
      (fun y : Space N => rho y + epsilon *
        (nearDifferenceKernel N epsilon (x-y) * rho y -
          farDifferenceKernel N epsilon (x-y) * rho y)) := by
    filter_upwards [hdiag] with y hy
    rw [rawRieszKernel_difference_identity N he (sub_ne_zero.mpr (Ne.symm hy))]
    ring
  have hiraw : Integrable (fun y : Space N => rawRieszKernel N epsilon (x-y) * rho y)
      (lebesgue N) := (hm.add hscaled).congr hpoint.symm
  have hsplit : rawDensityPotential N epsilon rho x =
      1 + epsilon * (nearDifferencePotential N epsilon rho x -
        farDifferencePotential N epsilon rho x) := by
    have hint : (∫ y : Space N, nearDifferenceKernel N epsilon (x-y) * rho y -
          farDifferenceKernel N epsilon (x-y) * rho y ∂lebesgue N) =
        nearDifferencePotential N epsilon rho x - farDifferencePotential N epsilon rho x := by
      simpa only [Pi.sub_apply, nearDifferencePotential, farDifferencePotential] using integral_sub hn hf
    calc
      _ = ∫ y : Space N, rho y + epsilon *
          (nearDifferenceKernel N epsilon (x-y) * rho y -
            farDifferenceKernel N epsilon (x-y) * rho y) ∂lebesgue N := integral_congr_ae hpoint
      _ = _ := by rw [integral_add hm hscaled, integral_const_mul, hint, hrho.mass]
  have hfar : 0 ≤ farDifferencePotential N epsilon rho x := by
    apply integral_nonneg_of_ae
    filter_upwards [hrho.nonnegative] with y hy
    have hynn : 0 ≤ rho y := hy
    exact mul_nonneg (farDifferenceKernel_nonneg N he (x-y)) hynn
  have hnear : |nearDifferencePotential N epsilon rho x| ≤
      kernelRowConstant beta (nearDifferenceKernel N epsilon) := by
    have hnorm : |nearDifferencePotential N epsilon rho x| ≤
        ∫ y, ‖nearDifferenceKernel N epsilon (x-y) * rho y‖ ∂lebesgue N := by
      simpa only [nearDifferencePotential, Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun y => nearDifferenceKernel N epsilon (x-y) * rho y)
    exact hnorm.trans (hrows x).2
  exact ⟨hiraw, hsplit, hfar, hnear⟩

/-- The fixed original near constant bounds every actual raw potential on all space. -/
theorem DensityClass.raw_potential_uniform_upper_bound {N : ℕ} (hN : 1 ≤ N)
    {beta d epsilon : ℝ} (hb : 1 < beta) (hd : 0 < d)
    (hdt : d * dualExponent beta < (N : ℝ)) (he : 0 < epsilon) (hed : epsilon ≤ d)
    {rho : Profile N} (hrho : DensityClass N beta rho) (x : Space N) :
    (rawDensityPotential N epsilon rho x - 1) / epsilon ≤
      kernelRowConstant beta (fixedNearMajorant N d) := by
  have ht : 0 < dualExponent beta := zero_lt_one.trans (dualExponent_gt_one hb)
  have hedual : epsilon * dualExponent beta < (N : ℝ) :=
    (mul_le_mul_of_nonneg_right hed ht.le).trans_lt hdt
  obtain ⟨_, hsplit, hfar, hnear⟩ := hrho.raw_potential_rows_data hN hb he hedual x
  have hK := nearDifferenceKernel_memLp hN he hd hed ht hdt
  have hU := fixedNearMajorant_memLp hN ht hdt
  have hnorm : kernelRowConstant beta (nearDifferenceKernel N epsilon) ≤
      kernelRowConstant beta (fixedNearMajorant N d) := by
    apply kernelRowConstant_mono_of_norm_le hb hK hU
    intro z
    rw [Real.norm_of_nonneg (fixedNearMajorant_nonneg N hd z)]
    exact nearDifferenceKernel_norm_le N he hd hed z
  have hvalue : (rawDensityPotential N epsilon rho x - 1) / epsilon =
      nearDifferencePotential N epsilon rho x - farDifferencePotential N epsilon rho x := by
    rw [hsplit]
    field_simp [he.ne'] <;> ring
  rw [hvalue]
  exact (sub_le_self _ hfar).trans (((le_abs_self _).trans hnear).trans hnorm)

/-- The literal original AE class needs no extra measurable-ground hypothesis. -/
theorem DensityClass.raw_positive_part_formula {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hrho : DensityClass N beta rho)
    (hmax : rawDensityEnergy epsilon rho = unitDensitySupremum N beta epsilon) :
    ∀ᵐ x ∂lebesgue N, rho x =
      (max ((2 * rawDensityPotential N epsilon rho x / rawDensityEnergy epsilon rho -
        densityMassExponent N beta epsilon) / (beta * densityLocalExponent N beta epsilon)) 0) ^
          (1 / (beta-1)) := by
  obtain ⟨eta, hm, _hnn, hc, hrep, hEnergy⟩ := hrho.exists_measurable_nonnegative_representative
  have hmaxeta : rawDensityEnergy epsilon eta = unitDensitySupremum N beta epsilon :=
    (hEnergy epsilon).trans hmax
  have hform := hc.density_positive_part_formula hN hb he hedual hm hmaxeta
  have heN := epsilon_lt_dimension_of_dual hb he hedual
  have hGamma : 0 < rieszConstant N ((N : ℝ)-epsilon) :=
    rieszConstant_pos (sub_pos.mpr heN) (sub_lt_self _ he)
  have hE : 0 < rawDensityEnergy epsilon rho := hrho.rawDensityEnergy_pos hN hb he heN hedual
  filter_upwards [hrep, hform] with x hx hfx
  have hV : rawDensityPotential N epsilon eta x = rawDensityPotential N epsilon rho x :=
    (rawDensityPotential_congr_ae hrep epsilon x).symm
  have hratio : 2 * SmallSetInteraction.densityPotential N ((N : ℝ)-epsilon) eta x /
      CriticalProfile.rieszDensityEnergy N ((N : ℝ)-epsilon) eta =
        2 * rawDensityPotential N epsilon rho x / rawDensityEnergy epsilon rho := by
    rw [densityPotential_eq_gamma_raw, rieszDensityEnergy_eq_gamma_raw, hV, hEnergy epsilon]
    field_simp [hGamma.ne', hE.ne'] <;> ring
  calc
    rho x = eta x := hx
    _ = _ := by rw [hratio] at hfx; exact hfx

/-- The source first-order equation (2.2) is actual finite-alpha algebra on positive values. -/
theorem DensityClass.positive_power_source_identity {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hrho : DensityClass N beta rho)
    (hmax : rawDensityEnergy epsilon rho = unitDensitySupremum N beta epsilon) :
    ∀ᵐ x ∂lebesgue N, 0 < rho x → rho x ^ (beta-1) =
      1 + (2 * (N : ℝ) / dualExponent beta) *
        (((rawDensityPotential N epsilon rho x - 1) / epsilon -
          firstOrderEnergy epsilon rho) / rawDensityEnergy epsilon rho) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hb0 : 0 < beta := zero_lt_one.trans hb
  have hbm : 0 < beta-1 := sub_pos.mpr hb
  have hk : 0 < 1 / (beta-1) := one_div_pos.mpr hbm
  have hE : 0 < rawDensityEnergy epsilon rho := hrho.rawDensityEnergy_pos hN hb he
    (epsilon_lt_dimension_of_dual hb he hedual) hedual
  filter_upwards [hrho.raw_positive_part_formula hN hb he hedual hmax] with x hx
  intro hxpos
  let Q : ℝ := (2 * rawDensityPotential N epsilon rho x / rawDensityEnergy epsilon rho -
    densityMassExponent N beta epsilon) / (beta * densityLocalExponent N beta epsilon)
  have hformula : rho x = (max Q 0) ^ (1 / (beta-1)) := hx
  have hQ : 0 < Q := by
    by_contra hnot
    have hQzero : max Q 0 = 0 := max_eq_right (le_of_not_gt hnot)
    have hz : rho x = 0 := by rw [hformula, hQzero, Real.zero_rpow hk.ne']
    exact (ne_of_gt hxpos) hz
  have hp : rho x ^ (beta-1) = Q := by
    rw [hformula, max_eq_left hQ.le, ← Real.rpow_mul hQ.le]
    have hexp : (1 / (beta-1)) * (beta-1) = 1 := by field_simp [hbm.ne']
    rw [hexp, Real.rpow_one]
  calc
    _ = Q := hp
    _ = _ := by
      dsimp only [Q]
      unfold densityMassExponent densityLocalExponent dualExponent firstOrderEnergy
      field_simp [hn.ne', hb0.ne', hbm.ne', he.ne', hE.ne'] <;> ring

/-- Both laws concern the SAME actual normalization of EVERY supplied original ground. -/
theorem every_original_normalized_density_source_law {N : ℕ} {q epsilon : ℝ}
    {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N 2 q ((N : ℝ)-epsilon)) u)
    (hedual : epsilon * dualExponent (q/2) < (N : ℝ)) :
    let rho : Profile N := normalizedDensity N q ((N : ℝ)-epsilon) u
    (∀ᵐ x ∂lebesgue N, rho x =
      (max ((2 * rawDensityPotential N epsilon rho x / rawDensityEnergy epsilon rho -
        densityMassExponent N (q/2) epsilon) / ((q/2) * densityLocalExponent N (q/2) epsilon)) 0) ^
          (1 / (q/2-1))) ∧
    (∀ᵐ x ∂lebesgue N, 0 < rho x → rho x ^ (q/2-1) =
      1 + (2 * (N : ℝ) / dualExponent (q/2)) *
        (((rawDensityPotential N epsilon rho x - 1) / epsilon -
          firstOrderEnergy epsilon rho) / rawDensityEnergy epsilon rho)) := by
  have hN : 1 ≤ N := hu.isAdmissible.1
  have hq : (2 : ℝ) < q := hu.isAdmissible.q_gt_two
  have hb : 1 < q/2 := by linarith only [hq]
  have he : 0 < epsilon := by
    have h : (N : ℝ)-epsilon < (N : ℝ) := hu.isAdmissible.alpha_lt_N
    linarith only [h]
  have hc := every_original_normalized_density_class hu
  have hmax := every_original_raw_density_supremum hu hedual
  exact ⟨hc.raw_positive_part_formula hN hb he hedual hmax,
    hc.positive_power_source_identity hN hb he hedual hmax⟩

end TfcTf000.CriticalLog
