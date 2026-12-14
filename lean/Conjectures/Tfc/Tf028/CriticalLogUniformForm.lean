import Conjectures.Tfc.Tf028.CriticalLogRawEnergy
import Conjectures.Tfc.Tf028.NearNewtonInteraction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Uniform first-order near bound on the entire original density class

F045 / TF028, original Sections 1--3. Every fixed beta>1 is retained,
including beta<2. The actual two unit moments, whole-space finite-power
interpolation and frozen quantitative mixed Young theorem pay the bound.
The fixed d majorant is independent of epsilon and of every density.
No compact support, height, radiality, ground state or far log moment is
assumed. Finite prelimit far cost remains nonnegative on the actual
product-AE class, so the literal source J_e and E_e have uniform upper
bounds before any compactness or attainment argument.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

local instance (N : ℕ) : SFinite (lebesgue N) := by unfold lebesgue; infer_instance

/-- The fixed all-space power majorant already paid by the near-kernel module. -/
def fixedNearMajorant (N : ℕ) (d : ℝ) : Profile N :=
  fun z => d⁻¹ * EndpointKernel.majorant N d z

/-- A finite fixed constant for all unit-moment densities and all 0<epsilon<=d. -/
def uniformNearConstant (N : ℕ) (beta d : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / pairExponent beta) * (2 : ℝ) ^ (1 / pairExponent beta) *
    kernelRowConstant beta (fixedNearMajorant N d)

theorem fixedNearMajorant_nonneg (N : ℕ) {d : ℝ} (hd : 0 < d) (z : Space N) :
    0 ≤ fixedNearMajorant N d z :=
  mul_nonneg (inv_nonneg.mpr hd.le) (EndpointKernel.majorant_nonneg N d z)

theorem fixedNearMajorant_memLp {N : ℕ} (hN : 1 ≤ N) {d t : ℝ}
    (ht : 0 < t) (hdt : d * t < (N : ℝ)) :
    MemLp (fixedNearMajorant N d) (ENNReal.ofReal t) (lebesgue N) :=
  (EndpointKernel.majorant_memLp hN ht hdt).const_mul d⁻¹

theorem uniformNearConstant_nonneg (N : ℕ) (beta d : ℝ) :
    0 ≤ uniformNearConstant N beta d :=
  mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _))
    (kernelRowConstant_nonneg beta (fixedNearMajorant N d))

/-- Actual unit-moment quantitative interpolation, without a finite ambient measure. -/
theorem DensityClass.intermediate_moment_le_two {N : ℕ} {beta r : ℝ}
    (hr1 : 1 ≤ r) (hrb : r ≤ beta) {rho : Profile N}
    (hrho : DensityClass N beta rho) : localLq r rho ≤ 2 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hb0 : 0 < beta := hr0.trans_le hrb
  have hir : Integrable (fun x : Space N => |rho x| ^ r) (lebesgue N) :=
    CriticalProfile.finite_power_integrable hr0
      (memLp_between_one_beta hrho.memLp_one hrho.memLp_beta hr1 hrb)
  have hi1 : Integrable (fun x : Space N => |rho x|) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using (memLp_one_iff_integrable.mp hrho.memLp_one).norm
  have hib : Integrable (fun x : Space N => |rho x| ^ beta) (lebesgue N) :=
    CriticalProfile.finite_power_integrable hb0 hrho.memLp_beta
  have hpoint (x : Space N) : |rho x| ^ r ≤ |rho x| + |rho x| ^ beta := by
    by_cases hx : |rho x| ≤ 1
    · have h : |rho x| ^ r ≤ |rho x| := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (rho x)) hx
            (show (0 : ℝ) ≤ 1 by norm_num) hr1
      linarith only [h, Real.rpow_nonneg (abs_nonneg (rho x)) beta]
    · have h : |rho x| ^ r ≤ |rho x| ^ beta :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hx)) hrb
      linarith only [h, abs_nonneg (rho x)]
  have hm : (∫ x, |rho x| ∂lebesgue N) = 1 := by
    simpa only [Real.norm_eq_abs] using hrho.norm_mass_eq_one
  change (∫ x, |rho x| ^ r ∂lebesgue N) ≤ 2
  calc
    _ ≤ ∫ x, |rho x| + |rho x| ^ beta ∂lebesgue N :=
      integral_mono hir (hi1.add hib) hpoint
    _ = 2 := by
      rw [integral_add hi1 hib, hm]
      change 1 + localLq beta rho = 2
      rw [hrho.beta_moment]
      norm_num

/-- The literal finite Lt integral norm is monotone under an actual norm majorant. -/
theorem kernelRowConstant_mono_of_norm_le {N : ℕ} {beta : ℝ} (hb : 1 < beta)
    {K U : Profile N}
    (hK : MemLp K (ENNReal.ofReal (dualExponent beta)) (lebesgue N))
    (hU : MemLp U (ENNReal.ofReal (dualExponent beta)) (lebesgue N))
    (hKU : ∀ z : Space N, ‖K z‖ ≤ ‖U z‖) :
    kernelRowConstant beta K ≤ kernelRowConstant beta U := by
  have ht : 0 < dualExponent beta := zero_lt_one.trans (dualExponent_gt_one hb)
  have hKi : Integrable (fun z : Space N => ‖K z‖ ^ dualExponent beta) (lebesgue N) := by
    simpa only [ENNReal.toReal_ofReal ht.le] using
      hK.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top
  have hUi : Integrable (fun z : Space N => ‖U z‖ ^ dualExponent beta) (lebesgue N) := by
    simpa only [ENNReal.toReal_ofReal ht.le] using
      hU.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top
  have hI : (∫ z, ‖K z‖ ^ dualExponent beta ∂lebesgue N) ≤
      ∫ z, ‖U z‖ ^ dualExponent beta ∂lebesgue N :=
    integral_mono hKi hUi (fun z => Real.rpow_le_rpow (norm_nonneg _) (hKU z) ht.le)
  exact Real.rpow_le_rpow
    (integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg (K z)) _)) hI
    (div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) ht.le)

/-- A fixed near bound for EVERY original limiting competitor. -/
theorem DensityClass.nearDifferenceEnergy_uniform_abs_bound {N : ℕ}
    (hN : 1 ≤ N) {beta d epsilon : ℝ} (hb : 1 < beta) (hd : 0 < d)
    (hdt : d * dualExponent beta < (N : ℝ)) (he : 0 < epsilon)
    (hed : epsilon ≤ d) {rho : Profile N} (hrho : DensityClass N beta rho) :
    |nearDifferenceEnergy epsilon rho| ≤ uniformNearConstant N beta d := by
  obtain ⟨hr1, hr2, hrb, hbalance⟩ := pairExponent_data hb
  have hr0 : 0 < pairExponent beta := zero_lt_one.trans hr1
  have ht : 1 < dualExponent beta := dualExponent_gt_one hb
  have hR := memLp_between_one_beta hrho.memLp_one hrho.memLp_beta hr1.le hrb
  have hK := nearDifferenceKernel_memLp hN he hd hed (zero_lt_one.trans ht) hdt
  have hU := fixedNearMajorant_memLp hN (zero_lt_one.trans ht) hdt
  have hKn : kernelRowConstant beta (nearDifferenceKernel N epsilon) ≤
      kernelRowConstant beta (fixedNearMajorant N d) := by
    apply kernelRowConstant_mono_of_norm_le hb hK hU
    intro z
    rw [Real.norm_of_nonneg (fixedNearMajorant_nonneg N hd z)]
    exact nearDifferenceKernel_norm_le N he hd hed z
  have hM : localLq (pairExponent beta) rho ≤ 2 :=
    hrho.intermediate_moment_le_two hr1.le hrb
  have hMn : 0 ≤ localLq (pairExponent beta) rho :=
    integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg (rho x)) _)
  have hMp : localLq (pairExponent beta) rho ^ (1 / pairExponent beta) ≤
      (2 : ℝ) ^ (1 / pairExponent beta) :=
    Real.rpow_le_rpow hMn hM (div_nonneg (by norm_num) hr0.le)
  have hMpn : 0 ≤ localLq (pairExponent beta) rho ^ (1 / pairExponent beta) :=
    Real.rpow_nonneg hMn _
  have htwo : 0 ≤ (2 : ℝ) ^ (1 / pairExponent beta) := Real.rpow_nonneg (by norm_num) _
  have hprod : localLq (pairExponent beta) rho ^ (1 / pairExponent beta) *
      localLq (pairExponent beta) rho ^ (1 / pairExponent beta) ≤
      (2 : ℝ) ^ (1 / pairExponent beta) * (2 : ℝ) ^ (1 / pairExponent beta) :=
    mul_le_mul hMp hMp hMpn htwo
  have hY : |nearDifferenceEnergy epsilon rho| ≤
      localLq (pairExponent beta) rho ^ (1 / pairExponent beta) *
      localLq (pairExponent beta) rho ^ (1 / pairExponent beta) *
      kernelRowConstant beta (nearDifferenceKernel N epsilon) := by
    simpa only [nearDifferenceEnergy, localLq, absPow, kernelRowConstant, Real.norm_eq_abs] using
      NearNewtonYoung.mixed_pairEnergy_abs_bound hr0 ht hbalance hR hR hK
  exact hY.trans (mul_le_mul hprod hKn
    (kernelRowConstant_nonneg beta (nearDifferenceKernel N epsilon)) (mul_nonneg htwo htwo))

/-- Actual far prelimit sign, paid on both product-AE density coordinates. -/
theorem DensityClass.farDifferenceEnergy_nonneg {N : ℕ} {beta epsilon : ℝ}
    (he : 0 < epsilon) {rho : Profile N} (hrho : DensityClass N beta rho) :
    0 ≤ farDifferenceEnergy epsilon rho := by
  have hfst := (Measure.quasiMeasurePreserving_fst
    (μ := lebesgue N) (ν := lebesgue N)).ae hrho.nonnegative
  have hsnd := (Measure.quasiMeasurePreserving_snd
    (μ := lebesgue N) (ν := lebesgue N)).ae hrho.nonnegative
  apply integral_nonneg_of_ae
  filter_upwards [hfst, hsnd] with z hz1 hz2
  have hz1' : 0 ≤ rho z.1 := hz1
  have hz2' : 0 ≤ rho z.2 := hz2
  exact mul_nonneg (mul_nonneg hz1' (farDifferenceKernel_nonneg N he (z.1-z.2))) hz2'

/-- The literal source J_e has a fixed upper bound before any radial compactness. -/
theorem DensityClass.firstOrderEnergy_uniform_upper_bound {N : ℕ}
    (hN : 1 ≤ N) {beta d epsilon : ℝ} (hb : 1 < beta) (hd : 0 < d)
    (hdt : d * dualExponent beta < (N : ℝ)) (he : 0 < epsilon)
    (hed : epsilon ≤ d) {rho : Profile N} (hrho : DensityClass N beta rho) :
    firstOrderEnergy epsilon rho ≤ uniformNearConstant N beta d := by
  have het : epsilon * dualExponent beta < (N : ℝ) :=
    (mul_le_mul_of_nonneg_right hed (zero_lt_one.trans (dualExponent_gt_one hb)).le).trans_lt hdt
  rw [hrho.firstOrderEnergy_identity hN hb he het]
  have hnear := hrho.nearDifferenceEnergy_uniform_abs_bound hN hb hd hdt he hed
  have hfar := hrho.farDifferenceEnergy_nonneg he
  exact (sub_le_self _ hfar).trans ((le_abs_self _).trans hnear)

/-- Genuine raw Riesz energy upper bound on the FULL original unit class. -/
theorem DensityClass.rawDensityEnergy_uniform_upper_bound {N : ℕ}
    (hN : 1 ≤ N) {beta d epsilon : ℝ} (hb : 1 < beta) (hd : 0 < d)
    (hdt : d * dualExponent beta < (N : ℝ)) (he : 0 < epsilon)
    (hed : epsilon ≤ d) {rho : Profile N} (hrho : DensityClass N beta rho) :
    rawDensityEnergy epsilon rho ≤ 1 + epsilon * uniformNearConstant N beta d := by
  have hJ := hrho.firstOrderEnergy_uniform_upper_bound hN hb hd hdt he hed
  change (rawDensityEnergy epsilon rho - 1) / epsilon ≤ uniformNearConstant N beta d at hJ
  have h := (div_le_iff₀ he).1 hJ
  linarith only [h]

end TfcTf000.CriticalLog
