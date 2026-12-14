import Conjectures.Tfc.Tf003.EndpointKernel
import Conjectures.Tfc.Tf028.CriticalLogContinuousProfile
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# A genuine supporting Holder modulus for the log potential

F045 / TF028, original Section 4. This pays a positive rough modulus
sufficient for the literal density-Holder and N=1 cancellation consumers.
It does not claim the source's sharper dimension-specific modulus. The
same logarithmic row comparison uses concave powers and the frozen
generic local-power majorant. All finite rows and bounds are paid; no
support, L2, prescribed height, Holder or differentiability is assumed
by the original full-class maximizer consumer.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

/-- The actual concave-power difference law includes zero bases. -/
theorem nonnegative_rpow_difference_le {gamma a b : ℝ}
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ gamma - b ^ gamma| ≤ |a - b| ^ gamma := by
  have hordered {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      y ^ gamma - x ^ gamma ≤ (y - x) ^ gamma := by
    have h := Real.rpow_add_le_add_rpow hx (sub_nonneg.mpr hxy) hg0 hg1
    have heq : x + (y - x) = y := by ring
    rw [heq] at h
    linarith only [h]
  by_cases hab : a ≤ b
  · have hpow : a ^ gamma ≤ b ^ gamma := Real.rpow_le_rpow ha hab hg0
    rw [abs_sub_comm (a ^ gamma) (b ^ gamma), abs_of_nonneg (sub_nonneg.mpr hpow),
      abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hordered ha hab
  · have hba : b ≤ a := le_of_not_ge hab
    have hpow : b ^ gamma ≤ a ^ gamma := Real.rpow_le_rpow hb hba hg0
    rw [abs_of_nonneg (sub_nonneg.mpr hpow), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hordered hb hba

/-- The scalar estimate is the same logarithmic row comparison, with a
locally integrable power weight instead of a dimension-specific split. -/
theorem log_difference_weighted_power_le {gamma r s : ℝ}
    (hg : 0 < gamma) (hg1 : gamma ≤ 1) (hr : 0 < r) (hs : 0 < s) :
    |Real.log r - Real.log s| ≤
      gamma⁻¹ * |r - s| ^ gamma * (r ^ (-gamma) + s ^ (-gamma)) := by
  have hordered {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
      Real.log y - Real.log x ≤ gamma⁻¹ * (y - x) ^ gamma * x ^ (-gamma) := by
    have hy : 0 < y := hx.trans_le hxy
    have hratio : 0 < y / x := div_pos hy hx
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hratio gamma)
    rw [Real.log_rpow hratio gamma, Real.log_div hy.ne' hx.ne',
      Real.div_rpow hy.le hx.le gamma] at hlog
    have hbase : 0 < x ^ gamma := Real.rpow_pos_of_pos hx gamma
    have hfraction : y ^ gamma / x ^ gamma - 1 =
        (y ^ gamma - x ^ gamma) / x ^ gamma := by
      field_simp [hbase.ne']
    rw [hfraction] at hlog
    have hmultiplied := (le_div_iff₀ hbase).mp hlog
    have hpower := Real.rpow_add_le_add_rpow hx.le (sub_nonneg.mpr hxy) hg.le hg1
    have hsum : x + (y - x) = y := by ring
    rw [hsum] at hpower
    have hbound : Real.log y - Real.log x ≤
        (y - x) ^ gamma / (gamma * x ^ gamma) := by
      apply (le_div_iff₀ (mul_pos hg hbase)).mpr
      nlinarith only [hmultiplied, hpower]
    calc
      Real.log y - Real.log x ≤ (y - x) ^ gamma / (gamma * x ^ gamma) := hbound
      _ = gamma⁻¹ * (y - x) ^ gamma * x ^ (-gamma) := by
        rw [Real.rpow_neg hx.le]
        field_simp [hg.ne', hbase.ne'] <;> ring
  by_cases hrs : r ≤ s
  · have hlog : Real.log r ≤ Real.log s := Real.log_le_log hr hrs
    rw [abs_sub_comm (Real.log r) (Real.log s), abs_of_nonneg (sub_nonneg.mpr hlog),
      abs_sub_comm r s, abs_of_nonneg (sub_nonneg.mpr hrs)]
    have hcoef : 0 ≤ gamma⁻¹ * (s - r) ^ gamma :=
      mul_nonneg (inv_nonneg.mpr hg.le) (Real.rpow_nonneg (sub_nonneg.mpr hrs) _)
    exact (hordered hr hrs).trans
      (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.rpow_nonneg hs.le (-gamma))) hcoef)
  · have hsr : s ≤ r := le_of_not_ge hrs
    have hlog : Real.log s ≤ Real.log r := Real.log_le_log hs hsr
    rw [abs_of_nonneg (sub_nonneg.mpr hlog), abs_of_nonneg (sub_nonneg.mpr hsr)]
    have hcoef : 0 ≤ gamma⁻¹ * (r - s) ^ gamma :=
      mul_nonneg (inv_nonneg.mpr hg.le) (Real.rpow_nonneg (sub_nonneg.mpr hsr) _)
    exact (hordered hs hsr).trans
      (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.rpow_nonneg hr.le (-gamma))) hcoef)

/-- L1 plus a genuine bounded density pays every full power row. The
global power kernel itself need not be integrable at infinity. -/
theorem bounded_density_power_row {N : ℕ} (hN : 1 ≤ N) {gamma : ℝ}
    (hg : 0 < gamma) (hgN : gamma < (N : ℝ)) {rho : Profile N}
    (h1 : Integrable rho (lebesgue N)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ z ∂lebesgue N, 0 ≤ rho z ∧ rho z ≤ M) (x : Space N) :
    Integrable (fun y => ‖x - y‖ ^ (-gamma) * rho y) (lebesgue N) ∧
      (∫ y, ‖x - y‖ ^ (-gamma) * rho y ∂lebesgue N) ≤
        (∫ y, rho y ∂lebesgue N) +
          M * (∫ y, EndpointKernel.majorant N gamma y ∂lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let K : Profile N := EndpointKernel.majorant N gamma
  have hKm : MemLp K 1 (lebesgue N) := by
    simpa only [ENNReal.ofReal_one, mul_one] using
      EndpointKernel.majorant_memLp hN (d := gamma) (t := 1) (by norm_num) (by simpa using hgN)
  have hK : Integrable K (lebesgue N) := memLp_one_iff_integrable.mp hKm
  have hKrow : Integrable (fun y => K (x - y)) (lebesgue N) :=
    (Measure.measurePreserving_sub_left (lebesgue N) x).integrable_comp_of_integrable hK
  have hweight (z : Space N) : ‖z‖ ^ (-gamma) ≤ 1 + K z := by
    by_cases hz : z ∈ Metric.ball (0 : Space N) 2
    · change ‖z‖ ^ (-gamma) ≤ 1 + EndpointKernel.majorant N gamma z
      rw [EndpointKernel.majorant, indicator_of_mem hz]
      have htwo : 0 ≤ (2 : ℝ) ^ gamma := Real.rpow_nonneg (by norm_num) _
      linarith only [htwo]
    · have hnorm : 2 ≤ ‖z‖ := by
        have hn : ¬ ‖z‖ < 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
        exact le_of_not_gt hn
      have hone : 1 ≤ ‖z‖ := by linarith only [hnorm]
      have hpow := Real.rpow_le_rpow_of_exponent_le hone (neg_nonpos.mpr hg.le)
      change ‖z‖ ^ (-gamma) ≤ 1 + EndpointKernel.majorant N gamma z
      rw [EndpointKernel.majorant, indicator_of_notMem hz, add_zero]
      simpa only [Real.rpow_zero] using hpow
  have hupper : ∀ᵐ y ∂lebesgue N,
      ‖‖x - y‖ ^ (-gamma) * rho y‖ ≤ rho y + M * K (x - y) := by
    filter_upwards [hbound] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hy.1)]
    have h1weight := mul_le_mul_of_nonneg_right (hweight (x - y)) hy.1
    have h2weight := mul_le_mul_of_nonneg_left hy.2
      (EndpointKernel.majorant_nonneg N gamma (x - y))
    change K (x - y) * rho y ≤ K (x - y) * M at h2weight
    nlinarith only [h1weight, h2weight]
  have hright : Integrable (fun y => rho y + M * K (x - y)) (lebesgue N) :=
    h1.add (hKrow.const_mul M)
  have hmeas : AEStronglyMeasurable
      (fun y : Space N => ‖x - y‖ ^ (-gamma) * rho y) (lebesgue N) :=
    (((measurable_const.sub measurable_id).norm.pow measurable_const).aestronglyMeasurable).mul
      h1.aestronglyMeasurable
  have hrow : Integrable (fun y => ‖x - y‖ ^ (-gamma) * rho y) (lebesgue N) :=
    hright.mono' hmeas hupper
  have hscalar : ∀ᵐ y ∂lebesgue N,
      ‖x - y‖ ^ (-gamma) * rho y ≤ rho y + M * K (x - y) := by
    filter_upwards [hupper] with y hy
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hy)
  have hrightIntegral : (∫ y, rho y + M * K (x - y) ∂lebesgue N) =
      (∫ y, rho y ∂lebesgue N) + M * (∫ y, K y ∂lebesgue N) := by
    calc
      _ = (∫ y, rho y ∂lebesgue N) + (∫ y, M * K (x - y) ∂lebesgue N) :=
        integral_add h1 (hKrow.const_mul M)
      _ = _ := by rw [integral_const_mul, integral_sub_left_eq_self K (lebesgue N) x]
  refine ⟨hrow, ?_⟩
  exact (integral_mono_ae hrow hright hscalar).trans_eq hrightIntegral

/-- Actual row integrability comes before every integral comparison.
Only the two genuine singleton singularities are discarded. -/
theorem logPotential_holder_of_bounded {N : ℕ} (hN : 1 ≤ N) {gamma : ℝ}
    (hg : 0 < gamma) (hg1 : gamma ≤ 1) (hgN : gamma < (N : ℝ))
    {rho : Profile N} (h1 : Integrable rho (lebesgue N)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ z ∂lebesgue N, 0 ≤ rho z ∧ rho z ≤ M)
    (hrows : ∀ x : Space N,
      Integrable (fun y => (-Real.log ‖x - y‖) * rho y) (lebesgue N)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Space N,
      |logPotential rho x - logPotential rho y| ≤ C * ‖x - y‖ ^ gamma := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let B : ℝ := (∫ z, rho z ∂lebesgue N) +
    M * (∫ z, EndpointKernel.majorant N gamma z ∂lebesgue N)
  let C : ℝ := (2 / gamma) * B
  have hmass : 0 ≤ ∫ z, rho z ∂lebesgue N :=
    integral_nonneg_of_ae (hbound.mono fun _ h => h.1)
  have hkernel : 0 ≤ ∫ z, EndpointKernel.majorant N gamma z ∂lebesgue N :=
    integral_nonneg (EndpointKernel.majorant_nonneg N gamma)
  have hB : 0 ≤ B := add_nonneg hmass (mul_nonneg hM hkernel)
  have hC : 0 ≤ C := mul_nonneg (div_nonneg (by norm_num) hg.le) hB
  refine ⟨C, hC, ?_⟩
  intro x y
  let A : ℝ := gamma⁻¹ * ‖x - y‖ ^ gamma
  have hA : 0 ≤ A := mul_nonneg (inv_nonneg.mpr hg.le) (Real.rpow_nonneg (norm_nonneg _) _)
  have hWx := bounded_density_power_row hN hg hgN h1 hM hbound x
  have hWy := bounded_density_power_row hN hg hgN h1 hM hbound y
  let D : Profile N := fun z =>
    (-Real.log ‖x - z‖) * rho z - (-Real.log ‖y - z‖) * rho z
  have hD : Integrable D (lebesgue N) := (hrows x).sub (hrows y)
  have hmajorant : Integrable (fun z => A *
      (‖x - z‖ ^ (-gamma) * rho z + ‖y - z‖ ^ (-gamma) * rho z)) (lebesgue N) :=
    (hWx.1.add hWy.1).const_mul A
  have hnx : ∀ᵐ z ∂lebesgue N, z ≠ x := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne x
  have hny : ∀ᵐ z ∂lebesgue N, z ≠ y := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne y
  have hboundD : ∀ᵐ z ∂lebesgue N, ‖D z‖ ≤ A *
      (‖x - z‖ ^ (-gamma) * rho z + ‖y - z‖ ^ (-gamma) * rho z) := by
    filter_upwards [hbound, hnx, hny] with z hz hzx hzy
    have hxp : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzx))
    have hyp : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzy))
    have hs := log_difference_weighted_power_le hg hg1 hxp hyp
    have hdist : |‖x - z‖ - ‖y - z‖| ≤ ‖x - y‖ := by
      have hsub : (x - z) - (y - z) = x - y := by abel
      simpa only [hsub] using abs_norm_sub_norm_le (x - z) (y - z)
    have hpow := Real.rpow_le_rpow (abs_nonneg _) hdist hg.le
    have hcoeff : gamma⁻¹ * |‖x - z‖ - ‖y - z‖| ^ gamma *
        (‖x - z‖ ^ (-gamma) + ‖y - z‖ ^ (-gamma)) ≤
        gamma⁻¹ * ‖x - y‖ ^ gamma *
          (‖x - z‖ ^ (-gamma) + ‖y - z‖ ^ (-gamma)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hg.le))
        (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
    have hscalar := mul_le_mul_of_nonneg_right (hs.trans hcoeff) hz.1
    have hidentity : D z = -(Real.log ‖x - z‖ - Real.log ‖y - z‖) * rho z := by
      dsimp only [D]
      ring
    rw [hidentity, norm_mul]
    simp only [Real.norm_eq_abs, abs_neg, abs_of_nonneg hz.1]
    exact hscalar.trans_eq (by dsimp only [A]; ring)
  have hpotentialDifference : logPotential rho x - logPotential rho y =
      ∫ z, D z ∂lebesgue N := (integral_sub (hrows x) (hrows y)).symm
  have hnorm : |∫ z, D z ∂lebesgue N| ≤ ∫ z, ‖D z‖ ∂lebesgue N := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm D (μ := lebesgue N)
  calc
    |logPotential rho x - logPotential rho y| = |∫ z, D z ∂lebesgue N| :=
      congrArg abs hpotentialDifference
    _ ≤ ∫ z, ‖D z‖ ∂lebesgue N := hnorm
    _ ≤ ∫ z, A * (‖x - z‖ ^ (-gamma) * rho z +
        ‖y - z‖ ^ (-gamma) * rho z) ∂lebesgue N :=
      integral_mono_ae hD.norm hmajorant hboundD
    _ = A * ((∫ z, ‖x - z‖ ^ (-gamma) * rho z ∂lebesgue N) +
        (∫ z, ‖y - z‖ ^ (-gamma) * rho z ∂lebesgue N)) := by
      rw [integral_const_mul]
      congr 1
      exact integral_add hWx.1 hWy.1
    _ ≤ A * (B + B) := mul_le_mul_of_nonneg_left (add_le_add hWx.2 hWy.2) hA
    _ = C * ‖x - y‖ ^ gamma := by
      dsimp only [A, C]
      simp only [div_eq_mul_inv]
      ring

/-- Every original full-class maximizer pays the bounded-density and
true-row hypotheses internally. This is only the rough supporting modulus. -/
theorem IsGlobalMaximizer.logContinuousRepresentative_potential_holder
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta) {rho : Profile N}
    (hmax : IsGlobalMaximizer N beta rho) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Space N,
      |logPotential (logContinuousRepresentative N beta rho) x -
        logPotential (logContinuousRepresentative N beta rho) y| ≤
        C * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  let eta : Profile N := logContinuousRepresentative N beta rho
  let M : ℝ := max 1 (logHeightBound N beta rho)
  have hAE : rho =ᵐ[lebesgue N] eta := hmax.logContinuousRepresentative_ae hN hb
  have hmeta : IsGlobalMaximizer N beta eta := hmax.congr_ae hAE
  have h1 : Integrable eta (lebesgue N) := memLp_one_iff_integrable.mp hmeta.1.memLp_one
  have hM : 0 ≤ M := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hbound : ∀ᵐ z ∂lebesgue N, 0 ≤ eta z ∧ eta z ≤ M := by
    apply Eventually.of_forall
    intro z
    exact ⟨logContinuousRepresentative_nonnegative N beta rho z,
      (hmax.logContinuousRepresentative_le_heightBound hN hb z).trans (le_max_right _ _)⟩
  have hrows : ∀ x : Space N,
      Integrable (fun y => (-Real.log ‖x - y‖) * eta y) (lebesgue N) :=
    (hmeta.1.logPotential_data hN hb hmeta.2.1).2.1
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact logPotential_holder_of_bounded hN (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (by linarith only [hNreal]) h1 hM hbound hrows

end TfcTf000.CriticalLog
