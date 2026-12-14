import Conjectures.Tfc.Tf028.CriticalProfileFarCompactness
import Conjectures.Tfc.Tf028.CriticalProfileFiniteAlpha
import Conjectures.Tfc.Tf028.CriticalProfileRadialCompactness
import Conjectures.Tfc.Tf028.CriticalProfileSchwarz
import Conjectures.Tfc.Tf028.CriticalProfileTranslationLoss
import Mathlib.MeasureTheory.Integral.DominatedConvergence

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual fixed-positive-alpha continuity before either moment is recovered

F042 / TF029, the analytic direct-method consumer in original Section 1.
The actual exterior convergence pays correlation convergence at every
nonzero displacement. The positive-alpha near kernel is genuinely L1.
Finite-ball far DCT and nonnegative Fatou transfer the common original
tails to the possibly deficient limit. This proves actual Gamma-Riesz
energy convergence before unit L2 or Lm recovery; neither is assumed.
The full nonradial fixed-alpha class and all p>1, including m<1, remain.
No unused sharp HLS constant or generic rearrangement inequality is claimed.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- The origin is a null set in every original positive dimension. The
actual exterior-error hypothesis pays the remaining correlation limits. -/
theorem preloss_correlation_ae_tendsto {N : ℕ} (hN : 1 ≤ N)
    {f : ℕ → Profile N} {rho : Profile N}
    (hf : ∀ n, MemLp (f n) 2 (lebesgue N)) (hMf : ∀ n, massL2 (f n) = 1)
    (hrho : MemLp rho 2 (lebesgue N)) (hMrho : massL2 rho ≤ 1)
    (hexterior : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Error delta (f n) rho) atTop (𝓝 0)) :
    ∀ᵐ z ∂lebesgue N, Tendsto (fun n => AlphaZero.correlation (f n) z) atTop
      (𝓝 (AlphaZero.correlation rho z)) := by
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hne : ∀ᵐ z ∂lebesgue N, z ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  filter_upwards [hne] with z hz
  exact (unit_density_fixed_translation_limits hN hf hMf hrho hMrho hexterior hz).1

/-- At FIXED positive alpha the actual near kernel is L1; its DCT does
not require a unit limiting mass or assumed whole-space strong L2 limit. -/
theorem preloss_fixed_alpha_near_tendsto {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {f : ℕ → Profile N} {rho : Profile N}
    (hf : ∀ n, MemLp (f n) 2 (lebesgue N)) (hMf : ∀ n, massL2 (f n) = 1)
    (hrho : MemLp rho 2 (lebesgue N)) (hMrho : massL2 rho ≤ 1)
    (hexterior : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Error delta (f n) rho) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, rieszNearKernel N alpha z * AlphaZero.correlation (f n) z
      ∂lebesgue N) atTop
      (𝓝 (∫ z, rieszNearKernel N alpha z * AlphaZero.correlation rho z ∂lebesgue N)) := by
  have hKI := (AlphaZero.rieszNear_integrable hN ha haN).norm
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun z => rieszNearKernel N alpha z * AlphaZero.correlation (f n) z) (lebesgue N) :=
    ((rieszNearKernel_measurable N alpha).mul (continuous_correlation (hf n)).measurable).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ z ∂lebesgue N,
      ‖rieszNearKernel N alpha z * AlphaZero.correlation (f n) z‖ ≤ ‖rieszNearKernel N alpha z‖ := by
    apply Eventually.of_forall
    intro z
    have hc := AlphaZero.correlation_abs_le (hf n) z
    rw [hMf n] at hc
    simpa only [norm_mul, Real.norm_eq_abs, mul_one] using
      mul_le_mul_of_nonneg_left hc (norm_nonneg (rieszNearKernel N alpha z))
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun n => rieszNearKernel N alpha z * AlphaZero.correlation (f n) z) atTop
      (𝓝 (rieszNearKernel N alpha z * AlphaZero.correlation rho z)) := by
    filter_upwards [preloss_correlation_ae_tendsto hN hf hMf hrho hMrho hexterior] with z hz
    exact hz.const_mul _
  exact tendsto_integral_of_dominated_convergence (fun z => ‖rieszNearKernel N alpha z‖)
    hmeas hKI hbound hpoint

/-- Nonnegative Fatou transfers the source's ACTUAL common fixed-alpha
tail bound while the limiting L2 and Lm integrals may still be deficient. -/
theorem preloss_fixed_alpha_tail_bound {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1))
    {f : ℕ → Profile N} {rho : Profile N}
    (hclass : ∀ n, DensityClass N (2 / p) (f n))
    (hrho : MemLp rho 2 (lebesgue N)) (hMrho : massL2 rho ≤ 1)
    (hnonnegative : NonnegativeAE rho)
    (hexterior : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Error delta (f n) rho) atTop (𝓝 0))
    {R : ℝ} (hR : 1 ≤ R) :
    Integrable (fun z => AlphaZero.criticalTailKernel N alpha R z *
      AlphaZero.correlation rho z) (lebesgue N) ∧
    |∫ z, AlphaZero.criticalTailKernel N alpha R z * AlphaZero.correlation rho z
      ∂lebesgue N| ≤ AlphaZero.criticalTailCost N p alpha R := by
  let F : ℕ → Profile N := fun n z => AlphaZero.criticalTailKernel N alpha R z *
    AlphaZero.correlation (f n) z
  let H : Profile N := fun z => AlphaZero.criticalTailKernel N alpha R z *
    AlphaZero.correlation rho z
  let B : ℝ := AlphaZero.criticalTailCost N p alpha R
  have hdata (n : ℕ) := full_class_far_tail_bound hN hp (hclass n) ha haN hac le_rfl hR
  have hFI (n : ℕ) : Integrable (F n) (lebesgue N) := (hdata n).1
  have hFn (n : ℕ) (z : Space N) : 0 ≤ F n z :=
    mul_nonneg (AlphaZero.criticalTailKernel_nonneg N alpha R z)
      (AlphaZero.correlation_nonneg (hclass n).nonnegative z)
  have hF : ∀ n, AEMeasurable (fun z => ENNReal.ofReal (F n z)) (lebesgue N) := fun n =>
    (hFI n).aemeasurable.ennreal_ofReal
  have hFB (n : ℕ) : (∫⁻ z, ENNReal.ofReal (F n z) ∂lebesgue N) ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hFI n) (Eventually.of_forall (hFn n))]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hdata n).2)
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto (fun n => ENNReal.ofReal (F n z)) atTop
      (𝓝 (ENNReal.ofReal (H z))) := by
    filter_upwards [preloss_correlation_ae_tendsto hN
      (fun n => (hclass n).memLp_two) (fun n => (hclass n).moment_two)
      hrho hMrho hexterior] with z hz
    exact ENNReal.tendsto_ofReal (hz.const_mul (AlphaZero.criticalTailKernel N alpha R z))
  have heq : (∫⁻ z, ENNReal.ofReal (H z) ∂lebesgue N) =
      ∫⁻ z, liminf (fun n => ENNReal.ofReal (F n z)) atTop ∂lebesgue N := by
    apply lintegral_congr_ae
    filter_upwards [hpoint] with z hz
    exact hz.liminf_eq.symm
  have hfatou : (∫⁻ z, ENNReal.ofReal (H z) ∂lebesgue N) ≤ ENNReal.ofReal B := by
    rw [heq]
    refine (lintegral_liminf_le' (u := atTop) hF).trans ?_
    have hliminf : liminf (fun n => ∫⁻ z, ENNReal.ofReal (F n z) ∂lebesgue N) atTop ≤
        liminf (fun _ : ℕ => ENNReal.ofReal B) atTop :=
      liminf_le_liminf (f := (atTop : Filter ℕ)) (Eventually.of_forall hFB)
    simpa only [liminf_const] using hliminf
  have hHmeas : Measurable H :=
    (AlphaZero.criticalTailKernel_measurable N alpha R).mul (continuous_correlation hrho).measurable
  have hHnonneg (z : Space N) : 0 ≤ H z :=
    mul_nonneg (AlphaZero.criticalTailKernel_nonneg N alpha R z)
      (AlphaZero.correlation_nonneg hnonnegative z)
  have hHI : Integrable H (lebesgue N) :=
    ⟨hHmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hHnonneg)).2 (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩
  have hBnonneg : 0 ≤ B := (abs_nonneg _).trans (hdata 0).2
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
  rw [ENNReal.toReal_ofReal hBnonneg] at hreal
  refine ⟨hHI, ?_⟩
  change |∫ z, H z ∂lebesgue N| ≤ B
  rw [abs_of_nonneg (integral_nonneg hHnonneg),
    integral_eq_lintegral_of_nonneg_ae (f := H) (Eventually.of_forall hHnonneg) hHmeas.aestronglyMeasurable]
  exact hreal

/-- The finite-ball actual far integral has the fixed-kernel DCT limit
even when the limit has only mass AT MOST one. -/
theorem preloss_fixed_alpha_cap_tendsto {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (haN : alpha < (N : ℝ))
    {f : ℕ → Profile N} {rho : Profile N}
    (hf : ∀ n, MemLp (f n) 2 (lebesgue N)) (hMf : ∀ n, massL2 (f n) = 1)
    (hrho : MemLp rho 2 (lebesgue N)) (hMrho : massL2 rho ≤ 1)
    (hexterior : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Error delta (f n) rho) atTop (𝓝 0)) (R : ℝ) :
    Tendsto (fun n => ∫ z, AlphaZero.cappedFarIntegrand alpha R (f n) z ∂lebesgue N) atTop
      (𝓝 (∫ z, AlphaZero.cappedFarIntegrand alpha R rho z ∂lebesgue N)) := by
  have hF (n : ℕ) : AEStronglyMeasurable (AlphaZero.cappedFarIntegrand alpha R (f n))
      (lebesgue N) :=
    ((AlphaZero.criticalFarKernel_measurable N alpha).mul
      (continuous_correlation (hf n)).measurable).aestronglyMeasurable.indicator measurableSet_ball
  have hbound (n : ℕ) : ∀ᵐ z ∂lebesgue N,
      ‖AlphaZero.cappedFarIntegrand alpha R (f n) z‖ ≤ TfcTf000.ballIndicator N R z := by
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · have hK := AlphaZero.criticalFarKernel_abs_le_one haN.le z
      have hC := AlphaZero.correlation_abs_le (hf n) z
      rw [hMf n] at hC
      simp only [AlphaZero.cappedFarIntegrand, TfcTf000.ballIndicator, indicator_of_mem hz,
        Real.norm_eq_abs, abs_mul]
      simpa only [one_mul] using mul_le_mul hK hC (abs_nonneg _) zero_le_one
    · simp only [AlphaZero.cappedFarIntegrand, TfcTf000.ballIndicator, indicator_of_notMem hz, norm_zero, le_refl]
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun n => AlphaZero.cappedFarIntegrand alpha R (f n) z) atTop
      (𝓝 (AlphaZero.cappedFarIntegrand alpha R rho z)) := by
    filter_upwards [preloss_correlation_ae_tendsto hN hf hMf hrho hMrho hexterior] with z hc
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · simpa only [AlphaZero.cappedFarIntegrand, indicator_of_mem hz] using
        hc.const_mul (AlphaZero.criticalFarKernel N alpha z)
    · simp only [AlphaZero.cappedFarIntegrand, indicator_of_notMem hz]
      exact tendsto_const_nhds
  exact tendsto_integral_of_dominated_convergence (TfcTf000.ballIndicator N R) hF
    (memLp_one_iff_integrable.mp (TfcTf000.ballIndicator_memLp N 1 R)) hbound hpoint

/-- The same radius controls EVERY sequence member AND the deficient
limit. Whole far convergence is a conclusion, with no unit-limit premise. -/
theorem preloss_fixed_alpha_far_tendsto {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1))
    {f : ℕ → Profile N} {rho : Profile N}
    (hclass : ∀ n, DensityClass N (2 / p) (f n))
    (hrho : MemLp rho 2 (lebesgue N)) (hMrho : massL2 rho ≤ 1)
    (hnonnegative : NonnegativeAE rho)
    (hexterior : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Error delta (f n) rho) atTop (𝓝 0)) :
    Tendsto (fun n => AlphaZero.farCorrelationIntegral alpha (f n)) atTop
      (𝓝 (AlphaZero.farCorrelationIntegral alpha rho)) := by
  have htailLimit (R : ℝ) (hR : 1 ≤ R) := preloss_fixed_alpha_tail_bound hN hp ha haN hac
    hclass hrho hMrho hnonnegative hexterior hR
  have hfarLimit : Integrable (fun z => AlphaZero.criticalFarKernel N alpha z *
      AlphaZero.correlation rho z) (lebesgue N) := by
    simpa only [criticalTailKernel_one] using (htailLimit 1 le_rfl).1
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  have hquarter : 0 < epsilon / 4 := div_pos hepsilon (by norm_num)
  have hcost := AlphaZero.criticalTailCost_tendsto hN hp ha haN hac
  obtain ⟨R, hR, hcostR⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hcost.eventually (gt_mem_nhds hquarter))).exists
  have hcap := preloss_fixed_alpha_cap_tendsto hN haN
    (fun n => (hclass n).memLp_two) (fun n => (hclass n).moment_two) hrho hMrho hexterior R
  have hcapSmall : ∀ᶠ n in atTop,
      |(∫ z, AlphaZero.cappedFarIntegrand alpha R (f n) z ∂lebesgue N) -
        (∫ z, AlphaZero.cappedFarIntegrand alpha R rho z ∂lebesgue N)| < epsilon / 2 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hcap) (epsilon / 2) (half_pos hepsilon)
  have htailRho : |∫ z, AlphaZero.criticalTailKernel N alpha R z * AlphaZero.correlation rho z
      ∂lebesgue N| < epsilon / 4 := (htailLimit R hR).2.trans_lt hcostR
  filter_upwards [hcapSmall] with n hcn
  have htailN := full_class_far_tail_bound hN hp (hclass n) ha haN hac le_rfl hR
  have hfarN : Integrable (fun z => AlphaZero.criticalFarKernel N alpha z *
      AlphaZero.correlation (f n) z) (lebesgue N) := by
    simpa only [criticalTailKernel_one] using
      (full_class_far_tail_bound hN hp (hclass n) ha haN hac le_rfl (le_rfl : (1 : ℝ) ≤ 1)).1
  have htailNsmall : |∫ z, AlphaZero.criticalTailKernel N alpha R z *
      AlphaZero.correlation (f n) z ∂lebesgue N| < epsilon / 4 := htailN.2.trans_lt hcostR
  let cn : ℝ := ∫ z, AlphaZero.cappedFarIntegrand alpha R (f n) z ∂lebesgue N
  let c0 : ℝ := ∫ z, AlphaZero.cappedFarIntegrand alpha R rho z ∂lebesgue N
  let tn : ℝ := ∫ z, AlphaZero.criticalTailKernel N alpha R z * AlphaZero.correlation (f n) z ∂lebesgue N
  let t0 : ℝ := ∫ z, AlphaZero.criticalTailKernel N alpha R z * AlphaZero.correlation rho z ∂lebesgue N
  have htriangle : |(cn + tn) - (c0 + t0)| ≤ |cn - c0| + |tn| + |t0| := by
    calc
      _ = |((cn - c0) + tn) + (-t0)| := by congr 1; ring
      _ ≤ |(cn - c0) + tn| + |-t0| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_neg]
        exact add_le_add (abs_add_le (cn - c0) tn) (le_refl (|t0|))
  rw [Real.dist_eq, AlphaZero.farCorrelationIntegral_eq_cap_add_tail hfarN,
    AlphaZero.farCorrelationIntegral_eq_cap_add_tail hfarLimit]
  change |(cn + tn) - (c0 + t0)| < epsilon
  have hsum : |cn - c0| + |tn| + |t0| < epsilon := by
    change |cn - c0| < epsilon / 2 at hcn
    change |tn| < epsilon / 4 at htailNsmall
    change |t0| < epsilon / 4 at htailRho
    linarith
  exact htriangle.trans_lt hsum

/-- Actual full-domain Fubini and the paid near/far kernel identity give
this literal fixed-alpha energy splitting for densities before mass recovery as well. -/
theorem partial_rieszDensityEnergy_eq_near_far {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hnonnegative : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) :
    rieszDensityEnergy N alpha rho =
      (∫ z, rieszNearKernel N alpha z * AlphaZero.correlation rho z ∂lebesgue N) +
        rieszConstant N alpha * AlphaZero.farCorrelationIntegral alpha rho := by
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  have hint := partial_density_riesz_pair_integrable hparams hnonnegative hm h2
  have hnear := AlphaZero.weighted_correlation_integrable
    (AlphaZero.pairIntegrable_L2_L1 h2 (AlphaZero.rieszNear_integrable hN ha haN))
  have hrawfar := (AlphaZero.pairEnergy_first_order_identity hN ha haN h2 hint).1
  have hfar := hrawfar.const_mul (rieszConstant N alpha)
  change AlphaZero.pairEnergy (rieszKernel N alpha) rho rho = _
  rw [AlphaZero.pairEnergy_eq_correlation hint, AlphaZero.farCorrelationIntegral,
    ← integral_const_mul, ← integral_add hnear hfar]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change rieszKernel N alpha z * AlphaZero.correlation rho z =
      rieszNearKernel N alpha z * AlphaZero.correlation rho z +
        rieszConstant N alpha * (AlphaZero.criticalFarKernel N alpha z * AlphaZero.correlation rho z)
    rw [congrFun (rieszKernel_eq_near_add_far N alpha) z,
      congrFun (AlphaZero.rieszFar_eq_coefficient_raw haN) z]
    ring

/-- The actual analytic direct-method consumer. The only sequence inputs
are the original unit class and genuine exterior L2 errors. The limit
has finite powers and mass AT MOST one, with no recovered moment supplied.
Actual Gamma-Riesz interaction continuity is the conclusion. -/
theorem full_class_fixed_alpha_energy_tendsto_of_exterior {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1))
    {f : ℕ → Profile N} {rho : Profile N}
    (hclass : ∀ n, DensityClass N (2 / p) (f n))
    (hnonnegative : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) (hMrho : massL2 rho ≤ 1)
    (hexterior : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Error delta (f n) rho) atTop (𝓝 0)) :
    Tendsto (fun n => rieszDensityEnergy N alpha (f n)) atTop
      (𝓝 (rieszDensityEnergy N alpha rho)) := by
  have hnear := preloss_fixed_alpha_near_tendsto hN ha haN
    (fun n => (hclass n).memLp_two) (fun n => (hclass n).moment_two) h2 hMrho hexterior
  have hfar := preloss_fixed_alpha_far_tendsto hN hp ha haN hac hclass h2 hMrho hnonnegative hexterior
  have hsum := hnear.add (hfar.const_mul (rieszConstant N alpha))
  rw [← partial_rieszDensityEnergy_eq_near_far hN hp ha haN hac hnonnegative hm h2] at hsum
  exact hsum.congr (fun n => (partial_rieszDensityEnergy_eq_near_far hN hp ha haN hac
    (hclass n).nonnegative (hclass n).memLp_m (hclass n).memLp_two).symm)

end TfcTf000.CriticalProfile
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual fixed-alpha recovery of BOTH moments on the extracted subsequence

F042 / TF029, original Section 1. The actual positive full-class supremum,
root legality and frozen two-moment gauge rule out either lost moment.
The centered maximizing sequence is an INTERNAL source input which the
remaining generic non-strict Riesz comparison must produce. Neither it
nor this supporting consumer is substituted for the final existence claim.
No maximizing limit, endpoint moment or ground is supplied as a premise.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- A positive ACTUAL interaction excludes a zero root, and the frozen
original gauge supplies a legal full-class trial with the exact denominator.
Both positive moments are derived from actual nonzero original-domain roots. -/
theorem partial_density_normalizing_trial {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hnonnegative : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) (hD : 0 < rieszDensityEnergy N alpha rho) :
    0 < localLq (2 / p) rho ∧ 0 < massL2 rho ∧
      ∃ tau : Profile N, DensityClass N (2 / p) tau ∧
        rieszDensityEnergy N alpha tau = rieszDensityEnergy N alpha rho /
          AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) alpha := by
  let params : Parameters := AlphaZero.zeroParameters N p (2 * p) alpha
  have hparams : params.IsAdmissible := criticalParameters_isAdmissible hN hp ha haN hac
  have hp0 : 0 < p := zero_lt_one.trans hp
  let v : Profile N := densityRoot p rho
  have hv : AdmissibleFunction params v := partial_root_admissible hp0 hm h2 alpha
  have hDroot : interaction params v = rieszDensityEnergy N alpha rho :=
    partial_root_interaction_eq_pair hparams hnonnegative hm h2
  have hvz : NonzeroAE v := by
    intro hz
    have hzero : interaction params v = 0 := P2Mass.interaction_eq_zero_of_ae_zero hparams.p_pos hz
    exact hD.ne' (hDroot.symm.trans hzero)
  have hA : 0 < localLq (2 / p) rho := by
    rw [← partial_root_massL2 hp0 hnonnegative]
    exact hv.massL2_pos hvz
  have hB : 0 < massL2 rho := by
    rw [← partial_root_localLq hp0 hnonnegative]
    exact P2Mass.localLq_pos (params := params) (u := v) hv hparams.q_pos hvz
  let w : Profile N := AlphaZero.normalizedProfile params v
  let tau : Profile N := absPow (N := N) p w
  have hw : AdmissibleFunction params w := AlphaZero.normalizedProfile_admissible hparams hv hvz
  have hclass : DensityClass N (2 / p) tau :=
    Eq.mp (by rfl) (normalized_critical_density_class hparams hv hvz (by rfl))
  have hpair : interaction params w = rieszDensityEnergy N alpha tau :=
    Eq.mp (by rfl) (AlphaZero.interaction_eq_pairEnergy hparams hw)
  have hQ : interaction params w = rieszDensityEnergy N alpha rho /
      AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) alpha := by
    calc
      _ = AlphaZero.quotient params v := AlphaZero.normalizedProfile_interaction_eq_quotient hparams hv hvz
      _ = _ := by
        change interaction params (densityRoot p rho) /
          (massL2 (densityRoot p rho) ^ AlphaZero.massExponent params *
            localLq (2 * p) (densityRoot p rho) ^ AlphaZero.localExponent params) = _
        rw [partial_root_interaction_eq_pair hparams hnonnegative hm h2,
          partial_root_massL2 hp0 hnonnegative, partial_root_localLq hp0 hnonnegative,
          AlphaZero.critical_massExponent hN hp alpha, AlphaZero.critical_localExponent hN hp alpha]
        rfl
  exact ⟨hA, hB, tau, hclass, hpair.symm.trans hQ⟩

/-- Literal no-loss argument at a FIXED positive alpha. Both strictly
positive original exponents are retained, including all m<1 sectors. -/
theorem fixed_alpha_moments_eq_one_of_energy_eq_supremum {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hnonnegative : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N)) (hA : localLq (2 / p) rho ≤ 1)
    (h2 : MemLp rho 2 (lebesgue N)) (hB : massL2 rho ≤ 1)
    (henergy : rieszDensityEnergy N alpha rho = unitDensitySupremum N p alpha) :
    localLq (2 / p) rho = 1 ∧ massL2 rho = 1 := by
  have hS : 0 < unitDensitySupremum N p alpha := (unitDensitySupremum_bounds hN hp ha haN hac).1
  have hD : 0 < rieszDensityEnergy N alpha rho := by rw [henergy]; exact hS
  obtain ⟨hApos, hBpos, tau, htau, hrestored⟩ :=
    partial_density_normalizing_trial hN hp ha haN hac hnonnegative hm h2 hD
  have hbound := htau.rieszDensityEnergy_le_supremum hN hp ha haN hac
  rw [hrestored, henergy] at hbound
  have hdenpos := AlphaZero.criticalTrialDenominator_pos N p hApos hBpos alpha
  have hdenge : 1 ≤ AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) alpha := by
    have hmul := (div_le_iff₀ hdenpos).mp hbound
    nlinarith
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  have heA : 0 < p * alpha / ((N : ℝ) * (p - 1)) := by
    rw [← AlphaZero.critical_massExponent hN hp alpha]
    exact AlphaZero.massExponent_pos hparams
  have heB : 0 < 1 - alpha / ((N : ℝ) * (p - 1)) := by
    rw [← AlphaZero.critical_localExponent hN hp alpha]
    exact AlphaZero.localExponent_pos hparams
  have hAle := Real.rpow_le_one hApos.le hA heA.le
  have hBle := Real.rpow_le_one hBpos.le hB heB.le
  constructor
  · apply le_antisymm hA
    by_contra hnot
    have hAlt : localLq (2 / p) rho < 1 := lt_of_not_ge hnot
    have hpowlt := Real.rpow_lt_one hApos.le hAlt heA
    have hdenlt : AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) alpha < 1 := by
      calc
        _ ≤ localLq (2 / p) rho ^ (p * alpha / ((N : ℝ) * (p - 1))) * 1 :=
          mul_le_mul_of_nonneg_left hBle (Real.rpow_nonneg hApos.le _)
        _ < 1 := by simpa only [mul_one] using hpowlt
    exact hdenlt.not_ge hdenge
  · apply le_antisymm hB
    by_contra hnot
    have hBlt : massL2 rho < 1 := lt_of_not_ge hnot
    have hpowlt := Real.rpow_lt_one hBpos.le hBlt heB
    have hdenlt : AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) alpha < 1 := by
      calc
        _ ≤ 1 * massL2 rho ^ (1 - alpha / ((N : ℝ) * (p - 1))) :=
          mul_le_mul_of_nonneg_right hAle (Real.rpow_nonneg hBpos.le _)
        _ < 1 := by simpa only [one_mul] using hpowlt
    exact hdenlt.not_ge hdenge

/-- The original direct-method internal consumer: ACTUAL centered unit
maximizing sequence, ACTUAL extracted deficient limit, then BOTH recovered
moments and a maximizer against EVERY full nonradial class member.
The generic Riesz rearrangement producer remains a separate unpaid input
to the final existence theorem; it is not postulated by this declaration. -/
theorem centered_maximizing_sequence_attains_supremum {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1))
    {f : ℕ → Profile N} (hclass : ∀ n, DensityClass N (2 / p) (f n))
    (hradial : ∀ n, CenteredRadial (f n))
    (hmax : Tendsto (fun n => rieszDensityEnergy N alpha (f n)) atTop
      (𝓝 (unitDensitySupremum N p alpha))) :
    ∃ rho : Profile N, CenteredRadial rho ∧ DensityClass N (2 / p) rho ∧
      rieszDensityEnergy N alpha rho = unitDensitySupremum N p alpha ∧
      ∀ tau : Profile N, DensityClass N (2 / p) tau →
        rieszDensityEnergy N alpha tau ≤ rieszDensityEnergy N alpha rho := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hm0 : 0 < 2 / p := div_pos two_pos hp0
  have hm2 : 2 / p < (2 : ℝ) := (div_lt_iff₀ hp0).2 (by linarith)
  obtain ⟨sigma, hsigma, rho, hradialRho, hnn, hmeas, hpoint, hm, hAm, h2, hM2, hExt⟩ :=
    centered_density_sequence_exterior_subsequence hN hm0 hm2 hclass hradial
  have hD := full_class_fixed_alpha_energy_tendsto_of_exterior hN hp ha haN hac
    (fun n => hclass (sigma n)) hnn hm h2 hM2 hExt
  have hmaxSigma : Tendsto (fun n => rieszDensityEnergy N alpha (f (sigma n))) atTop
      (𝓝 (unitDensitySupremum N p alpha)) := hmax.comp hsigma.tendsto_atTop
  have henergy : rieszDensityEnergy N alpha rho = unitDensitySupremum N p alpha :=
    (tendsto_nhds_unique hmaxSigma hD).symm
  obtain ⟨hAmOne, hM2One⟩ := fixed_alpha_moments_eq_one_of_energy_eq_supremum
    hN hp ha haN hac hnn hm hAm h2 hM2 henergy
  refine ⟨rho, hradialRho, ⟨hnn, hm, h2, hAmOne, hM2One⟩, henergy, ?_⟩
  intro tau htau
  rw [henergy]
  exact htau.rieszDensityEnergy_le_supremum hN hp ha haN hac

end TfcTf000.CriticalProfile
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The literal two-moment density gauge and its actual centered witness

F042 / TF029, original Section 1. The full-class test approximation and
compact-test Riesz comparison must be followed by the SAME original
amplitude and spatial gauge. The earlier existential normalizing trial
does not expose its witness's radial content, so this consumer names that
literal gauge, reuses the frozen normalization bodies, and proves its
centered content from the actual positive-radius root profile. No ground,
maximizer, unit moment, origin bound or convergence is assumed here.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- The exact frozen original normalization, applied to the actual density root. -/
def densityGauge {N : ℕ} (p alpha : ℝ) (rho : Profile N) : Profile N :=
  absPow (N := N) p
    (AlphaZero.normalizedProfile (AlphaZero.zeroParameters N p (2 * p) alpha)
      (densityRoot (N := N) p rho))

theorem partial_root_nonzero_of_rieszDensityEnergy_pos {N : ℕ} {p alpha : ℝ}
    (hparams : (AlphaZero.zeroParameters N p (2 * p) alpha).IsAdmissible)
    {rho : Profile N} (hnn : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) (hD : 0 < rieszDensityEnergy N alpha rho) :
    NonzeroAE (densityRoot p rho) := by
  intro hz
  have hzero := P2Mass.interaction_eq_zero_of_ae_zero hparams.p_pos hz
  have hroot := partial_root_interaction_eq_pair hparams hnn hm h2
  exact hD.ne' (hroot.symm.trans hzero)

/-- Both positive moments, class legality and the exact restored energy
belong to the NAMED physical gauge, rather than an unrelated witness. -/
theorem densityGauge_data {N : ℕ} (hN : 1 ≤ N) {p alpha : ℝ}
    (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hnn : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) (hD : 0 < rieszDensityEnergy N alpha rho) :
    0 < localLq (2 / p) rho ∧ 0 < massL2 rho ∧
      DensityClass N (2 / p) (densityGauge p alpha rho) ∧
      rieszDensityEnergy N alpha (densityGauge p alpha rho) =
        rieszDensityEnergy N alpha rho /
          AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) alpha := by
  let params : Parameters := AlphaZero.zeroParameters N p (2 * p) alpha
  have hparams : params.IsAdmissible := criticalParameters_isAdmissible hN hp ha haN hac
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hv : AdmissibleFunction params (densityRoot p rho) := partial_root_admissible hp0 hm h2 alpha
  have hnz : NonzeroAE (densityRoot p rho) :=
    partial_root_nonzero_of_rieszDensityEnergy_pos hparams hnn hm h2 hD
  obtain ⟨hA, hB, tau, htau, hE⟩ :=
    partial_density_normalizing_trial hN hp ha haN hac hnn hm h2 hD
  have hclass : DensityClass N (2 / p) (densityGauge p alpha rho) :=
    Eq.mp (by rfl) (normalized_critical_density_class hparams hv hnz (by rfl))
  have hw := AlphaZero.normalizedProfile_admissible hparams hv hnz
  have hpair : rieszDensityEnergy N alpha (densityGauge p alpha rho) =
      interaction params (AlphaZero.normalizedProfile params (densityRoot p rho)) :=
    Eq.mp (by rfl) (AlphaZero.interaction_eq_pairEnergy hparams hw).symm
  refine ⟨hA, hB, hclass, hpair.trans ?_⟩
  rw [AlphaZero.normalizedProfile_interaction_eq_quotient hparams hv hnz]
  change interaction params (densityRoot p rho) /
    (massL2 (densityRoot p rho) ^ AlphaZero.massExponent params *
      localLq (2 * p) (densityRoot p rho) ^ AlphaZero.localExponent params) = _
  rw [partial_root_interaction_eq_pair hparams hnn hm h2,
    partial_root_massL2 hp0 hnn, partial_root_localLq hp0 hnn,
    AlphaZero.critical_massExponent hN hp alpha, AlphaZero.critical_localExponent hN hp alpha]
  rfl

/-- The positive root of an ACTUAL rearranged density is itself a genuine
centered decreasing rearrangement. Only positive-radius values are used;
the original null-origin convention and every m<1 sector are retained. -/
theorem root_self_rearrangement_of_target {N : ℕ} {p : ℝ} (hp : 0 < p)
    {f rho : Profile N}
    (hrepr : OriginalRearrangement.IsSymmetricDecreasingRearrangement f rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N)) :
    OriginalRearrangement.IsSymmetricDecreasingRearrangement
      (densityRoot p rho) (densityRoot p rho) := by
  have hroot := partial_root_memLp_two hp hm
  have hmeas : AEMeasurable (densityRoot p rho) (lebesgue N) := hroot.aemeasurable
  have hnn (x : Space N) : 0 ≤ densityRoot p rho x := densityRoot_nonnegative p rho x
  refine ⟨hmeas, Eventually.of_forall hnn,
    fun t ht => superlevelDistribution_lt_top hroot ht, hmeas, hnn, ?_, fun _ _ => rfl⟩
  obtain ⟨U, hU, hUnn, hpoint⟩ := hrepr.target_radial
  refine ⟨fun r => U r ^ (1 / p), ?_, ?_, ?_⟩
  · intro r hr s hs hrs
    exact Real.rpow_le_rpow (hUnn s hs) (hU hr hs hrs) (one_div_pos.mpr hp).le
  · intro r hr
    exact Real.rpow_nonneg (hUnn r hr) _
  · intro x hx
    change |rho x| ^ (1 / p) = U ‖x‖ ^ (1 / p)
    rw [abs_of_nonneg (hrepr.target_nonnegative x), hpoint x hx]

/-- The SAME named gauge is centered, from a proved root criterion.
Radiality is neither assumed for the gauge nor inferred from its moments. -/
theorem densityGauge_centered_of_rearrangement {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {f rho : Profile N}
    (hrepr : OriginalRearrangement.IsSymmetricDecreasingRearrangement f rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) (hD : 0 < rieszDensityEnergy N alpha rho) :
    CenteredRadial (densityGauge p alpha rho) := by
  let params : Parameters := AlphaZero.zeroParameters N p (2 * p) alpha
  have hparams : params.IsAdmissible := criticalParameters_isAdmissible hN hp ha haN hac
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hnn : NonnegativeAE rho := Eventually.of_forall hrepr.target_nonnegative
  have hv : AdmissibleFunction params (densityRoot p rho) := partial_root_admissible hp0 hm h2 alpha
  have hnz : NonzeroAE (densityRoot p rho) :=
    partial_root_nonzero_of_rieszDensityEnergy_pos hparams hnn hm h2 hD
  have hself := root_self_rearrangement_of_target hp0 hrepr hm
  exact Eq.mp (by rfl) (normalized_rearranged_density_centered hparams hv hnz hself)

end TfcTf000.CriticalProfile
end
end
