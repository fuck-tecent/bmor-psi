import Conjectures.Tfc.Tf028.CriticalLogTruncations

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual compact tests from EVERY full L1/Lbeta density

F045 / TF028, original Section 1 full-domain classical approximation.
The frozen generic bounded compact constructor supplies ALL positive powers
and the true Gamma-Riesz energy. The changed full-class truncation consumer
and positive Gamma cancellation pay both original moment limits and raw energy.
Actual finite simultaneous selection gives one compact Lipschitz test sequence.
Every beta>1, including beta<2, is retained. No approximation, support,
radiality, maximizing limit or original existence is assumed for the source.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

/-- Every original full nonradial density supplies the actual same compact
sequence with BOTH original moments and its genuine raw-energy limit. -/
theorem DensityClass.exists_compact_tests_moments_rawEnergy
    {N : ℕ} (hN : 1 ≤ N) {beta epsilon : ℝ}
    (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ))
    {rho : Profile N} (hrho : DensityClass N beta rho) :
    ∃ g : ℕ → Profile N, (∀ j, ∃ K : NNReal, LipschitzWith K (g j)) ∧
      (∀ j x, 0 ≤ g j x ∧ g j x ≤ (j : ℝ) + 1) ∧
      (∀ (j : ℕ) (x : Space N), (j : ℝ) + 3 < ‖x‖ → g j x = 0) ∧
      Tendsto (fun j => localLq 1 (g j)) atTop (𝓝 (1 : ℝ)) ∧
      Tendsto (fun j => localLq beta (g j)) atTop (𝓝 (1 : ℝ)) ∧
      Tendsto (fun j => rawDensityEnergy epsilon (g j)) atTop
        (𝓝 (rawDensityEnergy epsilon rho)) := by
  classical
  have heN := epsilon_lt_dimension_of_dual hb he hedual
  have ha : 0 < (N : ℝ) - epsilon := sub_pos.mpr heN
  have haN : (N : ℝ) - epsilon < (N : ℝ) := sub_lt_self _ he
  have hGamma : 0 < rieszConstant N ((N : ℝ) - epsilon) := rieszConstant_pos ha haN
  let eta : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hEta : Tendsto eta atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have heta (j : ℕ) : 0 < eta j := by dsimp only [eta]; positivity
  have hcancel (f : Profile N) :
      (rieszConstant N ((N : ℝ) - epsilon))⁻¹ *
        CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) f =
      rawDensityEnergy epsilon f := by
    rw [rieszDensityEnergy_eq_gamma_raw]
    field_simp [hGamma.ne']
  have happrox (j : ℕ) : ∃ f : Profile N, ∃ K : NNReal,
      LipschitzWith K f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ (j : ℝ) + 1) ∧
      (∀ x, (j : ℝ) + 3 < ‖x‖ → f x = 0) ∧
      |localLq 1 f - localLq 1 (CriticalProfile.densityTruncation rho j)| ≤ eta j ∧
      |localLq beta f - localLq beta (CriticalProfile.densityTruncation rho j)| ≤ eta j ∧
      |rawDensityEnergy epsilon f -
        rawDensityEnergy epsilon (CriticalProfile.densityTruncation rho j)| ≤ eta j := by
    obtain ⟨g, hgLip, hgB, hgR, hpower, _, henergy⟩ :=
      CriticalProfile.exists_bounded_compact_tests_moments_energy hN ha haN
        (by positivity : 0 ≤ (j : ℝ) + 1) (by positivity : 0 ≤ (j : ℝ) + 1)
        (CriticalProfile.densityTruncation_measurable hrho.memLp_one.aestronglyMeasurable j)
        (CriticalProfile.densityTruncation_bounds rho j)
        (CriticalProfile.densityTruncation_zero_exterior rho j)
    have hraw : Tendsto (fun k => rawDensityEnergy epsilon (g k)) atTop
        (𝓝 (rawDensityEnergy epsilon (CriticalProfile.densityTruncation rho j))) := by
      have h : Tendsto (fun k => (rieszConstant N ((N : ℝ) - epsilon))⁻¹ *
          CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) (g k)) atTop
          (𝓝 ((rieszConstant N ((N : ℝ) - epsilon))⁻¹ *
            CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon)
              (CriticalProfile.densityTruncation rho j))) :=
        henergy.const_mul (rieszConstant N ((N : ℝ) - epsilon))⁻¹
      simpa only [hcancel] using h
    have hA : ∀ᶠ k in atTop,
        dist (localLq 1 (g k)) (localLq 1 (CriticalProfile.densityTruncation rho j)) < eta j :=
      (hpower 1 (by norm_num)).eventually (Metric.ball_mem_nhds _ (heta j))
    have hB : ∀ᶠ k in atTop,
        dist (localLq beta (g k))
          (localLq beta (CriticalProfile.densityTruncation rho j)) < eta j :=
      (hpower beta (zero_lt_one.trans hb)).eventually (Metric.ball_mem_nhds _ (heta j))
    have hD : ∀ᶠ k in atTop,
        dist (rawDensityEnergy epsilon (g k))
          (rawDensityEnergy epsilon (CriticalProfile.densityTruncation rho j)) < eta j :=
      hraw.eventually (Metric.ball_mem_nhds _ (heta j))
    obtain ⟨k, hkA, hkB, hkD⟩ := (hA.and (hB.and hD)).exists
    obtain ⟨K, hK⟩ := hgLip k
    refine ⟨g k, K, hK, hgB k, ?_, ?_, ?_, ?_⟩
    · intro x hx
      apply hgR k x
      linarith
    · simpa only [Real.dist_eq] using hkA.le
    · simpa only [Real.dist_eq] using hkB.le
    · simpa only [Real.dist_eq] using hkD.le
  choose g K hgLip hgB hgR hgA hgBmom hgD using happrox
  obtain ⟨hTrA, hTrB, hTrD⟩ := hrho.densityTruncation_moments_rawEnergy hN hb he hedual
  have hEA : Tendsto (fun j => localLq 1 (g j) -
      localLq 1 (CriticalProfile.densityTruncation rho j)) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero_norm (fun j => by simpa only [Real.norm_eq_abs] using hgA j) hEta
  have hEB : Tendsto (fun j => localLq beta (g j) -
      localLq beta (CriticalProfile.densityTruncation rho j)) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero_norm (fun j => by simpa only [Real.norm_eq_abs] using hgBmom j) hEta
  have hED : Tendsto (fun j => rawDensityEnergy epsilon (g j) -
      rawDensityEnergy epsilon (CriticalProfile.densityTruncation rho j)) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero_norm (fun j => by simpa only [Real.norm_eq_abs] using hgD j) hEta
  refine ⟨g, (fun j => ⟨K j, hgLip j⟩), hgB, hgR, ?_, ?_, ?_⟩
  · simpa only [sub_add_cancel, zero_add] using hEA.add hTrA
  · simpa only [sub_add_cancel, zero_add] using hEB.add hTrB
  · simpa only [sub_add_cancel, zero_add] using hED.add hTrD

end TfcTf000.CriticalLog
