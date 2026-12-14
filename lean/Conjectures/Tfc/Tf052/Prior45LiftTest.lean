import Conjectures.Tfc.Tf052.Prior45LiftRearrPolar
import Conjectures.Tfc.Tf039.CriticalProfileCenteredSequence
import Conjectures.Tfc.Tf039.CriticalProfileTranslationLoss

noncomputable section
open MeasureTheory Filter Set TfcTf000 TfcTf000.CriticalProfile
open TfcTf000.HalfspacePolarization TfcTf000.OriginalRearrangement
open scoped Topology ENNReal InnerProductSpace

namespace TF45

-- Adapted from Goldbach Proofs Tf039.CriticalProfileBoundedDCT and
-- CriticalProfileFullTests (Apache-2.0), tracking a prescribed pairing as well.
theorem boundedPairTrial {N : ℕ} (hN : 1 ≤ N) {u : Profile N} (hu : MemLp u 2 (lebesgue N))
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {f : Profile N} {B R : ℝ}
    (hR : 0 ≤ R) (hB0 : 0 ≤ B) (hm : AEStronglyMeasurable f (lebesgue N))
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    ∃ g : ℕ → Profile N, (∀ j, ∃ K : NNReal, LipschitzWith K (g j)) ∧
      (∀ j x, 0 ≤ g j x ∧ g j x ≤ B) ∧
      (∀ j x, R + 2 < ‖x‖ → g j x = 0) ∧
      (∀ r : ℝ, 0 < r → Tendsto (fun j => localLq r (g j)) atTop (𝓝 (localLq r f))) ∧
      Tendsto (fun j => massL2 (g j)) atTop (𝓝 (massL2 f)) ∧
      Tendsto (fun j => rieszDensityEnergy N alpha (g j)) atTop (𝓝 (rieszDensityEnergy N alpha f)) ∧
      Tendsto (fun j => l2Pairing (g j) u) atTop (𝓝 (l2Pairing f u)) := by
  obtain ⟨g, hgLip, hgB, hgSupport, hgAE⟩ :=
    exists_bounded_compact_lipschitz_tests hR hB0 hm hB hsupport
  have hgMeas (j : ℕ) : AEStronglyMeasurable (g j) (lebesgue N) :=
    (hgLip j).choose_spec.continuous.aestronglyMeasurable
  have hpower (r : ℝ) (hr : 0 < r) :=
    bounded_ae_power_tendsto hr hB0 hgMeas hgB hgSupport hgAE
  have hmass : Tendsto (fun j => massL2 (g j)) atTop (𝓝 (massL2 f)) := by
    simpa only [localLq, massL2, absPow, Real.rpow_two] using hpower 2 (by norm_num)
  exact ⟨g, hgLip, hgB, hgSupport, hpower, hmass,
    bounded_ae_rieszDensityEnergy_tendsto hN ha haN hB0 hgMeas hgB hgSupport hgAE,
    pairBounded hu hgMeas hgB hgSupport hgAE⟩

theorem pairTrial {N : ℕ} (hN : 1 ≤ N) {u : Profile N} (hu : MemLp u 2 (lebesgue N))
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) :
    ∃ g : ℕ → Profile N, (∀ j, ∃ K : NNReal, LipschitzWith K (g j)) ∧
      (∀ j x, 0 ≤ g j x ∧ g j x ≤ (j : ℝ) + 1) ∧
      (∀ (j : ℕ) (x : Space N), (j : ℝ) + 3 < ‖x‖ → g j x = 0) ∧
      Tendsto (fun j => localLq (2 / p) (g j)) atTop (𝓝 (1 : ℝ)) ∧
      Tendsto (fun j => massL2 (g j)) atTop (𝓝 (1 : ℝ)) ∧
      Tendsto (fun j => rieszDensityEnergy N alpha (g j)) atTop
        (𝓝 (rieszDensityEnergy N alpha rho)) ∧
      Tendsto (fun j => l2Pairing (g j) u) atTop (𝓝 (l2Pairing rho u)) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hm : 0 < 2 / p := div_pos two_pos hp0
  let epsilon : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hE : Tendsto epsilon atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have he (j : ℕ) : 0 < epsilon j := by dsimp only [epsilon]; positivity
  have happrox (j : ℕ) : ∃ f : Profile N, ∃ K : NNReal,
      LipschitzWith K f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ (j : ℝ) + 1) ∧
      (∀ x, (j : ℝ) + 3 < ‖x‖ → f x = 0) ∧
      |localLq (2 / p) f - localLq (2 / p) (densityTruncation rho j)| ≤ epsilon j ∧
      |massL2 f - massL2 (densityTruncation rho j)| ≤ epsilon j ∧
      |rieszDensityEnergy N alpha f - rieszDensityEnergy N alpha (densityTruncation rho j)| ≤
        epsilon j ∧
      |l2Pairing f u - l2Pairing (densityTruncation rho j) u| ≤ epsilon j := by
    obtain ⟨g, hgLip, hgB, hgR, hpower, hmass, henergy, hpair⟩ :=
      boundedPairTrial hN hu ha haN
        (by positivity : 0 ≤ (j : ℝ) + 1) (by positivity : 0 ≤ (j : ℝ) + 1)
        (densityTruncation_measurable hrho.memLp_two.aestronglyMeasurable j)
        (densityTruncation_bounds rho j) (densityTruncation_zero_exterior rho j)
    have hA : ∀ᶠ k in atTop,
        dist (localLq (2 / p) (g k)) (localLq (2 / p) (densityTruncation rho j)) < epsilon j :=
      (hpower (2 / p) hm).eventually (Metric.ball_mem_nhds _ (he j))
    have hB : ∀ᶠ k in atTop, dist (massL2 (g k)) (massL2 (densityTruncation rho j)) < epsilon j :=
      hmass.eventually (Metric.ball_mem_nhds _ (he j))
    have hD : ∀ᶠ k in atTop,
        dist (rieszDensityEnergy N alpha (g k))
          (rieszDensityEnergy N alpha (densityTruncation rho j)) < epsilon j :=
      henergy.eventually (Metric.ball_mem_nhds _ (he j))
    have hP : ∀ᶠ k in atTop, dist (l2Pairing (g k) u) (l2Pairing (densityTruncation rho j) u) < epsilon j :=
      hpair.eventually (Metric.ball_mem_nhds _ (he j))
    obtain ⟨k, hkA, hkB, hkD,hkP⟩ := (hA.and (hB.and (hD.and hP))).exists
    obtain ⟨K, hK⟩ := hgLip k
    refine ⟨g k, K, hK, hgB k, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      apply hgR k x
      linarith
    · simpa only [Real.dist_eq] using hkA.le
    · simpa only [Real.dist_eq] using hkB.le
    · simpa only [Real.dist_eq] using hkD.le
    · simpa only [Real.dist_eq] using hkP.le
  choose g K hgLip hgB hgR hgA hgM hgD hgP using happrox
  obtain ⟨hTrA, hTrM, hTrD⟩ := hrho.densityTruncation_moments_energy hN hp ha haN hac
  have hEA : Tendsto (fun j => localLq (2 / p) (g j) -
      localLq (2 / p) (densityTruncation rho j)) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero_norm (fun j => by simpa only [Real.norm_eq_abs] using hgA j) hE
  have hEM : Tendsto (fun j => massL2 (g j) - massL2 (densityTruncation rho j))
      atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero_norm (fun j => by simpa only [Real.norm_eq_abs] using hgM j) hE
  have hED : Tendsto (fun j => rieszDensityEnergy N alpha (g j) -
      rieszDensityEnergy N alpha (densityTruncation rho j)) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero_norm (fun j => by simpa only [Real.norm_eq_abs] using hgD j) hE
  have hEP : Tendsto (fun j => l2Pairing (g j) u - l2Pairing (densityTruncation rho j) u)
      atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero_norm (fun j => by simpa only [Real.norm_eq_abs] using hgP j) hE
  have hTrP : Tendsto (fun j => l2Pairing (densityTruncation rho j) u)
      atTop (𝓝 (l2Pairing rho u)) := by
    have hI : Integrable (fun x => rho x*u x) (lebesgue N) := hrho.memLp_two.integrable_mul hu
    unfold l2Pairing
    refine tendsto_integral_of_dominated_convergence (fun x => ‖rho x*u x‖)
      (fun j => (densityTruncation_measurable hrho.memLp_two.aestronglyMeasurable j).mul
        hu.aestronglyMeasurable) hI.norm ?_ ?_
    · intro j
      filter_upwards [hrho.nonnegative] with x hx
      rw [norm_mul,norm_mul,Real.norm_of_nonneg hx,Real.norm_of_nonneg (densityTruncation_bounds rho j x).1]
      exact mul_le_mul_of_nonneg_right (densityTruncation_le hx j) (norm_nonneg _)
    · filter_upwards [hrho.nonnegative] with x hx using (densityTruncation_point_tendsto hx).mul_const _
  refine ⟨g, (fun j => ⟨K j, hgLip j⟩), hgB, hgR, ?_, ?_, ?_, ?_⟩
  · simpa only [sub_add_cancel, zero_add] using hEA.add hTrA
  · simpa only [sub_add_cancel, zero_add] using hEM.add hTrM
  · simpa only [sub_add_cancel, zero_add] using hED.add hTrD
  · simpa only [sub_add_cancel, zero_add] using hEP.add hTrP


end TF45
