import Conjectures.Tfc.Tf028.CriticalProfileTruncations

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual compact test approximation of EVERY full critical density member

F042 / TF029, original Section 1 classical direct-method passage. The
source has only its literal full nonradial Lm and L2 data. For each genuine
height/ball truncation, the already-constructed bounded test sequence
approaches both moments and the actual Riesz energy. Actual simultaneous
finite selection with error 1/(n+1) then produces one compact nonnegative
Lipschitz test sequence for the untruncated source. This constructs all
inputs, including every m<1 sector; no approximation, compactness or
maximizing sequence is passed as a premise.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- Original full-domain data supply the actual compact test sequence,
its two moment limits and its genuine Gamma-Riesz interaction limit. -/
theorem DensityClass.exists_compact_tests_moments_energy {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) :
    ∃ g : ℕ → Profile N, (∀ j, ∃ K : NNReal, LipschitzWith K (g j)) ∧
      (∀ j x, 0 ≤ g j x ∧ g j x ≤ (j : ℝ) + 1) ∧
      (∀ (j : ℕ) (x : Space N), (j : ℝ) + 3 < ‖x‖ → g j x = 0) ∧
      Tendsto (fun j => localLq (2 / p) (g j)) atTop (𝓝 (1 : ℝ)) ∧
      Tendsto (fun j => massL2 (g j)) atTop (𝓝 (1 : ℝ)) ∧
      Tendsto (fun j => rieszDensityEnergy N alpha (g j)) atTop
        (𝓝 (rieszDensityEnergy N alpha rho)) := by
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
        epsilon j := by
    obtain ⟨g, hgLip, hgB, hgR, hpower, hmass, henergy⟩ :=
      exists_bounded_compact_tests_moments_energy hN ha haN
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
    obtain ⟨k, hkA, hkB, hkD⟩ := (hA.and (hB.and hD)).exists
    obtain ⟨K, hK⟩ := hgLip k
    refine ⟨g k, K, hK, hgB k, ?_, ?_, ?_, ?_⟩
    · intro x hx
      apply hgR k x
      linarith
    · simpa only [Real.dist_eq] using hkA.le
    · simpa only [Real.dist_eq] using hkB.le
    · simpa only [Real.dist_eq] using hkD.le
  choose g K hgLip hgB hgR hgA hgM hgD using happrox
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
  refine ⟨g, (fun j => ⟨K j, hgLip j⟩), hgB, hgR, ?_, ?_, ?_⟩
  · simpa only [sub_add_cancel, zero_add] using hEA.add hTrA
  · simpa only [sub_add_cancel, zero_add] using hEM.add hTrM
  · simpa only [sub_add_cancel, zero_add] using hED.add hTrD

end TfcTf000.CriticalProfile
