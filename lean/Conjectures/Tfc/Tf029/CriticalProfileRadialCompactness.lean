import Conjectures.Tfc.Tf029.CriticalProfileRadialExtraction
import Conjectures.Tfc.Tf029.CriticalProfileExterior

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The actual original radial compactness consumer away from the origin

F042 / TF029, Section 3 through (3.3). The spatial AE and Fatou extraction
and the integrable radial exterior envelope are composed on the SAME
subsequence. Every hypothesis of the exterior DCT is paid by these actual
outputs and the sequence's original unit moments. Possible loss at zero
is retained; no unit limit moment or global strong convergence is asserted.
Original existence and the fixed-translation concentration contradiction
remain separate original obligations.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TfcTf000.CriticalProfile

/-- Actual common-subsequence compactness outside EVERY positive core. -/
theorem centered_density_sequence_exterior_subsequence {N : ℕ} {m : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hm2 : m < 2)
    {f : ℕ → Profile N} (hclass : ∀ n, DensityClass N m (f n))
    (hradial : ∀ n, CenteredRadial (f n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ rho : Profile N,
      CenteredRadial rho ∧ NonnegativeAE rho ∧ AEStronglyMeasurable rho (lebesgue N) ∧
      (∀ᵐ x ∂lebesgue N, Tendsto (fun n => f (sigma n) x) atTop (𝓝 (rho x))) ∧
      MemLp rho (ENNReal.ofReal m) (lebesgue N) ∧ localLq m rho ≤ 1 ∧
      MemLp rho 2 (lebesgue N) ∧ massL2 rho ≤ 1 ∧
      ∀ delta : ℝ, 0 < delta →
        Tendsto (fun n => exteriorL2Error delta (f (sigma n)) rho) atTop (𝓝 0) := by
  obtain ⟨sigma, hsigma, rho, hrho_radial, hrho_nonnegative, hrho_measurable,
    hpoint, hrho_m, hAm, hrho_two, hAtwo⟩ :=
    centered_density_sequence_ae_subsequence hN hm hclass hradial
  refine ⟨sigma, hsigma, rho, hrho_radial, hrho_nonnegative, hrho_measurable,
    hpoint, hrho_m, hAm, hrho_two, hAtwo, ?_⟩
  intro delta hdelta
  exact radial_exterior_l2_tendsto hN hm hm2
    (fun n => hclass (sigma n)) (fun n => hradial (sigma n))
    hrho_m hAm hrho_two hrho_radial hpoint hdelta

/-- The literal centered/gauged density of EVERY supplied original ground
choice has this common subsequence. No selected branch or limit is supplied. -/
theorem every_original_ground_exterior_subsequence {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (hu : ∀ n, IsGroundState (AlphaZero.zeroParameters N p (2 * p) (alpha n)) (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ rho : Profile N,
      CenteredRadial rho ∧ NonnegativeAE rho ∧ AEStronglyMeasurable rho (lebesgue N) ∧
      (∀ᵐ x ∂lebesgue N, Tendsto
        (fun n => centeredNormalizedDensity N p (alpha (sigma n)) (u (sigma n)) x)
        atTop (𝓝 (rho x))) ∧
      MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N) ∧ localLq (2 / p) rho ≤ 1 ∧
      MemLp rho 2 (lebesgue N) ∧ massL2 rho ≤ 1 ∧
      ∀ delta : ℝ, 0 < delta → Tendsto
        (fun n => exteriorL2Error delta
          (centeredNormalizedDensity N p (alpha (sigma n)) (u (sigma n))) rho)
        atTop (𝓝 0) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hm2 : 2 / p < (2 : ℝ) := (div_lt_iff₀ hp0).2 (by linarith)
  exact centered_density_sequence_exterior_subsequence (f := fun i => centeredNormalizedDensity N p (alpha i) (u i)) hN (div_pos two_pos hp0) hm2
    (fun n => every_original_centered_density_class (hu n))
    (fun n => every_original_centered_density_radial (hu n))

end TfcTf000.CriticalProfile
