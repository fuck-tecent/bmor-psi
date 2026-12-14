import Conjectures.Tfc.Tf028.CriticalLogRoots
import Conjectures.Tfc.Tf028.NearNewtonFixedInteraction
import Mathlib.Tactic.Linarith

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual changed-beta radial compactness on one subsequence

F045 / TF028, original Section 1. The square roots of the genuine centered
unit L1/Lbeta densities have actual unit L2/L(2beta) moments. The frozen
generic positive-radius extraction and intermediate-power convergence
theorems are consumed at their literal unrestricted supporting scopes.
One subsequence works at EVERY 1<r<beta, including every beta below two.

Both limiting endpoint moments remain only <=1. No original ground,
optimizer, positive limiting mass, endpoint equality, uniform height,
support, interaction continuity or no-loss conclusion is assumed here.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

theorem CenteredRadial.absPow {N : ℕ} {rho : Profile N}
    (hrad : CenteredRadial rho) {s : ℝ} (hs : 0 < s) :
    CenteredRadial (absPow s rho) := by
  classical
  obtain ⟨U, hanti, hnonneg, heq⟩ := hrad
  refine ⟨fun r => U r ^ s, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    exact Real.rpow_le_rpow (hnonneg b hb) (hanti ha hb hab) hs.le
  · intro r hr
    exact Real.rpow_nonneg (hnonneg r hr) s
  · refine (absPow_congr_ae heq s).trans ?_
    apply Eventually.of_forall
    intro x
    by_cases hxzero : x = (0 : Space N)
    · simp only [TfcTf000.absPow, OriginalRearrangement.radialRepresentative, if_pos hxzero,
        abs_zero, Real.zero_rpow hs.ne']
    · have hnn : 0 ≤ U ‖x‖ := hnonneg _ (norm_pos_iff.mpr hxzero)
      simp only [TfcTf000.absPow, OriginalRearrangement.radialRepresentative, if_neg hxzero,
        abs_of_nonneg hnn]

theorem CenteredRadial.nonempty_weakRadialWitness {N : ℕ}
    (hN : 1 ≤ N) {rho : Profile N} (hrad : CenteredRadial rho) :
    Nonempty (RadialBoundary.WeakRadialWitness rho) := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨U, hanti, hnonneg, heq⟩ := hrad
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  refine ⟨⟨U, hanti, hnonneg, ?_⟩⟩
  filter_upwards [heq, hne] with x hx hxne
  simpa only [OriginalRearrangement.radialRepresentative, if_neg hxne] using hx

theorem centeredRadial_of_weakRadialWitness {N : ℕ}
    (hN : 1 ≤ N) {rho : Profile N}
    (w : RadialBoundary.WeakRadialWitness rho) : CenteredRadial rho := by
  exact ⟨w.radial, w.antitone, w.nonnegative,
    OriginalRearrangement.weakRadialWitness_ae_radialRepresentative hN w⟩

/-- One actual density subsequence, with both Fatou inequalities and EVERY
strict intermediate norm error. The endpoint moments have not been recovered. -/
theorem centered_unit_density_subsequence {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {f : ℕ → Profile N}
    (hclass : ∀ n, DensityClass N beta (f n))
    (hrad : ∀ n, CenteredRadial (f n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ rho : Profile N,
      CenteredRadial rho ∧ NonnegativeAE rho ∧
      AEStronglyMeasurable rho (lebesgue N) ∧
      MemLp rho 1 (lebesgue N) ∧ localLq 1 rho ≤ 1 ∧
      MemLp rho (ENNReal.ofReal beta) (lebesgue N) ∧ localLq beta rho ≤ 1 ∧
      (∀ᵐ x ∂lebesgue N,
        Tendsto (fun n => f (sigma n) x) atTop (𝓝 (rho x))) ∧
      ∀ r : ℝ, 1 < r → r < beta →
        MemLp rho (ENNReal.ofReal r) (lebesgue N) ∧
        Tendsto (fun n => localLq r (f (sigma n) - rho))
          atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun n => eLpNorm (f (sigma n) - rho)
          (ENNReal.ofReal r) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) := by
  classical
  have hb0 : 0 < beta := zero_lt_one.trans hb
  have hq0 : 0 < 2 * beta := mul_pos (by norm_num) hb0
  have hhalf : (2 * beta) / 2 = beta := by ring
  let u : ℕ → Profile N := fun n => densityRoot (f n)
  have hclassq (n : ℕ) : DensityClass N ((2 * beta) / 2) (f n) := by
    rw [hhalf]
    exact hclass n
  have hu2 (n : ℕ) : MemLp (u n) 2 (lebesgue N) := (hclass n).root_memLp_two
  have huq (n : ℕ) : MemLp (u n) (ENNReal.ofReal (2 * beta)) (lebesgue N) :=
    (hclassq n).root_memLp_q
  have hmass (n : ℕ) : massL2 (u n) = 1 := (hclass n).root_massL2
  have hlocal (n : ℕ) : localLq (2 * beta) (u n) = 1 := (hclassq n).root_localLq
  have hurad (n : ℕ) : CenteredRadial (u n) := by
    change CenteredRadial (absPow (1 / 2) (f n))
    exact (hrad n).absPow (by norm_num : (0 : ℝ) < 1 / 2)
  let w : ∀ n, RadialBoundary.WeakRadialWitness (u n) := fun n =>
    Classical.choice (CenteredRadial.nonempty_weakRadialWitness hN (hurad n))
  have hM2 : Tendsto (fun n => massL2 (u n)) atTop (𝓝 (1 : ℝ)) := by
    have heq : (fun n => massL2 (u n)) = (fun _ : ℕ => (1 : ℝ)) := funext hmass
    rw [heq]
    exact tendsto_const_nhds
  have hMq : Tendsto (fun n => localLq (2 * beta) (u n)) atTop (𝓝 (1 : ℝ)) := by
    have heq : (fun n => localLq (2 * beta) (u n)) = (fun _ : ℕ => (1 : ℝ)) :=
      funext hlocal
    rw [heq]
    exact tendsto_const_nhds
  obtain ⟨sigma, hsigma, v, wv, hvnonneg, hvmeas, hpoint, hv2, hvA, hvq, hvB⟩ :=
    NearNewtonRadialExtraction.radial_sequence_ae_subsequence
      hN hq0 w hu2 huq hM2 hMq
  let rho : Profile N := absPow 2 v
  have hv2r : MemLp v (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hv2
  have hrho1 : MemLp rho 1 (lebesgue N) := by
    have hi := CriticalProfile.memLp_absPow (by norm_num : (0 : ℝ) < 2) hv2r
    have hdiv : (2 : ℝ) / 2 = 1 := by norm_num
    simpa only [hdiv, ENNReal.ofReal_one, rho] using hi
  have hrhob : MemLp rho (ENNReal.ofReal beta) (lebesgue N) := by
    have hi := CriticalProfile.memLp_absPow (by norm_num : (0 : ℝ) < 2) hvq
    simpa only [hhalf, rho] using hi
  have hAeq : localLq 1 rho = massL2 v := by
    change localLq 1 (absPow 2 v) = massL2 v
    rw [NearNewtonDensityConvergence.density_moment_eq]
    simp only [mul_one, localLq, absPow, Real.rpow_two, massL2]
  have hBeq : localLq beta rho = localLq (2 * beta) v :=
    NearNewtonDensityConvergence.density_moment_eq 2 beta v
  have hrhon : NonnegativeAE rho := Eventually.of_forall fun x =>
    Real.rpow_nonneg (abs_nonneg (v x)) (2 : ℝ)
  have hback (n : ℕ) : f n =ᵐ[lebesgue N] absPow 2 (u n) :=
    (densityRoot_density_ae (hclass n).nonnegative).symm
  have hbackall : ∀ᵐ x ∂lebesgue N, ∀ n, f n x = absPow 2 (u n) x :=
    ae_all_iff.mpr hback
  have hdpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => f (sigma n) x) atTop (𝓝 (rho x)) := by
    filter_upwards [hpoint, hbackall] with x hx hxeq
    have hpowers : Tendsto (fun n => absPow 2 (u (sigma n)) x) atTop (𝓝 (rho x)) :=
      hx.abs.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 2))
    exact hpowers.congr (fun n => (hxeq (sigma n)).symm)
  have hrhorad : CenteredRadial rho :=
    (centeredRadial_of_weakRadialWitness hN wv).absPow (by norm_num : (0 : ℝ) < 2)
  refine ⟨sigma, hsigma, rho, hrhorad, hrhon, hrho1.aestronglyMeasurable, hrho1,
    hAeq.trans_le hvA, hrhob, hBeq.trans_le hvB, hdpoint, ?_⟩
  intro r hr1 hrb
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hs2 : 2 < 2 * r := by linarith
  have hsq : 2 * r < 2 * beta := by linarith
  have hu2r (n : ℕ) : MemLp (u n) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hu2 n
  have hus (n : ℕ) : MemLp (u (sigma n)) (ENNReal.ofReal (2 * r)) (lebesgue N) :=
    CriticalProfile.memLp_between_finite_powers (by norm_num : (0 : ℝ) < 2)
      hs2.le hsq.le (hu2r (sigma n)) (huq (sigma n))
  have hvs : MemLp v (ENNReal.ofReal (2 * r)) (lebesgue N) :=
    CriticalProfile.memLp_between_finite_powers (by norm_num : (0 : ℝ) < 2)
      hs2.le hsq.le hv2r hvq
  have hrootI : Tendsto (fun n => localLq (2 * r) (u (sigma n) - v))
      atTop (𝓝 (0 : ℝ)) :=
    NearNewtonIntermediate.radial_intermediate_power_tendsto hN hs2 hsq
      (fun n => w (sigma n)) wv (fun n => hu2 (sigma n)) (fun n => huq (sigma n)) hv2 hvq
      (fun n => (hmass (sigma n)).le) (fun n => (hlocal (sigma n)).le) hvA hvB hpoint
  have hrootE : Tendsto (fun n => eLpNorm (u (sigma n) - v)
      (ENNReal.ofReal (2 * r)) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) :=
    CriticalProfile.eLpNorm_tendsto_zero_of_power_error (mul_pos (by norm_num) hr0)
      (Eventually.of_forall fun n => (hus n).sub hvs) hrootI
  have hden := NearNewtonDensityConvergence.density_power_error_tendsto
    (by norm_num : (0 : ℝ) < 2) hr1.le (by linarith : 1 ≤ 2 * r) hus hvs hrootE hpoint
  have hmemr : MemLp rho (ENNReal.ofReal r) (lebesgue N) := by
    have hi := CriticalProfile.memLp_absPow (by norm_num : (0 : ℝ) < 2) hvs
    have hdiv : (2 * r) / 2 = r := by ring
    simpa only [hdiv, rho] using hi
  have herrorAE (n : ℕ) :
      absPow 2 (u (sigma n)) - absPow 2 v =ᵐ[lebesgue N] f (sigma n) - rho :=
    (hback (sigma n)).symm.sub (EventuallyEq.rfl : absPow 2 v =ᵐ[lebesgue N] rho)
  refine ⟨hmemr, ?_, ?_⟩
  · exact hden.1.congr (fun n => localLq_congr_ae (herrorAE n) r)
  · exact hden.2.congr (fun n => eLpNorm_congr_ae (herrorAE n))

end TfcTf000.CriticalLog
