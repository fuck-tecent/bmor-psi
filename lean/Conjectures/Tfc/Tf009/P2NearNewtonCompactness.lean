import Conjectures.Tfc.Tf009.NearNewtonNoLoss
import Conjectures.Tfc.Tf009.P2NearNewtonMoments
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Original p2 compactness: one subsequence, both endpoints, square-density L1

F046 / TF009, original all-ground-state-compactness Section5(5.1)-(5.5).
PUBLIC variable-moment Helly, two-power domination, density/min convergence
and genuine mixed Young interaction inputs are reused at their paid scopes.
Every original own-P ground sequence supplies its actual common moments;
the fixed Newton sharp equality recovers both endpoint norms. No ground
family, support bound, cap, endpoint equality or Newton-ground limit is an
input. The one strict subsequence precedes every intermediate exponent.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.P2NearNewtonCompactness

open TfcTf000.AlphaZero TfcTf000.RadialBoundary TfcTf000.NearNewtonParameters
  TfcTf000.NearNewtonSharpConstant TfcTf000.NearNewtonGroundMoments

open TfcTf000.NearNewtonNoLoss (commonMomentProduct)

private theorem sector_newton_admissible {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) :
    (nearParameters N 2 q 2).IsAdmissible := by
  obtain ⟨epsilon, sigma, hepsilon, hsigma, hsN, hwindow⟩ :=
    P2NearNewtonParameters.exists_fixed_weight_window hN hqLower
  exact (hwindow 2 (by simpa only [sub_self, abs_zero] using hepsilon)).1

theorem original_ground_ae_subsequence {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N 2 q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v, NonnegativeAE v ∧
        AEStronglyMeasurable v (lebesgue N) ∧
        (∀ᵐ x ∂lebesgue N,
          Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
        MemLp v 2 (lebesgue N) ∧ massL2 v ≤ commonMass N 2 q 2 ∧
        MemLp v (ENNReal.ofReal q) (lebesgue N) ∧ localLq q v ≤ commonLocal N 2 q 2 := by
  have hp2 := sector_newton_admissible hN hqLower
  obtain ⟨hAc, hBc, hDc⟩ := P2NearNewtonMoments.common_moments_continuousAt_two hN hqLower hqUpper
  have hAcommon : Tendsto (fun n => commonMass N 2 q (alpha n)) atTop
      (𝓝 (commonMass N 2 q 2)) := hAc.tendsto.comp halpha
  have hBcommon : Tendsto (fun n => commonLocal N 2 q (alpha n)) atTop
      (𝓝 (commonLocal N 2 q 2)) := hBc.tendsto.comp halpha
  have hA : Tendsto (fun n => massL2 (u n)) atTop (𝓝 (commonMass N 2 q 2)) :=
    hAcommon.congr (fun n => (ground_moments_eq_common (hu n)).1.symm)
  have hB : Tendsto (fun n => localLq q (u n)) atTop (𝓝 (commonLocal N 2 q 2)) :=
    hBcommon.congr (fun n => (ground_moments_eq_common (hu n)).2.1.symm)
  exact NearNewtonRadialExtraction.radial_sequence_ae_subsequence (by omega) hp2.q_pos w
    (fun n => (hu n).isPohozaevCompetitor.1.1)
    (fun n => (hu n).isPohozaevCompetitor.1.2) hA hB

theorem original_ground_intermediate_subsequence {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N 2 q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v, NonnegativeAE v ∧
        AEStronglyMeasurable v (lebesgue N) ∧
        (∀ᵐ x ∂lebesgue N,
          Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
        MemLp v 2 (lebesgue N) ∧ massL2 v ≤ commonMass N 2 q 2 ∧
        MemLp v (ENNReal.ofReal q) (lebesgue N) ∧ localLq q v ≤ commonLocal N 2 q 2 ∧
        ∀ s : ℝ, 2 < s → s < q →
          MemLp v (ENNReal.ofReal s) (lebesgue N) ∧
          Tendsto (fun n => localLq s (u (sigma n) - v)) atTop (𝓝 (0 : ℝ)) ∧
          Tendsto (fun n => eLpNorm (u (sigma n) - v) (ENNReal.ofReal s) (lebesgue N))
            atTop (𝓝 (0 : ℝ≥0∞)) := by
  obtain ⟨sigma, hsigma, v, wv, hvnonneg, hvmeas, hpoint, hv2, hvA, hvq, hvB⟩ :=
    original_ground_ae_subsequence hN hqLower hqUpper halpha hu w
  obtain ⟨hAc, hBc, hDc⟩ := P2NearNewtonMoments.common_moments_continuousAt_two hN hqLower hqUpper
  have hAcommon : Tendsto (fun n => commonMass N 2 q (alpha n)) atTop
      (𝓝 (commonMass N 2 q 2)) := hAc.tendsto.comp halpha
  have hBcommon : Tendsto (fun n => commonLocal N 2 q (alpha n)) atTop
      (𝓝 (commonLocal N 2 q 2)) := hBc.tendsto.comp halpha
  have hA : Tendsto (fun n => massL2 (u n)) atTop (𝓝 (commonMass N 2 q 2)) :=
    hAcommon.congr (fun n => (ground_moments_eq_common (hu n)).1.symm)
  have hB : Tendsto (fun n => localLq q (u n)) atTop (𝓝 (commonLocal N 2 q 2)) :=
    hBcommon.congr (fun n => (ground_moments_eq_common (hu n)).2.1.symm)
  obtain ⟨M2, hM2⟩ := hA.bddAbove_range
  obtain ⟨Mq, hMq⟩ := hB.bddAbove_range
  have hAupper : commonMass N 2 q 2 ≤ M2 :=
    le_of_tendsto' hA (fun n => hM2 ⟨n, rfl⟩)
  have hBupper : commonLocal N 2 q 2 ≤ Mq :=
    le_of_tendsto' hB (fun n => hMq ⟨n, rfl⟩)
  have hu2 (n : ℕ) : MemLp (u n) 2 (lebesgue N) := (hu n).isPohozaevCompetitor.1.1
  have huq (n : ℕ) : MemLp (u n) (ENNReal.ofReal q) (lebesgue N) :=
    (hu n).isPohozaevCompetitor.1.2
  have hu2r (n : ℕ) : MemLp (u n) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hu2 n
  have hv2r : MemLp v (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hv2
  refine ⟨sigma, hsigma, v, wv, hvnonneg, hvmeas, hpoint, hv2, hvA, hvq, hvB, ?_⟩
  intro s hs2 hsq
  have hs : 0 < s := lt_trans (by norm_num : (0 : ℝ) < 2) hs2
  have hv_s := CriticalProfile.memLp_between_finite_powers (by norm_num : (0 : ℝ) < 2)
    hs2.le hsq.le hv2r hvq
  have hu_s (n : ℕ) : MemLp (u (sigma n)) (ENNReal.ofReal s) (lebesgue N) :=
    CriticalProfile.memLp_between_finite_powers (by norm_num : (0 : ℝ) < 2)
      hs2.le hsq.le (hu2r (sigma n)) (huq (sigma n))
  have hlimit := NearNewtonIntermediate.radial_intermediate_power_tendsto (by omega : 1 ≤ N) hs2 hsq
    (fun n => w (sigma n)) wv (fun n => hu2 (sigma n)) (fun n => huq (sigma n)) hv2 hvq
    (fun n => hM2 ⟨sigma n, rfl⟩) (fun n => hMq ⟨sigma n, rfl⟩)
    (hvA.trans hAupper) (hvB.trans hBupper) hpoint
  refine ⟨hv_s, hlimit, ?_⟩
  exact CriticalProfile.eLpNorm_tendsto_zero_of_power_error hs
    (Eventually.of_forall fun n => (hu_s n).sub hv_s) hlimit

theorem original_ground_density_subsequence {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N 2 q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v, NonnegativeAE v ∧
        AEStronglyMeasurable v (lebesgue N) ∧
        (∀ᵐ x ∂lebesgue N,
          Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
        MemLp v 2 (lebesgue N) ∧ massL2 v ≤ commonMass N 2 q 2 ∧
        MemLp v (ENNReal.ofReal q) (lebesgue N) ∧ localLq q v ≤ commonLocal N 2 q 2 ∧
        ∀ r : ℝ, 1 ≤ r → 2 < 2*r → 2*r < q →
          MemLp (absPow 2 v) (ENNReal.ofReal r) (lebesgue N) ∧
          Tendsto (fun n => localLq r (absPow 2 (u (sigma n))-absPow 2 v))
            atTop (𝓝 (0 : ℝ)) ∧
          Tendsto (fun n => eLpNorm (absPow 2 (u (sigma n))-absPow 2 v)
            (ENNReal.ofReal r) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) := by
  obtain ⟨sigma, hsigma, v, wv, hvn, hvmeas, hpoint, hv2, hvA, hvq, hvB, hmiddle⟩ :=
    original_ground_intermediate_subsequence
      hN hqLower hqUpper halpha hu w
  have hp2 := sector_newton_admissible hN hqLower
  have hu2 (n : ℕ) : MemLp (u n) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    have hraw : MemLp (u n) 2 (lebesgue N) := (hu n).isPohozaevCompetitor.1.1
    simpa only [ENNReal.ofReal_ofNat] using hraw
  have huq (n : ℕ) : MemLp (u n) (ENNReal.ofReal q) (lebesgue N) :=
    (hu n).isPohozaevCompetitor.1.2
  refine ⟨sigma, hsigma, v, wv, hvn, hvmeas, hpoint, hv2, hvA, hvq, hvB, ?_⟩
  intro r hr hpr2 hprq
  obtain ⟨hvpr, hIpr, hEpr⟩ := hmiddle (2*r) hpr2 hprq
  have hupr (n : ℕ) : MemLp (u (sigma n)) (ENNReal.ofReal (2*r)) (lebesgue N) :=
    CriticalProfile.memLp_between_finite_powers (by norm_num : (0 : ℝ) < 2)
      hpr2.le hprq.le (hu2 (sigma n)) (huq (sigma n))
  have hlim := NearNewtonDensityConvergence.density_power_error_tendsto hp2.p_pos hr (by linarith : 1 ≤ 2*r)
    hupr hvpr hEpr hpoint
  have hvad : AdmissibleFunction (nearParameters N 2 q 2) v := ⟨hv2, hvq⟩
  have hvDensity : MemLp (absPow 2 v) (ENNReal.ofReal r) (lebesgue N) :=
    hvad.density_memLp hp2 (zero_lt_one.trans_le hr) hpr2.le hprq.le
  exact ⟨hvDensity, hlim.1, hlim.2⟩

theorem original_ground_fixed_interaction_subsequence {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N 2 q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v, NonnegativeAE v ∧
        AEStronglyMeasurable v (lebesgue N) ∧
        (∀ᵐ x ∂lebesgue N,
          Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
        AdmissibleFunction (nearParameters N 2 q 2) v ∧
        massL2 v ≤ commonMass N 2 q 2 ∧ localLq q v ≤ commonLocal N 2 q 2 ∧
        Tendsto (fun n => interaction (nearParameters N 2 q 2) (u (sigma n)))
          atTop (𝓝 (interaction (nearParameters N 2 q 2) v)) := by
  obtain ⟨sigma, hsigma, v, wv, hvn, hvmeas, hpoint, hv2, hvA, hvq, hvB, hdensity⟩ :=
    original_ground_density_subsequence
      hN hqLower hqUpper halpha hu w
  have hp2 := sector_newton_admissible hN hqLower
  have hvad : AdmissibleFunction (nearParameters N 2 q 2) v := ⟨hv2, hvq⟩
  have huad (n : ℕ) : AdmissibleFunction (nearParameters N 2 q 2) (u (sigma n)) := by
    have hraw : AdmissibleFunction (nearParameters N 2 q (alpha (sigma n)))
        (u (sigma n)) := (hu (sigma n)).isPohozaevCompetitor.1
    exact hraw
  obtain ⟨rn, rf, tn, tf, hn, hf⟩ := NearNewtonFixedInteraction.exists_strict_split_exponents hp2
  rcases hn with ⟨hn1, hn2, htn, hbn, hnlo, hnhi, hnker⟩
  rcases hf with ⟨hf1, hf2, htf, hbf, hflo, hfhi, hfker⟩
  have hnear : MemLp (rieszNearKernel N 2) (ENNReal.ofReal tn) (lebesgue N) :=
    rieszNearKernel_memLp hp2.1 hp2.alpha_pos hp2.alpha_lt_N (zero_lt_one.trans htn) hnker
  have hfar : MemLp (rieszFarKernel N 2) (ENNReal.ofReal tf) (lebesgue N) :=
    rieszFarKernel_memLp hp2.1 hp2.alpha_pos hp2.alpha_lt_N (zero_lt_one.trans htf) hfker
  obtain ⟨hvNear, hNearError, hNearLpError⟩ := hdensity rn hn1.le hnlo hnhi
  obtain ⟨hvFar, hFarError, hFarLpError⟩ := hdensity rf hf1.le hflo hfhi
  have huNear (n : ℕ) : MemLp (absPow 2 (u (sigma n))) (ENNReal.ofReal rn) (lebesgue N) :=
    (huad n).density_memLp hp2 (zero_lt_one.trans hn1) hnlo.le hnhi.le
  have huFar (n : ℕ) : MemLp (absPow 2 (u (sigma n))) (ENNReal.ofReal rf) (lebesgue N) :=
    (huad n).density_memLp hp2 (zero_lt_one.trans hf1) hflo.le hfhi.le
  have hNearLim := NearNewtonFixedInteraction.pairEnergy_tendsto_of_power_error hn1.le htn hbn
    huNear hvNear hnear hNearError
  have hFarLim := NearNewtonFixedInteraction.pairEnergy_tendsto_of_power_error hf1.le htf hbf
    huFar hvFar hfar hFarError
  have hsplit (a : Profile N) (ha : AdmissibleFunction (nearParameters N 2 q 2) a) :
      interaction (nearParameters N 2 q 2) a =
        pairEnergy (rieszNearKernel N 2) (absPow 2 a) (absPow 2 a) +
          pairEnergy (rieszFarKernel N 2) (absPow 2 a) (absPow 2 a) := by
    have han := ha.density_memLp hp2 (zero_lt_one.trans hn1) hnlo.le hnhi.le
    have haf := ha.density_memLp hp2 (zero_lt_one.trans hf1) hflo.le hfhi.le
    have hiN : Integrable (pairIntegrand (rieszNearKernel N 2) (absPow 2 a) (absPow 2 a))
        ((lebesgue N).prod (lebesgue N)) :=
      YoungEnergy.trilinear_integrable_of_one_lt_t (zero_lt_one.trans hn1) htn hbn han han hnear
    have hiF : Integrable (pairIntegrand (rieszFarKernel N 2) (absPow 2 a) (absPow 2 a))
        ((lebesgue N).prod (lebesgue N)) :=
      YoungEnergy.trilinear_integrable_of_one_lt_t (zero_lt_one.trans hf1) htf hbf haf haf hfar
    rw [interaction_eq_pairEnergy hp2 ha]
    change pairEnergy (rieszKernel N 2) (absPow 2 a) (absPow 2 a) = _
    unfold pairEnergy
    rw [← integral_add hiN hiF]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      simp only [pairIntegrand, Pi.add_apply]
      rw [congrFun (rieszKernel_eq_near_add_far N 2) (z.1-z.2)]
      ring
  refine ⟨sigma, hsigma, v, wv, hvn, hvmeas, hpoint, hvad, hvA, hvB, ?_⟩
  have hfun : (fun n => interaction (nearParameters N 2 q 2) (u (sigma n))) =
      fun n => pairEnergy (rieszNearKernel N 2) (absPow 2 (u (sigma n))) (absPow 2 (u (sigma n))) +
        pairEnergy (rieszFarKernel N 2) (absPow 2 (u (sigma n))) (absPow 2 (u (sigma n))) := by
    funext n
    exact hsplit (u (sigma n)) (huad n)
  rw [hfun, hsplit v hvad]
  exact hNearLim.add hFarLim

theorem original_ground_fixed_quotient_tendsto {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N 2 q (alpha n)) (u n)) :
    Tendsto (fun n => quotient (nearParameters N 2 q 2) (u n))
      atTop (𝓝 (sharpConstant N 2 q 2)) := by
  have hp2 := sector_newton_admissible hN hqLower
  have huad (n : ℕ) : AdmissibleFunction (nearParameters N 2 q 2) (u n) :=
    (hu n).isPohozaevCompetitor.1
  have hunz (n : ℕ) : NonzeroAE (u n) := (hu n).isPohozaevCompetitor.2.1
  let U : ℕ → Profile N := fun n => normalizedProfile (nearParameters N 2 q 2) (u n)
  have hUad (n : ℕ) : AdmissibleFunction (nearParameters N 2 q 2) (U n) :=
    normalizedProfile_admissible hp2 (huad n) (hunz n)
  have hU2 (n : ℕ) : massL2 (U n) = 1 :=
    normalizedProfile_massL2 hp2 (huad n) (hunz n)
  have hUq (n : ℕ) : localLq q (U n) = 1 :=
    normalizedProfile_localLq hp2 (huad n) (hunz n)
  have hQ2 (n : ℕ) : interaction (nearParameters N 2 q 2) (U n) =
      quotient (nearParameters N 2 q 2) (u n) :=
    normalizedProfile_interaction_eq_quotient hp2 (huad n) (hunz n)
  have hQa (n : ℕ) : interaction (nearParameters N 2 q (alpha n)) (U n) =
      sharpConstant N 2 q (alpha n) := by
    have hnorm : normalizedProfile (nearParameters N 2 q (alpha n)) (u n) = U n := rfl
    rw [← hnorm]
    exact (normalizedProfile_interaction_eq_quotient (hu n).isAdmissible
      (hu n).isPohozaevCompetitor.1 (hunz n)).trans (ground_quotient_eq_sharpConstant (hu n))
  obtain ⟨epsilon, L, hepsilon, hL, hadm, hbound⟩ :=
    P2NearNewtonMoments.exists_normalized_interaction_lipschitz_window
      hN hqLower hqUpper
  have hnear : ∀ᶠ n in atTop, |alpha n - 2| < epsilon := by
    simpa only [Metric.mem_ball, Real.dist_eq] using
      halpha.eventually (Metric.ball_mem_nhds (2 : ℝ) hepsilon)
  have htwo : |(2 : ℝ) - 2| < epsilon := by simpa only [sub_self, abs_zero] using hepsilon
  have hestimate : ∀ᶠ n in atTop,
      |sharpConstant N 2 q (alpha n) - quotient (nearParameters N 2 q 2) (u n)| ≤
        L * |alpha n - 2| := by
    filter_upwards [hnear] with n hn
    have h := hbound (alpha n) 2 hn htwo (U n) (hUad n) (hU2 n) (hUq n)
    simpa only [hQa n, hQ2 n] using h
  have hmajor : Tendsto (fun n => L * |alpha n - 2|) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, abs_zero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => L) atTop (𝓝 L)).mul
        (halpha.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2))).abs
  have habs := squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) hestimate hmajor
  have hdiff : Tendsto (fun n => sharpConstant N 2 q (alpha n) -
      quotient (nearParameters N 2 q 2) (u n)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq, sub_zero] using habs)
  have hC : Tendsto (fun n => sharpConstant N 2 q (alpha n)) atTop
      (𝓝 (sharpConstant N 2 q 2)) :=
    (P2NearNewtonMoments.sharpConstant_continuousAt_two hN hqLower hqUpper).tendsto.comp halpha
  simpa only [sub_zero, sub_sub_cancel] using hC.sub hdiff

private theorem ground_momentProducts_tendsto {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N 2 q (alpha n)) (u n)) :
    Tendsto (fun n => momentProduct (nearParameters N 2 q (alpha n)) (u n))
      atTop (𝓝 (commonMomentProduct N 2 q 2)) ∧
    Tendsto (fun n => momentProduct (nearParameters N 2 q 2) (u n))
      atTop (𝓝 (commonMomentProduct N 2 q 2)) := by
  have hp2 := sector_newton_admissible hN hqLower
  obtain ⟨hApos, hBpos, hDpos⟩ := common_moments_pos hp2
  obtain ⟨hAc, hBc, hDc⟩ := P2NearNewtonMoments.common_moments_continuousAt_two hN hqLower hqUpper
  have hac : ContinuousAt (fun alpha : ℝ => massExponent (nearParameters N 2 q alpha)) 2 := by
    change ContinuousAt (fun alpha : ℝ =>
      (q * ((N : ℝ) + alpha) - 2 * (N : ℝ) * 2) / ((N : ℝ) * (q-2))) 2
    fun_prop
  have hbc : ContinuousAt (fun alpha : ℝ => localExponent (nearParameters N 2 q alpha)) 2 := by
    change ContinuousAt (fun alpha : ℝ =>
      2 * ((N : ℝ) * (2-1) - alpha) / ((N : ℝ) * (q-2))) 2
    fun_prop
  have hprod : ContinuousAt (fun alpha : ℝ => commonMomentProduct N 2 q alpha) 2 :=
    (hAc.rpow hac (Or.inl hApos.ne')).mul (hBc.rpow hbc (Or.inl hBpos.ne'))
  have hvariable : Tendsto (fun n => momentProduct (nearParameters N 2 q (alpha n)) (u n))
      atTop (𝓝 (commonMomentProduct N 2 q 2)) := by
    apply (hprod.tendsto.comp halpha).congr'
    exact Eventually.of_forall fun n => by
      simp only [Function.comp_def, commonMomentProduct, momentProduct, nearParameters,
        (ground_moments_eq_common (hu n)).1, (ground_moments_eq_common (hu n)).2.1]
  have hMass : Tendsto (fun n => massL2 (u n)) atTop (𝓝 (commonMass N 2 q 2)) :=
    (hAc.tendsto.comp halpha).congr (fun n => (ground_moments_eq_common (hu n)).1.symm)
  have hLocal : Tendsto (fun n => localLq q (u n)) atTop (𝓝 (commonLocal N 2 q 2)) :=
    (hBc.tendsto.comp halpha).congr (fun n => (ground_moments_eq_common (hu n)).2.1.symm)
  have hfixed : Tendsto (fun n => momentProduct (nearParameters N 2 q 2) (u n))
      atTop (𝓝 (commonMomentProduct N 2 q 2)) := by
    simpa only [momentProduct, commonMomentProduct, nearParameters] using
      (hMass.rpow_const (p := massExponent (nearParameters N 2 q 2)) (Or.inl hApos.ne')).mul
        (hLocal.rpow_const (p := localExponent (nearParameters N 2 q 2)) (Or.inl hBpos.ne'))
  exact ⟨hvariable, hfixed⟩

theorem original_ground_fixed_interaction_tendsto {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N 2 q (alpha n)) (u n)) :
    Tendsto (fun n => interaction (nearParameters N 2 q 2) (u n))
      atTop (𝓝 (commonInteraction N 2 q 2)) ∧
    commonInteraction N 2 q 2 = sharpConstant N 2 q 2 * commonMomentProduct N 2 q 2 := by
  have hp2 := sector_newton_admissible hN hqLower
  have huad (n : ℕ) : AdmissibleFunction (nearParameters N 2 q 2) (u n) :=
    (hu n).isPohozaevCompetitor.1
  have hunz (n : ℕ) : NonzeroAE (u n) := (hu n).isPohozaevCompetitor.2.1
  obtain ⟨hvariable, hfixed⟩ := ground_momentProducts_tendsto hN hqLower hqUpper halpha hu
  have hQfixed := original_ground_fixed_quotient_tendsto hN hqLower hqUpper halpha hu
  have hDfixed : Tendsto (fun n => interaction (nearParameters N 2 q 2) (u n)) atTop
      (𝓝 (sharpConstant N 2 q 2 * commonMomentProduct N 2 q 2)) := by
    apply (hQfixed.mul hfixed).congr'
    exact Eventually.of_forall fun n => by
      exact div_mul_cancel₀ _ (momentProduct_pos (huad n) hp2.q_pos (hunz n)).ne'
  have hC : Tendsto (fun n => sharpConstant N 2 q (alpha n)) atTop
      (𝓝 (sharpConstant N 2 q 2)) :=
    (P2NearNewtonMoments.sharpConstant_continuousAt_two hN hqLower hqUpper).tendsto.comp halpha
  have hDvariable : Tendsto (fun n => interaction (nearParameters N 2 q (alpha n)) (u n)) atTop
      (𝓝 (sharpConstant N 2 q 2 * commonMomentProduct N 2 q 2)) := by
    apply (hC.mul hvariable).congr'
    exact Eventually.of_forall fun n => by
      have hcancel : quotient (nearParameters N 2 q (alpha n)) (u n) *
          momentProduct (nearParameters N 2 q (alpha n)) (u n) =
            interaction (nearParameters N 2 q (alpha n)) (u n) :=
        div_mul_cancel₀ _ (momentProduct_pos (hu n).isPohozaevCompetitor.1
          (hu n).isAdmissible.q_pos (hunz n)).ne'
      have hidentity : sharpConstant N 2 q (alpha n) *
          momentProduct (nearParameters N 2 q (alpha n)) (u n) =
            interaction (nearParameters N 2 q (alpha n)) (u n) :=
        (congrArg (fun c : ℝ => c * momentProduct (nearParameters N 2 q (alpha n)) (u n))
          (ground_quotient_eq_sharpConstant (hu n))).symm.trans hcancel
      exact hidentity
  have hCommon : Tendsto (fun n => interaction (nearParameters N 2 q (alpha n)) (u n))
      atTop (𝓝 (commonInteraction N 2 q 2)) :=
    ((P2NearNewtonMoments.common_moments_continuousAt_two hN hqLower hqUpper).2.2.tendsto.comp halpha).congr
      (fun n => (ground_moments_eq_common (hu n)).2.2.symm)
  have hidentity : commonInteraction N 2 q 2 =
      sharpConstant N 2 q 2 * commonMomentProduct N 2 q 2 :=
    tendsto_nhds_unique hCommon hDvariable
  rw [← hidentity] at hDfixed
  exact ⟨hDfixed, hidentity⟩

private theorem both_endpoints_recovered {A B A0 B0 a b : ℝ}
    (hApos : 0 < A) (hBpos : 0 < B) (hA0pos : 0 < A0) (hB0pos : 0 < B0)
    (ha : 0 < a) (hb : 0 < b) (hA : A ≤ A0) (hB : B ≤ B0)
    (hproduct : A ^ a * B ^ b = A0 ^ a * B0 ^ b) : A = A0 ∧ B = B0 := by
  have hAEq : A = A0 := by
    by_contra hneq
    have hAlt : A < A0 := (Ne.le_iff_lt hneq).mp hA
    have hpowA := Real.rpow_lt_rpow hApos.le hAlt ha
    have hpowB := Real.rpow_le_rpow hBpos.le hB hb.le
    have hlt : A ^ a * B ^ b < A0 ^ a * B0 ^ b := by
      calc
        _ < A0 ^ a * B ^ b := mul_lt_mul_of_pos_right hpowA (Real.rpow_pos_of_pos hBpos _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hpowB (Real.rpow_nonneg hA0pos.le _)
    exact (ne_of_lt hlt) hproduct
  refine ⟨hAEq, le_antisymm hB ?_⟩
  rw [hAEq] at hproduct
  have hpowEq : B ^ b = B0 ^ b :=
    mul_left_cancel₀ (Real.rpow_pos_of_pos hA0pos a).ne' hproduct
  exact (Real.rpow_le_rpow_iff hB0pos.le hBpos.le hb).mp hpowEq.ge

set_option maxHeartbeats 1000000 in
theorem original_ground_no_loss_subsequence {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N 2 q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v, NonnegativeAE v ∧ NonzeroAE v ∧
        AEStronglyMeasurable v (lebesgue N) ∧
        (∀ᵐ x ∂lebesgue N,
          Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
        AdmissibleFunction (nearParameters N 2 q 2) v ∧
        massL2 v = commonMass N 2 q 2 ∧ localLq q v = commonLocal N 2 q 2 ∧
        interaction (nearParameters N 2 q 2) v = commonInteraction N 2 q 2 ∧
        Tendsto (fun n => massL2 (u (sigma n)-v)) atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun n => localLq q (u (sigma n)-v)) atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun n => eLpNorm (u (sigma n)-v) 2 (lebesgue N))
          atTop (𝓝 (0 : ℝ≥0∞)) ∧
        Tendsto (fun n => eLpNorm (u (sigma n)-v) (ENNReal.ofReal q) (lebesgue N))
          atTop (𝓝 (0 : ℝ≥0∞)) ∧
        Tendsto (fun n => localLq 1 (absPow 2 (u (sigma n))-absPow 2 v))
          atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun n => eLpNorm (absPow 2 (u (sigma n))-absPow 2 v) 1 (lebesgue N))
          atTop (𝓝 (0 : ℝ≥0∞)) := by
  obtain ⟨sigma, hsigma, v, wv, hvn, hvmeas, hpoint, hvad, hvA, hvB, hFixed⟩ :=
    original_ground_fixed_interaction_subsequence (alpha := alpha) (u := u)
      hN hqLower hqUpper halpha hu w
  have hp2 := sector_newton_admissible hN hqLower
  have halphaSub : Tendsto (fun n => alpha (sigma n)) atTop (𝓝 (2 : ℝ)) :=
    halpha.comp hsigma.tendsto_atTop
  obtain ⟨hDseq, hcommonProduct⟩ := original_ground_fixed_interaction_tendsto
    (alpha := fun n => alpha (sigma n)) (u := fun n => u (sigma n)) hN hqLower hqUpper halphaSub (fun n => hu (sigma n))
  have hDv : interaction (nearParameters N 2 q 2) v = commonInteraction N 2 q 2 :=
    tendsto_nhds_unique hFixed hDseq
  obtain ⟨hA0pos, hB0pos, hD0pos⟩ := common_moments_pos hp2
  have hvnz : NonzeroAE v := by
    intro hz
    have hzero := P2Mass.interaction_eq_zero_of_ae_zero (params := nearParameters N 2 q 2) (u := v) hp2.p_pos hz
    rw [hDv] at hzero
    exact hD0pos.ne' hzero
  have hAvPos : 0 < massL2 v := hvad.massL2_pos hvnz
  have hBvPos : 0 < localLq q v := P2Mass.localLq_pos (params := nearParameters N 2 q 2) (u := v) hvad hp2.q_pos hvnz
  have hprodUpper : momentProduct (nearParameters N 2 q 2) v ≤ commonMomentProduct N 2 q 2 :=
    mul_le_mul (Real.rpow_le_rpow hAvPos.le hvA (massExponent_pos hp2).le)
      (Real.rpow_le_rpow hBvPos.le hvB (localExponent_pos hp2).le)
      (Real.rpow_nonneg hBvPos.le _) (Real.rpow_nonneg hA0pos.le _)
  have hsharp := admissible_interaction_le_sharpConstant hp2 hvad
  rw [hDv, hcommonProduct] at hsharp
  have hprodEq : momentProduct (nearParameters N 2 q 2) v = commonMomentProduct N 2 q 2 :=
    le_antisymm hprodUpper ((mul_le_mul_iff_of_pos_left (sharpConstant_pos hp2)).mp hsharp)
  have hRecovered := both_endpoints_recovered hAvPos hBvPos hA0pos hB0pos
    (massExponent_pos hp2) (localExponent_pos hp2) hvA hvB hprodEq
  have hAeq : massL2 v = commonMass N 2 q 2 := hRecovered.1
  have hBeq : localLq q v = commonLocal N 2 q 2 := hRecovered.2
  obtain ⟨hAc, hBc, hDc⟩ := P2NearNewtonMoments.common_moments_continuousAt_two hN hqLower hqUpper
  have hMass : Tendsto (fun n => massL2 (u (sigma n))) atTop (𝓝 (massL2 v)) := by
    rw [hAeq]
    exact (hAc.tendsto.comp halphaSub).congr
      (fun n => (ground_moments_eq_common (hu (sigma n))).1.symm)
  have hLocal : Tendsto (fun n => localLq q (u (sigma n))) atTop (𝓝 (localLq q v)) := by
    rw [hBeq]
    exact (hBc.tendsto.comp halphaSub).congr
      (fun n => (ground_moments_eq_common (hu (sigma n))).2.1.symm)
  have hMom2 : Tendsto (fun n => localLq 2 (u (sigma n))) atTop (𝓝 (localLq 2 v)) := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hMass
  have hU2 (n : ℕ) : MemLp (u (sigma n)) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    have hraw : MemLp (u (sigma n)) 2 (lebesgue N) := (hu (sigma n)).isPohozaevCompetitor.1.1
    simpa only [ENNReal.ofReal_ofNat] using hraw
  have hV2 : MemLp v (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    have hraw : MemLp v 2 (lebesgue N) := hvad.1
    simpa only [ENNReal.ofReal_ofNat] using hraw
  have hUq (n : ℕ) : MemLp (u (sigma n)) (ENNReal.ofReal q) (lebesgue N) :=
    (hu (sigma n)).isPohozaevCompetitor.1.2
  have hUn (n : ℕ) : NonnegativeAE (u (sigma n)) := (hu (sigma n)).isSolution.2.1
  have hPow2 := NearNewtonDensityConvergence.variable_power_error_tendsto (f := fun n => u (sigma n)) (v := v)
    (by norm_num : (1 : ℝ) ≤ 2) hUn hvn hU2 hV2 hMom2 hpoint
  have hq1 : 1 ≤ q := (by norm_num : (1 : ℝ) ≤ 2).trans hp2.q_gt_two.le
  have hPowq := NearNewtonDensityConvergence.variable_power_error_tendsto (f := fun n => u (sigma n)) (v := v)
    hq1 hUn hvn hUq hvad.2 hLocal hpoint
  have hL2 : Tendsto (fun n => massL2 (u (sigma n)-v)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hPow2
  have hE2raw := CriticalProfile.eLpNorm_tendsto_zero_of_power_error (w := fun n => u (sigma n) - v) (by norm_num : (0 : ℝ) < 2)
    (Eventually.of_forall fun n => (hU2 n).sub hV2) hPow2
  have hE2 : Tendsto (fun n => eLpNorm (u (sigma n)-v) 2 (lebesgue N))
      atTop (𝓝 (0 : ℝ≥0∞)) := by simpa only [ENNReal.ofReal_ofNat] using hE2raw
  have hEq := CriticalProfile.eLpNorm_tendsto_zero_of_power_error (w := fun n => u (sigma n) - v) hp2.q_pos
    (Eventually.of_forall fun n => (hUq n).sub hvad.2) hPowq
  have hU2Density (n : ℕ) :
      MemLp (u (sigma n)) (ENNReal.ofReal ((2 : ℝ)*1)) (lebesgue N) := by
    simpa only [mul_one] using hU2 n
  have hV2Density : MemLp v (ENNReal.ofReal ((2 : ℝ)*1)) (lebesgue N) := by
    simpa only [mul_one] using hV2
  have hE2Density : Tendsto
      (fun n => eLpNorm (u (sigma n)-v) (ENNReal.ofReal ((2 : ℝ)*1)) (lebesgue N))
        atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [mul_one] using hE2raw
  have hdensity := NearNewtonDensityConvergence.density_power_error_tendsto
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (1 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) ≤ 2*1) hU2Density hV2Density hE2Density hpoint
  have hEL1 : Tendsto
      (fun n => eLpNorm (absPow 2 (u (sigma n))-absPow 2 v) 1 (lebesgue N))
        atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_one] using hdensity.2
  exact ⟨sigma, hsigma, v, wv, hvn, hvnz, hvmeas, hpoint, hvad, hAeq, hBeq, hDv,
    hL2, hPowq, hE2, hEq, hdensity.1, hEL1⟩

end TfcTf000.P2NearNewtonCompactness
