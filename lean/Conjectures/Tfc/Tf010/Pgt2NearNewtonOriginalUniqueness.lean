import Conjectures.Tfc.Tf000.OriginalSymmetry
import Conjectures.Tfc.Tf000.Representatives
import Conjectures.Tfc.Tf010.Pgt2NearNewtonOriginalCapture
import Conjectures.Tfc.Tf010.Pgt2NearNewtonOriginalCompactness
import Conjectures.Tfc.Tf010.Pgt2NearNewtonParameters
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.MetricSpace.Pseudo.Defs

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.Pgt2NearNewtonOriginalUniqueness

open TfcTf000.NearNewtonParameters TfcTf000.RadialBoundary
/- Every selected failure is a ground pair inside the already admissible window. -/
private theorem exists_failed_radial_pair {N : ℕ} {p q : ℝ}
    {epsilon delta : ℝ}
    (hadm : ∀ alpha : ℝ, |alpha - 2| < epsilon →
      (nearParameters N p q alpha).IsAdmissible)
    (hfail : ¬ (
      ∃ delta : ℝ, 0 < delta ∧
        (∀ alpha : ℝ, |alpha - 2| < delta →
          (nearParameters N p q alpha).IsAdmissible) ∧
        ∀ alpha : ℝ, |alpha - 2| < delta →
          ∀ (u v : Profile N)
            (hu : IsGroundState (nearParameters N p q alpha) u)
            (hv : IsGroundState (nearParameters N p q alpha) v),
            ∀ (w : WeakRadialWitness u) (z : WeakRadialWitness v),
              w.supportRadius = z.supportRadius ∧ u =ᵐ[lebesgue N] v))
    (hdelta : 0 < delta) (hdelta_le : delta ≤ epsilon) :
    ∃ alpha : ℝ, |alpha - 2| < delta ∧
      ∃ (u v : Profile N),
        ∃ (hu : IsGroundState (nearParameters N p q alpha) u)
          (hv : IsGroundState (nearParameters N p q alpha) v),
          ∃ (w : WeakRadialWitness u) (z : WeakRadialWitness v),
            ¬ (w.supportRadius = z.supportRadius ∧ u =ᵐ[lebesgue N] v) := by
  classical
  by_contra! hnone
  apply hfail
  refine ⟨delta, hdelta, ?_, hnone⟩
  intro alpha halpha
  exact hadm alpha (lt_of_lt_of_le halpha hdelta_le)

/- The shrinking radii give all-index admissibility and alpha tending to two. -/
private theorem failed_radial_countersequence {N : ℕ} {p q : ℝ}
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hadm : ∀ alpha : ℝ, |alpha - 2| < epsilon →
      (nearParameters N p q alpha).IsAdmissible)
    (hfail : ¬ (
      ∃ delta : ℝ, 0 < delta ∧
        (∀ alpha : ℝ, |alpha - 2| < delta →
          (nearParameters N p q alpha).IsAdmissible) ∧
        ∀ alpha : ℝ, |alpha - 2| < delta →
          ∀ (u v : Profile N)
            (hu : IsGroundState (nearParameters N p q alpha) u)
            (hv : IsGroundState (nearParameters N p q alpha) v),
            ∀ (w : WeakRadialWitness u) (z : WeakRadialWitness v),
              w.supportRadius = z.supportRadius ∧ u =ᵐ[lebesgue N] v)) :
    ∃ alpha : ℕ → ℝ, ∃ u v : ℕ → Profile N,
      ∃ w : ∀ n, WeakRadialWitness (u n),
        ∃ z : ∀ n, WeakRadialWitness (v n),
          (∀ n, |alpha n - 2| < epsilon) ∧
          (∀ n, (nearParameters N p q (alpha n)).IsAdmissible) ∧
          (∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n)) ∧
          (∀ n, IsGroundState (nearParameters N p q (alpha n)) (v n)) ∧
          Tendsto alpha atTop (𝓝 (2 : ℝ)) ∧
          ∀ n, ¬ ((w n).supportRadius = (z n).supportRadius ∧
            u n =ᵐ[lebesgue N] v n) := by
  classical
  have hcounter : ∀ n : ℕ,
      ∃ alpha : ℝ, |alpha - 2| < min epsilon (1 / ((n : ℝ) + 1)) ∧
        ∃ (u v : Profile N),
          ∃ (hu : IsGroundState (nearParameters N p q alpha) u)
            (hv : IsGroundState (nearParameters N p q alpha) v),
            ∃ (w : WeakRadialWitness u) (z : WeakRadialWitness v),
              ¬ (w.supportRadius = z.supportRadius ∧ u =ᵐ[lebesgue N] v) := by
    intro n
    have hdelta : 0 < min epsilon (1 / ((n : ℝ) + 1)) :=
      lt_min hepsilon (by positivity)
    exact exists_failed_radial_pair hadm hfail hdelta (min_le_left _ _)
  choose alpha hbound u v hu hv w z hbad using hcounter
  have halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)) := by
    apply Metric.tendsto_atTop.mpr
    intro eta heta
    have hreciprocal :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    rcases (Metric.tendsto_atTop.mp hreciprocal) eta heta with ⟨n0, hn0⟩
    refine ⟨n0, ?_⟩
    intro n hn
    have hnonnegative : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    have hsmall : 1 / ((n : ℝ) + 1) < eta := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonnegative] using hn0 n hn
    rw [Real.dist_eq]
    exact lt_trans (lt_of_lt_of_le (hbound n) (min_le_right _ _)) hsmall
  refine ⟨alpha, u, v, w, z, ?_, ?_, hu, hv, halpha, hbad⟩
  · intro n
    exact lt_of_lt_of_le (hbound n) (min_le_left _ _)
  · intro n
    exact hadm (alpha n) (lt_of_lt_of_le (hbound n) (min_le_left _ _))

/- The same F055 Newton limit supplies the accepted F062 reference internally. -/
private theorem failed_sequence_contradiction {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} {u v : ℕ → Profile N}
    (hadmissible : ∀ n, (nearParameters N p q (alpha n)).IsAdmissible)
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (hv : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (v n))
    (w : ∀ n, WeakRadialWitness (u n))
    (z : ∀ n, WeakRadialWitness (v n))
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hbad : ∀ n, ¬ ((w n).supportRadius = (z n).supportRadius ∧
      u n =ᵐ[lebesgue N] v n)) : False := by
  classical
  rcases TfcTf000.Pgt2NearNewtonOriginalCompactness.original_ground_newton_compactness
      hN hp hq halpha hu w with
    ⟨R, M, hR, hM, sigma, hsigma, u2, w2, _, _, _, _, _, hu2, _⟩
  rcases TfcTf000.Pgt2NearNewton.original_ground_radial_uniqueness_near_two
      hN hp hq hu2 w2 with
    ⟨delta_ref, hdelta_ref, hadm_ref, huniq_ref⟩
  have hsubsequence :
      Tendsto (fun n => alpha (sigma n)) atTop (𝓝 (2 : ℝ)) :=
    halpha.comp hsigma.tendsto_atTop
  have hlate : ∀ᶠ n in atTop, |alpha (sigma n) - 2| < delta_ref := by
    rcases (Metric.tendsto_atTop.mp hsubsequence) delta_ref hdelta_ref with
      ⟨n0, hn0⟩
    filter_upwards [eventually_ge_atTop n0] with n hn
    simpa only [Real.dist_eq] using hn0 n hn
  obtain ⟨n, hn⟩ := hlate.exists
  exact hbad (sigma n) (huniq_ref (alpha (sigma n)) hn
    (u (sigma n)) (v (sigma n)) (hu (sigma n)) (hv (sigma n))
    (w (sigma n)) (z (sigma n)))

theorem original_ground_radial_uniqueness_near_two {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ delta : ℝ, 0 < delta ∧
      (∀ alpha : ℝ, |alpha - 2| < delta →
        (nearParameters N p q alpha).IsAdmissible) ∧
      ∀ alpha : ℝ, |alpha - 2| < delta →
        ∀ (u v : Profile N)
          (hu : IsGroundState (nearParameters N p q alpha) u)
          (hv : IsGroundState (nearParameters N p q alpha) v),
          ∀ (w : WeakRadialWitness u) (z : WeakRadialWitness v),
            w.supportRadius = z.supportRadius ∧ u =ᵐ[lebesgue N] v := by
  classical
  rcases TfcTf000.Pgt2NearNewton.exists_admissible_window hN hp hq with
    ⟨epsilon, hepsilon, hadm⟩
  by_contra hfail
  rcases failed_radial_countersequence hepsilon hadm hfail with
    ⟨alpha, u, v, w, z, hinside, hadmissible, hu, hv, halpha, hbad⟩
  exact failed_sequence_contradiction hN hp hq hadmissible hu hv w z halpha hbad

theorem original_ground_translation_uniqueness_near_two {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ delta : ℝ, 0 < delta ∧
      (∀ alpha : ℝ, |alpha - 2| < delta →
        (nearParameters N p q alpha).IsAdmissible) ∧
      ∀ alpha : ℝ, |alpha - 2| < delta →
        ∀ (u v : Profile N)
          (hu : IsGroundState (nearParameters N p q alpha) u)
          (hv : IsGroundState (nearParameters N p q alpha) v),
          TranslationEquivalent u v := by
  classical
  rcases original_ground_radial_uniqueness_near_two hN hp hq with
    ⟨delta, hdelta, hadm, huniq⟩
  refine ⟨delta, hdelta, hadm, ?_⟩
  intro alpha halpha u v hu hv
  rcases TfcTf000.OriginalSymmetry.original_ground_has_translated_weakRadialWitness hu with
    ⟨uc, huc, htranslate_u, ⟨wc⟩⟩
  rcases TfcTf000.OriginalSymmetry.original_ground_has_translated_weakRadialWitness hv with
    ⟨vc, hvc, htranslate_v, ⟨zc⟩⟩
  have hcentered : uc =ᵐ[lebesgue N] vc :=
    (huniq alpha halpha uc vc huc hvc wc zc).2
  have htranslate_uvc : TranslationEquivalent u vc :=
    (TfcTf000.translationEquivalent_congr_ae
      (Filter.EventuallyEq.rfl : u =ᵐ[lebesgue N] u) hcentered).mp htranslate_u
  exact htranslate_uvc.trans htranslate_v.symm

end TfcTf000.Pgt2NearNewtonOriginalUniqueness
