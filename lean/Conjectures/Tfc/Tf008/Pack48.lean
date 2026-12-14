import Conjectures.Tfc.Tf000.OriginalSymmetry
import Conjectures.Tfc.Tf008.Pack47

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Original near-Newton uniqueness at fixed coefficients

F043 / TF008, corrected statement02. The conditional all-ground capture
consumer is combined with original centering and translation algebra.
The Newton-anchor-or-empty-window case split is a theorem from actual
arbitrary-ground limit construction, never an existence assumption.
One parameter-only two-sided window precedes every actual original pair.
No amplitude, spatial dilation or arbitrary stationary solution is used.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.NearNewtonUniqueness
open TfcTf000.NearNewtonParameters TfcTf000.NearNewtonSpace TfcTf000.RadialBoundary

private theorem newton_ground_exists_or_nearby_ground_empty {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1+2/(N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2*(N : ℝ)*p/((N : ℝ)+2) < q) :
    (∃ v : Profile N, IsGroundState (nearParameters N p q 2) v ∧
      Nonempty (WeakRadialWitness v)) ∨
    (∃ epsilon > 0, ∀ alpha : ℝ, |alpha-2| < epsilon →
      ∀ u : Profile N, ¬ IsGroundState (nearParameters N p q alpha) u) := by
  classical
  by_cases hex : ∃ v : Profile N, IsGroundState (nearParameters N p q 2) v ∧
      Nonempty (WeakRadialWitness v)
  · exact Or.inl hex
  · right
    by_contra hnear
    push_neg at hnear
    have hcounter : ∀ n : ℕ, ∃ alpha : ℝ,
        |alpha-2| < ((1 : ℝ)/2)^n ∧ ∃ u : Profile N,
          IsGroundState (nearParameters N p q alpha) u := by
      intro n
      exact hnear (((1 : ℝ)/2)^n) (pow_pos (by norm_num) n)
    choose alpha hdist u hu using hcounter
    have hdelta : Tendsto (fun n : ℕ => ((1 : ℝ)/2)^n) atTop (𝓝 (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simpa only [Real.norm_eq_abs] using
        squeeze_zero' (Eventually.of_forall fun n => abs_nonneg (alpha n-2))
          (Eventually.of_forall fun n => (hdist n).le) hdelta
    have hcenter : ∀ n : ℕ, ∃ v : Profile N,
        IsGroundState (nearParameters N p q (alpha n)) v ∧ Nonempty (WeakRadialWitness v) := by
      intro n
      obtain ⟨v, hv, htrans, hw⟩ := OriginalSymmetry.original_ground_has_translated_weakRadialWitness (hu n)
      exact ⟨v, hv, hw⟩
    choose v hv hw using hcenter
    let w : ∀ n, WeakRadialWitness (v n) := fun n => Classical.choice (hw n)
    obtain ⟨sigma, hsigma, v0, w0, hv0, hweighted⟩ :=
      NearNewtonLimitGround.original_ground_newton_limit_subsequence
        hN hpLower hpUpper hq halpha hv w
    exact hex ⟨v0, hv0, ⟨w0⟩⟩

/-- Literal corrected TF008: a single parameter-only two-sided window,
all original full-real own-P ground pairs, and actual translation equivalence.
The centered radial corollary retains equality at the original fixed scale. -/
theorem near_newton_groundStateUniqueness {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1+2/(N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2*(N : ℝ)*p/((N : ℝ)+2) < q) :
    ∃ epsilon > 0, ∀ alpha : ℝ, |alpha-2| < epsilon →
      (nearParameters N p q alpha).IsAdmissible ∧
      GroundStateUniqueness (nearParameters N p q alpha) ∧
      RadialGroundStateUniqueness (nearParameters N p q alpha) := by
  classical
  rcases newton_ground_exists_or_nearby_ground_empty hN hpLower hpUpper hq with
    ⟨v, hv, hwv⟩ | ⟨epsilonEmpty, hepsilonEmpty, hempty⟩
  · obtain ⟨wv⟩ := hwv
    obtain ⟨epsilon, hepsilon, hnear⟩ :=
      NearNewtonCapture.ground_newton_nearby_weakRadial_uniqueness hN hpLower hpUpper hq hv wv
    refine ⟨epsilon, hepsilon, ?_⟩
    intro alpha halpha
    obtain ⟨hpalpha, huniq⟩ := hnear alpha halpha
    refine ⟨hpalpha, ?_, ?_⟩
    · intro u1 u2 hu1 hu2
      obtain ⟨v1, hv1, htrans1, hw1⟩ := OriginalSymmetry.original_ground_has_translated_weakRadialWitness hu1
      obtain ⟨v2, hv2, htrans2, hw2⟩ := OriginalSymmetry.original_ground_has_translated_weakRadialWitness hu2
      obtain ⟨w1⟩ := hw1
      obtain ⟨w2⟩ := hw2
      have hae : v1 =ᵐ[lebesgue N] v2 := huniq v1 v2 hv1 hv2 w1 w2
      have htrans : TranslationEquivalent v1 v2 := by
        refine ⟨(0 : Space (nearParameters N p q alpha).N), ?_⟩
        rw [translate_zero]
        exact hae
      exact htrans1.trans (htrans.trans htrans2.symm)
    · intro u1 u2 hu1 hu2 hr1 hr2
      obtain ⟨w1⟩ := exists_weakRadialWitness_of_radialNonincreasingAtOrigin hr1 hu1.isSolution.2.1
      obtain ⟨w2⟩ := exists_weakRadialWitness_of_radialNonincreasingAtOrigin hr2 hu2.isSolution.2.1
      exact huniq u1 u2 hu1 hu2 w1 w2
  · obtain ⟨epsilonAd, hepsilonAd, had⟩ := exists_admissible_window hN hpLower hq
    let epsilon : ℝ := min epsilonEmpty epsilonAd
    refine ⟨epsilon, lt_min hepsilonEmpty hepsilonAd, ?_⟩
    intro alpha halpha
    have haEmpty : |alpha-2| < epsilonEmpty := halpha.trans_le (min_le_left _ _)
    have haAd : |alpha-2| < epsilonAd := halpha.trans_le (min_le_right _ _)
    refine ⟨had alpha haAd, ?_, ?_⟩
    · intro u1 u2 hu1 hu2
      exact (hempty alpha haEmpty u1 hu1).elim
    · intro u1 u2 hu1 hu2 hr1 hr2
      exact (hempty alpha haEmpty u1 hu1).elim

end TfcTf000.NearNewtonUniqueness
end S01
