import Conjectures.Tfc.Tf039.CriticalProfileStrongLimits
import Conjectures.Tfc.Tf039.TF039FullM1CaptureBridge20261016
import Conjectures.Tfc.Tf039.TF039LegitimateCenter20261016
import Conjectures.Tfc.Tf039.TF039RoughStrictEnergy20261016V2

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section



noncomputable section
open MeasureTheory Set

namespace TfcTf000.TF039RoughEnergy20261016

open CriticalAlphaZeroFullM1FinitePart20261013
open TF039RoughReconstruction20261016

theorem centered_full_M1_maximizer_ae_unique
    {N : ℕ} (hN : 1 ≤ N) {rho0 rho1 : Profile N}
    (hc0 : CriticalProfile.CenteredRadial rho0)
    (hc1 : CriticalProfile.CenteredRadial rho1)
    (h0 : FullUnitDensity rho0)
    (h1 : FullUnitDensity rho1)
    (he0 : fullFinitePart rho0 = (fullSupremum N : WithBot ℝ))
    (he1 : fullFinitePart rho1 = (fullSupremum N : WithBot ℝ)) :
    rho0 =ᵐ[lebesgue N] rho1 := by
  by_contra hne
  obtain ⟨rm, hmid, hstrict⟩ :=
    TF039RoughStrictEnergy20261016.roughCurve_strict_midpoint_fullFinitePart
      hN h0 h1 hc0 hc1 hne he0 he1
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hmidFull : FullUnitDensity (roughCurve rho0 rho1 (1 / 2)) :=
    (roughCurve_fullM1 hN h0 h1 hhalf).1
  have hupper := FullUnitDensity.fullFinitePart_le_fullSupremum hN hmidFull
  rw [hmid] at hupper
  have hreal : rm ≤ fullSupremum N := WithBot.coe_le_coe.mp hupper
  have htooBig : fullSupremum N < rm := by linarith
  exact (not_lt_of_ge hreal) htooBig


end TfcTf000.TF039RoughEnergy20261016
end
end


section



noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.TF039RoughEnergy20261016

open CriticalAlphaZeroFullM1FinitePart20261013

private theorem canonical_whole_sequence_of_unique_fullM1
    {N : ℕ} (hN : 1 ≤ N) {rhoStar : Profile N}
    (hUnique : ∀ rho : Profile N,
      CriticalProfile.CenteredRadial rho →
      FullUnitDensity rho →
      fullFinitePart rho = (fullSupremum N : WithBot ℝ) →
      rho =ᵐ[lebesgue N] rhoStar)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (hadom : ∀ n, 0 < alpha n ∧ alpha n < (N : ℝ))
    (ha : Filter.Tendsto alpha Filter.atTop (nhds (0 : ℝ)))
    (hu : ∀ n, IsGroundState
      (AlphaZero.zeroParameters N 2 4 (alpha n)) (u n)) :
    Filter.Tendsto (fun n => localLq 1
      (CriticalProfile.centeredNormalizedDensity N 2 (alpha n) (u n) - rhoStar))
      Filter.atTop (nhds (0 : ℝ)) ∧
    Filter.Tendsto (fun n => eLpNorm
      (CriticalProfile.centeredNormalizedDensity N 2 (alpha n) (u n) - rhoStar)
      2 (lebesgue N)) Filter.atTop (nhds (0 : ℝ≥0∞)) ∧
    Filter.Tendsto (fun n => eLpNorm
      (CriticalProfile.centeredNormalizedRoot N 2 (alpha n) (u n) -
        CriticalProfile.densityRoot 2 rhoStar)
      2 (lebesgue N)) Filter.atTop (nhds (0 : ℝ≥0∞)) ∧
    Filter.Tendsto (fun n => eLpNorm
      (CriticalProfile.centeredNormalizedRoot N 2 (alpha n) (u n) -
        CriticalProfile.densityRoot 2 rhoStar)
      4 (lebesgue N)) Filter.atTop (nhds (0 : ℝ≥0∞)) := by
  let D1 : ℕ → ℝ := fun n => localLq 1
    (CriticalProfile.centeredNormalizedDensity N 2 (alpha n) (u n) - rhoStar)
  let D2 : ℕ → ENNReal := fun n => eLpNorm
    (CriticalProfile.centeredNormalizedDensity N 2 (alpha n) (u n) - rhoStar)
    2 (lebesgue N)
  let R2 : ℕ → ENNReal := fun n => eLpNorm
    (CriticalProfile.centeredNormalizedRoot N 2 (alpha n) (u n) -
      CriticalProfile.densityRoot 2 rhoStar) 2 (lebesgue N)
  let R4 : ℕ → ENNReal := fun n => eLpNorm
    (CriticalProfile.centeredNormalizedRoot N 2 (alpha n) (u n) -
      CriticalProfile.densityRoot 2 rhoStar) 4 (lebesgue N)
  have hSub : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∃ ms : ℕ → ℕ,
        Tendsto (fun n => D1 (ns (ms n))) atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun n => D2 (ns (ms n))) atTop (𝓝 (0 : ENNReal)) ∧
        Tendsto (fun n => R2 (ns (ms n))) atTop (𝓝 (0 : ENNReal)) ∧
        Tendsto (fun n => R4 (ns (ms n))) atTop (𝓝 (0 : ENNReal)) := by
    intro ns hns
    have hdomSub (n : ℕ) :
        0 < alpha (ns n) ∧
          alpha (ns n) < min (N : ℝ) ((N : ℝ) * ((2 : ℝ) - 1)) := by
      simpa only [show (N : ℝ) * ((2 : ℝ) - 1) = N by ring, min_self] using
        hadom (ns n)
    have hlimSub : Tendsto (fun n => alpha (ns n)) atTop (𝓝 (0 : ℝ)) :=
      ha.comp hns
    have huSub (n : ℕ) : IsGroundState
        (AlphaZero.zeroParameters N 2 (2 * (2 : ℝ)) (alpha (ns n)))
        (u (ns n)) := by
      have hq : (2 : ℝ) * 2 = 4 := by norm_num
      rw [hq]
      exact hu (ns n)
    obtain ⟨ms, _hms, rho, hradial, hmax, hD1, hD2, hR2, hR4,
      _hnonball⟩ :=
      CriticalProfile.every_original_ground_sequence_critical_profile hN
        (p := (2 : ℝ)) (by norm_num) hdomSub hlimSub huSub
    have hmaxOne : CriticalProfile.IsGlobalMaximizer N 1 rho := by
      simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using hmax
    have hfull := (TF039FullM1CaptureBridge20261016.isGlobalMaximizer_iff_fullM1
      hN).1 hmaxOne
    have hEq : rho =ᵐ[lebesgue N] rhoStar :=
      hUnique rho hradial hfull.1 hfull.2
    have hRootEq : CriticalProfile.densityRoot 2 rho =ᵐ[lebesgue N]
        CriticalProfile.densityRoot 2 rhoStar := by
      filter_upwards [hEq] with x hx
      change |rho x| ^ (1 / 2 : ℝ) = |rhoStar x| ^ (1 / 2 : ℝ)
      rw [hx]
    have hDensityLocal (n : ℕ) :
        localLq 1
            (CriticalProfile.centeredNormalizedDensity N 2
              (alpha (ns (ms n))) (u (ns (ms n))) - rho) =
          localLq 1
            (CriticalProfile.centeredNormalizedDensity N 2
              (alpha (ns (ms n))) (u (ns (ms n))) - rhoStar) := by
      apply localLq_congr_ae
      filter_upwards [hEq] with x hx
      change CriticalProfile.centeredNormalizedDensity N 2
          (alpha (ns (ms n))) (u (ns (ms n))) x - rho x =
        CriticalProfile.centeredNormalizedDensity N 2
          (alpha (ns (ms n))) (u (ns (ms n))) x - rhoStar x
      rw [hx]
    have hDensityNorm (n : ℕ) : ∀ p : ENNReal,
        eLpNorm
            (CriticalProfile.centeredNormalizedDensity N 2
              (alpha (ns (ms n))) (u (ns (ms n))) - rho)
            p (lebesgue N) =
          eLpNorm
            (CriticalProfile.centeredNormalizedDensity N 2
              (alpha (ns (ms n))) (u (ns (ms n))) - rhoStar)
            p (lebesgue N) := by
      intro p
      apply eLpNorm_congr_ae
      filter_upwards [hEq] with x hx
      change CriticalProfile.centeredNormalizedDensity N 2
          (alpha (ns (ms n))) (u (ns (ms n))) x - rho x =
        CriticalProfile.centeredNormalizedDensity N 2
          (alpha (ns (ms n))) (u (ns (ms n))) x - rhoStar x
      rw [hx]
    have hRootNorm (n : ℕ) : ∀ p : ENNReal,
        eLpNorm
            (CriticalProfile.centeredNormalizedRoot N 2
              (alpha (ns (ms n))) (u (ns (ms n))) -
                CriticalProfile.densityRoot 2 rho)
            p (lebesgue N) =
          eLpNorm
            (CriticalProfile.centeredNormalizedRoot N 2
              (alpha (ns (ms n))) (u (ns (ms n))) -
                CriticalProfile.densityRoot 2 rhoStar)
            p (lebesgue N) := by
      intro p
      apply eLpNorm_congr_ae
      filter_upwards [hRootEq] with x hx
      change CriticalProfile.centeredNormalizedRoot N 2
          (alpha (ns (ms n))) (u (ns (ms n))) x -
            CriticalProfile.densityRoot 2 rho x =
        CriticalProfile.centeredNormalizedRoot N 2
          (alpha (ns (ms n))) (u (ns (ms n))) x -
            CriticalProfile.densityRoot 2 rhoStar x
      rw [hx]
    simp only [show (2 : ℝ) / 2 = 1 by norm_num,
      show (2 : ℝ) * 2 = 4 by norm_num, ENNReal.ofReal_ofNat] at hD1 hR4
    refine ⟨ms,
      hD1.congr' (Eventually.of_forall hDensityLocal),
      hD2.congr' (Eventually.of_forall (fun n => hDensityNorm n 2)),
      hR2.congr' (Eventually.of_forall (fun n => hRootNorm n 2)),
      hR4.congr' (Eventually.of_forall (fun n => hRootNorm n 4))⟩
  exact ⟨Filter.tendsto_of_subseq_tendsto (fun ns hns => by
      obtain ⟨ms, h1, h2, h3, h4⟩ := hSub ns hns
      exact ⟨ms, h1⟩),
    Filter.tendsto_of_subseq_tendsto (fun ns hns => by
      obtain ⟨ms, h1, h2, h3, h4⟩ := hSub ns hns
      exact ⟨ms, h2⟩),
    Filter.tendsto_of_subseq_tendsto (fun ns hns => by
      obtain ⟨ms, h1, h2, h3, h4⟩ := hSub ns hns
      exact ⟨ms, h3⟩),
    Filter.tendsto_of_subseq_tendsto (fun ns hns => by
      obtain ⟨ms, h1, h2, h3, h4⟩ := hSub ns hns
      exact ⟨ms, h4⟩)⟩

theorem original_all_choice_whole_sequence
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ rhoStar : Profile N,
      CriticalProfile.CenteredRadial rhoStar ∧
      FullUnitDensity rhoStar ∧
      fullFinitePart rhoStar = (fullSupremum N : WithBot ℝ) ∧
      (∀ rho : Profile N,
        CriticalProfile.CenteredRadial rho →
        FullUnitDensity rho →
        fullFinitePart rho = (fullSupremum N : WithBot ℝ) →
        rho =ᵐ[lebesgue N] rhoStar) ∧
      ∀ (alpha : ℕ → ℝ) (u : ℕ → Profile N) (a : ℕ → Space N),
        (∀ n, 0 < alpha n ∧ alpha n < (N : ℝ)) →
        Filter.Tendsto alpha Filter.atTop (nhds (0 : ℝ)) →
        (∀ n, IsGroundState
          (AlphaZero.zeroParameters N 2 4 (alpha n)) (u n)) →
        (∀ n, Nonempty (RadialBoundary.WeakRadialWitness
          (TfcTf000.translate (-(a n)) (u n)))) →
        Filter.Tendsto (fun n => localLq 1
          (TF039LegitimateCenter20261016.centeredOriginalDensity
            (alpha n) (u n) (a n) - rhoStar))
          Filter.atTop (nhds (0 : ℝ)) ∧
        Filter.Tendsto (fun n => eLpNorm
          (TF039LegitimateCenter20261016.centeredOriginalDensity
            (alpha n) (u n) (a n) - rhoStar)
          2 (lebesgue N)) Filter.atTop (nhds (0 : ℝ≥0∞)) ∧
        Filter.Tendsto (fun n => eLpNorm
          (TF039LegitimateCenter20261016.centeredOriginalRoot
            (alpha n) (u n) (a n) - CriticalProfile.densityRoot 2 rhoStar)
          2 (lebesgue N)) Filter.atTop (nhds (0 : ℝ≥0∞)) ∧
        Filter.Tendsto (fun n => eLpNorm
          (TF039LegitimateCenter20261016.centeredOriginalRoot
            (alpha n) (u n) (a n) - CriticalProfile.densityRoot 2 rhoStar)
          4 (lebesgue N)) Filter.atTop (nhds (0 : ℝ≥0∞)) := by
  obtain ⟨rhoStar, hcStar, hfullStar, hvalueStar⟩ :=
    TF039FullM1CaptureBridge20261016.full_M1_supremum_attained hN
  have hUnique : ∀ rho : Profile N,
      CriticalProfile.CenteredRadial rho →
      FullUnitDensity rho →
      fullFinitePart rho = (fullSupremum N : WithBot ℝ) →
      rho =ᵐ[lebesgue N] rhoStar := by
    intro rho hc hfull hvalue
    exact centered_full_M1_maximizer_ae_unique hN hc hcStar hfull hfullStar
      hvalue hvalueStar
  refine ⟨rhoStar, hcStar, hfullStar, hvalueStar, hUnique, ?_⟩
  intro alpha u a hadom ha hu hcenters
  obtain ⟨hCanonicalD1, hCanonicalD2, hCanonicalR2, hCanonicalR4⟩ :=
    canonical_whole_sequence_of_unique_fullM1 hN hUnique hadom ha hu
  have hDensityAE (n : ℕ) :
      CriticalProfile.centeredNormalizedDensity N 2 (alpha n) (u n) =ᵐ[lebesgue N]
        TF039LegitimateCenter20261016.centeredOriginalDensity
          (alpha n) (u n) (a n) := by
    classical
    exact (TF039LegitimateCenter20261016.centeredOriginalDensity_eq_canonical
      (hu n) (Classical.choice (hcenters n))).symm
  have hRootAE (n : ℕ) :
      CriticalProfile.centeredNormalizedRoot N 2 (alpha n) (u n) =ᵐ[lebesgue N]
        TF039LegitimateCenter20261016.centeredOriginalRoot
          (alpha n) (u n) (a n) := by
    classical
    exact (TF039LegitimateCenter20261016.centeredOriginalRoot_eq_canonical
      (hu n) (Classical.choice (hcenters n))).symm
  have hDensityErrorAE (n : ℕ) :
      (CriticalProfile.centeredNormalizedDensity N 2 (alpha n) (u n) - rhoStar) =ᵐ[lebesgue N]
        (TF039LegitimateCenter20261016.centeredOriginalDensity
          (alpha n) (u n) (a n) - rhoStar) := by
    filter_upwards [hDensityAE n] with x hx
    change CriticalProfile.centeredNormalizedDensity N 2 (alpha n) (u n) x - rhoStar x =
      TF039LegitimateCenter20261016.centeredOriginalDensity
        (alpha n) (u n) (a n) x - rhoStar x
    rw [hx]
  have hRootErrorAE (n : ℕ) :
      (CriticalProfile.centeredNormalizedRoot N 2 (alpha n) (u n) -
        CriticalProfile.densityRoot 2 rhoStar) =ᵐ[lebesgue N]
        (TF039LegitimateCenter20261016.centeredOriginalRoot
          (alpha n) (u n) (a n) - CriticalProfile.densityRoot 2 rhoStar) := by
    filter_upwards [hRootAE n] with x hx
    change CriticalProfile.centeredNormalizedRoot N 2 (alpha n) (u n) x -
      CriticalProfile.densityRoot 2 rhoStar x =
      TF039LegitimateCenter20261016.centeredOriginalRoot
        (alpha n) (u n) (a n) x - CriticalProfile.densityRoot 2 rhoStar x
    rw [hx]
  exact ⟨
    hCanonicalD1.congr' (Filter.Eventually.of_forall fun n =>
      localLq_congr_ae (hDensityErrorAE n) 1),
    hCanonicalD2.congr' (Filter.Eventually.of_forall fun n =>
      eLpNorm_congr_ae (hDensityErrorAE n)),
    hCanonicalR2.congr' (Filter.Eventually.of_forall fun n =>
      eLpNorm_congr_ae (hRootErrorAE n)),
    hCanonicalR4.congr' (Filter.Eventually.of_forall fun n =>
      eLpNorm_congr_ae (hRootErrorAE n))⟩

end TfcTf000.TF039RoughEnergy20261016

end
end
