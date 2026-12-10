import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.NarrowStripReduction
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.HighModulus.LowModulus

open Finset

namespace Dyadic2k.RI
noncomputable section

open Goldbach.Dyadic2k.HighModulus (oddInterval weightedError lowCutoff grh_lowCutoff_saving scale)

def NarrowStripSieveCore : Prop :=
  ∃ (lower : ℕ → ℕ → ℝ) (upper₁ upper₂ : ℕ → ℕ → ℕ → ℝ) (J K : ℕ) (δ : ℝ),
    64 ≤ K ∧ 0 < δ ∧ ∀ k : ℕ, K ≤ k →
      let H : ℕ := 2 ^ k
      let T := lowLevel k
      let D := sieveLevel k
      let z₀ := cutoffLo k
      let zm := cutoffMid k
      let z₁ := cutoffHi k
      let c := coefficient z₀ zm z₁ (lower k) (upper₁ k) (upper₂ k)
      SieveWeightsSupported T D (lower k) (upper₁ k) (upper₂ k) ∧
      SieveWeightsPointwise z₀ zm z₁ (lower k) (upper₁ k) (upper₂ k) ∧
      Bilinear k J T D c ∧
      (∀ r ∈ oddInterval 0 T, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
      desiredMass k + δ * scale k ≤
        ∑ r ∈ oddModuli D, c r * ((H : ℝ) / r.totient)

theorem lowModuli_eq_of_le {T D : ℕ} (h : T ≤ D) :
    (oddModuli D).filter (fun r => r ≤ T) = oddInterval 0 T := by
  ext r
  simp only [oddModuli, oddInterval, mem_filter, mem_Icc, mem_Ioc]
  constructor
  · intro ⟨⟨⟨hr₁, _⟩, ho⟩, hrT⟩
    exact ⟨⟨hr₁, hrT⟩, ho⟩
  · intro ⟨⟨hr₁, hrT⟩, ho⟩
    exact ⟨⟨⟨hr₁, hrT.trans h⟩, ho⟩, hrT⟩

theorem analytic_core_of_sieve_core (hGRH : DirichletGRH) (h : NarrowStripSieveCore) :
    NarrowStripAnalyticCore := by
  obtain ⟨lower, upper₁, upper₂, J, K, δ, hK, hδ, hs⟩ := h
  obtain ⟨K', _, hlow⟩ := grh_lowCutoff_saving hGRH J hδ
  refine ⟨lower, upper₁, upper₂, J, max K K', hK.trans (le_max_left _ _), ?_⟩
  intro k hk
  have hk₁ := (le_max_left K K').trans hk
  have hk₂ := (le_max_right K K').trans hk
  have ⟨hsupp, hpw, hbilin, hcoeff, hmain⟩ := hs k hk₁
  refine ⟨hsupp, hpw, hbilin, ?_⟩
  have hcut := (dyadic_level_data (hK.trans hk₁)).2.2.2
  have hset := lowModuli_eq_of_le hcut
  let c := coefficient (cutoffLo k) (cutoffMid k) (cutoffHi k) (lower k) (upper₁ k) (upper₂ k)
  have hL := hlow k hk₂ c hcoeff
  have hL' : |∑ r ∈ (oddModuli (sieveLevel k)).filter (fun r => r ≤ lowLevel k),
      c r * progressionError (2 ^ k) r| ≤ δ * scale k := by
    rw [hset]
    exact hL
  have herr := neg_le_of_abs_le hL'
  change desiredMass k ≤ mainTermWithLow (2 ^ k) (lowLevel k) (sieveLevel k) c
  unfold mainTermWithLow
  change desiredMass k + δ * scale k ≤
    ∑ r ∈ oddModuli (sieveLevel k), c r * ((((2 ^ k : ℕ) : ℝ)) / r.totient) at hmain
  linarith

theorem frozen_of_sieve_core (h : NarrowStripSieveCore) : NarrowStripFrozen :=
  frozen_of_analytic_core fun hGRH => analytic_core_of_sieve_core hGRH h

end
end Dyadic2k.RI
