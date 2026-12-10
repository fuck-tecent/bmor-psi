import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.NarrowStripGRH

open Filter Finset

namespace Dyadic2k.RI
noncomputable section

open Goldbach.Dyadic2k.HighModulus (oddInterval scale)

/-- The normalized main term is the finite sum over odd moduli after dividing by
    the common scale H / log H. -/
def normalizedTotientMass (k : ℕ) (c : ℕ → ℝ) : ℝ :=
  Real.log ((2 ^ k : ℕ) : ℝ) * ∑ r ∈ oddModuli (sieveLevel k), c r / r.totient

theorem scale_mul_normalizedTotientMass {k : ℕ} (hk : 0 < k) (c : ℕ → ℝ) :
    scale k * normalizedTotientMass k c =
      ∑ r ∈ oddModuli (sieveLevel k), c r * (((2 ^ k : ℕ) : ℝ) / r.totient) := by
  have hH : (1 : ℕ) < 2 ^ k := by
    exact one_lt_pow₀ (by decide : (1 : ℕ) < 2) hk.ne'
  have hlog : 0 < Real.log ((2 ^ k : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast hH)
  unfold normalizedTotientMass Goldbach.Dyadic2k.HighModulus.scale
  rw [← mul_assoc, div_mul_cancel₀ _ hlog.ne', mul_sum]
  apply sum_congr rfl
  intro r _
  ring

def SieveWeightsEventuallyReady (lower : ℕ → ℕ → ℝ) (upper₁ upper₂ : ℕ → ℕ → ℕ → ℝ)
    (J : ℕ) : Prop :=
    ∀ᶠ k in atTop,
      let T := lowLevel k
      let D := sieveLevel k
      let z₀ := cutoffLo k
      let zm := cutoffMid k
      let z₁ := cutoffHi k
      let c := coefficient z₀ zm z₁ (lower k) (upper₁ k) (upper₂ k)
      SieveWeightsSupported T D (lower k) (upper₁ k) (upper₂ k) ∧
      SieveWeightsPointwise z₀ zm z₁ (lower k) (upper₁ k) (upper₂ k) ∧
      Bilinear k J T D c ∧
      ∀ r ∈ oddInterval 0 T, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J

/-- An eventual lower bound strictly above 1.98 leaves uniform slack for
    the GRH estimate below the low-modulus cutoff. -/
theorem sieve_core_of_normalized_lower
    (lower : ℕ → ℕ → ℝ) (upper₁ upper₂ : ℕ → ℕ → ℕ → ℝ) (J : ℕ) (m : ℝ)
    (hm : (198 / 100 : ℝ) < m)
    (hsieves : SieveWeightsEventuallyReady lower upper₁ upper₂ J)
    (hmain : ∀ᶠ k in atTop, m ≤ normalizedTotientMass k
      (coefficient (cutoffLo k) (cutoffMid k) (cutoffHi k)
        (lower k) (upper₁ k) (upper₂ k))) :
    NarrowStripSieveCore := by
  let δ : ℝ := (m - 198 / 100) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδm : (198 / 100 : ℝ) + δ ≤ m := by dsimp [δ]; linarith
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hsieves
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp hmain
  refine ⟨lower, upper₁, upper₂, J, max 64 (max K₁ K₂), δ, le_max_left _ _, hδ, ?_⟩
  intro k hk
  have hk64 := (le_max_left (64 : ℕ) (max K₁ K₂)).trans hk
  have hk₁ := (le_max_left K₁ K₂).trans ((le_max_right (64 : ℕ) _).trans hk)
  have hk₂ := (le_max_right K₁ K₂).trans ((le_max_right (64 : ℕ) _).trans hk)
  have ⟨hsupp, hpw, hbil, hcoeff⟩ := hK₁ k hk₁
  refine ⟨hsupp, hpw, hbil, hcoeff, ?_⟩
  let c := coefficient (cutoffLo k) (cutoffMid k) (cutoffHi k)
    (lower k) (upper₁ k) (upper₂ k)
  have hk0 : 0 < k := by omega
  have hH : (1 : ℕ) < 2 ^ k := by
    exact one_lt_pow₀ (by decide : (1 : ℕ) < 2) hk0.ne'
  have hscale : 0 ≤ scale k := by
    unfold Goldbach.Dyadic2k.HighModulus.scale
    exact div_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hH.le))
  change desiredMass k + δ * scale k ≤
    ∑ r ∈ oddModuli (sieveLevel k), c r * (((2 ^ k : ℕ) : ℝ) / r.totient)
  rw [← scale_mul_normalizedTotientMass hk0 c]
  unfold desiredMass
  change (198 / 100 : ℝ) * scale k + δ * scale k ≤ scale k * normalizedTotientMass k c
  rw [← add_mul]
  calc
    _ ≤ normalizedTotientMass k c * scale k := mul_le_mul_of_nonneg_right (hδm.trans (hK₂ k hk₂)) hscale
    _ = _ := mul_comm _ _

theorem sieve_core_of_normalized_limit
    (lower : ℕ → ℕ → ℝ) (upper₁ upper₂ : ℕ → ℕ → ℕ → ℝ) (J : ℕ) (limit : ℝ)
    (hlimit : (198 / 100 : ℝ) < limit)
    (hsieves : SieveWeightsEventuallyReady lower upper₁ upper₂ J)
    (hmain : Tendsto (fun k => normalizedTotientMass k
      (coefficient (cutoffLo k) (cutoffMid k) (cutoffHi k)
        (lower k) (upper₁ k) (upper₂ k))) atTop (nhds limit)) :
    NarrowStripSieveCore := by
  let m := ((198 / 100 : ℝ) + limit) / 2
  have hm : (198 / 100 : ℝ) < m := by dsimp [m]; linarith
  have hm' : m < limit := by dsimp [m]; linarith
  exact sieve_core_of_normalized_lower lower upper₁ upper₂ J m hm hsieves
    ((hmain.eventually_const_lt hm').mono (fun _ h => h.le))

end
end Dyadic2k.RI
