import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ClosePair

/-!
# Integer range checks for dyadic ordinates

Transfer range tests on natural numerators directly to the two-sample enclosure.
-/

namespace CesOsc

open Fixed ZetaApprox

theorem close_pair_height_bounds {k m : ℕ}
    (hm : 11 * S k ≤ m) (hm' : m ≤ 1599 * S k) :
    11 ≤ (m : ℝ) / S k ∧ (m : ℝ) / S k ≤ 1599 := by
  rw [le_div_iff₀ (cast_S_pos k), div_le_iff₀ (cast_S_pos k)]
  exact ⟨by exact_mod_cast hm, by exact_mod_cast hm'⟩

theorem lowHeight_bounds_nat {k m : ℕ} (hk : 512 ≤ k)
    (hm : 11 * S k ≤ m) (hm' : m ≤ 1599 * S k) :
    11 * S 512 ≤ lowHeight k m ∧ lowHeight k m ≤ 1600 * S 512 := by
  obtain ⟨hu, hu'⟩ := close_pair_height_bounds hm hm'
  obtain ⟨hv, hv'⟩ := lowHeight_bounds hk hu hu'
  rw [le_div_iff₀ (cast_S_pos 512)] at hv
  rw [div_le_iff₀ (cast_S_pos 512)] at hv'
  exact ⟨by exact_mod_cast hv, by exact_mod_cast hv'⟩

theorem close_pair_nat (hRH : RiemannHypothesis) {k m : ℕ} (hk : 512 ≤ k)
    (hm : 11 * S k ≤ m) (hm' : m ≤ 1599 * S k)
    (hs : ‖eta (rho ((m : ℝ) / S k))‖ ≤ (2 : ℝ)^320 / S k)
    (hl : 1 / (2 : ℝ)^65 ≤ ‖eta (rho ((lowHeight k m : ℝ) / S 512))‖) :
    ∃ w : ℝ, |w - (m : ℝ) / S k| ≤ (2 : ℝ)^344 / S k ∧ riemannZeta (rho w) = 0 := by
  obtain ⟨hu, hu'⟩ := close_pair_height_bounds hm hm'
  exact close_pair hRH hk hu hu' hs hl

end CesOsc
