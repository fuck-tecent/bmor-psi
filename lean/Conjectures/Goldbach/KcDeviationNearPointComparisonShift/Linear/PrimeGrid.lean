import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Linear.FhatSup
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Linear.PrimeWindowLevels

/- Finite-grid form of the prime-window level bound.
Original goldbach-frontier authors and contributors; Apache-2.0. -/
namespace KcNpcShift

open Finset Erdos12Proof

noncomputable section

noncomputable def primeGridFourier (T : Finset ℤ) (b : ℤ → ℂ) (J j : ℕ) : ℂ :=
  finiteFourierSum T b (-(j : ℝ) / (J : ℝ))

theorem prime_grid_level_set_bound
    (J : ℕ) (hJ : 0 < J) (S : Finset ℕ) (hSJ : S ⊆ range J)
    (T : Finset ℤ) (b : ℤ → ℂ) (D N L B v : ℝ)
    (hD : roughSieveThreshold ≤ D) (hDN : D ≤ N)
    (hB : 0 ≤ B) (hv : 0 < v) (hS : S.Nonempty)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N)
    (hpositive : ∀ n ∈ T, 0 ≤ n)
    (hprime : ∀ n ∈ T, n.toNat.Prime)
    (habove : ∀ n ∈ T, D < (n : ℝ))
    (hcoeff : ∀ n ∈ T, ‖b n‖ ≤ B)
    (hlevel : ∀ j ∈ S, v ≤ ‖primeGridFourier T b J j‖) :
    v ^ 2 * S.card ≤ linearPrimeRestrictionConstant * (N + (J : ℝ)) * N *
      (B / Real.log D) ^ 2 * Real.log (2 * (S.card : ℝ)) := by
  have hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      1 / (J : ℝ) ≤ dist ((-(i : ℝ) / (J : ℝ) : ℝ) : UnitAddCircle)
        ((-(j : ℝ) / (J : ℝ) : ℝ) : UnitAddCircle) := by
    intro i hi j hj hij
    simpa only [zero_sub, neg_div] using
      rational_grid_separation hJ 0 i (hSJ hi) j (hSJ hj) hij
  have h := prime_window_level_set_bound S (fun j : ℕ => -(j : ℝ) / (J : ℝ))
    T b D N L (1 / (J : ℝ)) B v hD hDN (by positivity) hB hv hS
    hinterval hpositive hprime habove hcoeff hsep hlevel
  simpa only [one_div, inv_inv] using h

set_option maxHeartbeats 4000000 in
theorem prime_grid_log_weight_level_bound
    (J : ℕ) (hJ : 0 < J) (S : Finset ℕ) (hSJ : S ⊆ range J)
    (T : Finset ℤ) (b : ℤ → ℂ) (D N L C0 v : ℝ)
    (hD : roughSieveThreshold ≤ D) (hDN : D ≤ N)
    (hJN : (J : ℝ) ≤ 32 * N) (hC0 : 0 ≤ C0) (hv : 0 < v) (hS : S.Nonempty)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N)
    (hpositive : ∀ n ∈ T, 0 ≤ n)
    (hprime : ∀ n ∈ T, n.toNat.Prime)
    (habove : ∀ n ∈ T, D < (n : ℝ))
    (hcoeff : ∀ n ∈ T, ‖b n‖ ≤ C0 * Real.log D)
    (hlevel : ∀ j ∈ S, v ≤ ‖primeGridFourier T b J j‖) :
    v ^ 2 * S.card ≤ (33 * linearPrimeRestrictionConstant * C0 ^ 2) * N ^ 2 *
      Real.log (2 * (S.card : ℝ)) := by
  have hDpos : 0 < D := roughSieveThreshold_pos.trans_le hD
  have hNpos : 0 < N := hDpos.trans_le hDN
  have hlD : 16 ≤ Real.log D := (roughSieveThreshold_log hD).1
  have hlDp : 0 < Real.log D := by linarith
  have hlogS : 0 ≤ Real.log (2 * (S.card : ℝ)) := by
    apply Real.log_nonneg
    have hc : 1 ≤ (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
    linarith
  have hC := linearPrimeRestrictionConstant_pos
  have h := prime_grid_level_set_bound J hJ S hSJ T b D N L
    (C0 * Real.log D) v hD hDN (by positivity) hv hS
    hinterval hpositive hprime habove hcoeff hlevel
  rw [mul_div_cancel_right₀ C0 hlDp.ne'] at h
  calc
    _ ≤ linearPrimeRestrictionConstant * (N + (J : ℝ)) * N * C0 ^ 2 *
        Real.log (2 * (S.card : ℝ)) := h
    _ ≤ linearPrimeRestrictionConstant * (33 * N) * N * C0 ^ 2 *
        Real.log (2 * (S.card : ℝ)) := by
      gcongr
      linarith
    _ = _ := by ring

end
end KcNpcShift
