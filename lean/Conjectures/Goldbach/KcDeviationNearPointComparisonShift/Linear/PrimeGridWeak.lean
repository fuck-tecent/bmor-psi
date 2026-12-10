import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Linear.GridWeakLog
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Linear.ConcretePrimeGrid

/- Weak finite-grid bounds for genuine prime windows, with their left endpoint retained.
Original goldbach-frontier authors and contributors; Apache-2.0. -/
namespace KcNpcShift

open Finset Erdos12Proof

noncomputable section

theorem prime_grid_scale_weak_bound
    (J : ℕ) (hJ : 0 < J) (T : Finset ℤ) (b : ℤ → ℂ) (N L B0 δ : ℝ)
    (hN : 1 ≤ N) (hD : roughSieveThreshold ≤ linearPrimeCut N)
    (hJN : (J : ℝ) ≤ 32 * N) (hB0 : 0 ≤ B0) (hδ : 0 < δ)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N)
    (hpositive : ∀ n ∈ T, 0 ≤ n) (hprime : ∀ n ∈ T, n.toNat.Prime)
    (habove : ∀ n ∈ T, linearPrimeCut N < (n : ℝ))
    (hcoeff : ∀ n ∈ T, ‖b n‖ ≤ B0 * Real.log N) :
    GridWeak (range J) (fun j => ‖primeGridFourier T b J j‖)
      (quadraticLogWeakConstant (33 * linearPrimeRestrictionConstant * (16 * B0) ^ 2) δ * N)
      (1 / 2 - 2 * δ) := by
  apply gridWeak_of_quadratic_log_level (range J) (fun j => ‖primeGridFourier T b J j‖)
    (33 * linearPrimeRestrictionConstant * (16 * B0) ^ 2) N δ
    (fun _ _ => norm_nonneg _)
    (by have h := linearPrimeRestrictionConstant_pos; positivity) (zero_le_one.trans hN) hδ
  intro E hE hne v hv hvalues
  exact prime_grid_scale_level_bound J hJ E hE T b N L B0 v hN hD hJN hB0 hv hne
    hinterval hpositive hprime habove hcoeff hvalues

theorem prime_grid_weak_bound_with_small_error
    (J : ℕ) (hJ : 0 < J) (T : Finset ℤ) (b : ℤ → ℂ) (N L B0 δ : ℝ)
    (hN : 1 ≤ N) (hD : roughSieveThreshold ≤ linearPrimeCut N)
    (hJN : (J : ℝ) ≤ 32 * N) (hB0 : 0 ≤ B0) (hδ : 0 < δ)
    (herror : smallPrimeError N B0 ≤ Real.sqrt N)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N)
    (hpositive : ∀ n ∈ T, 0 ≤ n) (hprime : ∀ n ∈ T, n.toNat.Prime)
    (hcoeff : ∀ n ∈ T, ‖b n‖ ≤ B0 * Real.log N) :
    GridWeak (range J) (fun j => ‖primeGridFourier T b J j‖)
      ((quadraticLogWeakConstant (33 * linearPrimeRestrictionConstant * (16 * B0) ^ 2) δ +
        Real.sqrt 32) * N) (1 / 2 - 2 * δ) := by
  apply gridWeak_of_quadratic_log_level_with_error (range J)
    (fun j => ‖primeGridFourier T b J j‖)
    (33 * linearPrimeRestrictionConstant * (16 * B0) ^ 2) N δ (smallPrimeError N B0)
    (by have h := linearPrimeRestrictionConstant_pos; positivity) (zero_le_one.trans hN) hδ
    (by simpa only [card_range] using hJN) herror
  intro E hE hne v hv hvalues
  exact prime_grid_level_bound_with_small_error J hJ E hE T b N L B0 v hN hD hJN hB0
    hv hne hinterval hpositive hprime hcoeff hvalues

theorem prime_grid_weak_bound_eventually (B0 δ : ℝ) (hB0 : 0 ≤ B0) (hδ : 0 < δ) :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N →
      ∀ J : ℕ, 0 < J → (J : ℝ) ≤ 32 * N →
      ∀ (T : Finset ℤ) (b : ℤ → ℂ) (L : ℝ),
      (∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N) →
      (∀ n ∈ T, 0 ≤ n) → (∀ n ∈ T, n.toNat.Prime) →
      (∀ n ∈ T, ‖b n‖ ≤ B0 * Real.log N) →
      GridWeak (range J) (fun j => ‖primeGridFourier T b J j‖)
        ((quadraticLogWeakConstant (33 * linearPrimeRestrictionConstant * (16 * B0) ^ 2) δ +
          Real.sqrt 32) * N) (1 / 2 - 2 * δ) := by
  obtain ⟨N0, hN0, hlarge⟩ := linear_prime_scale_eventually B0 hB0
  refine ⟨N0, hN0, ?_⟩
  intro N hN J hJ hJN T b L hinterval hpositive hprime hcoeff
  have hN1 : 1 ≤ N := hN0.trans hN
  have hscale := hlarge N hN
  exact prime_grid_weak_bound_with_small_error J hJ T b N L B0 δ hN1 hscale.1 hJN hB0 hδ
    hscale.2.2 hinterval hpositive hprime hcoeff

end
end KcNpcShift
