import Mathlib
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceArithmetic
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.StageComparison
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.MeshConvergence
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.MomentBounds
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceVerified

theorem Conjectures.TwinPrimes.ThreePrimeSwitchLoss : (let triple := fun (U p : ℕ) => p.Prime ∧ ∃ r s t : ℕ, r.Prime ∧ s.Prime ∧ t.Prime ∧ r < s ∧ s < t ∧ p+2 = r*s*t ∧ U^2 ≤ r^7 ∧ r*s^2 < U; let count := fun (U Y : ℕ) => (@Finset.filter ℕ (fun p => Y < p ∧ triple U p) (fun _ => Classical.propDecidable _) (Finset.range (U+1))).card; let twinC := ∏' q : ℕ, if q.Prime ∧ 2 < q then 1-1/((q:ℝ)-1)^2 else 1; ∀ ε : ℝ, 0 < ε → ∃ U₀ : ℕ, 2 ≤ U₀ ∧ ∀ U Y : ℕ, U₀ ≤ U → Y ≤ U → (count U Y : ℝ) ≤ ((3:ℝ)/20*(2*twinC)*((U-Y:ℕ):ℝ)+ε*(U:ℝ))/(Real.log (U:ℝ))^2) := by
  exact (Tri.Price.grid_of_certificates Tri.Price.price_verified Tri.uRows_momentBounds
    (C := 4000000) Tri.Price.continuous_le_stage
    (fun A _ j _ => Tri.LayerPolicy.meshLevelLimit_all A j)).finish
