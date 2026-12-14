import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.FinishAssembly
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.Rect

/- Count the marked prime pairs on a fixed logarithmic mesh.
The rectangle estimate includes the cost of stopping the long sieve triples. -/
set_option maxRecDepth 4000 in
theorem Conjectures.TwinPrimes.RedTeamSplitSwitchUpper : (by
  classical
  exact
    let split : ℕ → Prop := fun p =>
      ((Finset.range p).filter (fun a => (a^3+1) % p = (4*a) % p)).card = 3
    let C₂ : ℝ := ∏' l : Nat.Primes, if 2 < l.1 then 1 - 1 / ((l.1 : ℝ) - 1)^2 else 1
    let M : ℕ → ℝ := fun X => 2 * C₂ * (X : ℝ) / (Real.log (X : ℝ))^2
    let pairs : ℕ → Finset (ℕ × ℕ) := fun X =>
      ((Finset.range (X + 1)).product (Finset.range (X + 1))).filter fun rq =>
        let r := rq.1
        let q := rq.2
        r.Prime ∧ q.Prime ∧ r < q ∧ (r*q-2).Prime ∧
          X < 2*(r*q) ∧ r*q ≤ X ∧ X^9 ≤ r^20 ∧ r^100 ≤ X^49
    let all : ℕ → ℝ := fun X => (pairs X).card
    let marked : ℕ → ℝ := fun X => ((pairs X).filter (fun rq => rq.1 ≠ 229 ∧ split rq.1)).card
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      marked X ≤ ((91 : ℝ)/1000 + ε) * M X / 2) := by
  exact TwinSwitch.finish TwinSwitch.Sieve.rectUpper
