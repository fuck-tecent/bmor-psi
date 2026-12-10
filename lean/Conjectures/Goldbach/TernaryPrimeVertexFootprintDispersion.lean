import Main
import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.BoxControl
import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.ResultFromBoxV1

open scoped BigOperators

theorem Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion : (
by
  classical
  exact
    let W : ℕ → ℕ → Finset ℕ := fun X S =>
      (Finset.Ioc X (2*X)).filter (fun a => X < S-a ∧ S-a ≤ 2*X)
    let R : ℕ → ℕ → ℝ := fun X S =>
      ∑ a ∈ (W X S).filter (fun a => a.Prime ∧ (S-a).Prime),
        Real.log (a : ℝ) * Real.log ((S-a : ℕ) : ℝ)
    let K : ℕ → ℕ → ℝ := fun X S =>
      2 * ((W X S).card : ℝ) *
        ∏ l ∈ (Finset.Icc 3 (4*X)).filter Nat.Prime,
          (1 - 1/((l : ℝ)-1)^2) *
            (if l ∣ S then 1 + 1/((l : ℝ)-2) else 1)
    ∃ d X₀ : ℕ, 2 ≤ d ∧ 16 ≤ X₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ X H M : ℕ, X₀ ≤ X → H^30 ≤ X → X < (H+1)^30 →
        5*X + 4*H ≤ 2*M → 2*M ≤ 7*X → Odd M →
        (∑ p ∈ (Finset.Ioc H (2*H)).filter (fun p => Odd p ∧ p.Prime),
          Real.log (p : ℝ) * (R X (M-p) - K X (M-p))^2)^d ≤
            C*(H : ℝ)^d*(X : ℝ)^(2*d-1)
) := by
  classical
  change TernaryFootprint.Result
  exact TernaryFootprint.result_of_box_control TernaryFootprint.box_control
