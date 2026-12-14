import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BALink
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.MNResult

theorem Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit : (by
  classical
  exact
    let ν : ℝ := 1663/10000
    let ρ := (1-ν)/2
    let β : ℝ := 49999/100000
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, 2 ≤ x₀ ∧ ∀ x ≥ x₀,
      let L := Real.log (x : ℝ)
      let t := fun v : ℝ => Real.log v / L
      let N := 2*x
      let S := 2 * (∏' l : ℕ, if l.Prime ∧ 2 < l then
        1 - 1 / ((l : ℝ)-1)^2 else 1) *
        ∏ l ∈ N.primeFactors.filter (fun l => 2 < l), ((l : ℝ)-1)/((l : ℝ)-2)
      let a := fun n : ℕ => if (N-n).Prime then Real.log (N-n : ℕ) / S else 0
      let y := Real.exp (Real.rpow L (1/10))
      let Y := (Finset.range (Nat.ceil y)).filter Nat.Prime
      let C₀ := ∏ l ∈ Y, (1-1/(l : ℝ))⁻¹
      let b := fun n : ℕ => if ∀ l ∈ Y, ¬ l ∣ N-n then C₀/S else 0
      let I := Finset.Ioc (x/2) x
      let count := fun (n k : ℕ) (H : ℝ → Prop) =>
        (((n.primeFactors.powersetCard k).filter
          (fun A : Finset ℕ => H (∑ l ∈ A, t l))).card : ℝ)
      let W := fun n => 1 - count n 1 (fun v => v ≤ β) +
        count n 2 (fun v => ρ < v ∧ v ≤ β) - count n 3 (fun v => v ≤ β)
      (∀ p ∈ I, p.Prime → ¬ (N-p).Prime) →
      (∑ n ∈ I.filter (fun n => ∀ l : ℕ, l ∈ n.primeFactors → ν ≤ t l), (a n-b n)*W n) /
        ((x : ℝ)/(2*L)) ≤ -1060188/(10 : ℝ)^9 + 36/(10 : ℝ)^5 + ε) := by
  exact Debit.original_of_constant MarkerConst.numeric_goal
