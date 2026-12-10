import Mathlib
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.AssemblyFinal

theorem Conjectures.TwinPrimes.SwitchThroughSquareRoot : (by
  classical
  exact
    let B (X : ℕ) := ((Finset.Icc 2 X).product (Finset.Icc 2 X)).filter (fun v =>
      v.1.Prime ∧ v.2.Prime ∧ v.1 < v.2 ∧ X < 2*(v.1*v.2) ∧ v.1*v.2 ≤ X ∧
      X^47 ≤ v.1^100 ∧ v.1^100 ≤ X^49)
    ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X ≥ X₀,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => Odd d ∧ Squarefree d ∧ d^2 ≤ X),
        |(((B X).filter (fun v => (v.1 * v.2) % d = 2 % d)).card : ℝ) -
          (((B X).filter (fun v => Nat.Coprime (v.1*v.2) d)).card : ℝ) / Nat.totient d|) ≤
        C*(X : ℝ)/(Real.log X)^A) := by
  dsimp only
  intro A
  obtain ⟨C, hC, X₀, hX₀, hmain⟩ := SwitchSqrt.switch_through_square_root_main A
  refine ⟨C, hC, X₀, hX₀, fun X hX => ?_⟩
  have hle := hmain X hX
  have hB : ((Finset.Icc 2 X).product (Finset.Icc 2 X)).filter (fun v =>
      v.1.Prime ∧ v.2.Prime ∧ v.1 < v.2 ∧ X < 2 * (v.1 * v.2) ∧ v.1 * v.2 ≤ X ∧
      X ^ 47 ≤ v.1 ^ 100 ∧ v.1 ^ 100 ≤ X ^ 49) = SwitchSqrt.Bset X := by
    unfold SwitchSqrt.Bset
    exact Finset.filter_congr_decidable _ _ _
  have hdom : (Finset.Icc 1 X).filter (fun d => Odd d ∧ Squarefree d ∧ d ^ 2 ≤ X) =
      (Finset.Icc 1 X).filter (fun d => Odd d ∧ Squarefree d ∧ d ^ 2 ≤ X) := by
    exact Finset.filter_congr_decidable _ _ _
  convert hle using 1
  · rw [hdom]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold SwitchSqrt.disc
    rw [hB]
