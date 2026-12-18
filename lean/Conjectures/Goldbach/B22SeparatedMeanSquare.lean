import Conjectures.Goldbach.B22SeparatedMeanSquare.Part4

open Finset MeasureTheory

namespace Conjectures.Goldbach

set_option maxRecDepth 2048 in
theorem B22SeparatedMeanSquare : (by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let weight := fun (r : Σ _ : ℕ, Σ _ : ℕ, ℕ) => -μ r.2.2 * Λ (r.1 / r.2.1)
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => (max r.2.1 t.2.1 : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.2.1 t.2.1 : ℝ)
    let F := fun n : ℕ =>
      ∑ r ∈ A n (B₁ n) (B₂ n), ∑ t ∈ A n (B₁ n) (B₂ n),
        if ¬ selected n r t then
          (weight r : ℂ) * (weight t : ℂ) * I n ((r.1 : ℤ) + t.1 - n)
        else 0
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ T ⊆ Finset.Icc X (2 * X),
        (∑ n ∈ T, ‖F n‖ ^ 2) ≤ C * (X : ℝ) ^ (8 / 3 : ℝ) * (1 + Real.log (X : ℝ)) ^ 111 ∧
        ∀ J : ℕ, ((T.filter fun n => (X : ℝ) / (1 + Real.log (X : ℝ)) ^ J ≤ ‖F n‖).card : ℝ) ≤
          C * (X : ℝ) ^ (2 / 3 : ℝ) * (1 + Real.log (X : ℝ)) ^ (111 + 2 * J)) := by
  obtain ⟨C, hC, he⟩ := B22SeparatedMeanSquareProof.b22Separated_deepPart_eightThirds_energy
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1 he
  refine ⟨C, hC, max 1 X₀, ?_⟩
  intro X hX T hT
  have hBound := hX₀ X ((le_max_right 1 X₀).trans hX) T hT
  refine ⟨hBound, fun J => ?_⟩
  have hX1 : 1 ≤ X := (le_max_left 1 X₀).trans hX
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (zero_lt_one.trans_le hX1)
  have hL : 0 < 1 + Real.log (X : ℝ) := by
    have hlog := Real.log_natCast_nonneg X
    positivity
  exact B22SeparatedMeanSquareProof.count_large_targets_le_of_eightThirds_energy T _ 111 J hX0 hL hBound

end Conjectures.Goldbach
