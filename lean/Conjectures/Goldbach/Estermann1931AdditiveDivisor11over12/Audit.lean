import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.Bounds

open Estermann
namespace Estermann

def RemainderBound : Prop := ∀ f : ℕ, 1 ≤ f → ∀ ε : ℝ, 0 < ε →
  ∃ A : ℝ, 0 < A ∧ ∀ M : ℕ, 2 ≤ M →
    |correlation f M - model f M| ≤ A * (M : ℝ)^(11/12+ε:ℝ)
def MainBound : Prop := ∀ f : ℕ, 1 ≤ f → ∀ ε : ℝ, 0 < ε →
  ∃ b c B : ℝ, 0 < B ∧ ∀ M : ℕ, 2 ≤ M →
    |model f M - poly f b c M| ≤ B * (M : ℝ)^(11/12+ε:ℝ)

theorem frozen_of_parts (hr : RemainderBound) (hm : MainBound) : (letI := Classical.propDecidable;
∀ (f : ℕ) (ε : ℝ), 1 ≤ f → 0 < ε →
  ∃ (a₂ a₁ a₀ C : ℝ),
    a₂ = (6 / (Real.pi ^ 2)) * (∑ d ∈ Nat.divisors f, (1 : ℝ) / (d : ℝ)) ∧
    0 < C ∧
    ∀ (M : ℕ), 2 ≤ M →
      |(∑ n ∈ Finset.Icc 1 M,
          ((Nat.divisors n).card : ℝ) * ((Nat.divisors (n + f)).card : ℝ)) -
        (M : ℝ) * (a₂ * (Real.log (M : ℝ)) ^ 2 + a₁ * Real.log (M : ℝ) + a₀)| ≤
        C * ((M : ℝ) ^ (((11 : ℝ) / 12) + ε))) := by
  intro f ε hf hε
  obtain ⟨A,hA,hR⟩ := hr f hf ε hε
  obtain ⟨b,c,B,hB,hM⟩ := hm f hf ε hε
  obtain ⟨C,hC,h⟩ := combine f ε b c A B hA hB hR hM
  exact ⟨lead f,b,c,C,rfl,hC,h⟩

theorem frozen_large_epsilon : (letI := Classical.propDecidable;
∀ (f : ℕ) (ε : ℝ), 1 ≤ f → (1 : ℝ)/12 < ε →
  ∃ (a₂ a₁ a₀ C : ℝ),
    a₂ = (6 / (Real.pi ^ 2)) * (∑ d ∈ Nat.divisors f, (1 : ℝ) / (d : ℝ)) ∧
    0 < C ∧
    ∀ (M : ℕ), 2 ≤ M →
      |(∑ n ∈ Finset.Icc 1 M,
          ((Nat.divisors n).card : ℝ) * ((Nat.divisors (n + f)).card : ℝ)) -
        (M : ℝ) * (a₂ * (Real.log (M : ℝ)) ^ 2 + a₁ * Real.log (M : ℝ) + a₀)| ≤
        C * ((M : ℝ) ^ (((11 : ℝ) / 12) + ε))) := by
  intro f ε _ hε
  obtain ⟨C,hC,h⟩ := weak f ε hε
  exact ⟨lead f,0,0,C,rfl,hC,h⟩

end Estermann
