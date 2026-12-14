import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Basis
import Mathlib.Tactic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.ZMod.Basic

namespace OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1
open Finset Filter Real
open scoped Classical

def H1 : Prop := ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ c : ℝ, 0 < c → ∀ᶠ x : ℕ in Filter.atTop,
  let X : ℝ := x
  let U := Real.log (Real.log X)
  let y := c * X * Real.log X * Real.log U / U
  let P := (Finset.Ioc (x / 2) x).filter Nat.Prime
  let V := (Finset.Ioc x ⌊y⌋₊).filter Nat.Prime
  let T := Finset.Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)
  ∃ (H : Finset ℕ) (μ : ℕ → ℤ → ℝ) (u : ℝ),
    H.Nonempty ∧ (H.card : ℝ) ≤ (Real.log X) ^ (1 / 5 : ℝ) ∧
    (∀ h ∈ H, (h : ℝ) ≤ √(Real.log X)) ∧
    c₁ * U ≤ u ∧ u ≤ c₂ * U ∧
    (∀ p ∈ P, (∀ n : ℤ, 0 ≤ μ p n) ∧ (∀ n : ℤ, n ∉ T → μ p n = 0) ∧
      (∑ n ∈ T, μ p n) = 1 ∧ (∀ n : ℤ, μ p n ≤ X ^ (-2 / 3 : ℝ))) ∧
    (∀ q ∈ V, |(∑ p ∈ P, ∑ h ∈ H, μ p ((q : ℤ) - (h : ℤ) * p)) - u * X / (2 * y)| ≤
      (1 / U ^ 3) * (u * X / (2 * y)))

def H2 : Prop := ∀ c : ℝ, 0 < c → ∀ᶠ x : ℕ in Filter.atTop,
  let X : ℝ := x
  let U := Real.log (Real.log X)
  let y := c * X * Real.log X * Real.log U / U
  let z := X ^ (Real.log U / (4 * U))
  let P := (Finset.Ioc (x / 2) x).filter Nat.Prime
  let S := (Finset.range (⌊z⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ∉ P ∧ Real.log X ^ 20 < p)
  let V := (Finset.Ioc x ⌊y⌋₊).filter Nat.Prime
  let σ := ∏ p ∈ S, (1 - 1 / (p : ℝ))
  40 * U ^ 2 / (Real.log X * Real.log U) ≤ σ ∧
  σ ≤ 120 * U ^ 2 / (Real.log X * Real.log U) ∧
  (V.card : ℝ) * σ ≤ 400 * c * X * U / Real.log X


end OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1
