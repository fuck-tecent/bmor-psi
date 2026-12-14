import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Basis
import Mathlib.Tactic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.ZMod.Basic

namespace OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1
open Finset Filter Real
open scoped Classical

def H1 : Prop :=
  ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧ ∀ᶠ x : ℕ in Filter.atTop,
    ∃ B : ℕ, (B = 1 ∨ B.Prime) ∧ (B : ℝ) ≤ Real.exp (c₁ * √(Real.log x)) ∧
      ∃ M : ℕ → ℝ,
        (∀ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊, Nat.Coprime q B → ∀ a : (ZMod q)ˣ,
          |(((Finset.Ioc (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = (a : ZMod q))).card : ℝ) -
            (((Finset.Ioc (x / 2) x).filter Nat.Prime).card : ℝ) / (q.totient : ℝ)| ≤ M q) ∧
        (∑ q ∈ (Finset.Icc 1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊).filter (fun q => Nat.Coprime q B), M q) ≤
          C * (x : ℝ) * Real.exp (-c₂ * √(Real.log x))

def H2 : Prop :=
  ∀ᶠ x : ℕ in Filter.atTop,
    let X : ℝ := x
    let r := ⌊(Real.log X) ^ (1 / 5 : ℝ)⌋₊
    let P := (Finset.Ioc (x / 2) x).filter Nat.Prime
    (∃ H : Finset ℕ, H.card = r ∧ (∀ h ∈ H, h.Prime ∧ r < h ∧ h ≤ 2 * r ^ 2)) ∧
    (1 / 10 : ℝ) * X / Real.log X ≤ (P.card : ℝ) ∧
    (P.card : ℝ) ≤ 4 * X / Real.log X

def H3 : Prop :=
  ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ d₁ ≤ d₂ ∧ ∀ᶠ r : ℕ in Filter.atTop,
    ∃ g : ℝ → ℝ,
      Measurable g ∧ (∀ u, 0 ≤ g u ∧ g u ≤ 1) ∧
      AntitoneOn g (Set.Ici 0) ∧
      (∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0) ∧
      let γ := ∫ u : ℝ, (g u) ^ 2
      let α := ∫ u : ℝ, g u
      (32 * Real.log r)⁻¹ ≤ γ ∧
      (∫ u : ℝ, u * (g u) ^ 2) ≤ (1 / 4) * γ ∧
      (∫ u : ℝ, u ^ 2 * (g u) ^ 2) ≤ (r : ℝ) ^ (1 / 2 : ℝ) * γ ∧
      d₁ * Real.log r * γ ≤ α ^ 2 ∧
      α ^ 2 ≤ d₂ * Real.log r * γ

def H4 : Prop :=
  ∀ c c₁ c₂ C d₁ : ℝ, 0 < c → 0 < c₁ → 0 < c₂ → 0 < C → 0 < d₁ →
    ∀ᶠ x : ℕ in Filter.atTop,
      let X : ℝ := x
      let L := Real.log X
      let U := Real.log L
      let y := c * X * L * Real.log U / U
      let r := ⌊L ^ (1 / 5 : ℝ)⌋₊
      let P := (Finset.Ioc (x / 2) x).filter Nat.Prime
      let V := (Finset.Ioc x ⌊y⌋₊).filter Nat.Prime
      let T := Finset.Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)
      (1 / 10 : ℝ) * X / L ≤ (P.card : ℝ) →
      ∀ (B : ℕ) (M : ℕ → ℝ) (H : Finset ℕ) (g : ℝ → ℝ),
        (B = 1 ∨ B.Prime) → (B : ℝ) ≤ Real.exp (c₁ * √L) →
        (∀ q ∈ Finset.Icc 1 ⌊X ^ (1 / 3 : ℝ)⌋₊, Nat.Coprime q B → ∀ a : (ZMod q)ˣ,
          |(((Finset.Ioc (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = (a : ZMod q))).card : ℝ) -
            (P.card : ℝ) / (q.totient : ℝ)| ≤ M q) →
        (∑ q ∈ (Finset.Icc 1 ⌊X ^ (1 / 3 : ℝ)⌋₊).filter (fun q => Nat.Coprime q B), M q) ≤
          C * X * Real.exp (-c₂ * √L) →
        H.card = r → (∀ h ∈ H, h.Prime ∧ r < h ∧ h ≤ 2 * r ^ 2) →
        Measurable g → (∀ u, 0 ≤ g u ∧ g u ≤ 1) → AntitoneOn g (Set.Ici 0) →
        (∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0) →
        let γ := ∫ u : ℝ, (g u) ^ 2
        let α := ∫ u : ℝ, g u
        (32 * Real.log r)⁻¹ ≤ γ →
        (∫ u : ℝ, u * (g u) ^ 2) ≤ (1 / 4) * γ →
        (∫ u : ℝ, u ^ 2 * (g u) ^ 2) ≤ (r : ℝ) ^ (1 / 2 : ℝ) * γ →
        d₁ * Real.log r * γ ≤ α ^ 2 →
        ∃ (w : ℕ → ℤ → ℝ) (A : ℝ), X ^ (-(1 / 20 : ℝ)) ≤ A ∧
          (∀ p ∈ P, (∀ n, 0 ≤ w p n) ∧ (∀ n, n ∉ T → w p n = 0) ∧ (∀ n, w p n ≤ X ^ (1 / 4 : ℝ)) ∧
            |(∑ n ∈ T, w p n) - 2 * y * A| ≤ (1 / U ^ 4) * (2 * y * A)) ∧
          (∀ q ∈ V,
            let M₂ := (B.totient : ℝ) / (B : ℝ) * (P.card : ℝ) * (L / 10) * (α ^ 2 / γ) * A
            |(∑ p ∈ P, ∑ h ∈ H, w p ((q : ℤ) - (h : ℤ) * p)) - M₂| ≤ (1 / U ^ 4) * M₂)


end OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1
