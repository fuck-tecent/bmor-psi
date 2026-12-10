import Mathlib

open scoped BigOperators

namespace KcShiftCor82

noncomputable section

def mult (k : ℕ) (B x : ℝ) (a : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧
    (∀ i : Fin k, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧
      (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i

def mset (k : ℕ) (B x : ℝ) : Finset ℕ :=
  @Finset.filter ℕ (mult k B x) (Classical.decPred (mult k B x))
    (Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1))

def Ser (N : ℤ) : ℝ :=
  2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
    (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)

def Sa (N : ℤ) (a : ℕ) : ℝ :=
  Ser N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)

def Rw (x : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
    ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
      if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧
        (p : ℤ) - N = (a : ℤ) * (q : ℤ))
      then Real.log (p : ℝ) * Real.log (q : ℝ) else 0

def intervalError (x : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) : ℝ :=
  Rw x N a u v - Sa N a * (v - u) / (a : ℝ)

def ValidIntervals (k : ℕ) (B x : ℝ) (u v : ℕ → ℝ) : Prop :=
  ∀ a ∈ mset k B x, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x

def UniformL1 (D γ Ash : ℝ) (k : ℕ) (B : ℝ) : Prop :=
  ∃ U : ℝ, 0 < U ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ (Real.log x) ^ Ash →
      ∀ u v : ℕ → ℝ, ValidIntervals k B x u v →
        (∑ a ∈ mset k B x, |intervalError x N a (u a) (v a)|) ≤
          U * x * (Real.log x) ^ (-D - γ)

def UniformInput : Prop :=
  ∀ (D β γ Ash : ℝ), 0 ≤ D → 0 ≤ β → β < γ → 0 ≤ Ash →
    ∀ k : ℕ, (k : ℝ) > 7 + 4 * (D + γ) →
      ∃ B₂ : ℝ, 2 ≤ B₂ ∧ ∀ B : ℝ, B₂ ≤ B → UniformL1 D γ Ash k B

def Result : Prop :=
∀ (D β γ Ash : ℝ), 0 ≤ D → 0 ≤ β → β < γ → 0 ≤ Ash →
  ∀ k : ℕ, (k : ℝ) > 7 + 4 * (D + γ) →
    ∃ B₂ : ℝ, 2 ≤ B₂ ∧ ∀ B : ℝ, B₂ ≤ B →
      ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
        ∀ Ns : Finset ℤ, ((Ns.card : ℝ) ≤ (Real.log x) ^ β) →
          (∀ N ∈ Ns, N ≠ 0 ∧ Even N ∧ (N.natAbs : ℝ) ≤ (Real.log x) ^ Ash) →
            ∃ E : Finset ℕ, E ⊆ mset k B x ∧
              (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤ C * (Real.log x) ^ (-((γ - β) / 2)) ∧
              ∀ a ∈ mset k B x, a ∉ E → ∀ N ∈ Ns, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ x →
                |Rw x N a u v - Sa N a * (v - u) / (a : ℝ)| ≤ (Real.log x) ^ (-D - (γ - β) / 2) * Sa N a * x / (a : ℝ)

end

end KcShiftCor82
