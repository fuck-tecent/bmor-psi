import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace PairBudget
open Finset
noncomputable section

def ShiftGood : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N H : ℕ, 1 ≤ H → H ≤ N →
    (∑ h ∈ Finset.Icc 1 H, ∑ n ∈ Finset.Icc 1 N,
      ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n+h)) ≤
          C * (N:ℝ) * H

def size (D : Finset ℕ) : ℕ := ∏ p ∈ D, p

def wt (p : ℕ) : ℝ := 2/(p:ℝ)

def mass (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 + wt p)

def family (P : Finset ℕ) (z : ℕ) : Finset (Finset ℕ) := P.powerset.filter (fun D => size D ≤ z)

def retained (P : Finset ℕ) (z : ℕ) : ℝ := ∑ D ∈ family P z, ∏ p ∈ D, wt p

def corrMass (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 + wt p + 2 / (p:ℝ)^2)

end
end PairBudget
