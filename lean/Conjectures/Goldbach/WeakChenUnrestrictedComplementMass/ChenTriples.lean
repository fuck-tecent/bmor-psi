import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenCommon

/-! Ordered triples used in the switched term. -/
noncomputable section
namespace ChenMass
open Finset
open scoped Classical

abbrev Triple := ℕ × ℕ × ℕ

def value (v : Triple) : ℕ := v.1 * v.2.1 * v.2.2

def pool (N : ℕ) : Finset Triple :=
  ((Icc 2 N) ×ˢ ((Icc 2 N) ×ˢ (Icc 2 N))).filter fun v =>
    v.1.Prime ∧ v.2.1.Prime ∧ v.2.2.Prime ∧
    (N : ℝ)^(1/10:ℝ) ≤ v.1 ∧ (v.1 : ℝ) < (N : ℝ)^(1/3:ℝ) ∧
    (N : ℝ)^(1/3:ℝ) ≤ v.2.1 ∧ (N : ℝ)^(1/3:ℝ) ≤ v.2.2 ∧ value v < N

def switched (N : ℕ) : Finset Triple :=
  (pool N).filter fun v => Nat.Prime (N - value v)

def transition (N : ℕ) (r : ℕ) : Prop :=
  ((N : ℝ)^(434/1000:ℝ) ≤ r ∧ (r : ℝ) ≤ (N : ℝ)^(449/1000:ℝ)) ∨
  ((N : ℝ)^(551/1000:ℝ) ≤ r ∧ (r : ℝ) ≤ (N : ℝ)^(566/1000:ℝ))

def belt (N : ℕ) : Finset Triple :=
  (pool N).filter fun v => transition N v.2.2

end ChenMass
end
