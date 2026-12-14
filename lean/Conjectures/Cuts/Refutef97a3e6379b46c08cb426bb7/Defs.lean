import Mathlib

noncomputable section
namespace PreGcd

open Finset Real

def Suitable (W : ℕ) : Prop :=
  1 ≤ W ∧ Squarefree W ∧ ∀ p ∈ W.primeFactors, 100 < p

def density (W : ℕ) : ℝ := (W.totient:ℝ) / W

def loss (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, (1 + 16 / (p:ℝ))

def target (W t : ℕ) := 1 + W*t

def times (W X : ℕ) :=
  (Icc 1 (X / W)).filter fun t => X ≤ 4 * target W t ∧ Even (target W t)

def S (N : ℕ) := (Icc 1 (N-1)).filter fun x => Nat.Prime x ∧ Nat.Prime (N-x)

def score (N : ℕ) : ℝ :=
  let A := (S N).image fun x => x-1
  ∑ v ∈ (A ×ˢ A).filter (fun v => v.1 ≠ v.2), (Nat.gcd v.1 v.2 : ℝ)

def pairOK (X W t d u : ℕ) : Prop :=
  Nat.Prime (d*u+1) ∧ Nat.Prime (W*t-d*u) ∧
    X < (d*u+1)^16 ∧ X < (W*t-d*u)^16

instance (X W t d u : ℕ) : Decidable (pairOK X W t d u) := by
  unfold pairOK
  infer_instance

def low (X W d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 (X/W) ×ˢ (Icc 1 (X/d) ×ˢ Icc 1 (X/d))).filter fun r =>
    pairOK X W r.1 d r.2.1 ∧ pairOK X W r.1 d r.2.2

def high (X W u v : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 (X/W) ×ˢ Icc 1 (X/v)).filter fun r =>
    pairOK X W r.1 r.2 u ∧ pairOK X W r.1 r.2 v

def unitsTo (W Y : ℕ) := (Icc 1 Y).filter fun u => u.Coprime W

end PreGcd
