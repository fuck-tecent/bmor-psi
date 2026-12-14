import Mathlib

open Finset
noncomputable section

namespace Slim

def strip (N c : ℝ) (H : ℕ) : Finset ℕ :=
  let Y := 2 * (H : ℝ) * N / c
  (Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter fun n : ℕ =>
    min (Int.fract (N ^ 2 / (n : ℝ))) (1 - Int.fract (N ^ 2 / (n : ℝ))) ≤
      c ^ 2 / (2 * (H : ℝ))

structure Matching (N c α : ℝ) (H : ℕ) (P : Finset (ℕ × ℕ)) : Prop where
  fst : Set.InjOn Prod.fst (P : Set (ℕ × ℕ))
  snd : Set.InjOn Prod.snd (P : Set (ℕ × ℕ))
  mem : ∀ z ∈ P,
    c * N / (3 * (H : ℝ)) ≤ (z.1 : ℝ) ∧
    (z.1 : ℝ) ≤ c * N / (2 * (H : ℝ)) ∧
    z.2 ∈ strip N c H ∧
    z.1 ∈ Nat.smoothNumbers (⌊(N ^ 2) ^ α⌋₊ + 1) ∧
    z.2 ∈ Nat.smoothNumbers (⌊(N ^ 2) ^ α⌋₊ + 1) ∧
    N ^ 2 < (z.1 : ℝ) * (z.2 : ℝ) ∧
    (z.1 : ℝ) * (z.2 : ℝ) ≤ N ^ 2 + c * N

def DivBound (S : Finset ℕ) (B E : ℝ) (Z : ℕ) : Prop :=
  ∀ r : ℕ, 0 < r → r ≤ Z → ((S.filter (fun u => r ∣ u)).card : ℝ) ≤ B / (r : ℝ) + E

def F (k u : ℕ) : ℝ := ((2 : ℝ) ^ (k * ArithmeticFunction.cardFactors u))⁻¹

def harm (k Z : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 Z, F k n / (n : ℝ)

def near (b d : ℕ) : Prop := b ≤ 2*d ∧ d ≤ 2*b
instance (b d : ℕ) : Decidable (near b d) := by unfold near; infer_instance

def closeCount (s : ℕ) : ℕ :=
  ∑ b ∈ s.divisors, (s.divisors.filter (near b)).card

def mass (s : ℕ) : ℝ :=
  ∑ b ∈ s.divisors, ∑ d ∈ ((s / b).divisors.filter (near b)), F 1 b * F 1 d

def Good (K D : ℝ) (u : ℕ) : Prop :=
  ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ s * t = u ∧ (t.divisors.card : ℝ) ≤ K ∧
    (closeCount s : ℝ) ≤ D

end Slim
