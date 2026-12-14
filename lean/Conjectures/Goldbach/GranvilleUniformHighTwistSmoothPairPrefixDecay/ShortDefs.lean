import Mathlib

noncomputable section
namespace GranTwist

def smallP (X : ℝ) := Real.log X ^ ((6000:ℕ):ℝ)

theorem smallP_eq (X : ℝ) : smallP X = Real.log X ^ (6000:ℕ) := Real.rpow_natCast _ _

def smallQ (H : ℝ) := H ^ (1/50 : ℝ)
def smallT (X : ℝ) := Real.log X ^ 100

def rot (Q : ℝ) (f : ℕ → ℂ) (n : ℕ) :=
  f n * (n : ℂ) ^ (((2*Q : ℝ):ℂ)*Complex.I)

def good (g : ℕ → ℂ) : Prop :=
  (∀ n, ‖g n‖ ≤ 1) ∧ (∀ m n, g (m*n) = g m * g n)

def primePhase (g : ℕ → ℂ) (H T : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℝ) ≤ H →
    g p = Complex.exp (((T * Real.log p : ℝ) : ℂ) * Complex.I)

def shortRange (X H : ℝ) : Prop :=
  16 ≤ H ∧ H ≤ X ^ (1/100:ℝ) ∧ (Real.log (Real.log X)) ^ 8 ≤ Real.log H

structure Scale (X H : ℝ) : Prop where
  lx : 1 ≤ Real.log X
  lh : 1 ≤ Real.log H
  HX : H ≤ X
  expP : Real.exp 1 ≤ smallP X
  PQ : smallP X ≤ smallQ H
  QH : 4 * smallQ H ≤ H
  QX : smallQ H ≤ X ^ (1/100:ℝ)
  GP : Real.log (X^5) ^ 20 ≤ smallP X / 2
  logP : Real.log (smallQ H) ^ 800 ≤ smallP X
  HZ : 2*H * smallT X ^ 3 ≤ X ^ (1/2:ℝ)
  QZ : 3*(smallQ H)^2 ≤ X ^ (1/2:ℝ)

end GranTwist
