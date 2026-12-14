import Mathlib
namespace LiftTail
open Finset
noncomputable section
def Params (t Q : ℕ) (P : Finset ℕ) : Prop :=
  10 ≤ t ∧ P.card=t^3 ∧ Q = (∏ p ∈ P,p^2) ∧
    ∀ p ∈ P, Nat.Prime p ∧ Nat.mod p 4 = 1 ∧ 4*t^4 ≤ p ∧ p ≤ 8*t^4
def Root (P : Finset ℕ) (A : ℕ) : Prop := ∀ p ∈ P, p^2 ∣ A^2+4
def Good (t Q : ℕ) (P : Finset ℕ) (A : ℕ) (B : Finset ℕ) : Prop :=
  Q ≤ 16*t*B.card ∧ ∀ r ∈ B, r<Q ∧ Nat.Coprime r Q ∧ Nat.Coprime (A+Q-r) Q ∧
    ∃ p ∈ P, 2*r ≡ A [MOD p]
def allP (X : ℕ) := (Finset.Icc 1 (4*X)).filter Nat.Prime
def lowP (X Q a : ℕ) := (Finset.Icc X (2*X)).filter fun p => Nat.Prime p ∧ Nat.mod p Q = Nat.mod a Q
def highP (X Q a : ℕ) := (Finset.Icc X (4*X)).filter fun p => Nat.Prime p ∧ Nat.mod p Q = Nat.mod a Q
def AP (X Q : ℕ) : Prop := ((allP X).card:ℝ) ≤ 20 * X / Real.log X ∧
  ∀ a : ℕ, Nat.Coprime a Q → (X:ℝ)/(10*Q*Real.log X) ≤ ((lowP X Q a).card:ℝ) ∧
  ((highP X Q a).card:ℝ) ≤ 20*X/((Nat.totient Q:ℝ)*Real.log X)
def S (N : ℕ) := (Finset.Icc 1 (N-1)).filter fun x => Nat.Prime x ∧ Nat.Prime (N-x)
def R (m : ℕ) := ∏ p ∈ m.primeFactors, p
def D (m : ℕ) := Real.log ((m:ℝ)/(R m:ℝ))
def Loss (N x : ℕ) := Real.log (Real.log N) ≤ D (x*(N-x)+1)
open Classical in
def T (N : ℕ) := (S N).filter (Loss N)
def targets (X Q A : ℕ) := (Finset.Icc (2*X) (4*X)).filter fun N => Even N ∧ Nat.mod N Q = Nat.mod A Q
end
end LiftTail
