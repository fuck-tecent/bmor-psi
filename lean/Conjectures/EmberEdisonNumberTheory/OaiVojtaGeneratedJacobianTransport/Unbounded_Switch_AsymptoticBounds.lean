import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeneratedJacobianTransport.Unbounded_Switch_BoundedHeightField

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Stage

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter
variable (s : Stage)

 
def ev (x : s.K) : ∀ i, s.F i :=
  (s.inc x).rep

variable {s} {I : Type}

 


structure Admissible (x : I → s.K) (S : ∀ i, Finset (Place (s.F i))) : Prop where
  exhaust (p : Option Nat.Primes) : ∀ᶠ i in s.u, ∀ v, v.base = p → v ∈ S i
  poles : ∀ᶠ i in s.u, ∀ v : Place (s.F i), v ∉ S i → ∀ k, v.abv (s.ev (x k) i) ≤ 1
  small : ∃ C : ℝ, ∀ᶠ i in s.u, (∑ v ∈ S i, v.weight * ArithmeticJacobian.step v) ≤ C * s.H i

 

def Good (x : I → s.K) (J : Finset s.K) : Prop :=
  ∀ (S : ∀ i, Finset (Place (s.F i))), Admissible x S →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.u, ∀ j : Place (s.F i) → s.K,
    (∀ v, j v ∈ J) →
      (∑ v ∈ S i, v.weight * (Real.log (v.abv (s.ev (j v) i)) - ArithmeticJacobian.step v)) ≤ ε * s.H i

def SeparatedJacobianBound (s : Stage) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (x : I → s.K), AlgebraicIndependent ℚ x →
    ∀ J, (∀ j ∈ J, Separated x j) → Good x J

def GeneratedJacobianBound (s : Stage) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (x : I → s.K), AlgebraicIndependent ℚ x →
    ∀ J, (∀ j ∈ J, ∃ l, Generated x j l) → Good x J

end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
