import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Valuation.ValuationSubring

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Polynomial Function

def extend {I K : Type} (x : I → K) (t : K) : Option I → K :=
  fun z => z.elim t x

variable {I K : Type} [Field K] [CharZero K] [DecidableEq I]

 
def others (x : I → K) (i : I) : Subalgebra ℚ K :=
  Algebra.adjoin ℚ (x '' {k | k ≠ i})

 


inductive Move (x : I → K) : (I → K) → K → ℕ → Prop
 | reflect (i : I) (a : ℚ) : Move x (update x i ((2 : K) * a - x i)) (-1) 1
 | invert (i : I) : Move x (update x i (x i)⁻¹) (-1 / x i ^ 2) 1
 | pair (i j : I) (h : i ≠ j) :
    Move x (update (update x i (x i)⁻¹) j (x j / x i)) (-1 / x i ^ 3) 1
 | monic (i : I) (p : K[X]) (hm : p.Monic) (hd : 2 ≤ p.natDegree)
      (hc : ∀ n, p.coeff n ∈ others x i) :
    Move x (update x i (p.eval (x i))) ((derivative p).eval (x i)) p.natDegree

variable [Fintype I]

 
def Separated (x : I → K) (j : K) : Prop :=
  ∃ c : I → ℚ, j = ∏ i, (x i - c i)⁻¹

 

inductive Generated : (I → K) → K → Multiset ℕ → Prop
 | sep {x : I → K} {j : K} (h : Separated x j) : Generated x j 0
 | step {x y : I → K} {d j : K} {n : ℕ} {l : Multiset ℕ}
     (move : Move x y d n) (tail : Generated y j l) : Generated x (d * j) (n ::ₘ l)

end OAI.NumberTheory.Vojta.Unbounded.Switch
