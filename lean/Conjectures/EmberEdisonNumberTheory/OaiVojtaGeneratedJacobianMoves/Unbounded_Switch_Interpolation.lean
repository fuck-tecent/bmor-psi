import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeneratedJacobianMoves.Unbounded_Switch_GeneratedExpressions
import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeneratedJacobianMoves.Unbounded_Switch_ProjectiveLineSpecialization

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Filter

variable {I K : Type} [Field K] [CharZero K]

 


def Pays (x : I → K) (t : K) (y : Option I → K) (Δ : K) (helpers : Set K) : Prop :=
  ∀ O : ValuationSubring K, (∀ q, algebraMap ℚ K q ∈ O) →
  (∀ i, x i ∈ O) → t ∈ O →
  (O.valuation Δ ≠ 1 ∨ ∃ i, y i ∉ O) →
  ∃ j ∈ helpers, 1 < O.valuation (Δ * j)

 
def Endpoints (a : Bool) (f : K → K) (x y : K) : Prop :=
  Specializes (some 0) f x ∧ Specializes (some 1) f y ∧
    Specializes none f (if a then y else x)

variable [DecidableEq I] [Fintype I]

 
def helpers (n : ℕ) (y : I → K) : Set K :=
  {j | ∃ l, Generated y j l ∧ ∀ m ∈ l, m < n}

 



def Interpolation (x z : I → K) (d : K) (n : ℕ) : Prop :=
  ∀ a : Bool, ∃ (y : K → I → K) (Δ : K → K),
    (∀ i, Endpoints a (fun t => y t i) (x i) (z i)) ∧
    Endpoints a Δ 1 d ∧
    ∀ᶠ t in cocountable, AlgebraicIndependent ℚ (extend x t) →
      AlgebraicIndependent ℚ (extend (y t) t) → Δ t ≠ 0 →
      Pays x t (extend (y t) t) (Δ t) (helpers n (extend (y t) t))

end OAI.NumberTheory.Vojta.Unbounded.Switch
