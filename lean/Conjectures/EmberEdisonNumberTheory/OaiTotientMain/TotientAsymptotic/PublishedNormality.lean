import Conjectures.EmberEdisonNumberTheory.OaiTotientMain.TotientAsymptotic.PublishedComparison
import Conjectures.EmberEdisonNumberTheory.OaiTotientMain.TotientAsymptotic.DyadicCollisionMass

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math
Source OAI.NumberTheory.TotientAsymptotic.PublishedNormality

-/

namespace OAI

noncomputable section
open scoped Classical

namespace TotientAsymptotic

def nonNormalPrimes (S : ℝ) (N : ℕ) : Finset ℕ :=
  (Nat.primesLE N).filter (fun p => ¬ IsNormalPrime S p)

def FordLemma26Input : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 2 < S → ∀ N : ℕ, 3 < N →
    ((nonNormalPrimes S N).card : ℝ) ≤
      C*(N : ℝ)/Real.log N*(B N)^5*(Real.log S)^(-1/6 : ℝ)

lemma normal_two {S : ℝ} (hS : 1 < S) (hBS : 0 ≤ B S) : IsNormalPrime S 2 := by
  refine ⟨Nat.prime_two,?_,?_⟩
  · simp only [show (2 : ℕ)-1=1 from rfl,omegaIn,Nat.primeFactorsList_one,List.filter_nil,
      List.length_nil,Nat.cast_zero]
    linarith
  · intro U T hSU hUT hT
    norm_num at hT
    linarith

end TotientAsymptotic

end

end OAI
