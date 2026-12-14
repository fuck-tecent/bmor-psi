import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math
Source OAI.NumberTheory.TwoPoint.Bounds.PaddedListCode

-/

namespace OAI

namespace TwoPointCorrelations

variable {α : Type*} {N : ℕ}

def paddedListCode (l : List α) (h : l.length ≤ N) (default : α) : Fin N → α :=
  fun i => (l ++ List.replicate (N - l.length) default)[i.val]'(by
    simp only [List.length_append, List.length_replicate]
    omega)

@[simp] theorem paddedListCode_ofFn (l : List α) (h : l.length ≤ N) (default : α) :
    List.ofFn (paddedListCode l h default) = l ++ List.replicate (N - l.length) default := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_replicate]
    omega
  · intro i hi hj
    simp only [List.getElem_ofFn, paddedListCode]

end TwoPointCorrelations

end OAI
