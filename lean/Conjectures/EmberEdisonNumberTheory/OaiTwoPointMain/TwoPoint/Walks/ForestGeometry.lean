import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math
Source OAI.NumberTheory.TwoPoint.Walks.ForestGeometry

-/

namespace OAI

namespace TwoPointCorrelations

open Finset

theorem independent_directions_closed_chain {K ι V : Type*} [Field K]
    [Fintype ι] [AddCommGroup V] [Module K V]
    (d : ι → V) (hd : LinearIndependent K d) (p : ι → V)
    (next : Equiv.Perm ι) (c : ι → K)
    (hstep : ∀ i, p (next i) - p i = c i • d i) : ∀ i, c i = 0 := by
  apply Fintype.linearIndependent_iff.mp hd c
  simp_rw [← hstep]
  rw [sum_sub_distrib, Equiv.sum_comp next p, sub_self]

theorem independent_lines_cycle_degenerate {K ι V : Type*} [Field K]
    [Fintype ι] [AddCommGroup V] [Module K V]
    (d : ι → V) (hd : LinearIndependent K d) (anchor p : ι → V)
    (next : Equiv.Perm ι)
    (hincidence : ∀ i, ∃ s t : K,
      p i = anchor i + s • d i ∧ p (next i) = anchor i + t • d i) :
    ∀ i, p (next i) = p i := by
  choose s t hs ht using hincidence
  have hstep (i : ι) : p (next i) - p i = (t i - s i) • d i := by
    rw [ht i, hs i, sub_smul]
    abel
  have hc := independent_directions_closed_chain d hd p next (fun i => t i - s i) hstep
  intro i
  apply sub_eq_zero.mp
  rw [hstep i, hc i, zero_smul]

end TwoPointCorrelations

end OAI
