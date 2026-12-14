import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1,
Transcendence/Arith/Thesis/Mero.lean#L62.
Changes for v4.36.0: expand the codiscrete filter and simplify the full plane.
-/

open Filter Set
open scoped Topology

theorem Conjectures.Goldbach.OaiDec12A12MeroNonzero : (by
  classical
  exact
    ∀ {f : ℂ → ℂ} {x : ℂ} , ∀ (hf : MeromorphicOn f Set.univ) (h : meromorphicOrderAt f x ≠ ⊤), ∀ᶠ z in Filter.codiscrete ℂ, f z ≠ 0) := by
  intro f x hf h
  change {z | f z ≠ 0} ∈ codiscreteWithin (univ : Set ℂ)
  rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
  intro y hy
  rw [compl_univ, union_empty]
  exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf _ hy)).mp
    (hf.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ x) hy h)
