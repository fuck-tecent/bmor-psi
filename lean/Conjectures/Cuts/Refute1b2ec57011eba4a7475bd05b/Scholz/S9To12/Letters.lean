import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S9To12.Sec9

/-
Derived from Alex Gu, A counterexample to the Scholz conjecture on addition chains.
Apache-2.0, pinned source and license:
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/scholz-conjecture/lean
The chain definitions derive from Google DeepMind Formal Conjectures, Apache-2.0.
Copyright 2026 The Formal Conjectures Authors (addition-chain definitions).
Module headers, comments and declaration interfaces adapted for the target checker.
-/

noncomputable section

open Finset

namespace Scholz.S9_12

namespace Sec9Data

noncomputable section

open Classical

variable {κ : Type*} [DecidableEq κ] (D : Sec9Data κ)

def rowE (p : ℕ) : ℕ × ℕ := if h : ∃ e ∈ D.Pfin, e.1 = p then Classical.choose h else (p, 0)
def colE (i : ℕ) : ℕ × ℕ := if h : ∃ e ∈ D.Pfin, e.2 = i then Classical.choose h else (0, i)

lemma rowE_spec {e : ℕ × ℕ} (he : e ∈ D.Pfin) : D.rowE e.1 ∈ D.Pfin ∧ (D.rowE e.1).1 = e.1 := by
  have h : ∃ e' ∈ D.Pfin, e'.1 = e.1 := ⟨e, he, rfl⟩
  unfold rowE; rw [dif_pos h]; exact Classical.choose_spec h

lemma colE_spec {e : ℕ × ℕ} (he : e ∈ D.Pfin) : D.colE e.2 ∈ D.Pfin ∧ (D.colE e.2).2 = e.2 := by
  have h : ∃ e' ∈ D.Pfin, e'.2 = e.2 := ⟨e, he, rfl⟩
  unfold colE; rw [dif_pos h]; exact Classical.choose_spec h

def rowLetter (e : ℕ × ℕ) : PLab ⊕ LLab :=
  if D.oo e then Sum.inl (D.inc e).1 else Sum.inr (D.inc e).2
def colLetter (e : ℕ × ℕ) : PLab ⊕ LLab :=
  if D.oo e then Sum.inr (D.inc e).2 else Sum.inl (D.inc e).1

def rowL (p : ℕ) : PLab ⊕ LLab := D.rowLetter (D.rowE p)
def colL (i : ℕ) : PLab ⊕ LLab := D.colLetter (D.colE i)

lemma Pfin_CH {e : ℕ × ℕ} (he : e ∈ D.Pfin) : e ∈ D.CH := (D.Pfin_mem he).1
lemma Pfin_C {e : ℕ × ℕ} (he : e ∈ D.Pfin) : e ∈ D.C := D.CH_sub_C (D.Pfin_CH he)
lemma Pfin_H {e : ℕ × ℕ} (he : e ∈ D.Pfin) : e ∈ D.H := D.C_sub (D.Pfin_C he)

lemma key_row {e e' : ℕ × ℕ} (he : e ∈ D.Pfin) (he' : e' ∈ D.Pfin) (h : e.1 = e'.1) :
    D.key e = D.key e' :=
  D.key_eq_of_row (D.Pfin_CH he) (D.Pfin_CH he') (D.Pfin_mem he).2.1 (D.Pfin_mem he').2.1 h
    (D.Pfin_mem he).2.2.1

lemma key_col {e e' : ℕ × ℕ} (he : e ∈ D.Pfin) (he' : e' ∈ D.Pfin) (h : e.2 = e'.2) :
    D.key e = D.key e' :=
  D.key_eq_of_col (D.Pfin_CH he) (D.Pfin_CH he') (D.Pfin_mem he).2.1 (D.Pfin_mem he').2.1 h
    (D.Pfin_mem he).2.2.2.1

lemma oo_of_key {e e' : ℕ × ℕ} (h : D.key e = D.key e') : D.oo e = D.oo e' := by
  have := congrArg Prod.snd h; simpa [key] using this

lemma mem_pairsOf_key {e : ℕ × ℕ} (he : e ∈ D.Pfin) : e ∈ D.pairsOf (D.key e) :=
  Finset.mem_filter.mpr ⟨D.Pfin_CH he, rfl⟩

lemma rowLetter_eq {e e' : ℕ × ℕ} (he : e ∈ D.Pfin) (he' : e' ∈ D.Pfin) (h : e.1 = e'.1) :
    D.rowLetter e = D.rowLetter e' := by
  have hk := D.key_row he he' h
  have ho := D.oo_of_key hk
  have hr := D.rowJ_eq_of_row (D.mem_pairsOf_key he) (by rw [hk]; exact D.mem_pairsOf_key he') h
  unfold rowLetter
  cases h1 : D.oo e
  · rw [D.rowJ_ib h1, D.rowJ_ib (ho ▸ h1)] at hr
    rw [← ho, h1]; simp [D.ib_inj hr]
  · rw [D.rowJ_ia h1, D.rowJ_ia (ho ▸ h1)] at hr
    rw [← ho, h1]; simp [D.ia_inj hr]

lemma colLetter_eq {e e' : ℕ × ℕ} (he : e ∈ D.Pfin) (he' : e' ∈ D.Pfin) (h : e.2 = e'.2) :
    D.colLetter e = D.colLetter e' := by
  have hk := D.key_col he he' h
  have ho := D.oo_of_key hk
  have hc : D.colJ e = D.colJ e' := by
    have a := (D.eq31 (D.Pfin_C he)).2
    have a' := (D.eq31 (D.Pfin_C he')).2
    have hz : D.zz e = D.zz e' := by have := congrArg Prod.fst hk; simpa [key] using this
    rw [h, hz] at a; rw [a] at a'
    exact eU_inj (sub_left_injective a')
  unfold colLetter
  cases h1 : D.oo e
  · rw [D.colJ_ia h1, D.colJ_ia (ho ▸ h1)] at hc
    rw [← ho, h1]; simp [D.ia_inj hc]
  · rw [D.colJ_ib h1, D.colJ_ib (ho ▸ h1)] at hc
    rw [← ho, h1]; simp [D.ib_inj hc]

lemma rowL_eq {e : ℕ × ℕ} (he : e ∈ D.Pfin) : D.rowL e.1 = D.rowLetter e :=
  D.rowLetter_eq (D.rowE_spec he).1 he (D.rowE_spec he).2

lemma colL_eq {e : ℕ × ℕ} (he : e ∈ D.Pfin) : D.colL e.2 = D.colLetter e :=
  D.colLetter_eq (D.colE_spec he).1 he (D.colE_spec he).2

lemma orient {e : ℕ × ℕ} (he : e ∈ D.Pfin) :
    (D.rowL e.1 = Sum.inl (D.inc e).1 ∧ D.colL e.2 = Sum.inr (D.inc e).2) ∨
    (D.rowL e.1 = Sum.inr (D.inc e).2 ∧ D.colL e.2 = Sum.inl (D.inc e).1) := by
  rw [D.rowL_eq he, D.colL_eq he]
  unfold rowLetter colLetter
  cases D.oo e
  · right; simp
  · left; simp

lemma eq_of_letters {e e' : ℕ × ℕ} (he : e ∈ D.Pfin) (he' : e' ∈ D.Pfin)
    (hr : D.rowL e.1 = D.rowL e'.1) (hc : D.colL e.2 = D.colL e'.2) : e = e' := by
  apply D.inc_injOn (D.Pfin_C he) (D.Pfin_C he')
  rcases D.orient he with ⟨r1, c1⟩ | ⟨r1, c1⟩ <;> rcases D.orient he' with ⟨r2, c2⟩ | ⟨r2, c2⟩
  · rw [r1, r2] at hr; rw [c1, c2] at hc
    exact Prod.ext (Sum.inl_injective hr) (Sum.inr_injective hc)
  · rw [r1, r2] at hr; exact absurd hr Sum.inl_ne_inr
  · rw [r1, r2] at hr; exact absurd hr Sum.inr_ne_inl
  · rw [r1, r2] at hr; rw [c1, c2] at hc
    exact Prod.ext (Sum.inl_injective hc) (Sum.inr_injective hr)

lemma row_eq_of_rowL {e e' : ℕ × ℕ} (he : e ∈ D.Pfin) (he' : e' ∈ D.Pfin)
    (hk : D.key e = D.key e') (h : D.rowL e.1 = D.rowL e'.1) : e.1 = e'.1 := by
  rw [D.rowL_eq he, D.rowL_eq he'] at h
  have ho := D.oo_of_key hk
  apply D.row_eq_of_rowJ (D.mem_pairsOf_key he) (by rw [hk]; exact D.mem_pairsOf_key he')
  unfold rowLetter at h
  cases h1 : D.oo e
  · rw [h1, ← ho, h1] at h
    simp only [Bool.false_eq_true, if_false, Sum.inr.injEq] at h
    rw [D.rowJ_ib h1, D.rowJ_ib (ho ▸ h1), h]
  · rw [h1, ← ho, h1] at h
    simp only [if_true, Sum.inl.injEq] at h
    rw [D.rowJ_ia h1, D.rowJ_ia (ho ▸ h1), h]

lemma col_eq_of_colL {e e' : ℕ × ℕ} (he : e ∈ D.Pfin) (he' : e' ∈ D.Pfin)
    (hk : D.key e = D.key e') (h : D.colL e.2 = D.colL e'.2) : e.2 = e'.2 := by
  rw [D.colL_eq he, D.colL_eq he'] at h
  have ho := D.oo_of_key hk
  apply D.col_eq_of_colJ (D.mem_pairsOf_key he) (by rw [hk]; exact D.mem_pairsOf_key he')
  unfold colLetter at h
  cases h1 : D.oo e
  · rw [h1, ← ho, h1] at h
    simp only [Bool.false_eq_true, if_false, Sum.inl.injEq] at h
    rw [D.colJ_ia h1, D.colJ_ia (ho ▸ h1), h]
  · rw [h1, ← ho, h1] at h
    simp only [if_true, Sum.inr.injEq] at h
    rw [D.colJ_ib h1, D.colJ_ib (ho ▸ h1), h]

lemma colDeg (i : ℕ) : (D.Pfin.filter fun e => e.2 = i).card ≤ (q + 1) * q ^ 2 := by
  rcases (D.Pfin.filter fun e => e.2 = i).eq_empty_or_nonempty with h | ⟨e0, he0⟩
  · rw [h]; simp
  have he0' := Finset.mem_filter.mp he0
  have hsub : (D.Pfin.filter fun e => e.2 = i) ⊆ (D.pairsOf (D.key e0)).filter fun e => e.2 = i := by
    intro e he
    have he' := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨?_, he'.2⟩
    rw [D.key_col he0'.1 he'.1 (he0'.2.trans he'.2.symm)]
    exact D.mem_pairsOf_key he'.1
  exact (Finset.card_le_card hsub).trans (D.card_col_in_group _ i)

lemma rowDeg (p : ℕ) : (D.Pfin.filter fun e => e.1 = p).card ≤ (q + 1) * q ^ 2 := by
  rcases (D.Pfin.filter fun e => e.1 = p).eq_empty_or_nonempty with h | ⟨e0, he0⟩
  · rw [h]; simp
  have he0' := Finset.mem_filter.mp he0
  have hsub : (D.Pfin.filter fun e => e.1 = p) ⊆ (D.pairsOf (D.key e0)).filter fun e => e.1 = p := by
    intro e he
    have he' := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨?_, he'.2⟩
    rw [D.key_row he0'.1 he'.1 (he0'.2.trans he'.2.symm)]
    exact D.mem_pairsOf_key he'.1
  exact (Finset.card_le_card hsub).trans (D.card_row_in_group _ p)

end

end Sec9Data

end Scholz.S9_12
