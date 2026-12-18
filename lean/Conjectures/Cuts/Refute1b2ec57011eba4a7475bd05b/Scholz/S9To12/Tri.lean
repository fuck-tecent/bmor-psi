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

def Pvec (i0 p : ℕ) : (ℕ → ℚ) × (ℕ → ℚ) := (fun j => if p < j ∧ j < i0 then 1 else 0, 0)

lemma sum_fst {ι : Type*} (s : Finset ι) (c : ι → ℚ) (v : ι → (ℕ → ℚ) × (ℕ → ℚ)) (j : ℕ) :
    (∑ i ∈ s, c i • v i).1 j = ∑ i ∈ s, c i * (v i).1 j := by
  rw [Prod.fst_sum, Finset.sum_apply]; simp

lemma sum_snd {ι : Type*} (s : Finset ι) (c : ι → ℚ) (v : ι → (ℕ → ℚ) × (ℕ → ℚ)) (j : ℕ) :
    (∑ i ∈ s, c i • v i).2 j = ∑ i ∈ s, c i * (v i).2 j := by
  rw [Prod.snd_sum, Finset.sum_apply]; simp

theorem tri_zero (Rows Cs Bad : Finset ℕ) (i0 : ℕ) (hR : ∀ p ∈ Rows, p + 1 < i0)
    (hC : ∀ i ∈ Cs, i0 ≤ i) (hB : ∀ i ∈ Bad, i0 ≤ i)
    (Qc Nv : ℕ → (ℕ → ℚ) × (ℕ → ℚ))
    (hQ1 : ∀ i ∈ Cs, (Qc i).1 i = 1) (hQz : ∀ i ∈ Cs, ∀ j, i < j → (Qc i).1 j = 0 ∧ (Qc i).2 j = 0)
    (hN1 : ∀ i ∈ Bad, (Nv i).1 i = 0) (hN2 : ∀ i ∈ Bad, (Nv i).2 i ≠ 0)
    (hNz : ∀ i ∈ Bad, ∀ j, i < j → (Nv i).1 j = 0 ∧ (Nv i).2 j = 0)
    (c d e : ℕ → ℚ)
    (h : ∑ p ∈ Rows, c p • Pvec i0 p + ∑ i ∈ Cs, d i • Qc i + ∑ i ∈ Bad, e i • Nv i = 0) :
    (∀ p ∈ Rows, c p = 0) ∧ (∀ i ∈ Cs, d i = 0) ∧ (∀ i ∈ Bad, e i = 0) := by
  classical
  
  set S := (Cs.filter fun i => d i ≠ 0) ∪ (Bad.filter fun i => e i ≠ 0) with hS
  have hSe : S = ∅ := by
    by_contra hne
    have hSn : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    set j := S.max' hSn with hj
    have hjS : j ∈ S := S.max'_mem hSn
    have hgt : ∀ i, j < i → (i ∈ Cs → d i = 0) ∧ (i ∈ Bad → e i = 0) := by
      intro i hi
      constructor
      · intro hiC; by_contra hd
        have : i ∈ S := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiC, hd⟩)
        have := S.le_max' i this; omega
      · intro hiB; by_contra hd
        have : i ∈ S := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiB, hd⟩)
        have := S.le_max' i this; omega
    have hji0 : i0 ≤ j := by
      rcases Finset.mem_union.mp hjS with h1 | h1
      · exact hC j (Finset.mem_filter.mp h1).1
      · exact hB j (Finset.mem_filter.mp h1).1
    
    have h1 := congrArg (fun x => x.1 j) h
    simp only [Prod.fst_add, Pi.add_apply, Prod.fst_zero, Pi.zero_apply] at h1
    rw [sum_fst, sum_fst, sum_fst] at h1
    have hP0 : ∑ p ∈ Rows, c p * (Pvec i0 p).1 j = 0 := by
      apply Finset.sum_eq_zero; intro p _
      simp only [Pvec]; rw [if_neg (by omega)]; ring
    have hQj : ∑ i ∈ Cs, d i * (Qc i).1 j = if j ∈ Cs then d j else 0 := by
      split_ifs with hjC
      · rw [Finset.sum_eq_single j]
        · rw [hQ1 j hjC, mul_one]
        · intro i hi hij
          rcases lt_or_gt_of_ne hij with hlt | hlt
          · rw [(hQz i hi j hlt).1, mul_zero]
          · rw [(hgt i hlt).1 hi, zero_mul]
        · intro h; exact absurd hjC h
      · apply Finset.sum_eq_zero; intro i hi
        have hij : i ≠ j := fun h => hjC (h ▸ hi)
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · rw [(hQz i hi j hlt).1, mul_zero]
        · rw [(hgt i hlt).1 hi, zero_mul]
    have hNj : ∑ i ∈ Bad, e i * (Nv i).1 j = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      rcases lt_trichotomy i j with hlt | heq | hlt
      · rw [(hNz i hi j hlt).1, mul_zero]
      · rw [heq] at hi ⊢; rw [hN1 j hi, mul_zero]
      · rw [(hgt i hlt).2 hi, zero_mul]
    rw [hP0, hQj, hNj] at h1
    have hdj : j ∈ Cs → d j = 0 := by
      intro hjC; rw [if_pos hjC] at h1; linarith
    
    have h2 := congrArg (fun x => x.2 j) h
    simp only [Prod.snd_add, Pi.add_apply, Prod.snd_zero, Pi.zero_apply] at h2
    rw [sum_snd, sum_snd, sum_snd] at h2
    have hP0' : ∑ p ∈ Rows, c p * (Pvec i0 p).2 j = 0 := by
      apply Finset.sum_eq_zero; intro p _; simp [Pvec]
    have hQj' : ∑ i ∈ Cs, d i * (Qc i).2 j = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      rcases lt_trichotomy i j with hlt | heq | hlt
      · rw [(hQz i hi j hlt).2, mul_zero]
      · rw [heq] at hi ⊢; rw [hdj hi, zero_mul]
      · rw [(hgt i hlt).1 hi, zero_mul]
    have hNj' : ∑ i ∈ Bad, e i * (Nv i).2 j = if j ∈ Bad then e j * (Nv j).2 j else 0 := by
      split_ifs with hjB
      · rw [Finset.sum_eq_single j]
        · intro i hi hij
          rcases lt_or_gt_of_ne hij with hlt | hlt
          · rw [(hNz i hi j hlt).2, mul_zero]
          · rw [(hgt i hlt).2 hi, zero_mul]
        · intro h; exact absurd hjB h
      · apply Finset.sum_eq_zero; intro i hi
        have hij : i ≠ j := fun h => hjB (h ▸ hi)
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · rw [(hNz i hi j hlt).2, mul_zero]
        · rw [(hgt i hlt).2 hi, zero_mul]
    rw [hP0', hQj', hNj'] at h2
    have hej : j ∈ Bad → e j = 0 := by
      intro hjB
      rw [if_pos hjB] at h2
      have : e j * (Nv j).2 j = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h (hN2 j hjB)
    rcases Finset.mem_union.mp hjS with h1 | h1
    · exact (Finset.mem_filter.mp h1).2 (hdj (Finset.mem_filter.mp h1).1)
    · exact (Finset.mem_filter.mp h1).2 (hej (Finset.mem_filter.mp h1).1)
  have hd : ∀ i ∈ Cs, d i = 0 := by
    intro i hi; by_contra hd
    have : i ∈ S := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hd⟩)
    rw [hSe] at this; simp at this
  have he : ∀ i ∈ Bad, e i = 0 := by
    intro i hi; by_contra hd
    have : i ∈ S := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hd⟩)
    rw [hSe] at this; simp at this
  refine ⟨?_, hd, he⟩
  
  have hQ0 : ∑ i ∈ Cs, d i • Qc i = 0 := Finset.sum_eq_zero (fun i hi => by rw [hd i hi, zero_smul])
  have hN0 : ∑ i ∈ Bad, e i • Nv i = 0 := Finset.sum_eq_zero (fun i hi => by rw [he i hi, zero_smul])
  rw [hQ0, hN0, add_zero, add_zero] at h
  set SR := Rows.filter fun p => c p ≠ 0 with hSR
  by_contra hcon
  push Not at hcon
  obtain ⟨p0, hp0, hcp0⟩ := hcon
  have hSRn : SR.Nonempty := ⟨p0, Finset.mem_filter.mpr ⟨hp0, hcp0⟩⟩
  set p := SR.min' hSRn with hp
  have hpS : p ∈ SR := SR.min'_mem hSRn
  have hpR := (Finset.mem_filter.mp hpS).1
  have hlt : ∀ p' ∈ Rows, p' < p → c p' = 0 := by
    intro p' hp' hlt; by_contra hc
    have : p' ∈ SR := Finset.mem_filter.mpr ⟨hp', hc⟩
    have := SR.min'_le p' this; omega
  have h1 := congrArg (fun x => x.1 (p + 1)) h
  simp only [Prod.fst_zero, Pi.zero_apply] at h1
  rw [sum_fst] at h1
  rw [Finset.sum_eq_single p] at h1
  · simp only [Pvec] at h1
    rw [if_pos ⟨by omega, hR p hpR⟩, mul_one] at h1
    exact (Finset.mem_filter.mp hpS).2 h1
  · intro p' hp' hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · rw [hlt p' hp' h', zero_mul]
    · simp only [Pvec]; rw [if_neg (by omega), mul_zero]
  · intro h; exact absurd hpR h

end Scholz.S9_12
