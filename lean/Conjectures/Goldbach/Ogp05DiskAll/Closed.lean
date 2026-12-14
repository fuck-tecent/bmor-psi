import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Paths
import Conjectures.Goldbach.Ogp05DiskAll.Tuple
import Conjectures.Goldbach.Ogp00ElliottAll.Trace24

/-
SPDX-License-Identifier: Apache-2.0
Gaussian integer version of parts of OpenAI math, Family 007 at 231fff3d.
Adapted via the Goldbach-Proofs formalizations in DyadicChowlaOai007H1BaseBridge
and Ogp00ElliottAll.
-/
namespace GaussTrace
open GaussianChen Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

section MWalksColumnClosedEncoding

open Finset
open scoped Classical

lemma ofFn_rev_eq_reverse {α : Type*} {n : ℕ} (f : Fin n → α) :
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_reverse]
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev]
    omega

def closedColumnRows {J k : ℕ} {P : Fin J → Finset G} (Q : Finset G)
    (a b : Fin k → ((j : Fin J) → P j) × (Q × Bool)) :
    Fin (k + k) → ((j : Fin J) → P j) × (Q × Bool) :=
  Fin.append a (fun i => ((b i.rev).1, (b i.rev).2.1, !(b i.rev).2.2))

lemma closedColumnRows_word {J k : ℕ} {P : Fin J → Finset G} (Q : Finset G)
    (a b : Fin k → ((j : Fin J) → P j) × (Q × Bool)) :
    integerStepWord Q (fun d => ∏ j, (d j).val) (closedColumnRows Q a b) =
      integerClosedWordCode Q (fun d => ∏ j, (d j).val) (a, b) := by
  unfold integerStepWord closedColumnRows integerClosedWordCode
  rw [List.ofFn_fin_append, List.map_append]
  congr 1
  rw [reverseWord]
  simp only [integerStepWord, List.map_reverse, List.map_ofFn, Function.comp_def]
  rw [← ofFn_rev_eq_reverse]
  simp only [SignedStep.flip]

def closedColumnAssignment {J k : ℕ} {P : Fin J → Finset G} (Q : Finset G)
    (a b : Fin k → ((j : Fin J) → P j) × (Q × Bool)) :
    ColumnPrimeAssignment J (k + k) P :=
  fun j i => (closedColumnRows Q a b i).1 j

def closedColumnPadding {J k : ℕ} {P : Fin J → Finset G} (Q : Finset G)
    (a b : Fin k → ((j : Fin J) → P j) × (Q × Bool)) : Fin (k + k) → Q :=
  fun i => (closedColumnRows Q a b i).2.1

def closedColumnForward {J k : ℕ} {P : Fin J → Finset G} (Q : Finset G)
    (a b : Fin k → ((j : Fin J) → P j) × (Q × Bool)) : Fin (k + k) → Bool :=
  fun i => (closedColumnRows Q a b i).2.2

theorem closedColumn_encoding_word {J k : ℕ} {P : Fin J → Finset G} (Q : Finset G)
    (a b : Fin k → ((j : Fin J) → P j) × (Q × Bool)) :
    columnTupleWord (closedColumnAssignment Q a b) (closedColumnForward Q a b)
      (fun i => (closedColumnPadding Q a b i).val) =
      integerClosedWordCode Q (fun d => ∏ j, (d j).val) (a, b) := by
  rw [← closedColumnRows_word]
  simp only [columnTupleWord, columnTuple, closedColumnAssignment, closedColumnForward,
    closedColumnPadding, integerStepWord, List.map_ofFn, Function.comp_def]

end MWalksColumnClosedEncoding

section MWalksClosedTraceEncoding

open Finset

lemma columnTupleWord_reindex {J R S : ℕ} {P : Fin J → Finset G}
    (he : R = S) (w : ColumnPrimeAssignment J R P)
    (forward : Fin R → Bool) (padding : Fin R → G) :
    columnTupleWord (fun j i => w j (Fin.cast he.symm i))
      (fun i => forward (Fin.cast he.symm i)) (fun i => padding (Fin.cast he.symm i)) =
      columnTupleWord w forward padding := by
  subst S
  rfl

def closedTraceEncoding {J k : ℕ} {P : Fin J → Finset G} (Q : Finset G)
    (p : (Fin k → ((j : Fin J) → P j) × (Q × Bool)) ×
      (Fin k → ((j : Fin J) → P j) × (Q × Bool))) :
    (Fin (2 * k) → Bool) × (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) :=
  let castIndex : Fin (2 * k) → Fin (k + k) := Fin.cast (by omega)
  (fun i => closedColumnForward Q p.1 p.2 (castIndex i),
    (fun j i => closedColumnAssignment Q p.1 p.2 j (castIndex i),
      fun i => closedColumnPadding Q p.1 p.2 (castIndex i)))

theorem closedTraceEncoding_word {J k : ℕ} {P : Fin J → Finset G} (Q : Finset G)
    (p : (Fin k → ((j : Fin J) → P j) × (Q × Bool)) ×
      (Fin k → ((j : Fin J) → P j) × (Q × Bool))) :
    columnTupleWord (closedTraceEncoding Q p).2.1 (closedTraceEncoding Q p).1
      (fun i => ((closedTraceEncoding Q p).2.2 i).val) =
      integerClosedWordCode Q (fun d => ∏ j, (d j).val) p := by
  dsimp only [closedTraceEncoding]
  exact (columnTupleWord_reindex (show k + k = 2 * k by omega)
    (closedColumnAssignment Q p.1 p.2) (closedColumnForward Q p.1 p.2)
    (fun i => (closedColumnPadding Q p.1 p.2 i).val)).trans
      (closedColumn_encoding_word Q p.1 p.2)

end MWalksClosedTraceEncoding

section MWalksClosedTraceSummation

open Finset
open scoped Classical

noncomputable def closedTraceFiber {J k : ℕ} {P : Fin J → Finset G} (Q : Finset G)
    (F : Finset ((Fin k → ((j : Fin J) → P j) × (Q × Bool)) ×
      (Fin k → ((j : Fin J) → P j) × (Q × Bool)))) (forward : Fin (2 * k) → Bool) :
    Finset (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) :=
  (F.filter (fun p => (closedTraceEncoding Q p).1 = forward)).image
    (fun p => (closedTraceEncoding Q p).2)

lemma mem_closedTraceFiber {J k : ℕ} {P : Fin J → Finset G} (Q : Finset G)
    (F : Finset ((Fin k → ((j : Fin J) → P j) × (Q × Bool)) ×
      (Fin k → ((j : Fin J) → P j) × (Q × Bool)))) (forward : Fin (2 * k) → Bool)
    (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) :
    a ∈ closedTraceFiber Q F forward ↔
      ∃ p ∈ F, (closedTraceEncoding Q p).1 = forward ∧ (closedTraceEncoding Q p).2 = a := by
  simp only [closedTraceFiber, mem_image, mem_filter]
  constructor
  · rintro ⟨p, ⟨hp, hf⟩, ha⟩
    exact ⟨p, hp, hf, ha⟩
  · rintro ⟨p, hp, hf, ha⟩
    exact ⟨p, ⟨hp, hf⟩, ha⟩

lemma closedTraceFiber_word {J k : ℕ} {P : Fin J → Finset G} (Q : Finset G)
    (F : Finset ((Fin k → ((j : Fin J) → P j) × (Q × Bool)) ×
      (Fin k → ((j : Fin J) → P j) × (Q × Bool)))) (forward : Fin (2 * k) → Bool)
    (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q))
    (ha : a ∈ closedTraceFiber Q F forward) :
    ∃ p ∈ F, columnTupleWord a.1 forward (fun i => (a.2 i).val) =
      integerClosedWordCode Q (fun d => ∏ j, (d j).val) p := by
  obtain ⟨p, hp, hf, he⟩ := (mem_closedTraceFiber Q F forward a).mp ha
  refine ⟨p, hp, ?_⟩
  simpa only [hf, he] using closedTraceEncoding_word Q p

end MWalksClosedTraceSummation
