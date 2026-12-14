import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Step
import Conjectures.Goldbach.Ogp00ElliottAll.Trace13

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

abbrev CrudeWordCode := DyadicChowlaOai007.TwoPointCorrelations.CrudeWordCode

section MBoundsPrimeSlotCode

open Finset
open scoped Classical

structure PrimeSlotData (R N : ℕ) where
  forward : Fin R → Bool
  row : Fin N → Fin R
  isPadding : Fin N → Bool
  prime : Fin N → G

namespace PrimeSlotData

variable {R N : ℕ}

def slots (a : PrimeSlotData R N) (i : Fin R) (b : Bool) : Finset (Fin N) :=
  univ.filter (fun j => a.row j = i ∧ a.isPadding j = b)

def factor (a : PrimeSlotData R N) (i : Fin R) (b : Bool) : G :=
  ∏ j ∈ a.slots i b, a.prime j

def word (a : PrimeSlotData R N) : List SignedStep :=
  List.ofFn (fun i => ⟨a.forward i, a.factor i false, a.factor i true⟩)

noncomputable def code (a : PrimeSlotData R N) : CrudeWordCode R N R :=
  (a.forward, columnRepresentative a.prime ∅, a.row, a.isPadding)

lemma code_class_eq_iff (a : PrimeSlotData R N) (i j : Fin N) :
    a.code.2.1 i = a.code.2.1 j ↔ a.prime i = a.prime j :=
  columnRepresentative_eq_iff a.prime ∅ i j

lemma code_class_prime (a : PrimeSlotData R N) (i : Fin N) :
    a.prime (a.code.2.1 i) = a.prime i :=
  columnRepresentative_label a.prime ∅ i

end PrimeSlotData

namespace CrudeWordCode

variable {R N : ℕ}

def usedClasses (c : CrudeWordCode R N R) : Finset (Fin N) := univ.image c.2.1

def classAt (c : CrudeWordCode R N R) (i : Fin N) : c.usedClasses :=
  ⟨c.2.1 i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩

def primeData (c : CrudeWordCode R N R) (value : c.usedClasses → G) : PrimeSlotData R N where
  forward := c.1
  row := c.2.2.1
  isPadding := c.2.2.2
  prime i := value (c.classAt i)

def numericalWord (c : CrudeWordCode R N R) (value : c.usedClasses → G) : List SignedStep :=
  (c.primeData value).word

lemma primeData_encode (a : PrimeSlotData R N) :
    a.code.primeData (fun c => a.prime c.val) = a := by
  cases a with
  | mk forward row isPadding prime =>
      unfold primeData PrimeSlotData.code
      congr 1
      funext i
      exact columnRepresentative_label prime ∅ i

lemma numericalWord_encode (a : PrimeSlotData R N) :
    a.code.numericalWord (fun c => a.prime c.val) = a.word := by
  exact congrArg PrimeSlotData.word (primeData_encode a)

lemma numericalWord_length (c : CrudeWordCode R N R) (value : c.usedClasses → G) :
    (c.numericalWord value).length = R := by
  simp [numericalWord, PrimeSlotData.word]

lemma numericalWord_get (c : CrudeWordCode R N R) (value : c.usedClasses → G) (i : Fin R) :
    (c.numericalWord value)[i.val]'(by rw [numericalWord_length]; exact i.isLt) =
      ⟨c.1 i,
        ∏ j ∈ univ.filter (fun j => c.2.2.1 j = i ∧ c.2.2.2 j = false), value (c.classAt j),
        ∏ j ∈ univ.filter (fun j => c.2.2.1 j = i ∧ c.2.2.2 j = true), value (c.classAt j)⟩ := by
  simp [numericalWord, PrimeSlotData.word, PrimeSlotData.factor, PrimeSlotData.slots, primeData]
  constructor <;> congr 1

end CrudeWordCode

end MBoundsPrimeSlotCode

section MBoundsActualPrimeSlots

open Finset
open scoped Classical

variable {R : ℕ}

abbrev ActualPrimeSlot (w : Fin R → SignedStep) :=
  Σ i : Fin R, (w i).tuple.primeFactors ⊕ (w i).padding.primeFactors

def actualSlotPrime (w : Fin R → SignedStep) (s : ActualPrimeSlot w) : G :=
  match s.2 with
  | .inl p => p.val
  | .inr p => p.val

def actualSlotKind (w : Fin R → SignedStep) (s : ActualPrimeSlot w) : Bool :=
  match s.2 with
  | .inl _ => false
  | .inr _ => true

lemma actualSlotPrime_prime (w : Fin R → SignedStep) (s : ActualPrimeSlot w) :
    IsPrimaryPrime (actualSlotPrime w s) := by
  rcases s with ⟨i, p | p⟩
  · exact prime_of_mem_primeFactors p.property
  · exact prime_of_mem_primeFactors p.property

lemma actualPrimeSlot_card_ge (w : Fin R → SignedStep)
    (hused : ∀ i, 1 ≤ (w i).tuple.primeFactors.card + (w i).padding.primeFactors.card) :
    R ≤ Fintype.card (ActualPrimeSlot w) := by
  have hs := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin R))) => hused i)
  simpa only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_coe,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using hs

theorem actualPrimeSlot_card_le (w : Fin R → SignedStep) (J M : ℕ)
    (hJ : ∀ i, (w i).tuple.primeFactors.card ≤ J)
    (hM : ∀ i, (w i).padding.primeFactors.card ≤ M) :
    Fintype.card (ActualPrimeSlot w) ≤ R * (J + M) := by
  rw [Fintype.card_sigma]
  calc
    _ = ∑ i : Fin R, ((w i).tuple.primeFactors.card + (w i).padding.primeFactors.card) := by
      simp only [Fintype.card_sum, Fintype.card_coe]
    _ ≤ ∑ _i : Fin R, (J + M) := sum_le_sum (fun i _ => Nat.add_le_add (hJ i) (hM i))
    _ = _ := by simp

noncomputable def actualPrimeSlotEquiv (w : Fin R → SignedStep) :
    ActualPrimeSlot w ≃ Fin (Fintype.card (ActualPrimeSlot w)) :=
  Fintype.equivFin (ActualPrimeSlot w)

noncomputable def actualPrimeSlotData (w : Fin R → SignedStep) :
    PrimeSlotData R (Fintype.card (ActualPrimeSlot w)) where
  forward i := (w i).forward
  row j := ((actualPrimeSlotEquiv w).symm j).1
  isPadding j := actualSlotKind w ((actualPrimeSlotEquiv w).symm j)
  prime j := actualSlotPrime w ((actualPrimeSlotEquiv w).symm j)

lemma actualSlot_factor (w : Fin R → SignedStep) (i : Fin R) (b : Bool)
    (ht : Canonical (w i).tuple) (hq : Canonical (w i).padding) :
    (∏ s : ActualPrimeSlot w,
      if s.1 = i ∧ actualSlotKind w s = b then actualSlotPrime w s else 1) =
        if b then (w i).padding else (w i).tuple := by
  rw [Fintype.prod_sigma]
  rw [prod_eq_single i]
  · rw [Fintype.prod_sum_type]
    cases b
    · have hp := (Finset.prod_coe_sort (s := (w i).tuple.primeFactors)
        (f := fun p : G => p)).trans (prod_primeFactors_of_squarefree ht)
      simpa [actualSlotKind, actualSlotPrime] using hp
    · have hp := (Finset.prod_coe_sort (s := (w i).padding.primeFactors)
        (f := fun p : G => p)).trans (prod_primeFactors_of_squarefree hq)
      simpa [actualSlotKind, actualSlotPrime] using hp
  · intro j _ hji
    simp only [hji, false_and, ite_false, prod_const_one]
  · simp

lemma actualPrimeSlotData_factor (w : Fin R → SignedStep) (i : Fin R) (b : Bool)
    (ht : Canonical (w i).tuple) (hq : Canonical (w i).padding) :
    (actualPrimeSlotData w).factor i b = if b then (w i).padding else (w i).tuple := by
  have he := (actualPrimeSlotEquiv w).symm.prod_comp
    (fun s : ActualPrimeSlot w =>
      if s.1 = i ∧ actualSlotKind w s = b then actualSlotPrime w s else 1)
  calc
    _ = ∏ s : ActualPrimeSlot w,
        if s.1 = i ∧ actualSlotKind w s = b then actualSlotPrime w s else 1 := by
      unfold PrimeSlotData.factor PrimeSlotData.slots
      rw [prod_filter]
      refine Eq.trans ?_ he
      apply prod_congr rfl
      intro j _
      dsimp only [actualPrimeSlotData]
      congr 1
    _ = _ := actualSlot_factor w i b ht hq

theorem actualPrimeSlotData_word (w : Fin R → SignedStep)
    (ht : ∀ i, Canonical (w i).tuple) (hq : ∀ i, Canonical (w i).padding) :
    (actualPrimeSlotData w).word = List.ofFn w := by
  unfold PrimeSlotData.word
  congr 1
  funext i
  rw [actualPrimeSlotData_factor w i false (ht i) (hq i),
    actualPrimeSlotData_factor w i true (ht i) (hq i)]
  cases he : w i
  simp [actualPrimeSlotData, he]

theorem actual_word_code (w : Fin R → SignedStep)
    (ht : ∀ i, Canonical (w i).tuple) (hq : ∀ i, Canonical (w i).padding) :
    ∃ c : CrudeWordCode R (Fintype.card (ActualPrimeSlot w)) R,
      ∃ value : c.usedClasses → G, c.numericalWord value = List.ofFn w := by
  refine ⟨(actualPrimeSlotData w).code, (fun c => (actualPrimeSlotData w).prime c.val), ?_⟩
  rw [CrudeWordCode.numericalWord_encode]
  exact actualPrimeSlotData_word w ht hq

end MBoundsActualPrimeSlots
