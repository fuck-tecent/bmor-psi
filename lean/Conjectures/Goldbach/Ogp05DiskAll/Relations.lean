import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Witness
import Conjectures.Goldbach.Ogp05DiskAll.OrderedTotals
import Conjectures.Goldbach.Ogp00ElliottAll.Trace18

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

section MBoundsLabeledPrimeWords

open Finset

structure LabeledPrimeWord (ι : Type*) where
  word : List SignedStep
  labels : Fin word.length → Finset ι

namespace LabeledPrimeWord

variable {ι : Type*} [DecidableEq ι]

def Realizes (w : LabeledPrimeWord ι) (value : ι → G) : Prop :=
  ∀ i, ∏ j ∈ w.labels i, value j = (w.word[i.val]'i.isLt).tuple

def monomial (w : LabeledPrimeWord ι) (h : G) (i : Fin w.word.length) : PrimeMonomial ι where
  coefficient := (if (w.word[i.val]'i.isLt).forward then 1 else -1) * (h : G) * (w.word[i.val]'i.isLt).padding
  labels := w.labels i

omit [DecidableEq ι] in
lemma monomial_eval (w : LabeledPrimeWord ι) (h : G) (value : ι → G)
    (hw : w.Realizes value) (i : Fin w.word.length) :
    (w.monomial h i).eval (fun j => (value j : G)) = wordStepDisplacement h w.word i := by
  rw [wordStepDisplacement_getElem h w.word i i.isLt]
  unfold monomial PrimeMonomial.eval SignedStep.displacement
  rw [hw i]

omit [DecidableEq ι] in
lemma label_iff_occurrence (w : LabeledPrimeWord ι) (value : ι → G)
    (hinj : Function.Injective value) (hprime : ∀ j, IsPrimaryPrime (value j))
    (hw : w.Realizes value) (y : ι) (i : Fin w.word.length) :
    y ∈ w.labels i ↔ TuplePrimeAt w.word (value y) i := by
  rw [tuplePrimeAt_iff_getElem w.word (value y) i i.isLt, ← hw i]
  constructor
  · intro hy
    exact ⟨hprime y, Finset.dvd_prod_of_mem value hy⟩
  · rintro ⟨_, hy⟩
    obtain ⟨j, hj, hyj⟩ := ((hprime y).2.dvd_finsetProd_iff value).mp hy
    have heq := hinj ((prime_dvd_prime_iff_eq (hprime y) (hprime j)).mp hyj)
    exact heq.symm ▸ hj

def intervalRelation (w : LabeledPrimeWord ι) (h : G) (a b : ℕ) (i : Fin w.word.length) : PrimeMonomial ι :=
  if a ≤ i.val ∧ i.val < b then w.monomial h i else ⟨0, ∅⟩

lemma intervalRelation_support (w : LabeledPrimeWord ι) (h : G) (a b : ℕ) (y : ι) :
    y ∈ primeRelationSupport (w.intervalRelation h a b) ↔
      ∃ i : Fin w.word.length, a ≤ i.val ∧ i.val < b ∧ y ∈ w.labels i := by
  simp only [primeRelationSupport, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hab : a ≤ i.val ∧ i.val < b
    · exact ⟨i, hab.1, hab.2, by simpa only [intervalRelation, ite_eq_left hab, monomial] using hi⟩
    · simp only [intervalRelation, ite_eq_right hab, notMem_empty] at hi
  · rintro ⟨i, hai, hib, hi⟩
    exact ⟨i, by simpa only [intervalRelation, ite_eq_left (And.intro hai hib), monomial] using hi⟩

end LabeledPrimeWord

lemma sum_fin_interval (n a b : ℕ) (D : ℕ → G) (hb : b ≤ n) :
    (∑ i : Fin n, if a ≤ i.val ∧ i.val < b then D i.val else 0) = ∑ i ∈ Ico a b, D i := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if a ≤ i ∧ i < b then D i else 0) n]
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range, mem_Ico]
  omega

namespace LabeledPrimeWord

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
lemma intervalRelation_eval (w : LabeledPrimeWord ι) (h : G) (a b : ℕ) (value : ι → G)
    (hw : w.Realizes value) (hb : b ≤ w.word.length) :
    primeRelationEval (w.intervalRelation h a b) (fun j => (value j : G)) =
      intervalDisplacement (wordStepDisplacement h w.word) a b := by
  unfold primeRelationEval
  have ht (i : Fin w.word.length) :
      (w.intervalRelation h a b i).eval (fun j => (value j : G)) =
        if a ≤ i.val ∧ i.val < b then wordStepDisplacement h w.word i.val else 0 := by
    by_cases hi : a ≤ i.val ∧ i.val < b
    · simp only [intervalRelation, ite_eq_left hi]
      exact w.monomial_eval h value hw i
    · simp only [intervalRelation, ite_eq_right hi, PrimeMonomial.eval, zero_mul]
  simp_rw [ht]
  exact sum_fin_interval _ _ _ _ hb

lemma intervalRelation_contribution (w : LabeledPrimeWord ι) (h : G) (a b : ℕ)
    (value : ι → G) (hinj : Function.Injective value) (hprime : ∀ j, IsPrimaryPrime (value j))
    (hw : w.Realizes value) (hb : b ≤ w.word.length) (y : ι) :
    primeRelationContribution (w.intervalRelation h a b) y (fun j => (value j : G)) =
      wordPrimeContribution h w.word (value y) a b := by
  classical
  unfold primeRelationContribution
  have ht (i : Fin w.word.length) :
      (if y ∈ (w.intervalRelation h a b i).labels
        then (w.intervalRelation h a b i).eval (fun j => (value j : G)) else 0) =
      if a ≤ i.val ∧ i.val < b then
        (if TuplePrimeAt w.word (value y) i.val then wordStepDisplacement h w.word i.val else 0)
      else 0 := by
    by_cases hi : a ≤ i.val ∧ i.val < b
    · simp only [intervalRelation, ite_eq_left hi, monomial]
      by_cases hy : y ∈ w.labels i
      · have hp := (w.label_iff_occurrence value hinj hprime hw y i).mp hy
        simp only [hy, hp, ite_true]
        exact w.monomial_eval h value hw i
      · have hp : ¬TuplePrimeAt w.word (value y) i.val := fun hp =>
          hy ((w.label_iff_occurrence value hinj hprime hw y i).mpr hp)
        simp only [hy, hp, ite_false]
    · simp only [intervalRelation, ite_eq_right hi, notMem_empty, ite_false]
  simp_rw [ht]
  unfold wordPrimeContribution
  exact sum_fin_interval w.word.length a b
    (fun i => if TuplePrimeAt w.word (value y) i then wordStepDisplacement h w.word i else 0) hb

end LabeledPrimeWord

end MBoundsLabeledPrimeWords

section MWalksWordRelations

open Finset

variable {ι τ σ : Type*} [DecidableEq ι] [Fintype τ] [Fintype σ]

def relationAdd (m : τ → PrimeMonomial ι) (n : σ → PrimeMonomial ι) : τ ⊕ σ → PrimeMonomial ι :=
  Sum.elim m n

def relationNeg (m : τ → PrimeMonomial ι) (t : τ) : PrimeMonomial ι :=
  ⟨-(m t).coefficient, (m t).labels⟩

omit [DecidableEq ι] in
lemma relationAdd_eval (m : τ → PrimeMonomial ι) (n : σ → PrimeMonomial ι) (x : ι → G) :
    primeRelationEval (relationAdd m n) x = primeRelationEval m x + primeRelationEval n x := by
  simp [primeRelationEval, relationAdd, Fintype.sum_sum_type]

omit [DecidableEq ι] in
lemma relationNeg_eval (m : τ → PrimeMonomial ι) (x : ι → G) :
    primeRelationEval (relationNeg m) x = -primeRelationEval m x := by
  simp [primeRelationEval, relationNeg, PrimeMonomial.eval]

lemma relationAdd_contribution (m : τ → PrimeMonomial ι) (n : σ → PrimeMonomial ι)
    (y : ι) (x : ι → G) :
    primeRelationContribution (relationAdd m n) y x =
      primeRelationContribution m y x + primeRelationContribution n y x := by
  simp only [primeRelationContribution, relationAdd, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  congr 1

lemma relationNeg_contribution (m : τ → PrimeMonomial ι) (y : ι) (x : ι → G) :
    primeRelationContribution (relationNeg m) y x = -primeRelationContribution m y x := by
  unfold primeRelationContribution
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro t _
  by_cases ht : y ∈ (m t).labels <;> simp [relationNeg, PrimeMonomial.eval, ht]

lemma relationAdd_support (m : τ → PrimeMonomial ι) (n : σ → PrimeMonomial ι) :
    primeRelationSupport (relationAdd m n) = primeRelationSupport m ∪ primeRelationSupport n := by
  ext y
  simp [primeRelationSupport, relationAdd, Sum.exists]

lemma relationNeg_support (m : τ → PrimeMonomial ι) :
    primeRelationSupport (relationNeg m) = primeRelationSupport m := rfl

namespace LabeledPrimeWord

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
lemma occurrence_has_label (w : LabeledPrimeWord ι) (value : ι → G)
    (hprime : ∀ j, IsPrimaryPrime (value j)) (hw : w.Realizes value)
    (p : G) (i : Fin w.word.length) (hp : TuplePrimeAt w.word p i) :
    ∃ c ∈ w.labels i, value c = p := by
  rw [tuplePrimeAt_iff_getElem w.word p i i.isLt, ← hw i] at hp
  obtain ⟨c, hc, hpc⟩ := (hp.1.2.dvd_finsetProd_iff value).mp hp.2
  exact ⟨c, hc, ((prime_dvd_prime_iff_eq hp.1 (hprime c)).mp hpc).symm⟩

lemma intervalRelation_not_mem (w : LabeledPrimeWord ι) (h : G) (a b : ℕ)
    (value : ι → G) (hinj : Function.Injective value) (hprime : ∀ j, IsPrimaryPrime (value j))
    (hw : w.Realizes value) (y : ι)
    (hno : ∀ r, a ≤ r → r < b → ¬TuplePrimeAt w.word (value y) r) :
    y ∉ primeRelationSupport (w.intervalRelation h a b) := by
  intro hy
  obtain ⟨r, har, hrb, hyr⟩ := (w.intervalRelation_support h a b y).mp hy
  exact hno r har hrb ((w.label_iff_occurrence value hinj hprime hw y r).mp hyr)

end LabeledPrimeWord

def comparisonRelation {ι : Type*} [DecidableEq ι]
    (main wi wj : LabeledPrimeWord ι) (h : G) (aj ai ri rj : ℕ) :=
  relationAdd (main.intervalRelation h aj ai)
    (relationAdd (wi.intervalRelation h 0 ri) (relationNeg (wj.intervalRelation h 0 rj)))

lemma comparisonRelation_eval {ι : Type*} [DecidableEq ι]
    (main wi wj : LabeledPrimeWord ι) (h : G) (aj ai ri rj : ℕ) (value : ι → G)
    (hm : main.Realizes value) (hi : wi.Realizes value) (hj : wj.Realizes value)
    (hai : ai ≤ main.word.length) (hri : ri ≤ wi.word.length) (hrj : rj ≤ wj.word.length) :
    primeRelationEval (comparisonRelation main wi wj h aj ai ri rj) (fun j => (value j : G)) =
      intervalDisplacement (wordStepDisplacement h main.word) aj ai +
        wordDisplacement h (wi.word.take ri) - wordDisplacement h (wj.word.take rj) := by
  rw [comparisonRelation, relationAdd_eval, relationAdd_eval, relationNeg_eval,
    main.intervalRelation_eval h aj ai value hm hai,
    wi.intervalRelation_eval h 0 ri value hi hri, wj.intervalRelation_eval h 0 rj value hj hrj]
  simp only [intervalDisplacement, Nat.Ico_zero_eq_range, wordDisplacement_take]
  ring

lemma comparisonRelation_contribution {ι : Type*} [DecidableEq ι]
    (main wi wj : LabeledPrimeWord ι) (h : G) (aj ai ri rj : ℕ) (value : ι → G)
    (hinj : Function.Injective value) (hprime : ∀ j, IsPrimaryPrime (value j))
    (hm : main.Realizes value) (hi : wi.Realizes value) (hj : wj.Realizes value)
    (hai : ai ≤ main.word.length) (hri : ri ≤ wi.word.length) (hrj : rj ≤ wj.word.length) (y : ι) :
    primeRelationContribution (comparisonRelation main wi wj h aj ai ri rj) y
        (fun j => (value j : G)) =
      wordPrimeContribution h main.word (value y) aj ai +
        wordPrimeContribution h wi.word (value y) 0 ri -
        wordPrimeContribution h wj.word (value y) 0 rj := by
  rw [comparisonRelation, relationAdd_contribution, relationAdd_contribution, relationNeg_contribution,
    main.intervalRelation_contribution h aj ai value hinj hprime hm hai y,
    wi.intervalRelation_contribution h 0 ri value hinj hprime hi hri y,
    wj.intervalRelation_contribution h 0 rj value hinj hprime hj hrj y]
  ring

lemma comparisonRelation_not_mem {ι : Type*} [DecidableEq ι]
    (main wi wj : LabeledPrimeWord ι) (h : G) (aj ai ri rj : ℕ) (value : ι → G)
    (hinj : Function.Injective value) (hprime : ∀ j, IsPrimaryPrime (value j))
    (hm : main.Realizes value) (hi : wi.Realizes value) (hj : wj.Realizes value) (y : ι)
    (hmain : ∀ r, aj ≤ r → r < ai → ¬TuplePrimeAt main.word (value y) r)
    (hwi : ∀ r, ¬TuplePrimeAt wi.word (value y) r)
    (hwj : ∀ r, ¬TuplePrimeAt wj.word (value y) r) :
    y ∉ primeRelationSupport (comparisonRelation main wi wj h aj ai ri rj) := by
  rw [comparisonRelation, relationAdd_support, relationAdd_support, relationNeg_support]
  simp only [mem_union, not_or]
  exact ⟨main.intervalRelation_not_mem h aj ai value hinj hprime hm y hmain,
    wi.intervalRelation_not_mem h 0 ri value hinj hprime hi y (fun r _ _ => hwi r),
    wj.intervalRelation_not_mem h 0 rj value hinj hprime hj y (fun r _ _ => hwj r)⟩

lemma comparisonRelation_event {ι : Type*} [DecidableEq ι]
    (main wi wj : LabeledPrimeWord ι) (h : G) (aj ai ri rj : ℕ) (value : ι → G)
    (hinj : Function.Injective value) (hprime : ∀ j, IsPrimaryPrime (value j))
    (hm : main.Realizes value) (hi : wi.Realizes value) (hj : wj.Realizes value)
    (hai : ai ≤ main.word.length) (haji : aj ≤ ai) (x : G) (selected control : ι)
    (hwi : PositiveWord h (x + wordDisplacement h (main.word.take ai)) wi.word)
    (hwj : PositiveWord h (x + wordDisplacement h (main.word.take aj)) wj.word)
    (hci : TuplePrimeAt wi.word (value control) ri)
    (hcj : TuplePrimeAt wj.word (value control) rj)
    (hnonzero : ¬(value control : G) ∣
      wordPrimeContribution h main.word (value selected) aj ai +
        wordPrimeContribution h wi.word (value selected) 0 ri -
        wordPrimeContribution h wj.word (value selected) 0 rj) :
    primeRelationEvent (comparisonRelation main wi wj h aj ai ri rj) selected control
      (fun j => (value j : G)) := by
  constructor
  · rw [comparisonRelation_eval main wi wj h aj ai ri rj value hm hi hj hai
      hci.index_lt.le hcj.index_lt.le]
    exact hwi.main_comparison_relation haji hwj hci hcj
  · apply primeRelation_coefficient_nondegenerate
    rw [comparisonRelation_contribution main wi wj h aj ai ri rj value hinj hprime hm hi hj
      hai hci.index_lt.le hcj.index_lt.le selected]
    exact hnonzero

end MWalksWordRelations

section MBoundsComparisonRelationSelection

open Finset

theorem select_earlier_comparison_relations {n : ℕ} {h : G} {ι : Type*} [DecidableEq ι]
    (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (value : ι → G) (hinj : Function.Injective value) (hprime : ∀ j, IsPrimaryPrime (value j))
    (hm : main.Realizes value) (hw : ∀ i, (word i).Realizes value)
    (hsq : ∀ i t, t ∈ (word i).word → Canonical t.tuple)
    (mark : Fin n → ι) (attachment position : Fin n → ℕ)
    (horder : Monotone attachment) (hbound : ∀ i, attachment i ≤ main.word.length)
    (hprivate : ∀ i j, j ≠ i → value (mark i) ∉ wordPrimeSupport (word j).word)
    (hmain : ∀ i v, TuplePrimeAt main.word (value (mark i)) v → v = position i)
    (x : G) (hpositive : ∀ i, PositiveWord h (x + wordDisplacement h
      (main.word.take (attachment i))) (word i).word)
    (R : Finset (Fin n)) (partner : R → Fin n) (hpartner : ∀ i, partner i < i.val)
    (ri rj : R → ℕ) (prime : R → G) (hpos : ∀ i : R, attachment i ≤ position i)
    (hocc : ∀ i : R, TuplePrimeAt (word i).word (prime i) (ri i))
    (hocc' : ∀ i : R, TuplePrimeAt (word (partner i)).word (prime i) (rj i))
    (hnonzero : ∀ i : R, ¬(prime i : G) ∣
      wordPrimeContribution h (word i).word (value (mark i)) 0 (ri i)) :
    ∃ control : R → ι,
      (∀ i : R, value (control i) = prime i ∧ control i ≠ mark i ∧
        primeRelationEvent
          (comparisonRelation main (word i) (word (partner i)) h
            (attachment (partner i)) (attachment i) (ri i) (rj i))
          (mark i) (control i) (fun z => (value z : G))) ∧
      ∀ i j : R, i.val < j.val →
        mark j ∉ primeRelationSupport
          (comparisonRelation main (word i) (word (partner i)) h
            (attachment (partner i)) (attachment i) (ri i) (rj i)) ∧
          control i ≠ mark j := by
  classical
  have hc (i : R) : ∃ c : ι, value c = prime i := by
    obtain ⟨c, _, hc⟩ := (word i).occurrence_has_label value hprime (hw i) (prime i)
      ⟨ri i, (hocc i).index_lt⟩ (hocc i)
    exact ⟨c, hc⟩
  choose control hcontrol using hc
  have hshared (i : R) : ∀ k, prime i ≠ value (mark k) := by
    apply shared_prime_ne_private (fun i => (word i).word) (fun i => value (mark i)) hprivate
      (ne_of_gt (hpartner i))
    · exact (mem_wordPrimeSupport_iff _ _ (hsq i)).mpr ⟨ri i, hocc i⟩
    · exact (mem_wordPrimeSupport_iff _ _ (hsq (partner i))).mpr ⟨rj i, hocc' i⟩
  refine ⟨control, ?_, ?_⟩
  · intro i
    refine ⟨hcontrol i, ?_, ?_⟩
    · intro heq
      exact hshared i i (by simpa only [heq] using (hcontrol i).symm)
    · apply comparisonRelation_event main (word i) (word (partner i)) h
        (attachment (partner i)) (attachment i) (ri i) (rj i) value hinj hprime hm
        (hw i) (hw (partner i)) (hbound i) (horder (hpartner i).le) x
        (mark i) (control i) (hpositive i) (hpositive (partner i))
        (by simpa only [hcontrol i] using hocc i)
        (by simpa only [hcontrol i] using hocc' i)
      rw [earlier_comparison_private_contribution main.word (fun i => (word i).word)
        (fun i => value (mark i)) attachment position hsq hprivate hmain
        (hpartner i) (hpos i) (ri i) (rj i)]
      simpa only [hcontrol i] using hnonzero i
  · intro i j hij
    have he := earlier_comparison_excludes_later (fun i => (word i).word)
      (fun i => value (mark i)) attachment position horder hprivate (hpartner i) hij (hpos j)
    constructor
    · apply comparisonRelation_not_mem main (word i) (word (partner i)) h
        (attachment (partner i)) (attachment i) (ri i) (rj i) value hinj hprime hm
        (hw i) (hw (partner i)) (mark j)
      · intro r har hri hpr
        exact he.2.2 r (mem_Ico.mpr ⟨har, hri⟩) (hmain j r hpr)
      · intro r hpr
        exact he.1 ((mem_wordPrimeSupport_iff _ _ (hsq i)).mpr ⟨r, hpr⟩)
      · intro r hpr
        exact he.2.1 ((mem_wordPrimeSupport_iff _ _ (hsq (partner i))).mpr ⟨r, hpr⟩)
    · intro heq
      exact hshared i j (by simpa only [heq] using (hcontrol i).symm)

theorem select_later_comparison_relations {n : ℕ} {h : G} {ι : Type*} [DecidableEq ι]
    (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (value : ι → G) (hinj : Function.Injective value) (hprime : ∀ j, IsPrimaryPrime (value j))
    (hm : main.Realizes value) (hw : ∀ i, (word i).Realizes value)
    (hsq : ∀ i t, t ∈ (word i).word → Canonical t.tuple)
    (mark : Fin n → ι) (attachment position : Fin n → ℕ)
    (horder : Monotone attachment) (hbound : ∀ i, attachment i ≤ main.word.length)
    (hprivate : ∀ i j, j ≠ i → value (mark i) ∉ wordPrimeSupport (word j).word)
    (hmain : ∀ i v, TuplePrimeAt main.word (value (mark i)) v → v = position i)
    (x : G) (hpositive : ∀ i, PositiveWord h (x + wordDisplacement h
      (main.word.take (attachment i))) (word i).word)
    (R : Finset (Fin n)) (partner : R → Fin n) (hpartner : ∀ i, i.val < partner i)
    (ri rj : R → ℕ) (prime : R → G) (hpos : ∀ i : R, position i < attachment i)
    (hocc : ∀ i : R, TuplePrimeAt (word i).word (prime i) (ri i))
    (hocc' : ∀ i : R, TuplePrimeAt (word (partner i)).word (prime i) (rj i))
    (hnonzero : ∀ i : R, ¬(prime i : G) ∣
      wordPrimeContribution h (word i).word (value (mark i)) 0 (ri i)) :
    ∃ control : R → ι,
      (∀ i : R, value (control i) = prime i ∧ control i ≠ mark i ∧
        primeRelationEvent
          (comparisonRelation main (word (partner i)) (word i) h
            (attachment i) (attachment (partner i)) (rj i) (ri i))
          (mark i) (control i) (fun z => (value z : G))) ∧
      ∀ i j : R, j.val < i.val →
        mark j ∉ primeRelationSupport
          (comparisonRelation main (word (partner i)) (word i) h
            (attachment i) (attachment (partner i)) (rj i) (ri i)) ∧
          control i ≠ mark j := by
  classical
  have hc (i : R) : ∃ c : ι, value c = prime i := by
    obtain ⟨c, _, hc⟩ := (word i).occurrence_has_label value hprime (hw i) (prime i)
      ⟨ri i, (hocc i).index_lt⟩ (hocc i)
    exact ⟨c, hc⟩
  choose control hcontrol using hc
  have hshared (i : R) : ∀ k, prime i ≠ value (mark k) := by
    apply shared_prime_ne_private (fun i => (word i).word) (fun i => value (mark i)) hprivate
      (ne_of_lt (hpartner i))
    · exact (mem_wordPrimeSupport_iff _ _ (hsq i)).mpr ⟨ri i, hocc i⟩
    · exact (mem_wordPrimeSupport_iff _ _ (hsq (partner i))).mpr ⟨rj i, hocc' i⟩
  refine ⟨control, ?_, ?_⟩
  · intro i
    refine ⟨hcontrol i, ?_, ?_⟩
    · intro heq
      exact hshared i i (by simpa only [heq] using (hcontrol i).symm)
    · apply comparisonRelation_event main (word (partner i)) (word i) h
        (attachment i) (attachment (partner i)) (rj i) (ri i) value hinj hprime hm
        (hw (partner i)) (hw i) (hbound (partner i)) (horder (hpartner i).le) x
        (mark i) (control i) (hpositive (partner i)) (hpositive i)
        (by simpa only [hcontrol i] using hocc' i)
        (by simpa only [hcontrol i] using hocc i)
      rw [later_comparison_private_contribution main.word (fun i => (word i).word)
        (fun i => value (mark i)) attachment position hsq hprivate hmain
        (hpartner i) (hpos i) (ri i) (rj i)]
      rw [dvd_neg]
      simpa only [hcontrol i] using hnonzero i
  · intro i j hji
    have he := later_comparison_excludes_earlier (fun i => (word i).word)
      (fun i => value (mark i)) attachment position horder hprivate (hpartner i) hji (hpos j)
    constructor
    · apply comparisonRelation_not_mem main (word (partner i)) (word i) h
        (attachment i) (attachment (partner i)) (rj i) (ri i) value hinj hprime hm
        (hw (partner i)) (hw i) (mark j)
      · intro r har hri hpr
        exact he.2.2 r (mem_Ico.mpr ⟨har, hri⟩) (hmain j r hpr)
      · intro r hpr
        exact he.2.1 ((mem_wordPrimeSupport_iff _ _ (hsq (partner i))).mpr ⟨r, hpr⟩)
      · intro r hpr
        exact he.1 ((mem_wordPrimeSupport_iff _ _ (hsq i)).mpr ⟨r, hpr⟩)
    · intro heq
      exact hshared i j (by simpa only [heq] using (hcontrol i).symm)

end MBoundsComparisonRelationSelection

section MBoundsInternalRelationSelection

open Finset

namespace LabeledPrimeWord

variable {ι : Type*} [DecidableEq ι]

theorem active_relation_with_control (w : LabeledPrimeWord ι) (h : G) (value : ι → G)
    (hinj : Function.Injective value) (hprime : ∀ j, IsPrimaryPrime (value j))
    (hw : w.Realizes value) (y : ι) (hy : ActivePrime h w.word (value y)) :
    ∃ c a b r, c ≠ y ∧ a ≤ b ∧ b ≤ w.word.length ∧
      TuplePrimeAt w.word (value c) r ∧
      primeRelationEvent (w.intervalRelation h a b) y c (fun j => (value j : G)) := by
  obtain ⟨p, a, b, hpy, hab, hb, ⟨r, hpr⟩, hdiv, hnonzero⟩ := hy.distinct_controller
  obtain ⟨c, _, hc⟩ := w.occurrence_has_label value hprime hw p ⟨r, hpr.index_lt⟩ hpr
  refine ⟨c, a, b, r, ?_, hab, hb, ?_, ?_, ?_⟩
  · intro heq
    exact hpy (by simpa only [heq] using hc.symm)
  · simpa only [hc] using hpr
  · rw [w.intervalRelation_eval h a b value hw hb]
    change (value c : G) ∣ _
    simpa only [hc] using hdiv
  · apply primeRelation_coefficient_nondegenerate
    rw [w.intervalRelation_contribution h a b value hinj hprime hw hb y]
    change ¬(value c : G) ∣ _
    simpa only [hc] using hnonzero

end LabeledPrimeWord

theorem select_internal_relations {κ ι : Type*} [Fintype κ] [LinearOrder κ]
    [DecidableEq ι] (word : κ → LabeledPrimeWord ι) (h : G) (value : ι → G)
    (hinj : Function.Injective value) (hprime : ∀ j, IsPrimaryPrime (value j))
    (hw : ∀ i, (word i).Realizes value)
    (hsq : ∀ i t, t ∈ (word i).word → Canonical t.tuple)
    (active : κ → G) (hactive : ∀ i, ActivePrime h (word i).word (active i))
    (hfresh : ∀ i j, i < j → active j ∉ wordPrimeSupport (word i).word) :
    ∃ selected control : κ → ι, ∃ left right : κ → ℕ,
      Function.Injective selected ∧
      (∀ i, value (selected i) = active i) ∧
      (∀ i, control i ≠ selected i ∧ left i ≤ right i ∧ right i ≤ (word i).word.length ∧
        primeRelationEvent ((word i).intervalRelation h (left i) (right i))
          (selected i) (control i) (fun j => (value j : G))) ∧
      ∀ i j, i < j →
        selected j ∉ primeRelationSupport ((word i).intervalRelation h (left i) (right i)) ∧
          control i ≠ selected j := by
  classical
  have hsel (i : κ) : ∃ y : ι, value y = active i := by
    have hm := (hactive i).mem_wordPrimeSupport (hsq i)
    obtain ⟨r, hr⟩ := (mem_wordPrimeSupport_iff _ _ (hsq i)).mp hm
    obtain ⟨y, _, hy⟩ := (word i).occurrence_has_label value hprime (hw i) (active i)
      ⟨r, hr.index_lt⟩ hr
    exact ⟨y, hy⟩
  choose selected hselected using hsel
  have hrel (i : κ) := (word i).active_relation_with_control h value hinj hprime (hw i)
    (selected i) (by simpa only [hselected i] using hactive i)
  choose control left right occurrence hc hl hr hocc hevent using hrel
  refine ⟨selected, control, left, right, ?_, hselected,
    (fun i => ⟨hc i, hl i, hr i, hevent i⟩), ?_⟩
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij' | hji'
    · apply hfresh i j hij'
      rw [← hselected j, ← hij, hselected i]
      exact (hactive i).mem_wordPrimeSupport (hsq i)
    · apply hfresh j i hji'
      rw [← hselected i, hij, hselected j]
      exact (hactive j).mem_wordPrimeSupport (hsq j)
  · intro i j hij
    have hnot : ∀ r, ¬TuplePrimeAt (word i).word (value (selected j)) r := by
      intro r hpr
      apply hfresh i j hij
      rw [← hselected j]
      exact (mem_wordPrimeSupport_iff _ _ (hsq i)).mpr ⟨r, hpr⟩
    refine ⟨(word i).intervalRelation_not_mem h (left i) (right i) value hinj hprime
      (hw i) (selected j) (fun r _ _ => hnot r), ?_⟩
    intro heq
    exact hnot (occurrence i) (by simpa only [← heq] using hocc i)

end MBoundsInternalRelationSelection

section MBoundsRelationReindex

open Finset

variable {ι τ σ : Type*} [DecidableEq ι] [Fintype τ] [Fintype σ]

omit [DecidableEq ι] in
lemma primeRelationEval_reindex (e : τ ≃ σ) (m : τ → PrimeMonomial ι)
    (n : σ → PrimeMonomial ι) (hm : ∀ i, n (e i) = m i) (x : ι → G) :
    primeRelationEval n x = primeRelationEval m x := by
  unfold primeRelationEval
  rw [← e.sum_comp (fun i => (n i).eval x)]
  exact sum_congr rfl (fun i _ => by rw [hm])

lemma primeRelationCoefficient_reindex (e : τ ≃ σ) (m : τ → PrimeMonomial ι)
    (n : σ → PrimeMonomial ι) (hm : ∀ i, n (e i) = m i) (y : ι) (x : ι → G) :
    primeRelationCoefficient n y x = primeRelationCoefficient m y x := by
  unfold primeRelationCoefficient
  rw [← e.sum_comp (fun i => (n i).coefficientAt y x)]
  exact sum_congr rfl (fun i _ => by rw [hm])

lemma primeRelationSupport_reindex (e : τ ≃ σ) (m : τ → PrimeMonomial ι)
    (n : σ → PrimeMonomial ι) (hm : ∀ i, n (e i) = m i) :
    primeRelationSupport n = primeRelationSupport m := by
  ext y
  simp only [primeRelationSupport, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    exact ⟨j, by simpa only [hm] using hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨e i, by simpa only [hm] using hi⟩

lemma primeRelationEvent_reindex (e : τ ≃ σ) (m : τ → PrimeMonomial ι)
    (n : σ → PrimeMonomial ι) (hm : ∀ i, n (e i) = m i)
    (selected control : ι) (x : ι → G) :
    primeRelationEvent n selected control x ↔ primeRelationEvent m selected control x := by
  unfold primeRelationEvent
  rw [primeRelationEval_reindex e m n hm, primeRelationCoefficient_reindex e m n hm]

end MBoundsRelationReindex
