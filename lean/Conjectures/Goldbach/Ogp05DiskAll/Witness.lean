import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Holes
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

section MWalksWitnessSupport

open Finset

def wordPrimeSupport : List SignedStep → Finset G
  | [] => ∅
  | a :: w => a.tuple.primeFactors ∪ wordPrimeSupport w

lemma mem_wordPrimeSupport (p : G) (w : List SignedStep) :
    p ∈ wordPrimeSupport w ↔ ∃ a ∈ w, p ∈ a.tuple.primeFactors := by
  induction w with
  | nil => simp [wordPrimeSupport]
  | cons a w ih => simp only [wordPrimeSupport, mem_union, ih, List.mem_cons]; aesop

lemma mem_wordPrimeSupport_iff (p : G) (w : List SignedStep)
    (hsq : ∀ a ∈ w, Canonical a.tuple) :
    p ∈ wordPrimeSupport w ↔ ∃ i, TuplePrimeAt w p i := by
  rw [mem_wordPrimeSupport]
  constructor
  · rintro ⟨a, ha, hp⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
    have hprime := mem_primeFactors.mp hp
    exact ⟨i, hprime.1, a, hi, hprime.2.1⟩
  · rintro ⟨i, hp, a, hi, hpa⟩
    have ha : a ∈ w := List.mem_iff_getElem?.mpr ⟨i, hi⟩
    exact ⟨a, ha, mem_primeFactors.mpr ⟨hp, hpa, (hsq a ha).ne_zero⟩⟩

lemma wordPrimeSupport_card_le (w : List SignedStep) (J : ℕ)
    (hcard : ∀ a ∈ w, a.tuple.primeFactors.card ≤ J) :
    (wordPrimeSupport w).card ≤ w.length * J := by
  induction w with
  | nil => simp [wordPrimeSupport]
  | cons a w ih =>
      have hw := ih (fun b hb => hcard b (List.mem_cons_of_mem a hb))
      have ha := hcard a (List.mem_cons_self)
      calc
        (wordPrimeSupport (a :: w)).card ≤ a.tuple.primeFactors.card + (wordPrimeSupport w).card :=
          Finset.card_union_le _ _
        _ ≤ J + w.length * J := Nat.add_le_add ha hw
        _ = (a :: w).length * J := by simp [Nat.add_mul, Nat.add_comm]

def wordCoordinateSupport {ι : Type*} [Fintype ι] (prime : ι → G) (w : List SignedStep) : Finset ι :=
  Finset.univ.filter (fun i => prime i ∈ wordPrimeSupport w)

lemma wordCoordinateSupport_card_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prime : ι → G) (hinj : Function.Injective prime) (w : List SignedStep) (J : ℕ)
    (hcard : ∀ a ∈ w, a.tuple.primeFactors.card ≤ J) :
    (wordCoordinateSupport prime w).card ≤ w.length * J := by
  apply (Finset.card_le_card_of_injOn prime ?_ (fun _ _ _ _ heq => hinj heq)).trans
    (wordPrimeSupport_card_le w J hcard)
  intro i hi
  exact (Finset.mem_filter.mp hi).2

lemma bounded_wordCoordinateSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prime : ι → G) (hinj : Function.Injective prime) (w : List SignedStep) (s J : ℕ)
    (hlen : w.length ≤ s) (hcard : ∀ a ∈ w, a.tuple.primeFactors.card ≤ J) :
    (wordCoordinateSupport prime w).card ≤ s * J :=
  (wordCoordinateSupport_card_le prime hinj w J hcard).trans (Nat.mul_le_mul_right J hlen)

theorem numerical_witness_cover {ι W A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype W] [DecidableEq W] (prime : ι → G) (hinj : Function.Injective prime)
    (word : W → List SignedStep) (I : W → (ι → A) → Bool) (a x : ι → A)
    (hdepends : ∀ w, DependsOn (wordCoordinateSupport prime (word w)) (I w))
    (hnonzero : mixedDifference a (witnessAvoidance I) x ≠ 0)
    (s J T : ℕ) (hlen : ∀ w, (word w).length ≤ s)
    (hsq : ∀ w t, t ∈ word w → Canonical t.tuple)
    (hcard : ∀ w t, t ∈ word w → t.tuple.primeFactors.card ≤ J)
    (hT : T * (s * J) < Fintype.card ι) :
    ∃ R : Finset W, R.card = T ∧ ∃ H : Finset ι,
      (∀ w ∈ R, I w (forceCoordinates H a x) = true) ∧
      ∃ mark : R → ι, Function.Injective mark ∧
        ∀ w : R, (∃ i, TuplePrimeAt (word w) (prime (mark w)) i) ∧
          ∀ v ∈ R, v ≠ w → ¬∃ i, TuplePrimeAt (word v) (prime (mark w)) i := by
  obtain ⟨R, hR, H, hI, mark, hinjmark, hmark⟩ :=
    mixedDifference_private_witnesses (fun w => wordCoordinateSupport prime (word w))
      I hdepends a x hnonzero (s * J) T
      (fun w => bounded_wordCoordinateSupport prime hinj (word w) s J (hlen w) (hcard w)) hT
  refine ⟨R, hR, H, hI, mark, hinjmark, ?_⟩
  intro w
  constructor
  · apply (mem_wordPrimeSupport_iff _ _ (hsq w)).mp
    exact (Finset.mem_filter.mp (hmark w).1).2
  · intro v hv hne hocc
    apply (hmark w).2 v hv hne
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (mem_wordPrimeSupport_iff _ _ (hsq v)).mpr hocc⟩

end MWalksWitnessSupport

section MWalksWitnessOrdering

open Finset

lemma exists_monotone_enumeration {W : Type*} [Fintype W]
    (attachment : W → ℕ) (n : ℕ) (hcard : Fintype.card W = n) :
    ∃ e : Fin n ≃ W, Monotone (fun i => attachment (e i)) := by
  classical
  let e₀ : Fin n ≃ W := (Fintype.equivFinOfCardEq hcard).symm
  let f : Fin n → ℕ := fun i => attachment (e₀ i)
  exact ⟨(Tuple.sort f).trans e₀, Tuple.monotone_sort f⟩

theorem ordered_numerical_witness_cover {ι W A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    (prime : ι → G) (hinj : Function.Injective prime)
    (word : W → List SignedStep) (attachment : W → ℕ)
    (I : W → (ι → A) → Bool) (a x : ι → A)
    (hdepends : ∀ w, DependsOn (wordCoordinateSupport prime (word w)) (I w))
    (hnonzero : mixedDifference a (witnessAvoidance I) x ≠ 0)
    (s J T : ℕ) (hlen : ∀ w, (word w).length ≤ s)
    (hsq : ∀ w t, t ∈ word w → Canonical t.tuple)
    (hcard : ∀ w t, t ∈ word w → t.tuple.primeFactors.card ≤ J)
    (hT : T * (s * J) < Fintype.card ι) :
    ∃ index : Fin T → W, Function.Injective index ∧
      Monotone (fun i => attachment (index i)) ∧ ∃ H : Finset ι,
      (∀ i, I (index i) (forceCoordinates H a x) = true) ∧
      ∃ mark : Fin T → ι, Function.Injective mark ∧
        ∀ i, (∃ r, TuplePrimeAt (word (index i)) (prime (mark i)) r) ∧
          ∀ j, j ≠ i → ¬∃ r, TuplePrimeAt (word (index j)) (prime (mark i)) r := by
  classical
  obtain ⟨R, hR, H, hI, mark, hmark, hprivate⟩ := numerical_witness_cover
    prime hinj word I a x hdepends hnonzero s J T hlen hsq hcard hT
  obtain ⟨e, he⟩ := exists_monotone_enumeration (fun i : R => attachment i.val) T
    (by simpa only [Fintype.card_coe] using hR)
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, he, H,
    fun i => hI (e i) (e i).property, fun i => mark (e i), hmark.comp e.injective, ?_⟩
  intro i
  refine ⟨(hprivate (e i)).1, ?_⟩
  intro j hji
  apply (hprivate (e i)).2 (e j) (e j).property
  exact fun hij => hji (e.injective (Subtype.ext hij))

end MWalksWitnessOrdering

section MWalksWitnessSelection

open Finset

noncomputable def freshActiveBefore {n : ℕ} (h : G) (word : Fin n → List SignedStep)
    (i : Fin n) : Prop :=
  ∃ z, ActivePrime h (word i) z ∧ ∀ j : Fin n, j < i → z ∉ wordPrimeSupport (word j)

noncomputable def freshActiveAfter {n : ℕ} (h : G) (word : Fin n → List SignedStep)
    (i : Fin n) : Prop :=
  ∃ z, ActivePrime h (word i) z ∧ ∀ j : Fin n, i < j → z ∉ wordPrimeSupport (word j)

theorem select_witness_relations {n K : ℕ} {h : G} {s J : ℕ} {supply : G → G → Prop}
    (word : Fin n → List SignedStep) (mark : Fin n → G)
    (attachment position : Fin n → ℕ)
    (hsize : 4 * K ≤ n + 3)
    (hminimal : ∀ i, MinimalWord (ForwardProhibited h s supply) (word i))
    (hsq : ∀ i t, t ∈ word i → Canonical t.tuple)
    (hcard : ∀ i t, t ∈ word i → t.tuple.primeFactors.card = J)
    (hsupport : ∀ i p j, TuplePrimeAt (word i) p j →
      ¬p ∣ h ∧ ∀ t ∈ word i, ¬p ∣ t.padding)
    (hmark : ∀ i, mark i ∈ wordPrimeSupport (word i))
    (hprivate : ∀ i j, j ≠ i → mark i ∉ wordPrimeSupport (word j)) :
    ∃ R : Finset (Fin n), K ≤ R.card ∧
      ((∀ i ∈ R, freshActiveBefore h word i) ∨
       (∀ i ∈ R, freshActiveAfter h word i) ∨
       (∀ i ∈ R, attachment i ≤ position i ∧
         ∃ z r j, j < i ∧ ActivePrime h (word i) z ∧ TuplePrimeAt (word i) z r ∧
           ¬(z : G) ∣ wordPrimeContribution h (word i) (mark i) 0 r ∧
           z ∈ wordPrimeSupport (word j)) ∨
       (∀ i ∈ R, position i < attachment i ∧
         ∃ z r j, i < j ∧ ActivePrime h (word i) z ∧ TuplePrimeAt (word i) z r ∧
           ¬(z : G) ∣ wordPrimeContribution h (word i) (mark i) 0 r ∧
           z ∈ wordPrimeSupport (word j))) := by
  classical
  let B : Finset (Fin n) := univ.filter (freshActiveBefore h word)
  let A : Finset (Fin n) := univ.filter (freshActiveAfter h word)
  let C : Finset (Fin n) := univ.filter (fun i =>
    i ∉ B ∧ i ∉ A ∧ attachment i ≤ position i)
  let D : Finset (Fin n) := univ.filter (fun i =>
    i ∉ B ∧ i ∉ A ∧ position i < attachment i)
  have hcover : B ∪ A ∪ C ∪ D = univ := by
    apply Finset.eq_univ_of_forall
    intro i
    by_cases hiB : i ∈ B
    · simp only [mem_union]; tauto
    by_cases hiA : i ∈ A
    · simp only [mem_union]; tauto
    by_cases hi : attachment i ≤ position i
    · have hiC : i ∈ C := mem_filter.mpr ⟨mem_univ _, hiB, hiA, hi⟩
      simp only [mem_union]; tauto
    · have hiD : i ∈ D := mem_filter.mpr ⟨mem_univ _, hiB, hiA, by omega⟩
      simp only [mem_union]; tauto
  have hcount : n ≤ B.card + A.card + C.card + D.card := by
    have hBA := card_union_le B A
    have hBAC := card_union_le (B ∪ A) C
    have hBACD := card_union_le (B ∪ A ∪ C) D
    rw [hcover, card_univ, Fintype.card_fin] at hBACD
    omega
  have hcompare (i : Fin n) (hiB : i ∉ B) (hiA : i ∉ A) :
      ∃ z r, ActivePrime h (word i) z ∧ TuplePrimeAt (word i) z r ∧
        ¬(z : G) ∣ wordPrimeContribution h (word i) (mark i) 0 r ∧
        (∃ j : Fin n, j < i ∧ z ∈ wordPrimeSupport (word j)) ∧
        (∃ j : Fin n, i < j ∧ z ∈ wordPrimeSupport (word j)) := by
    have hnotactive : ¬ActivePrime h (word i) (mark i) := by
      intro ha
      apply hiB
      exact mem_filter.mpr ⟨mem_univ _, mark i, ha,
        fun j hji => hprivate i j (ne_of_lt hji)⟩
    have hocc := (mem_wordPrimeSupport_iff (mark i) (word i) (hsq i)).mp (hmark i)
    rcases (hminimal i).active_dichotomy_of_squarefree (hsq i) (hcard i) (hsupport i)
      (mark i) hocc with ha | ⟨z, r, hz, hzr, hn⟩
    · exact False.elim (hnotactive ha)
    · refine ⟨z, r, hz, hzr, hn, ?_, ?_⟩
      · by_contra! hj
        exact hiB (mem_filter.mpr ⟨mem_univ _, z, hz, hj⟩)
      · by_contra! hj
        exact hiA (mem_filter.mpr ⟨mem_univ _, z, hz, hj⟩)
  by_cases hB : K ≤ B.card
  · exact ⟨B, hB, Or.inl (fun i hi => (mem_filter.mp hi).2)⟩
  by_cases hA : K ≤ A.card
  · exact ⟨A, hA, Or.inr (Or.inl (fun i hi => (mem_filter.mp hi).2))⟩
  by_cases hC : K ≤ C.card
  · refine ⟨C, hC, Or.inr (Or.inr (Or.inl ?_))⟩
    intro i hi
    rcases (mem_filter.mp hi).2 with ⟨hiB, hiA, htime⟩
    obtain ⟨z, r, hz, hzr, hn, ⟨j, hji, hzj⟩, _⟩ := hcompare i hiB hiA
    exact ⟨htime, z, r, j, hji, hz, hzr, hn, hzj⟩
  · have hD : K ≤ D.card := by omega
    refine ⟨D, hD, Or.inr (Or.inr (Or.inr ?_))⟩
    intro i hi
    rcases (mem_filter.mp hi).2 with ⟨hiB, hiA, htime⟩
    obtain ⟨z, r, hz, hzr, hn, _, ⟨j, hij, hzj⟩⟩ := hcompare i hiB hiA
    exact ⟨htime, z, r, j, hij, hz, hzr, hn, hzj⟩

lemma wordPrimeContribution_zero_of_not_mem (h : G) (w : List SignedStep) (p : G) (a b : ℕ)
    (hsq : ∀ t ∈ w, Canonical t.tuple) (hp : p ∉ wordPrimeSupport w) :
    wordPrimeContribution h w p a b = 0 := by
  classical
  unfold wordPrimeContribution
  apply sum_eq_zero
  intro i _
  have hnot : ¬TuplePrimeAt w p i := fun hpi =>
    hp ((mem_wordPrimeSupport_iff p w hsq).mpr ⟨i, hpi⟩)
  simp only [hnot, ite_false]

lemma ActivePrime.mem_wordPrimeSupport {h p : G} {w : List SignedStep}
    (hp : ActivePrime h w p) (hsq : ∀ t ∈ w, Canonical t.tuple) :
    p ∈ wordPrimeSupport w := by
  by_contra hnot
  obtain ⟨c, a, b, _, _, _, _, hnonzero⟩ := hp
  apply hnonzero
  rw [wordPrimeContribution_zero_of_not_mem h w p a b hsq hnot]
  exact dvd_zero _

theorem select_fresh_before_labels {n : ℕ} {h : G} (word : Fin n → List SignedStep)
    (R : Finset (Fin n)) (hsq : ∀ i t, t ∈ word i → Canonical t.tuple)
    (hfresh : ∀ i ∈ R, freshActiveBefore h word i) :
    ∃ z : R → G, Function.Injective z ∧
      (∀ i : R, ActivePrime h (word i) (z i)) ∧
      ∀ i j : R, i.val < j.val → z j ∉ wordPrimeSupport (word i) := by
  classical
  have hex (i : R) : ∃ z, ActivePrime h (word i) z ∧
      ∀ j : Fin n, j < i.val → z ∉ wordPrimeSupport (word j) := hfresh i i.property
  choose z hz using hex
  refine ⟨z, ?_, (fun i => (hz i).1), fun i j hij => (hz j).2 i hij⟩
  intro i j heq
  apply Subtype.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact (hz j).2 i hij (heq ▸ (hz i).1.mem_wordPrimeSupport (hsq i))
  · exact (hz i).2 j hji (heq.symm ▸ (hz j).1.mem_wordPrimeSupport (hsq j))

theorem select_fresh_after_labels {n : ℕ} {h : G} (word : Fin n → List SignedStep)
    (R : Finset (Fin n)) (hsq : ∀ i t, t ∈ word i → Canonical t.tuple)
    (hfresh : ∀ i ∈ R, freshActiveAfter h word i) :
    ∃ z : R → G, Function.Injective z ∧
      (∀ i : R, ActivePrime h (word i) (z i)) ∧
      ∀ i j : R, j.val < i.val → z j ∉ wordPrimeSupport (word i) := by
  classical
  have hex (i : R) : ∃ z, ActivePrime h (word i) z ∧
      ∀ j : Fin n, i.val < j → z ∉ wordPrimeSupport (word j) := hfresh i i.property
  choose z hz using hex
  refine ⟨z, ?_, (fun i => (hz i).1), fun i j hji => (hz j).2 i hji⟩
  intro i j heq
  apply Subtype.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact (hz i).2 j hij (heq.symm ▸ (hz j).1.mem_wordPrimeSupport (hsq j))
  · exact (hz j).2 i hji (heq ▸ (hz i).1.mem_wordPrimeSupport (hsq i))

lemma shared_prime_ne_private {n : ℕ} (word : Fin n → List SignedStep)
    (mark : Fin n → G)
    (hprivate : ∀ i j, j ≠ i → mark i ∉ wordPrimeSupport (word j))
    {i j : Fin n} (hij : i ≠ j) {z : G}
    (hi : z ∈ wordPrimeSupport (word i)) (hj : z ∈ wordPrimeSupport (word j)) :
    ∀ k, z ≠ mark k := by
  intro k heq
  by_cases hki : k = i
  · subst k
    exact hprivate i j hij.symm (heq ▸ hj)
  · exact hprivate k i (fun heq => hki heq.symm) (heq ▸ hi)

lemma earlier_comparison_excludes_later {n : ℕ} (word : Fin n → List SignedStep)
    (mark : Fin n → G) (attachment position : Fin n → ℕ)
    (horder : Monotone attachment)
    (hprivate : ∀ i j, j ≠ i → mark i ∉ wordPrimeSupport (word j))
    {i j k : Fin n} (hji : j < i) (hik : i < k) (hpos : attachment k ≤ position k) :
    mark k ∉ wordPrimeSupport (word i) ∧ mark k ∉ wordPrimeSupport (word j) ∧
      ∀ v ∈ Ico (attachment j) (attachment i), v ≠ position k := by
  refine ⟨hprivate k i (ne_of_lt hik), hprivate k j (ne_of_lt (hji.trans hik)), ?_⟩
  intro v hv heq
  have hle := horder hik.le
  have hv' := (mem_Ico.mp hv).2
  omega

lemma later_comparison_excludes_earlier {n : ℕ} (word : Fin n → List SignedStep)
    (mark : Fin n → G) (attachment position : Fin n → ℕ)
    (horder : Monotone attachment)
    (hprivate : ∀ i j, j ≠ i → mark i ∉ wordPrimeSupport (word j))
    {i j k : Fin n} (hij : i < j) (hki : k < i) (hpos : position k < attachment k) :
    mark k ∉ wordPrimeSupport (word i) ∧ mark k ∉ wordPrimeSupport (word j) ∧
      ∀ v ∈ Ico (attachment i) (attachment j), v ≠ position k := by
  refine ⟨hprivate k i (ne_of_gt hki), hprivate k j (ne_of_gt (hki.trans hij)), ?_⟩
  intro v hv heq
  have hle := horder hki.le
  have hv' := (mem_Ico.mp hv).1
  omega

lemma PositiveWord.comparison_relation {h p : G} {ri rj : ℕ} {xi xj : G}
    {wi wj : List SignedStep} (hi : PositiveWord h xi wi) (hj : PositiveWord h xj wj)
    (hpi : TuplePrimeAt wi p ri) (hpj : TuplePrimeAt wj p rj) :
    (p : G) ∣ (xi + wordDisplacement h (wi.take ri)) -
      (xj + wordDisplacement h (wj.take rj)) :=
  (hi.tuplePrime_departure hpi).sub (hj.tuplePrime_departure hpj)

lemma wordPrimeContribution_zero_of_avoids (h : G) (w : List SignedStep) (p : G) (a b : ℕ)
    (hp : ∀ i ∈ Ico a b, ¬TuplePrimeAt w p i) :
    wordPrimeContribution h w p a b = 0 := by
  classical
  unfold wordPrimeContribution
  apply sum_eq_zero
  intro i hi
  simp only [hp i hi, ite_false]

lemma wordPrimeContribution_zero_of_unique_position (h : G) (w : List SignedStep)
    (p : G) (a b position : ℕ) (hunique : ∀ i, TuplePrimeAt w p i → i = position)
    (hposition : ∀ i ∈ Ico a b, i ≠ position) :
    wordPrimeContribution h w p a b = 0 := by
  apply wordPrimeContribution_zero_of_avoids
  intro i hi hpi
  exact hposition i hi (hunique i hpi)

lemma PositiveWord.main_comparison_relation {h p : G} {ai aj ri rj : ℕ} {x : G}
    {main wi wj : List SignedStep} (haji : aj ≤ ai)
    (hi : PositiveWord h (x + wordDisplacement h (main.take ai)) wi)
    (hj : PositiveWord h (x + wordDisplacement h (main.take aj)) wj)
    (hpi : TuplePrimeAt wi p ri) (hpj : TuplePrimeAt wj p rj) :
    (p : G) ∣ intervalDisplacement (wordStepDisplacement h main) aj ai +
      wordDisplacement h (wi.take ri) - wordDisplacement h (wj.take rj) := by
  have hr := hi.comparison_relation hj hpi hpj
  rw [intervalDisplacement_eq_sub _ haji]
  simp only [wordDisplacement_take] at hr ⊢
  convert hr using 1
  ring

lemma earlier_comparison_private_contribution {n : ℕ} {h : G}
    (main : List SignedStep) (word : Fin n → List SignedStep) (mark : Fin n → G)
    (attachment position : Fin n → ℕ)
    (hsq : ∀ i t, t ∈ word i → Canonical t.tuple)
    (hprivate : ∀ i j, j ≠ i → mark i ∉ wordPrimeSupport (word j))
    (hmain : ∀ i v, TuplePrimeAt main (mark i) v → v = position i)
    {i j : Fin n} (hji : j < i) (hpos : attachment i ≤ position i)
    (ri rj : ℕ) :
    wordPrimeContribution h main (mark i) (attachment j) (attachment i) +
      wordPrimeContribution h (word i) (mark i) 0 ri -
      wordPrimeContribution h (word j) (mark i) 0 rj =
      wordPrimeContribution h (word i) (mark i) 0 ri := by
  have hm : wordPrimeContribution h main (mark i) (attachment j) (attachment i) = 0 := by
    apply wordPrimeContribution_zero_of_unique_position h main (mark i) _ _ (position i) (hmain i)
    intro v hv heq
    have hv' := (mem_Ico.mp hv).2
    omega
  have hjzero := wordPrimeContribution_zero_of_not_mem h (word j) (mark i) 0 rj
    (hsq j) (hprivate i j (ne_of_lt hji))
  rw [hm, hjzero]
  ring

lemma later_comparison_private_contribution {n : ℕ} {h : G}
    (main : List SignedStep) (word : Fin n → List SignedStep) (mark : Fin n → G)
    (attachment position : Fin n → ℕ)
    (hsq : ∀ i t, t ∈ word i → Canonical t.tuple)
    (hprivate : ∀ i j, j ≠ i → mark i ∉ wordPrimeSupport (word j))
    (hmain : ∀ i v, TuplePrimeAt main (mark i) v → v = position i)
    {i j : Fin n} (hij : i < j) (hpos : position i < attachment i)
    (ri rj : ℕ) :
    wordPrimeContribution h main (mark i) (attachment i) (attachment j) +
      wordPrimeContribution h (word j) (mark i) 0 rj -
      wordPrimeContribution h (word i) (mark i) 0 ri =
      -wordPrimeContribution h (word i) (mark i) 0 ri := by
  have hm : wordPrimeContribution h main (mark i) (attachment i) (attachment j) = 0 := by
    apply wordPrimeContribution_zero_of_unique_position h main (mark i) _ _ (position i) (hmain i)
    intro v hv heq
    have hv' := (mem_Ico.mp hv).1
    omega
  have hjzero := wordPrimeContribution_zero_of_not_mem h (word j) (mark i) 0 rj
    (hsq j) (hprivate i j (ne_of_gt hij))
  rw [hm, hjzero]
  ring

end MWalksWitnessSelection
