import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Labels
import Conjectures.Goldbach.Ogp00ElliottAll.Trace25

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

section MWalksWitnessRecordBounds

open Finset
open scoped Classical

lemma mem_recordedWitnessWord {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) (t : SignedStep) :
    t ∈ recordedWitnessWord main word ↔ t ∈ main ∨ ∃ i, t ∈ word i := by
  simp [recordedWitnessWord]

lemma recordedWitnessWord_length {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) :
    (recordedWitnessWord main word).length = main.length + ∑ i, (word i).length := by
  simp [recordedWitnessWord, List.length_flatten, List.sum_ofFn]

lemma recordedWitnessWord_length_le {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) (s : ℕ) (hlen : ∀ i, (word i).length ≤ s) :
    (recordedWitnessWord main word).length ≤ main.length + n * s := by
  rw [recordedWitnessWord_length]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin n, s := sum_le_sum (fun i _ => hlen i)
    _ = _ := by simp

theorem recordedWitnessWord_slots_le {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) (J M : ℕ)
    (hmain : ∀ t ∈ main, t.tuple.primeFactors.card ≤ J ∧ t.padding.primeFactors.card ≤ M)
    (hword : ∀ i t, t ∈ word i →
      t.tuple.primeFactors.card ≤ J ∧ t.padding.primeFactors.card ≤ M) :
    Fintype.card (ActualPrimeSlot (recordedWitnessWord main word).get) ≤
      (recordedWitnessWord main word).length * (J + M) := by
  have hvalid (t : SignedStep) (ht : t ∈ recordedWitnessWord main word) :
      t.tuple.primeFactors.card ≤ J ∧ t.padding.primeFactors.card ≤ M := by
    rcases (mem_recordedWitnessWord main word t).mp ht with ht | ⟨i, hi⟩
    · exact hmain t ht
    · exact hword i t hi
  exact actualPrimeSlot_card_le _ J M
    (fun i => (hvalid _ (List.get_mem _ i)).1)
    (fun i => (hvalid _ (List.get_mem _ i)).2)

end MWalksWitnessRecordBounds

section MBoundsSingletonEncodedSupport

open Finset
open scoped Classical

def WitnessStepAdmissible (P Q : Finset G) (J M : ℕ) (t : SignedStep) : Prop :=
  Canonical t.tuple ∧ Canonical t.padding ∧
    t.tuple.primeFactors.card ≤ J ∧ t.padding.primeFactors.card ≤ M ∧
    t.tuple.primeFactors ⊆ P ∧ t.padding.primeFactors ⊆ Q

end MBoundsSingletonEncodedSupport

section MBoundsSingletonPaddingSupport

open Finset
open scoped Classical

theorem selected_residue_has_padding_witness {ι W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    (S : Finset ι) (p : ι → G) (hprime : ∀ i, IsPrimaryPrime (p i)) (hinj : Function.Injective p)
    (B : ℕ) (h : G) (s J n M D : ℕ) (P Q : Finset G) (supply : G → G → Prop)
    (main : List SignedStep) (word : W → List SignedStep) (attachment : W → ℕ)
    (a x : ι → Fin B)
    (hatt : ∀ w, attachment w ≤ main.length)
    (hminimal : ∀ w, MinimalWord (ForwardProhibited h s supply) (word w))
    (hlen : ∀ w, (word w).length ≤ s)
    (hdivsq : ∀ w t, t ∈ word w → Canonical (t.padding * t.tuple))
    (hcard : ∀ w t, t ∈ word w → t.tuple.primeFactors.card = J)
    (hsupport : ∀ w q j, TuplePrimeAt (word w) q j →
      ¬q ∣ h ∧ ∀ t ∈ word w, ¬q ∣ t.padding)
    (hpad : ∀ i ∈ S, ∀ w t, t ∈ word w → ¬p i ∣ t.padding)
    (hcover : ∀ w q, q ∈ wordDivisorPrimeSupport (word w) → ∃ i, p i = q)
    (position : S → ℕ)
    (hmain : ∀ i : S, ∀ v, TuplePrimeAt main (p i) v → v = position i)
    (V : Finset ι) (hSV : S ⊆ V) (hretain : RetainedMainTests p V h B main x)
    (hmainvalid : ∀ t ∈ main, WitnessStepAdmissible P Q J M t)
    (hwordvalid : ∀ w t, t ∈ word w → WitnessStepAdmissible P Q J M t)
    (hP : ∀ p ∈ P, IsPrimaryPrime p) (hPQ : Disjoint P Q)
    (hD : main.length + n * s ≤ D)
    (hnonzero : selectedMixedDifference S a
      (witnessAvoidance (fun w z => decide (AttachedResiduePositiveWord p h (word w)
        (wordDisplacement h (main.take (attachment w))) B z))) x ≠ 0)
    (hn : n * (s * J) < S.card) :
    ∃ R : Fin (D + 1), ∃ d : WitnessRecord n R.val,
      ∃ e : PrimeWordEncoding R.val (R.val * (J + M)) P Q,
        EncodedPaddingWitnessEvent V d e main p B h s J supply x := by
  have hsq (w) (t) (ht : t ∈ word w) := (hwordvalid w t ht).1
  obtain ⟨index, _hindex, hnum, y, hy, htests⟩ :=
    selected_residue_witnesses_and_hybrid S p hprime hinj B h s J n supply main word
      attachment a x hatt hminimal hlen hsq hdivsq hcard hsupport hpad hcover
      position hmain hnonzero hn
  let v := recordedWitnessWord main (fun i => word (index i))
  have hvlen : v.length ≤ D :=
    (recordedWitnessWord_length_le main (fun i => word (index i)) s
      (fun i => hlen (index i))).trans hD
  have hvalid (t) (ht : t ∈ v) : WitnessStepAdmissible P Q J M t := by
    rcases (mem_recordedWitnessWord main (fun i => word (index i)) t).mp ht with
      ht | ⟨i, hi⟩
    · exact hmainvalid t ht
    · exact hwordvalid (index i) t hi
  have hslots : Fintype.card (ActualPrimeSlot v.get) ≤ v.length * (J + M) := by
    exact recordedWitnessWord_slots_le main (fun i => word (index i)) J M
      (fun t ht => ⟨(hmainvalid t ht).2.2.1, (hmainvalid t ht).2.2.2.1⟩)
      (fun i t ht => ⟨(hwordvalid (index i) t ht).2.2.1,
        (hwordvalid (index i) t ht).2.2.2.1⟩)
  have hdisjoint (t) (ht : t ∈ v) (u) (hu : u ∈ v) :
      Disjoint t.tuple.primeFactors u.padding.primeFactors :=
    hPQ.mono (hvalid t ht).2.2.2.2.1 (hvalid u hu).2.2.2.2.2
  obtain ⟨d, e, he, hdecode, hem, hew, hea, heweight⟩ :=
    actual_witness_has_encoded_record main (fun i => word (index i))
      (fun i => attachment (index i)) (fun i => hatt (index i)) P Q (v.length * (J + M))
      h s J supply p hnum hslots (fun t ht => (hvalid t ht).1)
      (fun t ht => (hvalid t ht).2.1) (fun t ht => (hvalid t ht).2.2.2.2.1)
      (fun t ht => (hvalid t ht).2.2.2.2.2) hdisjoint hP
  refine ⟨⟨v.length, Nat.lt_succ_of_le hvlen⟩, d, e, he, ⟨hem, ?_, heweight⟩, hretain, y, ?_, ?_⟩
  · rw [hdecode]
    congr 1
    funext i
    simpa only [hdecode] using (hew i).symm
  · intro i hi
    exact hy i (fun his => hi (hSV his))
  · intro i
    rw [hew i, hea i]
    exact htests i

theorem forced_selected_residue_has_padding_witness {ι W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    (S : Finset ι) (p : ι → G) (hprime : ∀ i, IsPrimaryPrime (p i)) (hinj : Function.Injective p)
    (B : ℕ) (h : G) (s J n M D : ℕ) (P Q : Finset G) (supply : G → G → Prop)
    (main : List SignedStep) (word : W → List SignedStep) (attachment : W → ℕ)
    (a b x : ι → Fin B) (lit : Finset ι) (hSlit : Disjoint S lit)
    (hatt : ∀ w, attachment w ≤ main.length)
    (hminimal : ∀ w, MinimalWord (ForwardProhibited h s supply) (word w))
    (hlen : ∀ w, (word w).length ≤ s)
    (hdivsq : ∀ w t, t ∈ word w → Canonical (t.padding * t.tuple))
    (hcard : ∀ w t, t ∈ word w → t.tuple.primeFactors.card = J)
    (hsupport : ∀ w q j, TuplePrimeAt (word w) q j →
      ¬q ∣ h ∧ ∀ t ∈ word w, ¬q ∣ t.padding)
    (hpad : ∀ i ∈ S, ∀ w t, t ∈ word w → ¬p i ∣ t.padding)
    (hcover : ∀ w q, q ∈ wordDivisorPrimeSupport (word w) → ∃ i, p i = q)
    (position : S → ℕ)
    (hmain : ∀ i : S, ∀ v, TuplePrimeAt main (p i) v → v = position i)
    (V : Finset ι) (hSV : S ⊆ V) (hlitV : lit ⊆ V)
    (hretain : RetainedMainTests p V h B main x)
    (hmainvalid : ∀ t ∈ main, WitnessStepAdmissible P Q J M t)
    (hwordvalid : ∀ w t, t ∈ word w → WitnessStepAdmissible P Q J M t)
    (hP : ∀ p ∈ P, IsPrimaryPrime p) (hPQ : Disjoint P Q)
    (hD : main.length + n * s ≤ D)
    (hnonzero : selectedMixedDifference S a
      (fun z => witnessAvoidance (fun w y => decide (AttachedResiduePositiveWord p h (word w)
        (wordDisplacement h (main.take (attachment w))) B y)) (forceCoordinates lit b z)) x ≠ 0)
    (hn : n * (s * J) < S.card) :
    ∃ R : Fin (D + 1), ∃ d : WitnessRecord n R.val,
      ∃ e : PrimeWordEncoding R.val (R.val * (J + M)) P Q,
        EncodedPaddingWitnessEvent V d e main p B h s J supply x := by
  let F : (ι → Fin B) → ℝ := witnessAvoidance (fun w z => decide
    (AttachedResiduePositiveWord p h (word w)
      (wordDisplacement h (main.take (attachment w))) B z))
  have hnz : selectedMixedDifference S a F (forceCoordinates lit b x) ≠ 0 := by
    rw [← selectedMixedDifference_force_disjoint S lit hSlit a b x F]
    exact hnonzero
  have hsame : ∀ i, i ∉ V → forceCoordinates lit b x i = x i := by
    intro i hi
    have hilit : i ∉ lit := fun hilit => hi (hlitV hilit)
    simp only [forceCoordinates_apply, hilit, ite_false]
  have hretain' : RetainedMainTests p V h B main (forceCoordinates lit b x) :=
    (retainedMainTests_congr p V h B main _ x hsame).mpr hretain
  obtain ⟨R, d, e, he⟩ := selected_residue_has_padding_witness S p hprime hinj
    B h s J n M D P Q supply main word attachment a (forceCoordinates lit b x)
    hatt hminimal hlen hdivsq hcard hsupport hpad hcover position hmain V hSV hretain'
    hmainvalid hwordvalid hP hPQ hD hnz hn
  exact ⟨R, d, e, (EncodedPaddingWitnessEvent.congr V d e main p B h s J supply
    (forceCoordinates lit b x) x hsame).mp he⟩

end MBoundsSingletonPaddingSupport

section MBoundsSingletonWordEnvelope

open Finset
open scoped Classical

theorem singleton_envelope_has_padding_witness {ι τ W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype τ] [Fintype W] [DecidableEq W]
    (label : τ → ι) (p : ι → G) (hprime : ∀ i, IsPrimaryPrime (p i))
    (hinj : Function.Injective p) (B : ℕ) (h : G) (s J n M D : ℕ)
    (P Q : Finset G) (supply : G → G → Prop)
    (main : List SignedStep) (word : W → List SignedStep) (attachment : W → ℕ)
    (target : τ → Fin B) (base x : ι → Fin B) (R : (ι → Fin B) → ℝ)
    (hatt : ∀ w, attachment w ≤ main.length)
    (hminimal : ∀ w, MinimalWord (ForwardProhibited h s supply) (word w))
    (hlen : ∀ w, (word w).length ≤ s)
    (hdivsq : ∀ w t, t ∈ word w → Canonical (t.padding * t.tuple))
    (hcard : ∀ w t, t ∈ word w → t.tuple.primeFactors.card = J)
    (hsupport : ∀ w q j, TuplePrimeAt (word w) q j →
      ¬q ∣ h ∧ ∀ t ∈ word w, ¬q ∣ t.padding)
    (hpad : ∀ i ∈ singletonLabels label, ∀ w t, t ∈ word w → ¬p i ∣ t.padding)
    (hcover : ∀ w q, q ∈ wordDivisorPrimeSupport (word w) → ∃ i, p i = q)
    (position : singletonLabels label → ℕ)
    (hmain : ∀ i : singletonLabels label, ∀ v, TuplePrimeAt main (p i) v → v = position i)
    (hretain : R x ≠ 0 → RetainedMainTests p (univ.image label) h B main x)
    (hmainvalid : ∀ t ∈ main, WitnessStepAdmissible P Q J M t)
    (hwordvalid : ∀ w t, t ∈ word w → WitnessStepAdmissible P Q J M t)
    (hP : ∀ q ∈ P, IsPrimaryPrime q) (hPQ : Disjoint P Q)
    (hD : main.length + n * s ≤ D)
    (hn : n * (s * J) < (singletonLabels label).card)
    (hne : centeredWordEnvelope label target base R
      (witnessAvoidance (fun w z => decide (AttachedResiduePositiveWord p h (word w)
        (wordDisplacement h (main.take (attachment w))) B z))) x ≠ 0) :
    ∃ r : Fin (D + 1), ∃ d : WitnessRecord n r.val,
      ∃ e : PrimeWordEncoding r.val (r.val * (J + M)) P Q,
        EncodedPaddingWitnessEvent (univ.image label) d e main p B h s J supply x := by
  obtain ⟨U, _hU, _hL, hRx, hd⟩ := centeredWordEnvelope_ne_zero label target base R _ x hne
  have hS : singletonLabels label ⊆ univ.image label := by
    intro i hi
    obtain ⟨t, ht⟩ := singleton_occurrence_exists label ⟨i, hi⟩
    exact mem_image.mpr ⟨t, mem_univ _, ht⟩
  have hlit : (nonsingletonSlots label \ U).image label ⊆ univ.image label := by
    intro i hi
    obtain ⟨t, _, ht⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨t, mem_univ _, ht⟩
  exact forced_selected_residue_has_padding_witness (singletonLabels label) p hprime hinj
    B h s J n M D P Q supply main word attachment (singletonTarget label target base)
    (litForcedTarget (nonsingletonSlots label \ U) label target base) x
    ((nonsingletonSlots label \ U).image label) (singleton_disjoint_designated label U)
    hatt hminimal hlen hdivsq hcard hsupport hpad hcover position hmain
    (univ.image label) hS hlit (hretain hRx) hmainvalid hwordvalid hP hPQ hD hd hn

end MBoundsSingletonWordEnvelope

section MBoundsSingletonCenteredCatalog

open Finset
open scoped Classical

theorem singleton_centered_words_le_catalog {ι τ W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype τ] [Fintype W] [DecidableEq W]
    (p : ι → G) (hprime : ∀ i, IsPrimaryPrime (p i)) (hinj : Function.Injective p)
    (B : ℕ) (h : G) (s J n M D : ℕ) (P Q : Finset G) (supply : G → G → Prop)
    (F : Finset (List SignedStep))
    (label : List SignedStep → τ → ι) (target : List SignedStep → τ → Fin B)
    (base : ι → Fin B) (R : List SignedStep → (ι → Fin B) → ℝ)
    (word : List SignedStep → W → List SignedStep)
    (attachment : List SignedStep → W → ℕ)
    (C : List SignedStep → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hpB : ∀ i, gnorm (p i) ≤ B) (hP : ∀ q ∈ P, IsPrimaryPrime q) (hQ : ∀ q ∈ Q, IsPrimaryPrime q)
    (hPQ : Disjoint P Q) (hcover : ∀ q ∈ P ∪ Q, ∃ i, p i = q)
    (htarget : ∀ main ∈ F, ∀ t, (target main t).val < gnorm (p (label main t)))
    (hR : ∀ main ∈ F, ∀ x, 0 ≤ R main x)
    (hRC : ∀ main ∈ F, ∀ x, R main x ≤ C main)
    (hC : ∀ main ∈ F, 0 ≤ C main)
    (hcost : ∀ main ∈ F,
      C main * 2 ^ (Fintype.card τ + (singletonLabels (label main)).card) ≤ K)
    (hRdep : ∀ main ∈ F, ∀ x y,
      (∀ i, i ∉ univ.image (label main) → x i = y i) → R main x = R main y)
    (hS : ∀ main ∈ F, ∀ i ∈ univ.image (label main), p i ∈ wordDivisorPrimeSupport main)
    (hatt : ∀ main ∈ F, ∀ w, attachment main w ≤ main.length)
    (hminimal : ∀ main ∈ F, ∀ w,
      MinimalWord (ForwardProhibited h s supply) (word main w))
    (hlen : ∀ main ∈ F, ∀ w, (word main w).length ≤ s)
    (hdivsq : ∀ main ∈ F, ∀ w t, t ∈ word main w → Canonical (t.padding * t.tuple))
    (hcard : ∀ main ∈ F, ∀ w t, t ∈ word main w → t.tuple.primeFactors.card = J)
    (hsupport : ∀ main ∈ F, ∀ w q j, TuplePrimeAt (word main w) q j →
      ¬q ∣ h ∧ ∀ t ∈ word main w, ¬q ∣ t.padding)
    (hpad : ∀ main ∈ F, ∀ i ∈ singletonLabels (label main), ∀ w t,
      t ∈ word main w → ¬p i ∣ t.padding)
    (hwordcover : ∀ main ∈ F, ∀ w q,
      q ∈ wordDivisorPrimeSupport (word main w) → ∃ i, p i = q)
    (position : ∀ main, singletonLabels (label main) → ℕ)
    (hmain : ∀ main ∈ F, ∀ i : singletonLabels (label main), ∀ v,
      TuplePrimeAt main (p i) v → v = position main i)
    (hretain : ∀ main ∈ F, ∀ x,
      R main x ≠ 0 → RetainedMainTests p (univ.image (label main)) h B main x)
    (hmainvalid : ∀ main ∈ F, ∀ t ∈ main, WitnessStepAdmissible P Q J M t)
    (hwordvalid : ∀ main ∈ F, ∀ w t, t ∈ word main w → WitnessStepAdmissible P Q J M t)
    (hD : ∀ main ∈ F, main.length + n * s ≤ D)
    (hn : ∀ main ∈ F, n * (s * J) < (singletonLabels (label main)).card) :
    (∑ main ∈ F,
      |(FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hprime i).pos (hpB i))).average
        (fun x => R main x * (∏ t,
          ((if x (label main t) = target main t then (1 : ℝ) else 0) -
            (gnorm (p (label main t)) : ℝ)⁻¹)) *
          witnessAvoidance (fun w z => decide (AttachedResiduePositiveWord p h (word main w)
            (wordDisplacement h (main.take (attachment main w))) B z)) x)|) ≤
      K * ∑ r : Fin (D + 1), ∑ d : WitnessRecord n r.val,
        ∑ e : PrimeWordEncoding r.val (r.val * (J + M)) P Q,
          if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val)
            (fun i => (d.1.2.2 i).val) h s J supply then e.weight else 0 := by
  apply centered_words_le_witness_catalog (fun r => r * (J + M)) P Q F p hinj B h s J supply
    (fun i => (hprime i).pos) hpB hP hQ hcover label target base R _ C K hK
    htarget hR hRC hC (fun _ _ x => witnessAvoidance_abs_le_one _ x) hcost hRdep hS
  intro main hm x hx
  exact singleton_envelope_has_padding_witness (label main) p hprime hinj B h s J n M D
    P Q supply main (word main) (attachment main) (target main) base x (R main)
    (hatt main hm) (hminimal main hm) (hlen main hm) (hdivsq main hm) (hcard main hm)
    (hsupport main hm) (hpad main hm) (hwordcover main hm) (position main) (hmain main hm)
    (hretain main hm x) (hmainvalid main hm) (hwordvalid main hm) hP hPQ (hD main hm)
    (hn main hm) hx

end MBoundsSingletonCenteredCatalog

section MWalksProhibitedFamilyWitnesses
namespace ProhibitedPrimeFamily

open Finset
open scoped Classical

variable {h : G} {J M : ℕ} (F : ProhibitedPrimeFamily h J M)

lemma catalog_pairs (s : ℕ) (c : ProhibitedCatalog F.pairs h s)
    (t : SignedStep) (ht : t ∈ decodeStepWord c.val) : (t.tuple, t.padding) ∈ F.pairs :=
  c.property.1.2.2.1 t ht

lemma catalog_admissible (s : ℕ) (c : ProhibitedCatalog F.pairs h s)
    (t : SignedStep) (ht : t ∈ decodeStepWord c.val) : WitnessStepAdmissible F.P F.Q J M t := by
  have hp := F.catalog_pairs s c t ht
  exact ⟨F.tuple_squarefree _ hp, F.padding_squarefree _ hp,
    (F.tuple_card _ hp).le, F.padding_card _ hp, F.tuple_pool _ hp, F.padding_pool _ hp⟩

lemma catalog_whole_squarefree (s : ℕ) (c : ProhibitedCatalog F.pairs h s)
    (t : SignedStep) (ht : t ∈ decodeStepWord c.val) : Canonical (t.padding * t.tuple) :=
  F.whole_squarefree _ (F.catalog_pairs s c t ht)

lemma catalog_tuple_card (s : ℕ) (c : ProhibitedCatalog F.pairs h s)
    (t : SignedStep) (ht : t ∈ decodeStepWord c.val) : t.tuple.primeFactors.card = J :=
  F.tuple_card _ (F.catalog_pairs s c t ht)

lemma catalog_prime_support (s : ℕ) (c : ProhibitedCatalog F.pairs h s)
    (q : G) (v : ℕ) (hq : TuplePrimeAt (decodeStepWord c.val) q v) :
    ¬q ∣ h ∧ ∀ t ∈ decodeStepWord c.val, ¬q ∣ t.padding := by
  obtain ⟨hqprime, t, ht, hqt⟩ := hq
  have htpairs := F.catalog_pairs s c t (List.mem_of_getElem? ht)
  have hqP : q ∈ F.P := F.tuple_pool _ htpairs
    (mem_primeFactors.mpr ⟨hqprime, hqt, (F.tuple_squarefree _ htpairs).ne_zero⟩)
  refine ⟨F.excluded q hqP, ?_⟩
  intro a ha hqa
  have hapairs := F.catalog_pairs s c a ha
  have hqQ : q ∈ F.Q := F.padding_pool _ hapairs
    (mem_primeFactors.mpr ⟨hqprime, hqa, (F.padding_squarefree _ hapairs).ne_zero⟩)
  exact disjoint_left.mp F.disjoint hqP hqQ

lemma catalog_padding_excluded (s : ℕ) (c : ProhibitedCatalog F.pairs h s)
    (q : G) (hq : q ∈ F.P) (t : SignedStep) (ht : t ∈ decodeStepWord c.val) :
    ¬q ∣ t.padding := by
  intro hd
  have hpairs := F.catalog_pairs s c t ht
  have hqQ : q ∈ F.Q := F.padding_pool _ hpairs
    (mem_primeFactors.mpr ⟨(F.primeP q hq), hd, (F.padding_squarefree _ hpairs).ne_zero⟩)
  exact disjoint_left.mp F.disjoint hq hqQ

end ProhibitedPrimeFamily
end MWalksProhibitedFamilyWitnesses
