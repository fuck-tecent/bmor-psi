import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai23
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai24
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai26
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai27

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai28: 16 source units.
-/

namespace DyadicChowlaOai007

section MBoundsSingletonCenteredCatalog
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem singleton_centered_words_le_catalog {ι τ W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype τ] [Fintype W] [DecidableEq W]
    (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (B h s J n M D : ℕ) (P Q : Finset ℕ) (supply : ℕ → ℕ → Prop)
    (F : Finset (List SignedStep))
    (label : List SignedStep → τ → ι) (target : List SignedStep → τ → Fin B)
    (base : ι → Fin B) (R : List SignedStep → (ι → Fin B) → ℝ)
    (word : List SignedStep → W → List SignedStep)
    (attachment : List SignedStep → W → ℕ)
    (C : List SignedStep → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hpB : ∀ i, p i ≤ B) (hP : ∀ q ∈ P, q.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (hPQ : Disjoint P Q) (hcover : ∀ q ∈ P ∪ Q, ∃ i, p i = q)
    (htarget : ∀ main ∈ F, ∀ t, (target main t).val < p (label main t))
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
    (hdivsq : ∀ main ∈ F, ∀ w t, t ∈ word main w → Squarefree (t.padding * t.tuple))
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
      |(FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hprime i).pos (hpB i))).average
        (fun x => R main x * (∏ t,
          ((if x (label main t) = target main t then (1 : ℝ) else 0) -
            (p (label main t) : ℝ)⁻¹)) *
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

end TwoPointCorrelations
end MBoundsSingletonCenteredCatalog

section MWalksProhibitedFamilyWitnesses
namespace TwoPointCorrelations.ProhibitedPrimeFamily

open Finset
open scoped Classical

variable {h J M : ℕ} (F : ProhibitedPrimeFamily h J M)

lemma catalog_pairs (s : ℕ) (c : ProhibitedCatalog F.pairs h s)
    (t : SignedStep) (ht : t ∈ decodeStepWord c.val) : (t.tuple, t.padding) ∈ F.pairs :=
  c.property.1.2.2.1 t ht

lemma catalog_admissible (s : ℕ) (c : ProhibitedCatalog F.pairs h s)
    (t : SignedStep) (ht : t ∈ decodeStepWord c.val) : WitnessStepAdmissible F.P F.Q J M t := by
  have hp := F.catalog_pairs s c t ht
  exact ⟨F.tuple_squarefree _ hp, F.padding_squarefree _ hp,
    (F.tuple_card _ hp).le, F.padding_card _ hp, F.tuple_pool _ hp, F.padding_pool _ hp⟩

lemma catalog_whole_squarefree (s : ℕ) (c : ProhibitedCatalog F.pairs h s)
    (t : SignedStep) (ht : t ∈ decodeStepWord c.val) : Squarefree (t.padding * t.tuple) :=
  F.whole_squarefree _ (F.catalog_pairs s c t ht)

lemma catalog_tuple_card (s : ℕ) (c : ProhibitedCatalog F.pairs h s)
    (t : SignedStep) (ht : t ∈ decodeStepWord c.val) : t.tuple.primeFactors.card = J :=
  F.tuple_card _ (F.catalog_pairs s c t ht)

lemma catalog_prime_support (s : ℕ) (c : ProhibitedCatalog F.pairs h s)
    (q v : ℕ) (hq : TuplePrimeAt (decodeStepWord c.val) q v) :
    ¬q ∣ h ∧ ∀ t ∈ decodeStepWord c.val, ¬q ∣ t.padding := by
  obtain ⟨hqprime, t, ht, hqt⟩ := hq
  have htpairs := F.catalog_pairs s c t (List.mem_of_getElem? ht)
  have hqP : q ∈ F.P := F.tuple_pool _ htpairs
    (hqprime.mem_primeFactors hqt (F.tuple_squarefree _ htpairs).ne_zero)
  refine ⟨F.excluded q hqP, ?_⟩
  intro a ha hqa
  have hapairs := F.catalog_pairs s c a ha
  have hqQ : q ∈ F.Q := F.padding_pool _ hapairs
    (hqprime.mem_primeFactors hqa (F.padding_squarefree _ hapairs).ne_zero)
  exact disjoint_left.mp F.disjoint hqP hqQ

lemma catalog_padding_excluded (s : ℕ) (c : ProhibitedCatalog F.pairs h s)
    (q : ℕ) (hq : q ∈ F.P) (t : SignedStep) (ht : t ∈ decodeStepWord c.val) :
    ¬q ∣ t.padding := by
  intro hd
  have hpairs := F.catalog_pairs s c t ht
  have hqQ : q ∈ F.Q := F.padding_pool _ hpairs
    ((F.primeP q hq).mem_primeFactors hd (F.padding_squarefree _ hpairs).ne_zero)
  exact disjoint_left.mp F.disjoint hq hqQ

end TwoPointCorrelations.ProhibitedPrimeFamily
end MWalksProhibitedFamilyWitnesses

section MWalksAttachedCatalogAvoidance
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma attachedResiduePositiveWord_iff {ι : Type*} (p : ι → ℕ) (h B : ℕ)
    (w : List SignedStep) (a n : ℤ) (x : ι → Fin B)
    (hn : ∀ i, (n : ZMod (p i)) = ((x i).val : ZMod (p i)))
    (hsq : ∀ t ∈ w, Squarefree (t.padding * t.tuple))
    (hcover : ∀ q ∈ wordDivisorPrimeSupport w, ∃ i, p i = q) :
    AttachedResiduePositiveWord p h w a B x ↔ PositiveWord h (n + a) w := by
  let r (i : ι) : ZMod (p i) := ((x i).val : ZMod (p i)) + (a : ZMod (p i))
  have hr : ∀ i, ((n + a : ℤ) : ZMod (p i)) = r i := by
    intro i
    simp only [Int.cast_add, hn, r]
  rw [← residuePositiveWord_iff p h w r (n + a) hr hsq hcover]
  constructor
  · intro ht k i hi
    change ((x i).val : ZMod (p i)) + (a : ZMod (p i)) = _
    rw [ht k i hi, Int.cast_add]
    ring
  · intro ht k i hi
    have he := ht k i hi
    change ((x i).val : ZMod (p i)) + (a : ZMod (p i)) = _ at he
    change ((x i).val : ZMod (p i)) = _
    rw [Int.cast_add]
    calc
      _ = (((x i).val : ZMod (p i)) + (a : ZMod (p i))) - a := by ring
      _ = _ := by rw [he]; ring

noncomputable def attachedCatalogAvoidance {h J M : ℕ}
    (F : ProhibitedPrimeFamily h J M) (s B D : ℕ) (main : List SignedStep)
    (x : ↥(F.P ∪ F.Q) → Fin B) : ℝ :=
  witnessAvoidance
    (fun a : Fin (D + 1) × ProhibitedCatalog F.pairs h s => fun z => decide
      (AttachedResiduePositiveWord (fun p : ↥(F.P ∪ F.Q) => p.val) h
        (decodeStepWord a.2.val) (wordDisplacement h (main.take (min a.1.val main.length))) B z)) x

theorem attachedCatalogAvoidance_ne_zero_iff {h J M : ℕ}
    (F : ProhibitedPrimeFamily h J M) (s B D : ℕ) (main : List SignedStep)
    (hD : main.length ≤ D) (x : ↥(F.P ∪ F.Q) → Fin B) (n : ℤ)
    (hn : ∀ p : ↥(F.P ∪ F.Q), (n : ZMod p.val) = ((x p).val : ZMod p.val)) :
    attachedCatalogAvoidance F s B D main x ≠ 0 ↔
      ∀ v ≤ main.length, ¬ProhibitedSite h s (fun d q => (d, q) ∈ F.pairs)
        (n + wordDisplacement h (main.take v)) := by
  have htest (a : Fin (D + 1) × ProhibitedCatalog F.pairs h s) :
      AttachedResiduePositiveWord (fun p : ↥(F.P ∪ F.Q) => p.val) h
        (decodeStepWord a.2.val) (wordDisplacement h (main.take (min a.1.val main.length))) B x ↔
      PositiveWord h (n + wordDisplacement h (main.take (min a.1.val main.length)))
        (decodeStepWord a.2.val) := by
    apply attachedResiduePositiveWord_iff _ h B _ _ n x hn
    · exact F.catalog_whole_squarefree s a.2
    · intro q hq
      exact ⟨⟨q, F.support_subset s a.2 hq⟩, rfl⟩
  have hne : attachedCatalogAvoidance F s B D main x ≠ 0 ↔
      ∀ a : Fin (D + 1) × ProhibitedCatalog F.pairs h s,
        ¬PositiveWord h (n + wordDisplacement h (main.take (min a.1.val main.length)))
          (decodeStepWord a.2.val) := by
    unfold attachedCatalogAvoidance witnessAvoidance
    rw [prod_ne_zero_iff]
    constructor
    · intro hx a ha
      have hz := hx a (mem_univ a)
      have ht := (htest a).mpr ha
      simp [ht] at hz
    · intro hx a _
      have ht : ¬AttachedResiduePositiveWord (fun p : ↥(F.P ∪ F.Q) => p.val) h
          (decodeStepWord a.2.val)
          (wordDisplacement h (main.take (min a.1.val main.length))) B x :=
        fun hp => hx a ((htest a).mp hp)
      simp [ht]
  rw [hne]
  constructor
  · intro ha v hv ⟨w, hw, hm⟩
    obtain ⟨c, hc⟩ := stepWord_covered F.pairs s w hm.1.2.1 hm.1.2.2.1
    have hcm : MinimalWord (ForwardProhibited h s (fun d q => (d, q) ∈ F.pairs))
        (decodeStepWord c) := by rw [hc]; exact hm
    have hh := ha (⟨v, by omega⟩, ⟨c, hcm⟩)
    rw [min_eq_left hv, hc] at hh
    exact hh hw
  · intro ha a hw
    exact ha (min a.1.val main.length) (Nat.min_le_right _ _)
      ⟨decodeStepWord a.2.val, hw, a.2.property⟩

end TwoPointCorrelations
end MWalksAttachedCatalogAvoidance

section MBoundsCatalogVertexIndicator
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma witnessAvoidance_eq_indicator {ι A W : Type*} [Fintype W]
    (I : W → (ι → A) → Bool) (x : ι → A) :
    witnessAvoidance I x = if ∀ w, I w x = false then 1 else 0 := by
  unfold witnessAvoidance
  split_ifs with hI
  · apply prod_eq_one
    intro w _
    simp only [hI w, Bool.false_eq_true, ite_false, sub_zero]
  · obtain ⟨w, hw⟩ := not_forall.mp hI
    have ht : I w x = true := Bool.eq_true_of_not_eq_false hw
    apply prod_eq_zero (mem_univ w)
    simp [ht]

lemma witnessAvoidance_eq_one_of_ne_zero {ι A W : Type*} [Fintype W]
    (I : W → (ι → A) → Bool) (x : ι → A) (hx : witnessAvoidance I x ≠ 0) :
    witnessAvoidance I x = 1 := by
  rw [witnessAvoidance_eq_indicator] at hx ⊢
  split_ifs with hI
  · rfl
  · simp [hI] at hx

theorem attachedCatalogAvoidance_eq_indicator {h J M : ℕ}
    (F : ProhibitedPrimeFamily h J M) (s B D : ℕ) (main : List SignedStep)
    (hD : main.length ≤ D) (x : ↥(F.P ∪ F.Q) → Fin B) (n : ℤ)
    (hn : ∀ p : ↥(F.P ∪ F.Q), (n : ZMod p.val) = ((x p).val : ZMod p.val)) :
    attachedCatalogAvoidance F s B D main x =
      if ∀ v ≤ main.length, ¬ProhibitedSite h s (fun d q => (d, q) ∈ F.pairs)
        (n + wordDisplacement h (main.take v)) then 1 else 0 := by
  split_ifs with hkeep
  · exact witnessAvoidance_eq_one_of_ne_zero _ x
      ((attachedCatalogAvoidance_ne_zero_iff F s B D main hD x n hn).mpr hkeep)
  · by_contra hne
    exact hkeep ((attachedCatalogAvoidance_ne_zero_iff F s B D main hD x n hn).mp hne)

theorem attachedCatalogAvoidance_eq_vertex_product {h J M : ℕ}
    (F : ProhibitedPrimeFamily h J M) (s B D : ℕ) (main : List SignedStep)
    (hD : main.length ≤ D) (x : ↥(F.P ∪ F.Q) → Fin B) (n : ℤ)
    (hn : ∀ p : ↥(F.P ∪ F.Q), (n : ZMod p.val) = ((x p).val : ZMod p.val)) :
    attachedCatalogAvoidance F s B D main x =
      ∏ v : Fin (main.length + 1),
        if ProhibitedSite h s (fun d q => (d, q) ∈ F.pairs)
          (n + wordDisplacement h (main.take v.val)) then (0 : ℝ) else 1 := by
  rw [attachedCatalogAvoidance_eq_indicator F s B D main hD x n hn]
  split_ifs with hkeep
  · symm
    apply prod_eq_one
    intro v _
    exact ite_eq_right (hkeep v.val (Nat.le_of_lt_succ v.isLt))
  · push Not at hkeep
    obtain ⟨v, hv, hbad⟩ := hkeep
    symm
    exact prod_eq_zero (mem_univ (⟨v, by omega⟩ : Fin (main.length + 1))) (ite_eq_left hbad)

theorem attachedCatalogAvoidance_eq_departure_product {h J M : ℕ}
    (F : ProhibitedPrimeFamily h J M) (s B D : ℕ) (main : List SignedStep)
    (hD : main.length ≤ D) (hlen : 0 < main.length) (hclosed : wordDisplacement h main = 0)
    (x : ↥(F.P ∪ F.Q) → Fin B) (n : ℤ)
    (hn : ∀ p : ↥(F.P ∪ F.Q), (n : ZMod p.val) = ((x p).val : ZMod p.val)) :
    attachedCatalogAvoidance F s B D main x =
      ∏ v : Fin main.length,
        if ProhibitedSite h s (fun d q => (d, q) ∈ F.pairs)
          (n + wordDisplacement h (main.take v.val)) then (0 : ℝ) else 1 := by
  have he : (∀ v ≤ main.length, ¬ProhibitedSite h s (fun d q => (d, q) ∈ F.pairs)
        (n + wordDisplacement h (main.take v))) ↔
      (∀ v < main.length, ¬ProhibitedSite h s (fun d q => (d, q) ∈ F.pairs)
        (n + wordDisplacement h (main.take v))) := by
    constructor
    · exact fun hh v hv => hh v hv.le
    · intro hh v hv
      rcases lt_or_eq_of_le hv with hv | rfl
      · exact hh v hv
      · simpa only [List.take_length, hclosed, add_zero, List.take_zero,
          wordDisplacement_nil] using hh 0 hlen
  rw [attachedCatalogAvoidance_eq_indicator F s B D main hD x n hn]
  simp only [he]
  split_ifs with hkeep
  · symm
    apply prod_eq_one
    intro v _
    exact ite_eq_right (hkeep v.val v.isLt)
  · push Not at hkeep
    obtain ⟨v, hv, hbad⟩ := hkeep
    symm
    exact prod_eq_zero (mem_univ (⟨v, hv⟩ : Fin main.length)) (ite_eq_left hbad)

end TwoPointCorrelations
end MBoundsCatalogVertexIndicator

section MWalksClosedVertexMask
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma closed_binary_mask_product {m : ℕ} (hm : 0 < m)
    (site : Fin (m + 1) → ℤ) (hclosed : site (Fin.last m) = site 0)
    (mask : ℤ → ℝ) (hmask : ∀ z, mask z = 0 ∨ mask z = 1) :
    (∏ i : Fin m, mask (site i.castSucc) * mask (site i.succ)) =
      ∏ i : Fin m, mask (site i.castSucc) := by
  by_cases hz : ∃ i : Fin m, mask (site i.castSucc) = 0
  · obtain ⟨i, hi⟩ := hz
    rw [prod_mul_distrib, prod_eq_zero (mem_univ i) hi, zero_mul]
  · have hd (i : Fin m) : mask (site i.castSucc) = 1 :=
      (hmask _).resolve_left (fun hi => hz ⟨i, hi⟩)
    have ha (i : Fin m) : mask (site i.succ) = 1 := by
      by_cases hi : i.val + 1 < m
      · have he : i.succ = (⟨i.val + 1, hi⟩ : Fin m).castSucc := Fin.ext rfl
        rw [he, hd]
      · have he : i.succ = Fin.last m := Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
        have he0 : (⟨0, hm⟩ : Fin m).castSucc = (0 : Fin (m + 1)) := Fin.ext rfl
        rw [he, hclosed, ← he0, hd]
    simp only [hd, ha, mul_one, prod_const_one]

theorem closed_masked_scalar_word {m : ℕ} (hm : 0 < m)
    (h : ℕ) (step : Fin m → SignedStep) (n : ℤ)
    (hclosed : wordDisplacement h (List.ofFn step) = 0)
    (weight : SignedStep → ℤ → ℝ) (mask : ℤ → ℝ)
    (hmask : ∀ z, mask z = 0 ∨ mask z = 1) :
    scalarWalkProduct h (fun t z => mask z * weight t z * mask (z + t.displacement h))
      n (List.ofFn step) =
      scalarWalkProduct h weight n (List.ofFn step) *
        scalarWalkProduct h (fun _ z => mask z) n (List.ofFn step) := by
  let site (i : Fin (m + 1)) := n + wordDisplacement h ((List.ofFn step).take i.val)
  have hsite : site (Fin.last m) = site 0 := by
    have ht : (List.ofFn step).take m = List.ofFn step :=
      List.take_of_length_le (by simp)
    simp only [site, Fin.val_last, ht, hclosed, add_zero, Fin.val_zero,
      List.take_zero, wordDisplacement_nil]
  have hs (i : Fin m) : site i.castSucc + (step i).displacement h = site i.succ := by
    have ht : wordStepDisplacement h (List.ofFn step) i.val = (step i).displacement h := by
      simp only [wordStepDisplacement, List.getElem?_ofFn, i.isLt, dite_true, Fin.eta,
        Option.map_some, Option.getD_some]
    simp only [site, Fin.val_castSucc, Fin.val_succ, wordDisplacement_take_succ, ht, add_assoc]
  simp only [scalarWalkProduct_ofFn]
  change (∏ i : Fin m, mask (site i.castSucc) * weight (step i) (site i.castSucc) *
      mask (site i.castSucc + (step i).displacement h)) =
    (∏ i : Fin m, weight (step i) (site i.castSucc)) * ∏ i : Fin m, mask (site i.castSucc)
  calc
    _ = (∏ i : Fin m, weight (step i) (site i.castSucc)) *
        ∏ i : Fin m, mask (site i.castSucc) * mask (site i.succ) := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      rw [hs]
      ring
    _ = _ := by rw [closed_binary_mask_product hm site hsite mask hmask]

end TwoPointCorrelations
end MWalksClosedVertexMask

section MWalksGoodWordHybrid
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem good_word_integer_hybrid {h J M B s D m : ℕ}
    (data : ProhibitedPrimeFamily h J M) (step : Fin m → SignedStep)
    (hstep : ∀ i, ((step i).tuple, (step i).padding) ∈ data.pairs)
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (hmD : m ≤ D)
    (label : Fin m × Fin J → ↥(data.P ∪ data.Q))
    (hlabels : ∀ i (p : ↥(data.P ∪ data.Q)), p.val ∈ (step i).tuple.primeFactors →
      ∃ j, label (i, j) = p)
    (U : Finset (Fin m × Fin J)) (base x : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (hweight : ∀ y z, (∀ i, i ∉ univ.image label → y i = z i) → weight y = weight z)
    (hpadding : ∀ y, weight y ≠ 0 → MainPaddingTests
      (fun p : ↥(data.P ∪ data.Q) => p.val) h B (List.ofFn step) y)
    (hx : weight x ≠ 0)
    (hL : LitConsistent (nonsingletonSlots label \ U) label
      (fun t => forcedResidue B (label t).val (data.prime _).pos (hB _ (label t).property)
        (wordDisplacement h ((List.ofFn step).take t.1.val))))
    (hnz : selectedMixedDifference (singletonLabels label)
      (singletonTarget label
        (fun t => forcedResidue B (label t).val (data.prime _).pos (hB _ (label t).property)
          (wordDisplacement h ((List.ofFn step).take t.1.val))) base)
      (fun z => attachedCatalogAvoidance data s B D (List.ofFn step)
        (forceCoordinates ((nonsingletonSlots label \ U).image label)
          (litForcedTarget (nonsingletonSlots label \ U) label
            (fun t => forcedResidue B (label t).val (data.prime _).pos (hB _ (label t).property)
              (wordDisplacement h ((List.ofFn step).take t.1.val))) base) z)) x ≠ 0) :
    ∃ n : ℤ,
      (∀ i ∈ perfectRows label U, (step i).divisor ∣
        n + wordDisplacement h ((List.ofFn step).take i.val)) ∧
      (∀ v ≤ m, ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs)
        (n + wordDisplacement h ((List.ofFn step).take v))) := by
  let main := List.ofFn step
  let target (t : Fin m × Fin J) := forcedResidue B (label t).val (data.prime _).pos
    (hB _ (label t).property) (wordDisplacement h (main.take t.1.val))
  obtain ⟨y, _hy, hylit, hyw, hyG⟩ := centered_word_nonzero_hybrid label target base x U
    (attachedCatalogAvoidance data s B D main) weight hweight hL hnz
  have hypad := hpadding y (fun hzero => hx (hyw.symm.trans hzero))
  let (p : ↥(data.P ∪ data.Q)) : NeZero p.val := ⟨(data.prime p).ne_zero⟩
  have hcop : Pairwise (fun p q : ↥(data.P ∪ data.Q) => p.val.Coprime q.val) := by
    intro p q hpq
    exact (Nat.coprime_primes (data.prime p) (data.prime q)).mpr
      (fun he => hpq (Subtype.ext he))
  obtain ⟨n, hn⟩ := exists_common_integer_residue (fun p : ↥(data.P ∪ data.Q) => p.val)
    hcop (fun p => ((y p).val : ZMod p.val))
  refine ⟨n, ?_, ?_⟩
  · intro i hi
    have hsquare := data.whole_squarefree _ (hstep i)
    have htests : ∀ q ∈ ((step i).padding * (step i).tuple).primeFactors,
        (q : ℤ) ∣ n + wordDisplacement h (main.take i.val) := by
      intro q hq
      have hq' := hq
      rw [Nat.primeFactors_mul (data.padding_squarefree _ (hstep i)).ne_zero
        (data.tuple_squarefree _ (hstep i)).ne_zero, mem_union] at hq'
      have hqpool : q ∈ data.P ∪ data.Q := by
        rcases hq' with hpad | htup
        · exact mem_union_right _ (data.padding_pool _ (hstep i) hpad)
        · exact mem_union_left _ (data.tuple_pool _ (hstep i) htup)
      let c : ↥(data.P ∪ data.Q) := ⟨q, hqpool⟩
      apply (residue_offset_divisibility (((y c).val : ZMod c.val)) n
        (wordDisplacement h (main.take i.val)) (hn c)).mpr
      rcases hq' with hpad | htup
      · have hk : i.val < main.length := by simpa only [main, List.length_ofFn] using i.isLt
        have ht := hypad (⟨i.val, hk⟩ : Fin main.length) c
        have he : main.get ⟨i.val, hk⟩ = step i := by simp [main, List.get_eq_getElem]
        have hpad' : c.val ∈ (main.get ⟨i.val, hk⟩).padding.primeFactors := by
          simpa only [he] using hpad
        exact ht hpad'
      · obtain ⟨j, hj⟩ := hlabels i c htup
        have hyl := hylit (i, j) (perfectRows_lit label U i hi j)
        rw [hj] at hyl
        rw [hyl]
        dsimp [target]
        rw [hj]
        exact ZMod.natCast_zmod_val
          (-(wordDisplacement h (main.take i.val) : ZMod c.val))
    have hd := (squarefree_divisor_iff ((step i).padding * (step i).tuple) hsquare
      (n + wordDisplacement h (main.take i.val))).mpr htests
    simpa only [SignedStep.divisor, Nat.cast_mul] using hd
  · have hmainD : main.length ≤ D := by simpa only [main, List.length_ofFn] using hmD
    have havoid := (attachedCatalogAvoidance_ne_zero_iff data s B D main hmainD y n hn).mp hyG
    simpa only [main, List.length_ofFn] using havoid

end TwoPointCorrelations
end MWalksGoodWordHybrid

section MWalksGoodWordForest
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma ProhibitedPrimeFamily.supplied_word_support {h J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) (word : List SignedStep)
    (hpairs : ∀ a ∈ word, (a.tuple, a.padding) ∈ data.pairs)
    (p v : ℕ) (hp : TuplePrimeAt word p v) :
    ¬p ∣ h ∧ ∀ a ∈ word, ¬p ∣ a.padding := by
  obtain ⟨hpprime, t, ht, hpt⟩ := hp
  have htword := List.mem_of_getElem? ht
  have htpair := hpairs t htword
  have hpP : p ∈ data.P := data.tuple_pool _ htpair
    (hpprime.mem_primeFactors hpt (data.tuple_squarefree _ htpair).ne_zero)
  refine ⟨data.excluded p hpP, ?_⟩
  intro a ha hpa
  have hapair := hpairs a ha
  have hpQ : p ∈ data.Q := data.padding_pool _ hapair
    (hpprime.mem_primeFactors hpa (data.padding_squarefree _ hapair).ne_zero)
  exact disjoint_left.mp data.disjoint hpP hpQ

theorem good_word_column_cover {h J M B s D R r : ℕ}
    (data : ProhibitedPrimeFamily h J M) (P : Fin J → Finset ℕ)
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (hpairs : ∀ i, (columnTuple w i, padding i) ∈ data.pairs)
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (hRD : R ≤ D)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (U : Finset (Fin R × Fin J)) (base x : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (hweight : ∀ y z, (∀ i, i ∉ univ.image label → y i = z i) → weight y = weight z)
    (hpadding : ∀ y, weight y ≠ 0 → MainPaddingTests
      (fun p : ↥(data.P ∪ data.Q) => p.val) h B (columnTupleWord w forward padding) y)
    (hx : weight x ≠ 0)
    (hL : LitConsistent (nonsingletonSlots label \ U) label
      (fun t => forcedResidue B (label t).val (data.prime _).pos (hB _ (label t).property)
        (wordDisplacement h ((columnTupleWord w forward padding).take t.1.val))))
    (hnz : selectedMixedDifference (singletonLabels label)
      (singletonTarget label
        (fun t => forcedResidue B (label t).val (data.prime _).pos (hB _ (label t).property)
          (wordDisplacement h ((columnTupleWord w forward padding).take t.1.val))) base)
      (fun z => attachedCatalogAvoidance data s B D (columnTupleWord w forward padding)
        (forceCoordinates ((nonsingletonSlots label \ U).image label)
          (litForcedTarget (nonsingletonSlots label \ U) label
            (fun t => forcedResidue B (label t).val (data.prime _).pos (hB _ (label t).property)
              (wordDisplacement h ((columnTupleWord w forward padding).take t.1.val))) base) z)) x ≠ 0)
    (hh : 0 < h) (hs : 0 < s) (cut : Fin R)
    (hleft : ((columnTupleWord w forward padding).take cut.val).IsChain
      (fun a b => a.tuple ≠ b.tuple))
    (hright : ((columnTupleWord w forward padding).drop cut.val).IsChain
      (fun a b => a.tuple ≠ b.tuple))
    (L : ℝ) (hLone : 1 ≤ L) (hRL : (R : ℝ) ≤ 2 * L)
    (hsL : L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ))
    (hrL : (r : ℝ) ≤ L ^ (1 / 50 : ℝ))
    (hI : (imperfectColumnCount ((perfectRows label U).erase cut) : ℝ) ≤
      2 * L ^ (1 / 4 : ℝ))
    (hno : ∀ j, ColumnLowRank (tupleColumnPattern w hR forward padding j)
      hR h (perfectRows label U) cut r) :
    ∃ code : BudgetColumnArrayCode J (2 * R) L,
      ∀ j i l, decodeBudgetColumnArray (show R ≤ 2 * R by omega) code j i l =
        decide (w j i = w j l) := by
  let step : Fin R → SignedStep := fun i => ⟨forward i, columnTuple w i, padding i⟩
  have hlabels : ∀ i (p : ↥(data.P ∪ data.Q)), p.val ∈ (step i).tuple.primeFactors →
      ∃ j, label (i, j) = p := by
    intro i p hp
    change p.val ∈ (columnTuple w i).primeFactors at hp
    rw [columnTuple_primeFactors w i hprime hdisjoint] at hp
    obtain ⟨j, _, hj⟩ := mem_image.mp hp
    exact ⟨j, Subtype.ext ((hlabel i j).trans hj)⟩
  obtain ⟨n, hn, havoid⟩ := good_word_integer_hybrid data step hpairs hB hRD label
    hlabels U base x weight hweight hpadding hx hL hnz
  have hpairword : ∀ a ∈ columnTupleWord w forward padding,
      (a.tuple, a.padding) ∈ data.pairs := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hpairs i
  apply tuple_column_array_cover P w hR forward padding hprime hdisjoint
    (supply := fun d q => (d, q) ∈ data.pairs) (x := n) hh hs
    (perfectRows label U) cut ?_ hpairword ?_ ?_ ?_ hleft hright
    (data.supplied_word_support _ hpairword) ?_ L hLone hRL hsL hrL hI hno
  · intro i hi
    simpa only [step, SignedStep.divisor, columnTupleWord] using hn i hi
  · intro a ha
    exact Nat.pos_of_ne_zero (data.padding_squarefree _ (hpairword a ha)).ne_zero
  · intro a ha
    exact data.tuple_squarefree _ (hpairword a ha)
  · intro a ha
    exact data.tuple_card _ (hpairword a ha)
  · intro y hy
    obtain ⟨a, b, hab, rfl⟩ := hy
    have ha : a.length ≤ R := by
      have hlen := congrArg List.length hab
      simp only [columnTupleWord, List.length_ofFn, List.length_append] at hlen
      omega
    have htake : (columnTupleWord w forward padding).take a.length = a := by
      rw [hab, List.take_left]
    have hv := havoid a.length ha
    change ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs)
      (n + wordDisplacement h ((columnTupleWord w forward padding).take a.length)) at hv
    rw [htake] at hv
    exact hv

end TwoPointCorrelations
end MWalksGoodWordForest

section MBoundsGoodDesignatedWordSum
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma budgetColumnArray_cover_congr {n J N M : ℕ} {L : ℝ}
    (hn : n ≤ N) (hm : n ≤ M) (he : N = M)
    (pattern : Fin J → Fin n → Fin n → Bool)
    (hc : ∃ code : BudgetColumnArrayCode J N L,
      ∀ j i l, decodeBudgetColumnArray hn code j i l = pattern j i l) :
    ∃ code : BudgetColumnArrayCode J M L,
      ∀ j i l, decodeBudgetColumnArray hm code j i l = pattern j i l := by
  subst M
  exact hc

noncomputable def tupleForcedTarget {h J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (t : Fin R × Fin J) : Fin B :=
  forcedResidue B (label t).val (data.prime _).pos (hB _ (label t).property)
    (wordDisplacement h (word.take t.1.val))

noncomputable def prohibitedWordDifference {h J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B) (U : Finset (Fin R × Fin J))
    (x : ↥(data.P ∪ data.Q) → Fin B) : ℝ :=
  selectedMixedDifference (singletonLabels label)
    (singletonTarget label (tupleForcedTarget data hB word label) base)
    (fun y => attachedCatalogAvoidance data s B D word
      (forceCoordinates ((nonsingletonSlots label \ U).image label)
        (litForcedTarget (nonsingletonSlots label \ U) label
          (tupleForcedTarget data hB word label) base) y)) x

lemma prohibitedWordDifference_abs_le {h J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B) (U : Finset (Fin R × Fin J))
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    |prohibitedWordDifference data hB s D word label base U x| ≤
      2 ^ (singletonLabels label).card := by
  apply selectedMixedDifference_bound
  intro y
  exact witnessAvoidance_abs_le_one _ _

theorem good_designated_word_sum {h J M B s D k S r : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (P : Fin J → Finset ℕ) (Q : Finset ℕ)
    (F : Finset (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)))
    (hR : 0 < 2 * k) (forward : Fin (2 * k) → Bool)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (hpairs : ∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs)
    (hRD : 2 * k ≤ D)
    (label : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) →
      Fin (2 * k) × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val)
    (base : ↥(data.P ∪ data.Q) → Fin B) (U : Finset (Fin (2 * k) × Fin J))
    (hU : ∀ a ∈ F, U ⊆ nonsingletonSlots (label a))
    (hLit : ∀ a ∈ F, LitConsistent (nonsingletonSlots (label a) \ U) (label a)
      (tupleForcedTarget data hB (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a)))
    (weight : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) →
      (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (hweight : ∀ a ∈ F, ∀ y z, (∀ i, i ∉ univ.image (label a) → y i = z i) →
      weight a y = weight a z)
    (hpadding : ∀ a ∈ F, ∀ x, weight a x ≠ 0 → MainPaddingTests
      (fun p : ↥(data.P ∪ data.Q) => p.val) h B
      (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x)
    (hh : 0 < h) (hs : 0 < s) (cut : Fin (2 * k))
    (hleft : ∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take cut.val).IsChain
      (fun a b => a.tuple ≠ b.tuple))
    (hright : ∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop cut.val).IsChain
      (fun a b => a.tuple ≠ b.tuple))
    (L K A : ℝ) (hL : 1 ≤ L) (hRL : (2 * k : ℕ) ≤ 2 * L)
    (hsL : L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ))
    (hrL : (r : ℝ) ≤ L ^ (1 / 50 : ℝ))
    (hI : ∀ a ∈ F, (imperfectColumnCount ((perfectRows (label a) U).erase cut) : ℝ) ≤
      2 * L ^ (1 / 4 : ℝ))
    (hno : ∀ a ∈ F, ∀ j, ColumnLowRank
      (tupleColumnPattern a.1 hR forward (fun i => (a.2 i).val) j)
      hR h (perfectRows (label a) U) cut r)
    (u : ℕ → ℝ) (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → Prop)
    (next : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
    (origin : (↥(data.P ∪ data.Q) → Fin B) → ℤ)
    (hK : 0 ≤ K) (hA : 1 ≤ A) (hu : ∀ q, 0 ≤ u q)
    (hmass : ∀ j, primeHarmonicMass (P j) ≤ A)
    (hsingle : ∀ a ∈ F, columnSingletonCount a.1 ≤ 2 * S)
    (hw : ∀ a ∈ F, ∀ x, 0 ≤ weight a x)
    (hpad : ∀ a ∈ F, ∀ x, weight a x ≤
      retainedColumnPaddingWeight Q u eligible g L K extra next (origin x) a.1 a.2) :
    (∑ a ∈ F, designatedReciprocal (fun p : ↥(data.P ∪ data.Q) => p.val)
      (singletonLabels (label a)) (nonsingletonSlots (label a) \ U) U (label a) *
      (data.residueLaw B hB).average (fun x => weight a x *
        |prohibitedWordDifference data hB s D
          (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a) base U x|)) ≤
      (2 : ℝ) ^ (2 * S) * ((Fintype.card (BudgetColumnArrayCode J (4 * k) L) : ℝ) *
        K ^ (2 * k) * A ^ (J * k + S)) := by
  let delta a := prohibitedWordDifference data hB s D
    (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a) base U
  apply le_trans _ (good_weighted_difference_sum (data.residueLaw B hB) P Q F
    (decodeBudgetColumnArray (show 2 * k ≤ 4 * k by omega)) u eligible g L K A
    (2 ^ (2 * S)) extra next origin weight delta (by linarith) hK hA (by positivity)
    hu hmass hsingle hw hpad ?_ ?_)
  · apply sum_le_sum
    intro a ha
    exact mul_le_mul_of_nonneg_right
      (designatedReciprocal_le_tuple a.1 hdisjoint _ Subtype.val_injective
        (fun p => (data.prime p).pos) (label a) (hlabel a ha) U (hU a ha))
      ((data.residueLaw B hB).average_nonneg
        (fun x => mul_nonneg (hw a ha x) (abs_nonneg _)))
  · intro a ha x
    apply (prohibitedWordDifference_abs_le data hB s D _ _ base U x).trans
    apply pow_le_pow_right₀ (by norm_num)
    rw [tuple_label_singleton_count a.1 hdisjoint _ Subtype.val_injective _ (hlabel a ha)]
    exact hsingle a ha
  · intro a ha x hx hd
    apply budgetColumnArray_cover_congr (show 2 * k ≤ 2 * (2 * k) by omega)
      (show 2 * k ≤ 4 * k by omega) (show 2 * (2 * k) = 4 * k by omega)
      (fun j i l => decide (a.1 j i = a.1 j l))
    exact good_word_column_cover data P a.1 hR forward (fun i => (a.2 i).val)
      hprime hdisjoint (hpairs a ha) hB hRD (label a) (hlabel a ha) U base x
      (weight a) (hweight a ha) (hpadding a ha) hx (hLit a ha) hd hh hs cut
      (hleft a ha) (hright a ha) L hL hRL hsL hrL (hI a ha) (hno a ha)

end TwoPointCorrelations
end MBoundsGoodDesignatedWordSum

section MWalksProhibitedSingletonCatalog
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem prohibited_singleton_words_le_catalog {h J M : ℕ} {τ : Type*} [Fintype τ]
    (data : ProhibitedPrimeFamily h J M) (B s n D : ℕ)
    (F : Finset (List SignedStep))
    (label : List SignedStep → τ → ↥(data.P ∪ data.Q))
    (target : List SignedStep → τ → Fin B) (base : ↥(data.P ∪ data.Q) → Fin B)
    (R : List SignedStep → (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (C : List SignedStep → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (htarget : ∀ main ∈ F, ∀ t, (target main t).val < (label main t).val)
    (hR : ∀ main ∈ F, ∀ x, 0 ≤ R main x)
    (hRC : ∀ main ∈ F, ∀ x, R main x ≤ C main)
    (hC : ∀ main ∈ F, 0 ≤ C main)
    (hcost : ∀ main ∈ F,
      C main * 2 ^ (Fintype.card τ + (singletonLabels (label main)).card) ≤ A)
    (hRdep : ∀ main ∈ F, ∀ x y,
      (∀ i, i ∉ univ.image (label main) → x i = y i) → R main x = R main y)
    (hseen : ∀ main ∈ F, ∀ i ∈ univ.image (label main), i.val ∈ wordDivisorPrimeSupport main)
    (hlabelP : ∀ main ∈ F, ∀ i ∈ univ.image (label main), i.val ∈ data.P)
    (hmainpairs : ∀ main ∈ F, ∀ t ∈ main, (t.tuple, t.padding) ∈ data.pairs)
    (htupleCover : ∀ main ∈ F, ∀ (k : Fin main.length) (i : ↥(data.P ∪ data.Q)),
      i.val ∈ (main.get k).tuple.primeFactors → i ∈ univ.image (label main))
    (position : ∀ main, singletonLabels (label main) → ℕ)
    (hposition : ∀ main ∈ F, ∀ i : singletonLabels (label main), ∀ v,
      TuplePrimeAt main i.val v → v = position main i)
    (hD : ∀ main ∈ F, main.length + n * s ≤ D)
    (hn : ∀ main ∈ F, n * (s * J) < (singletonLabels (label main)).card) :
    (∑ main ∈ F,
      |(data.residueLaw B hB).average (fun x =>
        paddingWeightedFunction (fun p : ↥(data.P ∪ data.Q) => p.val) h B main (R main) x *
        (∏ t, ((if x (label main t) = target main t then (1 : ℝ) else 0) -
          ((label main t).val : ℝ)⁻¹)) * attachedCatalogAvoidance data s B D main x)|) ≤
      A * ∑ r : Fin (D + 1), ∑ d : WitnessRecord n r.val,
        ∑ e : PrimeWordEncoding r.val (r.val * (J + M)) data.P data.Q,
          if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val)
            (fun i => (d.1.2.2 i).val) h s J (fun d q => (d, q) ∈ data.pairs)
          then e.weight else 0 := by
  let p : ↥(data.P ∪ data.Q) → ℕ := Subtype.val
  let R' (main : List SignedStep) := paddingWeightedFunction p h B main (R main)
  let word (_main : List SignedStep) (a : Fin (D + 1) × ProhibitedCatalog data.pairs h s) :=
    decodeStepWord a.2.val
  let attachment (main : List SignedStep) (a : Fin (D + 1) × ProhibitedCatalog data.pairs h s) :=
    min a.1.val main.length
  have hsingle (main : List SignedStep) (hm : main ∈ F)
      (i : ↥(data.P ∪ data.Q)) (hi : i ∈ singletonLabels (label main)) : i.val ∈ data.P := by
    obtain ⟨t, ht⟩ := singleton_occurrence_exists (label main) ⟨i, hi⟩
    exact hlabelP main hm i (mem_image.mpr ⟨t, mem_univ _, ht⟩)
  apply singleton_centered_words_le_catalog p data.prime Subtype.val_injective B h s J n M D
    data.P data.Q (fun d q => (d, q) ∈ data.pairs) F label target base R' word attachment C A hA
    (fun i => hB i.val i.property) data.primeP data.primeQ data.disjoint
    (fun q hq => ⟨⟨q, hq⟩, rfl⟩) htarget
    (fun main hm => paddingWeightedFunction_nonneg p h B main (R main) (hR main hm))
    (fun main hm => paddingWeightedFunction_le p h B main (R main) (C main)
      (hC main hm) (hRC main hm)) hC hcost ?_ hseen
    (fun _ _ a => Nat.min_le_right a.1.val _) (fun _ _ a => a.2.property)
    (fun _ _ a => a.2.property.1.2.1)
    (fun _ _ a => data.catalog_whole_squarefree s a.2)
    (fun _ _ a => data.catalog_tuple_card s a.2)
    (fun _ _ a => data.catalog_prime_support s a.2)
    (fun main hm i hi a => data.catalog_padding_excluded s a.2 i.val (hsingle main hm i hi))
    (fun _ _ a q hq => ⟨⟨q, data.support_subset s a.2 hq⟩, rfl⟩)
    position hposition ?_ ?_ (fun _ _ a => data.catalog_admissible s a.2) hD hn
  · intro main hm x y hxy
    apply paddingWeightedFunction_invariant p (univ.image (label main)) h B main (R main)
      _ (hRdep main hm) x y hxy
    intro k i hi his
    have hq := data.padding_pool _ (hmainpairs main hm _ (List.get_mem main k)) hi
    exact disjoint_left.mp data.disjoint (hlabelP main hm i his) hq
  · intro main hm x hx
    exact paddingWeightedFunction_retained p (univ.image (label main)) h B main (R main) x
      (fun t ht => (data.padding_squarefree _ (hmainpairs main hm t ht)).ne_zero)
      (fun t ht => (data.tuple_squarefree _ (hmainpairs main hm t ht)).ne_zero)
      (htupleCover main hm) hx
  · intro main hm t ht
    have ht' := hmainpairs main hm t ht
    exact ⟨data.tuple_squarefree _ ht', data.padding_squarefree _ ht',
      (data.tuple_card _ ht').le, data.padding_card _ ht', data.tuple_pool _ ht',
      data.padding_pool _ ht'⟩

end TwoPointCorrelations
end MWalksProhibitedSingletonCatalog

section MWalksProhibitedTraceTerms
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def prohibitedCenteredAverage {h J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (weight : (↥(data.P ∪ data.Q) → Fin B) → ℝ) : ℝ :=
  (data.residueLaw B hB).average (fun x => weight x * (∏ t,
    ((if ((label t).val : ℤ) ∣ (x (label t)).val + wordDisplacement h (word.take t.1.val)
      then (1 : ℝ) else 0) - ((label t).val : ℝ)⁻¹)) *
        attachedCatalogAvoidance data s B D word x)

noncomputable def prohibitedDesignatedTerm {h J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (↥(data.P ∪ data.Q) → Fin B) → ℝ) (U : Finset (Fin R × Fin J)) : ℝ :=
  if LitConsistent (nonsingletonSlots label \ U) label (tupleForcedTarget data hB word label) then
    designatedReciprocal (fun p : ↥(data.P ∪ data.Q) => p.val)
      (singletonLabels label) (nonsingletonSlots label \ U) U label *
        (data.residueLaw B hB).average
          (fun x => weight x * |prohibitedWordDifference data hB s D word label base U x|)
  else 0

lemma prohibitedDesignatedTerm_nonneg {h J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (↥(data.P ∪ data.Q) → Fin B) → ℝ) (hw : ∀ x, 0 ≤ weight x)
    (U : Finset (Fin R × Fin J)) :
    0 ≤ prohibitedDesignatedTerm data hB s D word label base weight U := by
  unfold prohibitedDesignatedTerm
  split_ifs
  · apply mul_nonneg
    · unfold designatedReciprocal
      positivity
    · exact (data.residueLaw B hB).average_nonneg (fun x => mul_nonneg (hw x) (abs_nonneg _))
  · exact le_rfl

theorem prohibited_centering_bound {h J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (↥(data.P ∪ data.Q) → Fin B) → ℝ) (hw : ∀ x, 0 ≤ weight x)
    (hdep : ∀ x y, (∀ i, i ∉ univ.image label → x i = y i) → weight x = weight y) :
    |prohibitedCenteredAverage data hB s D word label weight| ≤
      ∑ U ∈ (nonsingletonSlots label).powerset,
        prohibitedDesignatedTerm data hB s D word label base weight U := by
  have hb := uniform_weighted_centered_word_majorant B
    (fun p : ↥(data.P ∪ data.Q) => p.val) (fun p => (data.prime p).pos)
    (fun p => hB _ p.property) label (tupleForcedTarget data hB word label) base
    (fun t => forcedResidue_lt B (label t).val (data.prime _).pos
      (hB _ (label t).property) (wordDisplacement h (word.take t.1.val)))
    weight (attachedCatalogAvoidance data s B D word) hw hdep
  unfold prohibitedCenteredAverage
  change |(FiniteLaw.independent _).average _| ≤ _
  rw [uniform_weighted_divisor_word_average B
    (fun p : ↥(data.P ∪ data.Q) => p.val) (fun p => (data.prime p).pos)
    (fun p => hB _ p.property) label
    (fun t => wordDisplacement h (word.take t.1.val)) weight
    (attachedCatalogAvoidance data s B D word)]
  apply hb.trans_eq
  apply sum_congr rfl
  intro U _
  unfold prohibitedDesignatedTerm prohibitedWordDifference
  simp only [designation_sdiff_decidable (fun a b => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (Fin R × Fin J))]
  rfl

end TwoPointCorrelations
end MWalksProhibitedTraceTerms

section MBoundsTraceClassPartition
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem prohibited_trace_class_bound {α : Type*} {h J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (F : Finset α) (word : α → List SignedStep)
    (label : α → Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : α → (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (hw : ∀ a ∈ F, ∀ x, 0 ≤ weight a x)
    (hdep : ∀ a ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label a) → x i = y i) →
      weight a x = weight a y)
    (Smax Umax : ℕ) (rankBad : α → Finset (Fin R × Fin J) → Prop) :
    (∑ a ∈ F, |prohibitedCenteredAverage data hB s D (word a) (label a) (weight a)|) ≤
      (∑ a ∈ F.filter (fun a => Smax < (singletonLabels (label a)).card),
        |prohibitedCenteredAverage data hB s D (word a) (label a) (weight a)|) +
      (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
        ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter (fun U => Umax < U.card),
          prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) +
      (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
        ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
          (fun U => U.card ≤ Umax ∧ rankBad a U),
          prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) +
      (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
        ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
          (fun U => U.card ≤ Umax ∧ ¬rankBad a U),
          prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) := by
  let A (a : α) := |prohibitedCenteredAverage data hB s D (word a) (label a) (weight a)|
  let T (a : α) (U : Finset (Fin R × Fin J)) :=
    prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U
  have hp (a : α) : (∑ U ∈ (nonsingletonSlots (label a)).powerset, T a U) =
      (∑ U ∈ (nonsingletonSlots (label a)).powerset.filter (fun U => Umax < U.card), T a U) +
      (∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
        (fun U => U.card ≤ Umax ∧ rankBad a U), T a U) +
      (∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
        (fun U => U.card ≤ Umax ∧ ¬rankBad a U), T a U) := by
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro U _
    by_cases hu : Umax < U.card <;> by_cases hr : rankBad a U
    · simp [hu, Nat.not_le.mpr hu]
    · simp [hu, Nat.not_le.mpr hu]
    · simp [hu, Nat.le_of_not_gt hu, hr]
    · simp [hu, Nat.le_of_not_gt hu, hr]
  change (∑ a ∈ F, A a) ≤ _
  calc
    _ = (∑ a ∈ F.filter (fun a => Smax < (singletonLabels (label a)).card), A a) +
        (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax), A a) := by
      rw [sum_filter, sum_filter, ← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      by_cases ha : Smax < (singletonLabels (label a)).card
      · simp [ha, Nat.not_le.mpr ha]
      · simp [ha, Nat.le_of_not_gt ha]
    _ ≤ (∑ a ∈ F.filter (fun a => Smax < (singletonLabels (label a)).card), A a) +
        (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
          ∑ U ∈ (nonsingletonSlots (label a)).powerset, T a U) := by
      apply add_le_add_right
      apply sum_le_sum
      intro a ha
      exact prohibited_centering_bound data hB s D (word a) (label a) base
        (weight a) (hw a (mem_filter.mp ha).1) (hdep a (mem_filter.mp ha).1)
    _ = _ := by
      simp_rw [hp, sum_add_distrib]
      ring

end TwoPointCorrelations
end MBoundsTraceClassPartition

section MBoundsTraceDesignationSlices
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem prohibited_designation_sum_eq_slices {α : Type*} {h J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (F : Finset α) (word : α → List SignedStep)
    (label : α → Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : α → (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (keep : α → Finset (Fin R × Fin J) → Prop) :
    (∑ a ∈ F, ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter (keep a),
      prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) =
    ∑ U : Finset (Fin R × Fin J),
      ∑ a ∈ F.filter (fun a => U ⊆ nonsingletonSlots (label a) ∧ keep a U),
        prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U := by
  symm
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have hset : (univ : Finset (Finset (Fin R × Fin J))).filter
      (fun U => U ⊆ nonsingletonSlots (label a) ∧ keep a U) =
      (nonsingletonSlots (label a)).powerset.filter (keep a) := by
    ext U
    simp only [mem_filter, mem_univ, true_and, mem_powerset]
  rw [← sum_filter, hset, sum_filter]

theorem prohibited_designated_sum_eq_lit_filter {α : Type*} {h J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (F : Finset α) (word : α → List SignedStep)
    (label : α → Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : α → (↥(data.P ∪ data.Q) → Fin B) → ℝ) (U : Finset (Fin R × Fin J)) :
    (∑ a ∈ F, prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) =
      ∑ a ∈ F.filter (fun a => LitConsistent (nonsingletonSlots (label a) \ U) (label a)
        (tupleForcedTarget data hB (word a) (label a))),
        designatedReciprocal (fun p : ↥(data.P ∪ data.Q) => p.val)
          (singletonLabels (label a)) (nonsingletonSlots (label a) \ U) U (label a) *
          (data.residueLaw B hB).average
            (fun x => weight a x * |prohibitedWordDifference data hB s D (word a) (label a) base U x|) := by
  simp only [prohibitedDesignatedTerm, sum_filter]

theorem prohibited_designation_sum_le {α : Type*} {h J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (F : Finset α) (word : α → List SignedStep)
    (label : α → Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : α → (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (keep : α → Finset (Fin R × Fin J) → Prop) (A : ℝ)
    (hA : ∀ U : Finset (Fin R × Fin J),
      (∑ a ∈ F.filter (fun a => U ⊆ nonsingletonSlots (label a) ∧ keep a U),
        prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) ≤ A) :
    (∑ a ∈ F, ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter (keep a),
      prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) ≤
        (2 : ℝ) ^ (R * J) * A := by
  calc
    _ = ∑ U : Finset (Fin R × Fin J),
        ∑ a ∈ F.filter (fun a => U ⊆ nonsingletonSlots (label a) ∧ keep a U),
          prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U :=
      prohibited_designation_sum_eq_slices data hB s D F word label base weight keep
    _ ≤ ∑ _U : Finset (Fin R × Fin J), A := sum_le_sum (fun U _ => hA U)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_finset, Fintype.card_prod,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

end TwoPointCorrelations
end MBoundsTraceDesignationSlices

section MBoundsGoodTraceTotal
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_prohibited_good_trace_total (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (h J M B s D k S : ℕ)
      (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (P : Fin J → Finset ℕ) (Q : Finset ℕ)
      (F : Finset (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)))
      (hR : 0 < 2 * k) (forward : Fin (2 * k) → Bool)
      (label : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) →
        Fin (2 * k) × Fin J → ↥(data.P ∪ data.Q))
      (base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) →
        (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cut : Fin (2 * k))
      (u : ℕ → ℝ) (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → ℕ → Prop)
      (g : ℤ → ℝ) (K : ℝ)
      (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → Prop)
      (next : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
      (origin : (↥(data.P ∪ data.Q) → Fin B) → ℤ),
      1 ≤ J → L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L → (S : ℝ) ≤ L ^ (1 / 4 : ℝ) →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs) →
      2 * k ≤ D → (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
      (∀ a ∈ F, ∀ y z, (∀ i, i ∉ univ.image (label a) → y i = z i) → weight a y = weight a z) →
      (∀ a ∈ F, ∀ x, weight a x ≠ 0 → MainPaddingTests Subtype.val h B
        (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
      0 < h → 0 < s → L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ) →
      (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take cut.val).IsChain
        (fun a b => a.tuple ≠ b.tuple)) →
      (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop cut.val).IsChain
        (fun a b => a.tuple ≠ b.tuple)) →
      0 ≤ K → (∀ q, 0 ≤ u q) → (∀ j, primeHarmonicMass (P j) ≤ 2 * W) →
      (∀ a ∈ F, columnSingletonCount a.1 ≤ S) →
      (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
      (∀ a ∈ F, ∀ x, weight a x ≤
        retainedColumnPaddingWeight Q u eligible g L K extra next (origin x) a.1 a.2) →
      Real.exp (108 * L) *
        (∑ a ∈ F, ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
          (fun U => U.card ≤ ⌊L ^ (1 / 50 : ℝ)⌋₊ ∧ ∀ j, ColumnLowRank
            (tupleColumnPattern a.1 hR forward (fun i => (a.2 i).val) j)
            hR h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊),
          prohibitedDesignatedTerm data hB s D
            (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a) base (weight a) U) ≤
      (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_tuple_perfectRows_budget,
    eventually_good_trace_cost W hW] with L hL hbudget hcost
  intro h J M B s D k S data hB P Q F hR forward label base weight cut u eligible g K extra next origin
    hJ hklo hkhi hS hprime hdisjoint hpairs hRD hlabel hweight hpadding hh hs hsL
    hleft hright hK hu hmass hsingle hw hpad
  let word (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) :=
    columnTupleWord a.1 forward (fun i => (a.2 i).val)
  let keep (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q))
      (U : Finset (Fin (2 * k) × Fin J)) := U.card ≤ ⌊L ^ (1 / 50 : ℝ)⌋₊ ∧ ∀ j, ColumnLowRank
    (tupleColumnPattern a.1 hR forward (fun i => (a.2 i).val) j)
    hR h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊
  let A := (2 : ℝ) ^ (2 * S) * ((Fintype.card (BudgetColumnArrayCode J (4 * k) L) : ℝ) *
    K ^ (2 * k) * (2 * W) ^ (J * k + S))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hslice (U : Finset (Fin (2 * k) × Fin J)) :
      (∑ a ∈ F.filter (fun a => U ⊆ nonsingletonSlots (label a) ∧ keep a U),
        prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) ≤ A := by
    let E := (F.filter (fun a => U ⊆ nonsingletonSlots (label a) ∧ keep a U)).filter
      (fun a => LitConsistent (nonsingletonSlots (label a) \ U) (label a)
        (tupleForcedTarget data hB (word a) (label a)))
    have hEF : E ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
    rw [prohibited_designated_sum_eq_lit_filter]
    apply good_designated_word_sum data hB P Q E hR forward hprime hdisjoint
      (fun a ha => hpairs a (hEF ha)) hRD label (fun a ha => hlabel a (hEF ha)) base U
      (fun _ ha => (mem_filter.mp (mem_filter.mp ha).1).2.1)
      (fun _ ha => (mem_filter.mp ha).2) weight
      (fun a ha => hweight a (hEF ha)) (fun a ha => hpadding a (hEF ha)) hh hs cut
      (fun a ha => hleft a (hEF ha)) (fun a ha => hright a (hEF ha))
      L K (2 * W) hL (by exact_mod_cast (mul_le_mul_of_nonneg_left hkhi (by norm_num : (0 : ℝ) ≤ 2)))
      hsL (Nat.floor_le (Real.rpow_nonneg (by linarith) _)) ?_ ?_
      u eligible g extra next origin hK (by linarith) hu hmass
      (fun a ha => (hsingle a (hEF ha)).trans (by omega))
      (fun a ha => hw a (hEF ha)) (fun a ha => hpad a (hEF ha))
    · intro a ha
      rw [tuple_label_perfectRows a.1 hdisjoint _ Subtype.val_injective _ (hlabel a (hEF ha))]
      apply hbudget J (2 * k) P a.1 U cut
      · exact (show (columnSingletonCount a.1 : ℝ) ≤ S by exact_mod_cast hsingle a (hEF ha)).trans hS
      · exact (show (U.card : ℝ) ≤ ⌊L ^ (1 / 50 : ℝ)⌋₊ by
          exact_mod_cast (mem_filter.mp (mem_filter.mp ha).1).2.2.1).trans
          (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
    · intro a ha
      exact (mem_filter.mp (mem_filter.mp ha).1).2.2.2
  have htotal := prohibited_designation_sum_le data hB s D F word label base weight keep A
    (by
      intro U
      convert hslice U using 1
      apply sum_congr
      · ext a
        simp only [mem_filter]
      · intro a _
        rfl)
  have hexp : 2 * k * J ≤ 4 * k * J :=
    Nat.mul_le_mul_right J (Nat.mul_le_mul_right k (by decide : 2 ≤ 4))
  have htotal' := htotal.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) hexp) hA)
  convert (mul_le_mul_of_nonneg_left htotal' (Real.exp_pos (108 * L)).le).trans
    (by simpa only [mul_assoc] using hcost J k S K A hJ hklo hkhi hS hK le_rfl) using 1
  congr 1
  apply sum_congr rfl
  intro a _
  apply sum_congr
  · ext U
    simp only [mem_filter, keep]
  · intro U _
    rfl

end TwoPointCorrelations
end MBoundsGoodTraceTotal

section MBoundsTraceFourBounds
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem prohibited_trace_four_bounds {α : Type*} {h J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (F : Finset α) (word : α → List SignedStep)
    (label : α → Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : α → (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (hw : ∀ a ∈ F, ∀ x, 0 ≤ weight a x)
    (hdep : ∀ a ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label a) → x i = y i) →
      weight a x = weight a y)
    (Smax Umax : ℕ) (rankBad : α → Finset (Fin R × Fin J) → Prop)
    (single unlit rank good : ℝ)
    (hsingle : (∑ a ∈ F.filter (fun a => Smax < (singletonLabels (label a)).card),
      |prohibitedCenteredAverage data hB s D (word a) (label a) (weight a)|) ≤ single)
    (hunlit : (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
      ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
      (fun U => Umax < U.card),
      prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) ≤ unlit)
    (hrank : (∑ a ∈ F, ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter (rankBad a),
      prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) ≤ rank)
    (hgood : (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
      ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
        (fun U => U.card ≤ Umax ∧ ¬rankBad a U),
      prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) ≤ good) :
    (∑ a ∈ F, |prohibitedCenteredAverage data hB s D (word a) (label a) (weight a)|) ≤
      single + unlit + rank + good := by
  have hnonneg (a : α) (ha : a ∈ F) (U : Finset (Fin R × Fin J)) :
      0 ≤ prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U :=
    prohibitedDesignatedTerm_nonneg data hB s D (word a) (label a) base (weight a) (hw a ha) U
  have hr : (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
      ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
        (fun U => U.card ≤ Umax ∧ rankBad a U),
      prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) ≤ rank := by
    apply le_trans _ hrank
    calc
      _ ≤ ∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
          ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter (rankBad a),
          prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U := by
        apply sum_le_sum
        intro a ha
        apply sum_le_sum_of_subset_of_nonneg
        · intro U hU
          exact mem_filter.mpr ⟨(mem_filter.mp hU).1, (mem_filter.mp hU).2.2⟩
        · intro U _ _
          exact hnonneg a (mem_filter.mp ha).1 U
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro a ha _
        exact sum_nonneg (fun U _ => hnonneg a ha U)
  exact (prohibited_trace_class_bound data hB s D F word label base weight hw hdep
    Smax Umax rankBad).trans (add_le_add (add_le_add (add_le_add hsingle hunlit) hr) hgood)

end TwoPointCorrelations
end MBoundsTraceFourBounds

section MWalksProhibitedHighRankDecay
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_prohibited_high_rank_decay (h : ℕ) (Cj Cm Cw : ℝ)
    (hCj : 0 ≤ Cj) (hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (J R M Q D Y H Z s N : ℕ)
      (data : ProhibitedPrimeFamily h J M)
      (hZ : ∀ p ∈ data.P ∪ data.Q, p ≤ Z)
      (P : Fin J → Finset ℕ)
      (F : Finset (ColumnPrimeAssignment J R P × (Fin R → ℕ)))
      (forward : Fin R → Bool) (j : Fin J) (perfect : Finset (Fin R)) (cut : Fin R)
      (label : (ColumnPrimeAssignment J R P × (Fin R → ℕ)) →
        Fin R × Fin J → ↥(data.P ∪ data.Q))
      (base : ↥(data.P ∪ data.Q) → Fin Z) (U : Finset (Fin R × Fin J))
      (weight : (ColumnPrimeAssignment J R P × (Fin R → ℕ)) →
        (↥(data.P ∪ data.Q) → Fin Z) → ℝ)
      (cap : (ColumnPrimeAssignment J R P × (Fin R → ℕ)) → ℝ) (W : ℝ),
      (hR : 1 ≤ R) → (R : ℝ) ≤ 2 * L →
      (J : ℝ) ≤ Cj * Real.log L → (M : ℝ) ≤ Cm * Real.log L →
      ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (∀ l, P l ⊆ data.P) →
      (∀ l, primeHarmonicMass (P l) ≤ L ^ (2 : ℕ)) →
      primeHarmonicMass data.Q ≤ L ^ (2 : ℕ) → 1 ≤ primeHarmonicMass (P j) →
      (∀ l, ∀ p ∈ P l, p.Prime) →
      (∀ l m, m ≠ l → Disjoint (P l) (P m)) →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      (Q : ℝ) ≤ Real.exp (100 * L + 1) → (D : ℝ) ≤ Real.exp (2 * L) →
      (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∀ a ∈ F, ∀ i, (columnTuple a.1 i, a.2 i) ∈ data.pairs) →
      (∀ a ∈ F, ∀ i, a.2 i ≤ Q) →
      (∀ a ∈ F, ∀ i, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D) →
      (∀ a ∈ F, ¬ColumnLowRank (tupleColumnPattern a.1 (by omega) forward a.2 j)
        (by change 0 < R; omega) h perfect cut ⌊L ^ (1 / 50 : ℝ)⌋₊) →
      (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
      (∀ a ∈ F, perfect ⊆ perfectRows (label a) U) →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∀ a ∈ F, U ⊆ nonsingletonSlots (label a)) →
      (∀ a ∈ F, 0 ≤ cap a) →
      (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
      (∀ a ∈ F, ∀ x, weight a x ≤ cap a) →
      (∀ a ∈ F, ∀ x, weight a x ≠ 0 →
        MainPaddingTests Subtype.val h Z (columnTupleWord a.1 forward a.2) x) →
      (∀ a ∈ F, cap a * 2 ^ (singletonLabels (label a)).card ≤ W) →
      (∑ a ∈ F, prohibitedDesignatedTerm data hZ s N
        (columnTupleWord a.1 forward a.2) (label a) base (weight a) U) ≤
        Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) := by
  filter_upwards [eventually_weighted_high_rank_words h Cj Cm Cw hCj hCm hCw] with L hdecay
  intro J R M Q D Y H Z s N data hZ P F forward j perfect cut label base U weight cap W
    hR hRL hJ hM hT hRp hP hmass hQmass hV hprime hdisjoint hlo hY hQ hD hYexp hH
    hpairs hq hd hrank hlabel hperfect hW hWexp hU hcap hw hwcap hpadding hcost
  let E := F.filter (fun a => LitConsistent (nonsingletonSlots (label a) \ U) (label a)
    (tupleForcedTarget data hZ (columnTupleWord a.1 forward a.2) (label a)))
  have hEF : E ⊆ F := filter_subset _ _
  obtain ⟨origin, horigin⟩ := ambient_tuple_lit_origins E
    (fun a => a.1) Z Subtype.val data.prime Subtype.val_injective
    (fun p => hZ _ p.property) label (fun a ha => hlabel a (hEF ha)) U
    (fun a i => wordDisplacement h ((columnTupleWord a.1 forward a.2).take i.val))
    base perfect (fun a ha => hperfect a (hEF ha)) (fun a ha => (mem_filter.mp ha).2)
  have hlow : ∀ a ∈ E, ∀ p ∈ nonsingletonLabels (label a), (H : ℝ) ≤ p.val := by
    intro a ha p hp
    have hn : 0 < (labelOccurrences (label a) p).card :=
      lt_of_lt_of_le (by norm_num) (mem_filter.mp hp).2
    obtain ⟨t, ht⟩ := card_pos.mp hn
    have he : label a t = p := (mem_filter.mp ht).2
    rw [← he, hlabel a (hEF ha) t.1 t.2]
    exact_mod_cast hlo _ (hP t.2 (a.1 t.2 t.1).property)
  have hb := hdecay ↥(data.P ∪ data.Q) J R M Q D Y H Z P data.Q E forward j perfect cut
    (fun w q => origin (w, q)) Subtype.val (fun p => (data.prime p).pos)
    (fun p => hZ _ p.property) label
    (fun a => tupleForcedTarget data hZ (columnTupleWord a.1 forward a.2) (label a))
    base U weight (fun a => attachedCatalogAvoidance data s Z N (columnTupleWord a.1 forward a.2))
    cap W hR hRL hJ hM hT hRp hmass hQmass hV hprime hdisjoint
    (fun p hp => hlo p (hP j hp)) (fun p hp => hY p (hP j hp)) hQ hD hYexp hH
    (fun a ha => hq a (hEF ha)) (fun a ha => hd a (hEF ha))
    (fun a ha i => data.padding_squarefree _ (hpairs a (hEF ha) i))
    (fun a ha i => data.padding_pool _ (hpairs a (hEF ha) i))
    (fun a ha i => data.padding_card _ (hpairs a (hEF ha) i))
    (fun a ha => hrank a (hEF ha))
    (fun a ha i hi => horigin a ha i hi j) hW hWexp Subtype.val_injective
    (fun a ha => hU a (hEF ha)) hlow
    (fun a ha => supplied_tuple_padding_disjoint data a.1 a.2
      (hpairs a (hEF ha)) hprime hdisjoint)
    (fun a ha => supplied_tuple_label_seen data a.1 forward a.2 (hpairs a (hEF ha))
      hprime hdisjoint (label a) (hlabel a (hEF ha)))
    (fun a ha p hp => ⟨⟨p, data.supplied_word_support_subset _
      (columnTupleWord_pairs data a.1 forward a.2 (hpairs a (hEF ha))) hp⟩, rfl⟩)
    (fun a ha => hcap a (hEF ha)) (fun a ha => hw a (hEF ha))
    (fun a ha => hwcap a (hEF ha))
    (fun _ _ _ => witnessAvoidance_abs_le_one _ _)
    (fun a ha x hx => supplied_tuple_padding_retained data a.1 forward a.2
      (hpairs a (hEF ha)) hprime hdisjoint (label a) (hlabel a (hEF ha)) x
      (hpadding a (hEF ha) x hx))
    (fun a ha => hcost a (hEF ha))
  apply le_trans _ hb
  simp only [E, sum_filter, prohibitedDesignatedTerm, prohibitedWordDifference]
  rfl

end TwoPointCorrelations
end MWalksProhibitedHighRankDecay

section MWalksHighRankTraceSlices
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def highRankTraceSlice {J R : ℕ} {P : Fin J → Finset ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (ColumnPrimeAssignment J R P × (Fin R → ℕ)))
    (label : (ColumnPrimeAssignment J R P × (Fin R → ℕ)) → Fin R × Fin J → ι)
    (forward : Fin R → Bool) (hR : 0 < R) (h r : ℕ) (cut : Fin R)
    (U : Finset (Fin R × Fin J)) (perfect : Finset (Fin R)) (j : Fin J) :=
  F.filter (fun a => U ⊆ nonsingletonSlots (label a) ∧ perfectRows (label a) U = perfect ∧
    ¬ColumnLowRank (tupleColumnPattern a.1 hR forward a.2 j) hR h perfect cut r)

theorem prohibited_high_rank_sum_le_slices {h J M R B : ℕ} {P : Fin J → Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D r : ℕ) (F : Finset (ColumnPrimeAssignment J R P × (Fin R → ℕ)))
    (label : (ColumnPrimeAssignment J R P × (Fin R → ℕ)) →
      Fin R × Fin J → ↥(data.P ∪ data.Q))
    (forward : Fin R → Bool) (hR : 0 < R) (cut : Fin R)
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (ColumnPrimeAssignment J R P × (Fin R → ℕ)) →
      (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (hw : ∀ a ∈ F, ∀ x, 0 ≤ weight a x) :
    (∑ a ∈ F, ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
      (fun U => ∃ j, ¬ColumnLowRank (tupleColumnPattern a.1 hR forward a.2 j)
        hR h (perfectRows (label a) U) cut r),
      prohibitedDesignatedTerm data hB s D (columnTupleWord a.1 forward a.2)
        (label a) base (weight a) U) ≤
      ∑ U : Finset (Fin R × Fin J), ∑ perfect : Finset (Fin R), ∑ j : Fin J,
        ∑ a ∈ highRankTraceSlice F label forward hR h r cut U perfect j,
          prohibitedDesignatedTerm data hB s D (columnTupleWord a.1 forward a.2)
            (label a) base (weight a) U := by
  let T a U := prohibitedDesignatedTerm data hB s D (columnTupleWord a.1 forward a.2)
    (label a) base (weight a) U
  let S a U perfect j := U ⊆ nonsingletonSlots (label a) ∧
    perfectRows (label a) U = perfect ∧
    ¬ColumnLowRank (tupleColumnPattern a.1 hR forward a.2 j) hR h perfect cut r
  have hT a (ha : a ∈ F) U : 0 ≤ T a U :=
    prohibitedDesignatedTerm_nonneg data hB s D _ _ base _ (hw a ha) U
  have hnonneg a (ha : a ∈ F) U perfect j :
      0 ≤ if S a U perfect j then T a U else 0 := by
    split_ifs
    · exact hT a ha U
    · exact le_rfl
  have hpoint a (ha : a ∈ F) U (hU : U ∈ (nonsingletonSlots (label a)).powerset.filter
      (fun U => ∃ j, ¬ColumnLowRank (tupleColumnPattern a.1 hR forward a.2 j)
        hR h (perfectRows (label a) U) cut r)) :
      T a U ≤ ∑ perfect : Finset (Fin R), ∑ j : Fin J, if S a U perfect j then T a U else 0 := by
    obtain ⟨hU, j, hj⟩ := mem_filter.mp hU
    have hs : S a U (perfectRows (label a) U) j := ⟨mem_powerset.mp hU, rfl, hj⟩
    calc
      T a U = if S a U (perfectRows (label a) U) j then T a U else 0 := (ite_eq_left hs).symm
      _ ≤ ∑ j : Fin J, if S a U (perfectRows (label a) U) j then T a U else 0 :=
        single_le_sum (f := fun j => if S a U (perfectRows (label a) U) j then T a U else 0)
          (fun j _ => hnonneg a ha U _ j) (mem_univ j)
      _ ≤ _ := single_le_sum
        (f := fun perfect => ∑ j : Fin J, if S a U perfect j then T a U else 0)
        (fun perfect _ => sum_nonneg (fun j _ => hnonneg a ha U perfect j))
        (mem_univ (perfectRows (label a) U))
  calc
    _ ≤ ∑ a ∈ F, ∑ U : Finset (Fin R × Fin J), ∑ perfect : Finset (Fin R), ∑ j : Fin J,
        if S a U perfect j then T a U else 0 := by
      apply sum_le_sum
      intro a ha
      apply (sum_le_sum (fun U hU => hpoint a ha U hU)).trans
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro U _ _
      exact sum_nonneg (fun perfect _ => sum_nonneg (fun j _ => hnonneg a ha U perfect j))
    _ = _ := by
      simp only [highRankTraceSlice, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro U _
      rw [sum_comm]
      apply sum_congr rfl
      intro perfect _
      rw [sum_comm]

theorem prohibited_high_rank_sum_le_uniform_slices {h J M R B : ℕ} {P : Fin J → Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D r : ℕ) (F : Finset (ColumnPrimeAssignment J R P × (Fin R → ℕ)))
    (label : (ColumnPrimeAssignment J R P × (Fin R → ℕ)) →
      Fin R × Fin J → ↥(data.P ∪ data.Q))
    (forward : Fin R → Bool) (hR : 0 < R) (cut : Fin R)
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (ColumnPrimeAssignment J R P × (Fin R → ℕ)) →
      (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (hw : ∀ a ∈ F, ∀ x, 0 ≤ weight a x) (E : ℝ)
    (hE : ∀ U perfect j,
      (∑ a ∈ highRankTraceSlice F label forward hR h r cut U perfect j,
        prohibitedDesignatedTerm data hB s D (columnTupleWord a.1 forward a.2)
          (label a) base (weight a) U) ≤ E) :
    (∑ a ∈ F, ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
      (fun U => ∃ j, ¬ColumnLowRank (tupleColumnPattern a.1 hR forward a.2 j)
        hR h (perfectRows (label a) U) cut r),
      prohibitedDesignatedTerm data hB s D (columnTupleWord a.1 forward a.2)
        (label a) base (weight a) U) ≤ (2 : ℝ) ^ (R * J) * 2 ^ R * J * E := by
  apply (prohibited_high_rank_sum_le_slices data hB s D r F label forward hR cut base weight hw).trans
  calc
    _ ≤ ∑ _U : Finset (Fin R × Fin J), ∑ _perfect : Finset (Fin R), ∑ _j : Fin J, E :=
      sum_le_sum (fun U _ => sum_le_sum (fun perfect _ => sum_le_sum (fun j _ => hE U perfect j)))
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_finset, Fintype.card_prod,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      ring

end TwoPointCorrelations
end MWalksHighRankTraceSlices

end DyadicChowlaOai007
