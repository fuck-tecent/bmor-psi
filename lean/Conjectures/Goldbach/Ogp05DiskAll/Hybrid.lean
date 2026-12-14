import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Singleton
import Conjectures.Goldbach.Ogp05DiskAll.Paths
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

section MWalksAttachedCatalogAvoidance

open Finset
open scoped Classical

lemma attachedResiduePositiveWord_iff {ι : Type*} (p : ι → G) (h : G) (B : ℕ)
    (w : List SignedStep) (a n : G) (x : ι → Fin B)
    (hn : ∀ i, (gModMk (p i) (n)) = (resDigit (p i) ((x i).val)))
    (hsq : ∀ t ∈ w, Canonical (t.padding * t.tuple))
    (hcover : ∀ q ∈ wordDivisorPrimeSupport w, ∃ i, p i = q) :
    AttachedResiduePositiveWord p h w a B x ↔ PositiveWord h (n + a) w := by
  let r (i : ι) : GMod (p i) := (resDigit (p i) ((x i).val)) + (gModMk (p i) (a))
  have hr : ∀ i, (gModMk (p i) ((n + a : G))) = r i := by
    intro i
    simp only [map_add, hn, r]
  rw [← residuePositiveWord_iff p h w r (n + a) hr hsq hcover]
  constructor
  · intro ht k i hi
    change (resDigit (p i) ((x i).val)) + (gModMk (p i) (a)) = _
    rw [ht k i hi, map_add]
    ring
  · intro ht k i hi
    have he := ht k i hi
    change (resDigit (p i) ((x i).val)) + (gModMk (p i) (a)) = _ at he
    change (resDigit (p i) ((x i).val)) = _
    rw [map_add]
    calc
      _ = ((resDigit (p i) ((x i).val)) + (gModMk (p i) (a))) - gModMk (p i) a := by ring
      _ = _ := by rw [he]; ring

noncomputable def attachedCatalogAvoidance {h : G} {J M : ℕ}
    (F : ProhibitedPrimeFamily h J M) (s B D : ℕ) (main : List SignedStep)
    (x : ↥(F.P ∪ F.Q) → Fin B) : ℝ :=
  witnessAvoidance
    (fun a : Fin (D + 1) × ProhibitedCatalog F.pairs h s => fun z => decide
      (AttachedResiduePositiveWord (fun p : ↥(F.P ∪ F.Q) => p.val) h
        (decodeStepWord a.2.val) (wordDisplacement h (main.take (min a.1.val main.length))) B z)) x

theorem attachedCatalogAvoidance_ne_zero_iff {h : G} {J M : ℕ}
    (F : ProhibitedPrimeFamily h J M) (s B D : ℕ) (main : List SignedStep)
    (hD : main.length ≤ D) (x : ↥(F.P ∪ F.Q) → Fin B) (n : G)
    (hn : ∀ p : ↥(F.P ∪ F.Q), (gModMk p.val (n)) = (resDigit p.val ((x p).val))) :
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

end MWalksAttachedCatalogAvoidance

section MBoundsCatalogVertexIndicator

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

theorem attachedCatalogAvoidance_eq_indicator {h : G} {J M : ℕ}
    (F : ProhibitedPrimeFamily h J M) (s B D : ℕ) (main : List SignedStep)
    (hD : main.length ≤ D) (x : ↥(F.P ∪ F.Q) → Fin B) (n : G)
    (hn : ∀ p : ↥(F.P ∪ F.Q), (gModMk p.val (n)) = (resDigit p.val ((x p).val))) :
    attachedCatalogAvoidance F s B D main x =
      if ∀ v ≤ main.length, ¬ProhibitedSite h s (fun d q => (d, q) ∈ F.pairs)
        (n + wordDisplacement h (main.take v)) then 1 else 0 := by
  split_ifs with hkeep
  · exact witnessAvoidance_eq_one_of_ne_zero _ x
      ((attachedCatalogAvoidance_ne_zero_iff F s B D main hD x n hn).mpr hkeep)
  · by_contra hne
    exact hkeep ((attachedCatalogAvoidance_ne_zero_iff F s B D main hD x n hn).mp hne)

theorem attachedCatalogAvoidance_eq_departure_product {h : G} {J M : ℕ}
    (F : ProhibitedPrimeFamily h J M) (s B D : ℕ) (main : List SignedStep)
    (hD : main.length ≤ D) (hlen : 0 < main.length) (hclosed : wordDisplacement h main = 0)
    (x : ↥(F.P ∪ F.Q) → Fin B) (n : G)
    (hn : ∀ p : ↥(F.P ∪ F.Q), (gModMk p.val (n)) = (resDigit p.val ((x p).val))) :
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

end MBoundsCatalogVertexIndicator

section MWalksClosedVertexMask

open Finset
open scoped Classical

lemma closed_binary_mask_product {m : ℕ} (hm : 0 < m)
    (site : Fin (m + 1) → G) (hclosed : site (Fin.last m) = site 0)
    (mask : G → ℝ) (hmask : ∀ z, mask z = 0 ∨ mask z = 1) :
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
    (h : G) (step : Fin m → SignedStep) (n : G)
    (hclosed : wordDisplacement h (List.ofFn step) = 0)
    (weight : SignedStep → G → ℝ) (mask : G → ℝ)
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

end MWalksClosedVertexMask

section MWalksGoodWordHybrid

open Finset
open scoped Classical

theorem good_word_integer_hybrid {h : G} {J M B s D m : ℕ}
    (data : ProhibitedPrimeFamily h J M) (step : Fin m → SignedStep)
    (hstep : ∀ i, ((step i).tuple, (step i).padding) ∈ data.pairs)
    (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B) (hmD : m ≤ D)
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
    ∃ n : G,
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
  have hcop : Pairwise (fun p q : ↥(data.P ∪ data.Q) => IsCoprime p.val q.val) := by
    intro p q hpq
    exact (coprime_primes (data.prime p) (data.prime q)).mpr
      (fun he => hpq (Subtype.ext he))
  obtain ⟨n, hn⟩ := exists_common_integer_residue (fun p : ↥(data.P ∪ data.Q) => p.val)
    hcop (fun p => (resDigit p.val ((y p).val)))
  refine ⟨n, ?_, ?_⟩
  · intro i hi
    have hsquare := data.whole_squarefree _ (hstep i)
    have htests : ∀ q ∈ ((step i).padding * (step i).tuple).primeFactors,
        (q : G) ∣ n + wordDisplacement h (main.take i.val) := by
      intro q hq
      have hq' := hq
      rw [primeFactors_mul (data.padding_squarefree _ (hstep i)).ne_zero
        (data.tuple_squarefree _ (hstep i)).ne_zero, mem_union] at hq'
      have hqpool : q ∈ data.P ∪ data.Q := by
        rcases hq' with hpad | htup
        · exact mem_union_right _ (data.padding_pool _ (hstep i) hpad)
        · exact mem_union_left _ (data.tuple_pool _ (hstep i) htup)
      let c : ↥(data.P ∪ data.Q) := ⟨q, hqpool⟩
      apply (residue_offset_divisibility ((resDigit c.val ((y c).val))) n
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
        exact digit_index (data.prime c).ne_zero
          (-(gModMk c.val (wordDisplacement h (main.take i.val))))
    have hd := (squarefree_divisor_iff ((step i).padding * (step i).tuple) hsquare
      (n + wordDisplacement h (main.take i.val))).mpr htests
    simpa only [SignedStep.divisor] using hd
  · have hmainD : main.length ≤ D := by simpa only [main, List.length_ofFn] using hmD
    have havoid := (attachedCatalogAvoidance_ne_zero_iff data s B D main hmainD y n hn).mp hyG
    simpa only [main, List.length_ofFn] using havoid

end MWalksGoodWordHybrid
