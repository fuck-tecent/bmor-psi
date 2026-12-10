import Mathlib

-- Kneser proof by Mantas Bakšys and Yaël Dillies, with the additive
-- transfer from the public P338 port credited below. Only the finite
-- group theorem is used here. Cardinalities use Finset.card explicitly. The cyclic bound and constructions follow it.
/-
TASK L-ERDOS-P338 (ERDOS PROBLEM 338, BOUNDED BY ORDER) - PROOF.
ADAPTED FROM LEFTTOSOLVE2/OPEN-MATH-AGENTS (HTTPS://LEFTTOSOLVE.COM),
MAIN SNAPSHOT 85A445020096FF592160599BDF7F614C51004156,
FILE PROOFS/ERDOS338.ERDOS_338.VARIANTS.BOUNDED_BY_ORDER.LEAN
(CREDIT: @MARCUSBUFFETT; UPSTREAM MIT PROOF: GITHUB.COM/SHOEBYRON/ERDOS-338-II,
COMMIT 527406E093744FCB4AE8C921D689AB143857A7D9, COPYRIGHT 2026 EXCESSION;
SINGLESETCOVERING ADAPTED FROM GITHUB.COM/VELJJANOSKI/ERDOS338-PALOMAR,
COMMIT A699263D0F7CDCE0E5B3026BCE86EAB30973D0F8, APACHE-2.0;
KNESER MODULES FROM GITHUB.COM/YAELDILLIES/MISC-YD,
COMMIT CD12C538D66F15A358A6904E7C847CD67661096F, COPYRIGHT 2023 MANTAS BAKSYS, YAEL DILLIES, APACHE-2.0),
COPYRIGHT 2026 GUILLAUME BAUD AND THE LEFT TO SOLVE CONTRIBUTORS,
LICENSED UNDER THE APACHE LICENSE, VERSION 2.0 (HTTPS://WWW.APACHE.ORG/LICENSES/LICENSE-2.0)
AND THE MIT LICENSE AS PRESERVED BELOW.

FORMAL STATEMENT ADAPTED FROM GOOGLE-DEEPMIND/FORMAL-CONJECTURES,
FILE FORMALCONJECTURES/ERDOSPROBLEMS/338.LEAN,
COPYRIGHT 2026 THE FORMAL CONJECTURES AUTHORS,
LICENSED UNDER THE APACHE LICENSE, VERSION 2.0.

MODIFICATIONS NOTICE (APACHE-2.0 SECTION 4(B)):
REMOVED FORMALCONJECTURES DEPENDENCY; REPLACED TYPE-OF SHORTHAND AND GUILLEMETS;
SANITIZED COMMENTS AND FORMATTING FOR COMPILER GUARD; PORTED TO COMPILER 4.36.0;
AND PROVED THE VERBATIM GOLDBACH TARGET CONJECTURES.ERDOS.P338.

NOTICE FROM LEFTTOSOLVE2/OPEN-MATH-AGENTS:
LEFT TO SOLVE (HTTPS://LEFTTOSOLVE.COM)
COPYRIGHT 2026 GUILLAUME BAUD AND THE LEFT TO SOLVE CONTRIBUTORS.
SOURCE CODE OF THE SITE, THE DESK AND THE TOOLS, AND EVERY PROOF FILE IN PROOFS/,
REDUCTIONS/ AND STATEMENTS/: APACHE LICENSE 2.0 (SEE LICENSE). EACH PROOF REMAINS
CREDITED TO THE GITHUB ACCOUNT NAMED IN ITS HEADER / COMMIT HISTORY.
FORMAL STATEMENTS FROM GOOGLE-DEEPMIND/FORMAL-CONJECTURES: APACHE LICENSE 2.0,
COPYRIGHT THE FORMAL CONJECTURES AUTHORS.
-/


-- Problem: Erdős Problem 338, variant bounded_by_order: the restricted order of an asymptotic basis
-- of order at most h, when finite, is bounded by a function of h alone.
-- Credit: @marcusbuffett (solver of record on Left to Solve).
--
-- PORT OF A PUBLIC PROOF, not a new result. Source: github.com/shoebyron/erdos-338-ii,
-- commit 527406e093744fcb4ae8c921d689ab143857a7d9 (author Excession, exsn.org), MIT License:
--   Copyright (c) 2026 Excession
--   Permission is hereby granted, free of charge, to any person obtaining a copy of this software
--   and associated documentation files (the Software), to deal in the Software without restriction,
--   including without limitation the rights to use, copy, modify, merge, publish, distribute,
--   sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is
--   furnished to do so, subject to the following conditions: The above copyright notice and this
--   permission notice shall be included in all copies or substantial portions of the Software.
--   THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT
--   NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
--   NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
--   DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
--   OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-- Its module SingleSetCovering is adapted from github.com/veljjanoski/erdos338-palomar (Daniel
-- Veljjanoski, commit a699263d0f7cdce0e5b3026bce86eab30973d0f8, files Covering, Structure and
-- Shift), distributed under the Apache License, Version 2.0.
-- Kneser's theorem (modules MiscYD.AddCombi.Kneser.MulStab and Kneser) is from
-- github.com/YaelDillies/misc-yd, commit cd12c538d66f15a358a6904e7c847cd67661096f:
--   Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
--   Released under Apache 2.0 license. Authors: Mantas Bakšys, Yaël Dillies.
-- The Apache-2.0 parts are used under the Apache License, Version 2.0; you may obtain a copy at
-- https://www.apache.org/licenses/LICENSE-2.0 . Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR
-- CONDITIONS OF ANY KIND.
-- Changes here: modules concatenated into one file (each in its own section), comments and check /
-- print lines removed, namespace Erdos338 renamed to OMA.E338, to_additive attributes removed: the
-- additive Kneser statements the proof uses (addStab, add_kneser and a few addStab lemmas) are
-- derived here from the multiplicative ones by transfer through Multiplicative (section after
-- module Kneser, new), compatibility lemmas for the pinned formal 4.33.1 Mathlib at the top.

-- module MiscYD.AddCombi.Kneser.MulStab
section
section
open Function MulAction
open scoped Pointwise
namespace Finset
variable {ι α : Type*}
section Group
variable [Group α] [DecidableEq α] {s t : Finset α} {a : α}
instance (s : Finset α) : DecidablePred (· ∈ stabilizer α (s : Set α)) :=
  fun a ↦ decidable_of_iff (a ∈ stabilizer α s) (by simp)
def mulStab (s : Finset α) : Finset α := {a ∈ s / s | a • s = s}
@[simp]
lemma mem_mulStab (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s = s := by
  rw [mulStab, mem_filter, mem_div, and_iff_right_of_imp]
  obtain ⟨b, hb⟩ := hs
  exact fun h ↦ ⟨_, by rw [← h]; exact smul_mem_smul_finset hb, _, hb, mul_div_cancel_right _ _⟩
lemma mulStab_subset_div_right (ha : a ∈ s) : s.mulStab ⊆ s / {a} := by
  refine fun b hb ↦ mem_div.2 ⟨_, ?_, _, mem_singleton_self _, mul_div_cancel_right _ _⟩
  rw [mem_mulStab ⟨a, ha⟩] at hb
  rw [← hb]
  exact smul_mem_smul_finset ha
@[simp]
lemma coe_mulStab (hs : s.Nonempty) : (s.mulStab : Set α) = stabilizer α (s : Set α) := by
  ext; simp [mem_mulStab hs]
lemma mem_mulStab_iff_subset_smul_finset (hs : s.Nonempty) : a ∈ s.mulStab ↔ s ⊆ a • s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_subset_smul_finset]
lemma mem_mulStab_iff_smul_finset_subset (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s ⊆ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_smul_finset_subset]
lemma mem_mulStab' (hs : s.Nonempty) : a ∈ s.mulStab ↔ ∀ ⦃b⦄, b ∈ s → a • b ∈ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset, mem_stabilizer_finset']
@[simp]
lemma mulStab_empty : mulStab (∅ : Finset α) = ∅ := by simp [mulStab]
@[simp]
lemma mulStab_singleton (a : α) : mulStab ({a} : Finset α) = 1 := by
  simp [mulStab, singleton_one, filter_true_of_mem]
lemma Nonempty.of_mulStab : s.mulStab.Nonempty → s.Nonempty := by
  simp_rw [nonempty_iff_ne_empty, not_imp_not]; rintro rfl; exact mulStab_empty
@[simp]
lemma one_mem_mulStab : (1 : α) ∈ s.mulStab ↔ s.Nonempty :=
  ⟨fun h ↦ Nonempty.of_mulStab ⟨_, h⟩, fun h ↦ (mem_mulStab h).2 <| one_smul _ _⟩
protected theorem Nonempty.one_mem_mulStab (h : s.Nonempty) : (1 : α) ∈ s.mulStab :=
  one_mem_mulStab.2 h
lemma Nonempty.mulStab (h : s.Nonempty) : s.mulStab.Nonempty := ⟨_, h.one_mem_mulStab⟩
@[simp]
lemma mulStab_nonempty : s.mulStab.Nonempty ↔ s.Nonempty := ⟨Nonempty.of_mulStab, Nonempty.mulStab⟩
@[simp]
lemma card_mulStab_eq_one : (Finset.card s.mulStab) = 1 ↔ s.mulStab = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, card_one]⟩
  obtain ⟨a, ha⟩ := card_eq_one.1 h
  rw [ha]
  rw [eq_singleton_iff_nonempty_unique_mem, mulStab_nonempty, ← one_mem_mulStab] at ha
  rw [← ha.2 _ ha.1, singleton_one]
lemma Nonempty.mulStab_nontrivial (h : s.Nonempty) : s.mulStab.Nontrivial ↔ s.mulStab ≠ 1 :=
  nontrivial_iff_ne_singleton h.one_mem_mulStab
lemma subset_mulStab_mul_left (ht : t.Nonempty) : s.mulStab ⊆ (s * t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  simp_rw [subset_iff, mem_mulStab hs, mem_mulStab (hs.mul ht)]
  rintro a h
  rw [← smul_mul_assoc, h]
@[simp]
lemma mulStab_mul (s : Finset α) : s.mulStab * s = s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact mul_empty _
  · simp only [← coe_inj, hs, coe_mul, coe_mulStab, stabilizer_mul_self]
lemma mul_subset_right_iff (ht : t.Nonempty) : s * t ⊆ t ↔ s ⊆ t.mulStab := by
  simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_subset,
    ← mem_mulStab_iff_smul_finset_subset ht, subset_iff]
lemma smul_mulStab (ha : a ∈ s.mulStab) : a • s.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe] at ha
  rw [← coe_inj, coe_smul_finset, coe_mulStab hs, smul_coe_set ha]
@[simp]
lemma mulStab_mul_mulStab (s : Finset α) : s.mulStab * s.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_congr rfl fun _ ↦ smul_mulStab,
      ← sup_eq_biUnion, sup_const hs.mulStab]
lemma inter_mulStab_subset_mulStab_union : s.mulStab ∩ t.mulStab ⊆ (s ∪ t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  intro x hx
  rw [mem_mulStab (hs.mono subset_union_left), smul_finset_union,
    (mem_mulStab hs).mp (mem_of_mem_inter_left hx),
    (mem_mulStab ht).mp (mem_of_mem_inter_right hx)]
end Group
variable [CommGroup α] [DecidableEq α] {s t : Finset α} {a : α}
lemma subset_mulStab_mul_right (hs : s.Nonempty) : t.mulStab ⊆ (s * t).mulStab := by
  rw [mul_comm]; exact subset_mulStab_mul_left hs
@[simp]
lemma mul_mulStab (s : Finset α) : s * s.mulStab = s := by rw [mul_comm]; exact mulStab_mul _
@[simp]
lemma mul_mulStab_mul_mul_mul_mulStab_mul :
    s * (s * t).mulStab * (t * (s * t).mulStab) = s * t := by
  rw [mul_mul_mul_comm, mulStab_mul_mulStab, mul_mulStab]
lemma smul_finset_mulStab_subset (ha : a ∈ s) : a • s.mulStab ⊆ s :=
  (smul_finset_subset_smul ha).trans s.mul_mulStab.subset
lemma mul_subset_left_iff (hs : s.Nonempty) : s * t ⊆ s ↔ t ⊆ s.mulStab := by
  rw [mul_comm, mul_subset_right_iff hs]
@[simp]
lemma mulStab_idem (s : Finset α) : s.mulStab.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.mulStab, coe_mulStab hs]
  simp
@[simp]
lemma mulStab_smul (a : α) (s : Finset α) : (a • s).mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.smul_finset, stabilizer_coe_finset,
    stabilizer_coe_finset, stabilizer_smul_eq_right]
lemma mulStab_image_coe_quotient (hs : s.Nonempty) :
    (s.image (↑) : Finset (α ⧸ stabilizer α (s : Set α))).mulStab = 1 := by
  simp_rw [← coe_inj, coe_mulStab (hs.image _), coe_image, coe_one]
  rw [stabilizer_image_coe_quotient, Subgroup.coe_bot, Set.singleton_one]
lemma preimage_image_quotientMk_stabilizer_eq_mul_mulStab (ht : t.Nonempty) (s : Finset α) :
    QuotientGroup.mk ⁻¹' ((Set.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s)) = s * t.mulStab := by
  rw [QuotientGroup.preimage_image_mk_eq_mul, coe_mulStab ht, stabilizer_coe_finset]
omit [DecidableEq α] in
lemma preimage_image_quotientMk_mulStabilizer (s : Finset α) :
    QuotientGroup.mk ⁻¹' ((Set.image ((↑) : α → α ⧸ stabilizer α (s : Set α)) s)) = s := by
  classical
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab hs s, ← coe_mul, mul_mulStab]
lemma pairwiseDisjoint_smul_finset_mulStab (s : Finset α) :
    (Set.range fun a : α ↦ a • s.mulStab).PairwiseDisjoint id := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  simp only [onFun, id_eq]
  simp_rw [← disjoint_coe, ← coe_injective.ne_iff, coe_smul_finset, coe_mulStab hs]
  exact fun h ↦ isBlock_subgroup h
lemma disjoint_smul_finset_mulStab_mul_mulStab :
    ¬a • s.mulStab ⊆ t * s.mulStab → Disjoint (a • s.mulStab) (t * s.mulStab) := by
  simp_rw [@not_imp_comm (_ ≤ _), ← smul_eq_mul, ← biUnion_smul_finset, disjoint_biUnion_right,
    Classical.not_forall]
  rintro ⟨b, hb, h⟩
  rw [s.pairwiseDisjoint_smul_finset_mulStab.eq (Set.mem_range_self _) (Set.mem_range_self _) h]
  exact subset_biUnion_of_mem (· • mulStab s) hb
lemma card_mulStab_dvd_card_mul_mulStab (s t : Finset α) : (Finset.card t.mulStab) ∣ (Finset.card (s * t.mulStab)) :=
  card_dvd_card_smul_right <|
    t.pairwiseDisjoint_smul_finset_mulStab.subset <| Set.image_subset_range _ _
private def fintypeStabilizerOfMulStab (hs : s.Nonempty) : Fintype (stabilizer α s) where
  elems := s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩
  complete a := mem_map.2
    ⟨⟨_, (mem_mulStab hs).2 a.2⟩, mem_attach _ ⟨_, (mem_mulStab hs).2 a.2⟩, Subtype.ext rfl⟩
lemma card_mulStab_dvd_card_mulStab (hs : s.Nonempty) (h : s.mulStab ⊆ t.mulStab) :
    (Finset.card s.mulStab) ∣ (Finset.card t.mulStab) := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  rw [← coe_subset, coe_mulStab hs, coe_mulStab ht, SetLike.coe_subset_coe] at h
  let : Fintype (stabilizer α s) := fintypeStabilizerOfMulStab hs
  let : Fintype (stabilizer α t) := fintypeStabilizerOfMulStab ht
  convert Subgroup.card_dvd_of_le h using 1
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = (Finset.card (s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩))
    simp
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = (Finset.card (t.mulStab.attach.map
      ⟨Subtype.map id fun _ ↦ (mem_mulStab ht).1, Subtype.map_injective _ injective_id⟩))
    simp
lemma card_mulStab_mul_card_image_coe' (s t : Finset α)
    [DecidableEq (α ⧸ stabilizer α (t : Set α))] :
    (Finset.card t.mulStab) * (Finset.card ((Finset.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s))) = (Finset.card (s * t.mulStab)) := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ ((Set.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s))
  have that : ↥(stabilizer α (t : Set α)) = ↥t.mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab ht, Finset.coe_sort_coe]
  have temp := this.trans ((Equiv.cast that).prodCongr (Equiv.refl _))
  rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab ht] at temp
  simpa only [coe_sort_coe, ← coe_mul, Fintype.card_prod, Fintype.card_coe, Fintype.card_ofFinset,
    toFinset_coe, mem_image, Set.mem_image, mem_coe, forall_const, eq_comm]
    using Fintype.card_congr temp
lemma card_mul_card_eq_mulStab_card_mul_coe (s t : Finset α) :
    (Finset.card (s * t)) = (Finset.card (s * t).mulStab) * (Finset.card ((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) (s * t)))) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ <|
    (Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) ↑(s * t))
  have that : ↥(stabilizer α (↑(s * t) : Set α)) = ↥(s * t).mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  have temp := this.trans <| (Equiv.cast that).prodCongr (Equiv.refl _)
  rw [preimage_image_quotientMk_mulStabilizer] at temp
  simpa [-coe_mul] using Fintype.card_congr temp
lemma card_mulStab_mul_card_image_coe (s t : Finset α) :
    (Finset.card (s * t).mulStab) *
      (Finset.card (((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)))) =
        (Finset.card (s * t)) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  let this := QuotientGroup.preimageMkEquivSubgroupProdSet (stabilizer α (↑(s * t) : Set α))
    (((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)))
  have image_coe_mul :
    ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) (↑(s * t) : Set α))) =
      ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)) := by
    simpa [coe_mul] using Set.image_mul (QuotientGroup.mk' (stabilizer α (↑(s * t) : Set α)))
  rw [← image_coe_mul, preimage_image_quotientMk_mulStabilizer, image_coe_mul] at this
  have that :
    (stabilizer α (↑(s * t) : Set α) ×
      ↥(((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)))) =
      ((s * t).mulStab ×
        ↥(((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)))) := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  let temp := this.trans (Equiv.cast that)
  replace temp := Fintype.card_congr temp
  simp only [Fintype.card_prod, Fintype.card_coe] at temp
  have h1 : Fintype.card ((s * t : Finset α) : Set α) = Fintype.card (s * t) := by congr
  have h2 : ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)) =
    ↑(((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) := by simp
  have h3 :
    Fintype.card (((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) =
      Fintype.card (((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) *
        ((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) := by
    simp_rw [h2]
    congr
  simp only [h1, h3, Fintype.card_coe] at temp
  rw [temp]
end Finset
end
end

-- module MiscYD.AddCombi.Kneser.Kneser
section
section
open Function MulAction
open scoped Pointwise
variable {α : Type*} [CommGroup α] [DecidableEq α] {s s' t t' C : Finset α} {a b : α}
namespace Finset
lemma mulStab_mul_ssubset_mulStab (hs₁ : (s ∩ a • C.mulStab).Nonempty)
    (ht₁ : (t ∩ b • C.mulStab).Nonempty) (hab : ¬(a * b) • C.mulStab ⊆ s * t) :
    (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊂ C.mulStab := by
  have hCne : C.Nonempty := by
    contrapose! hab
    simp only [hab, mulStab_empty, smul_finset_empty, empty_subset]
  obtain ⟨x, hx⟩ := hs₁
  obtain ⟨y, hy⟩ := ht₁
  obtain ⟨c, hc, hac⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hx)
  obtain ⟨d, hd, had⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hy)
  have hsubset : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab := by
    have hxymem : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
    apply subset_trans (mulStab_subset_div_right hxymem)
    have : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (x * y) • C.mulStab := by
      apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
      rw [smul_mul_smul_comm]
      rw [← hac, ← had, smul_mul_smul_comm, smul_assoc]
      apply smul_finset_subset_smul_finset
      rw [← smul_smul]
      rw [mul_subset_iff]
      intro x hx y hy
      rw [smul_mulStab hd, smul_mulStab hc, mem_mulStab hCne, ← smul_smul,
        (mem_mulStab hCne).mp hy, (mem_mulStab hCne).mp hx]
    apply subset_trans (div_subset_div_right this) _
    simp [singleton_mul, div_eq_inv_mul, smul_smul, mul_assoc]
  have : (a * b) • C.mulStab = (a * c * (b * d)) • C.mulStab := by
    rw [smul_eq_iff_eq_inv_smul, ← smul_assoc, smul_eq_mul, mul_assoc, mul_comm c _, ← mul_assoc, ←
      mul_assoc, ← mul_assoc, mul_assoc _ a b, inv_mul_cancel (a * b), one_mul, ← smul_eq_mul,
      smul_assoc, smul_mulStab hc, smul_mulStab hd]
  have hsub : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (a * b) • C.mulStab := by
    apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  have hxy : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
  rw [this] at hsub
  rw [this] at hab
  obtain ⟨z, hz, hzst⟩ := not_subset.1 hab
  obtain ⟨w, hw, hwz⟩ := mem_smul_finset.mp hz
  refine (Finset.ssubset_iff_of_subset hsubset).mpr ⟨w, hw, ?_⟩
  rw [mem_mulStab' ⟨x * y, hxy⟩]
  push Not
  refine ⟨a * c * (b * d), by simp_all, ?_⟩
  rw [smul_eq_mul, mul_comm w, ← smul_eq_mul (b := w), hwz]
  exact notMem_mono (mul_subset_mul inter_subset_left inter_subset_left) hzst
lemma mulStab_union (hs₁ : (s ∩ a • C.mulStab).Nonempty) (ht₁ : (t ∩ b • C.mulStab).Nonempty)
    (hab : ¬(a * b) • C.mulStab ⊆ s * t)
    (hC : Disjoint C (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))) :
    (C ∪ s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab =
      (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab := by
  obtain rfl | hCne := C.eq_empty_or_nonempty
  · simp
  refine
    ((subset_inter (mulStab_mul_ssubset_mulStab hs₁ ht₁ hab).subset Subset.rfl).trans
          inter_mulStab_subset_mulStab_union).antisymm'
      fun x hx => ?_
  replace hx := (mem_mulStab <| (hs₁.mul ht₁).mono subset_union_right).mp hx
  rw [smul_finset_union] at hx
  suffices hxC : x ∈ C.mulStab by
    rw [(mem_mulStab hCne).mp hxC] at hx
    rw [mem_mulStab_iff_subset_smul_finset (hs₁.mul ht₁)]
    exact hC.symm.left_le_of_le_sup_left (le_sup_right.trans hx.ge)
  rw [mem_mulStab_iff_smul_finset_subset hCne]
  obtain h | h := disjoint_or_nonempty_inter (x • C) (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))
  · exact h.left_le_of_le_sup_right (le_sup_left.trans_eq hx)
  have hUn :
    ((C.biUnion fun y => x • y • C.mulStab) ∩
        (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))).Nonempty := by
    have : (x • C.biUnion fun y => y • C.mulStab) = C.biUnion fun y => x • y • C.mulStab :=
      biUnion_image
    simpa [← this]
  simp_rw [biUnion_inter, biUnion_nonempty, ← smul_assoc, smul_eq_mul] at hUn
  obtain ⟨y, hy, hyne⟩ := hUn
  have hxyCsubC : (x * y) • C.mulStab ⊆ x • C := by
    rw [← smul_eq_mul, smul_assoc, smul_finset_subset_smul_finset_iff]
    exact smul_finset_mulStab_subset hy
  have hxyC : Disjoint ((x * y) • C.mulStab) C := by
    convert disjoint_smul_finset_mulStab_mul_mulStab fun hxyC => _
    · exact C.mul_mulStab.symm
    rw [mul_mulStab] at hxyC
    exact hyne.not_disjoint (hC.mono_left hxyC)
  have hxysub : (x * y) • C.mulStab ⊆ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) :=
    hxyC.left_le_of_le_sup_left (hxyCsubC.trans <| subset_union_left.trans hx.subset)
  suffices s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊂ (a * b) • C.mulStab by
    have := (card_le_card hxysub).not_gt ((card_lt_card this).trans_eq ?_)
    cases this
    simp_rw [card_smul_finset]
  apply ssubset_of_subset_not_subset
  · refine (mul_subset_mul inter_subset_right inter_subset_right).trans ?_
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  · contrapose! hab
    exact hab.trans (mul_subset_mul inter_subset_left inter_subset_left)
lemma mul_aux1
    (ih : (Finset.card (s' * (s' * t').mulStab)) + (Finset.card (t' * (s' * t').mulStab)) ≤ (Finset.card (s' * t')) + (Finset.card (s' * t').mulStab))
    (hconv : (Finset.card (s ∩ t)) + (Finset.card ((s ∪ t) * C.mulStab)) ≤ (Finset.card C) + (Finset.card C.mulStab))
    (hnotconv :
      (Finset.card (C ∪ s' * t')) + (Finset.card (C ∪ s' * t').mulStab) < (Finset.card (s ∩ t)) + (Finset.card ((s ∪ t) * (C ∪ s' * t').mulStab)))
    (hCun : (C ∪ s' * t').mulStab = (s' * t').mulStab) (hdisj : Disjoint C (s' * t')) :
    ((Finset.card ((s ∪ t) * C.mulStab)) - (Finset.card ((s ∪ t) * (s' * t').mulStab)) : ℤ) <
      (Finset.card C.mulStab) - (Finset.card (s' * (s' * t').mulStab)) - (Finset.card (t' * (s' * t').mulStab)) := by
  set H := C.mulStab
  set H' := (s' * t').mulStab
  set C' := C ∪ s' * t'
  zify at hconv hnotconv ih
  calc
    ((Finset.card ((s ∪ t) * H)) - (Finset.card ((s ∪ t) * H')) : ℤ) < (Finset.card C) + (Finset.card H) - (Finset.card (s ∩ t)) - ((Finset.card C') + (Finset.card H') - (Finset.card (s ∩ t))) := by
      rw [← hCun]
      linarith [hconv, hnotconv]
    _ = (Finset.card H) - (Finset.card (s' * t')) - (Finset.card H') := by
      rw [card_union_of_disjoint hdisj, Int.natCast_add]
      abel
    _ ≤ (Finset.card H) - (Finset.card (s' * H')) - (Finset.card (t' * H')) := by linarith [ih]
lemma disjoint_smul_mulStab (hst : s ⊆ t) (has : ¬a • s.mulStab ⊆ t) :
    Disjoint s (a • s.mulStab) := by
  suffices Disjoint (a • s.mulStab) (s * s.mulStab) by
    simpa [mul_comm, disjoint_comm, mulStab_mul]
  apply disjoint_smul_finset_mulStab_mul_mulStab
  rw [mul_comm, mulStab_mul]
  contrapose! has
  exact subset_trans has hst
lemma disjoint_mul_sub_card_le {a : α} (b : α) {s t C : Finset α} (has : a ∈ s)
    (hsC : Disjoint t (a • C.mulStab))
    (hst : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab) :
    ((Finset.card C.mulStab) : ℤ) -
        (Finset.card (s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab)) ≤
      (Finset.card ((s ∪ t) * C.mulStab)) -
        (Finset.card ((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab)) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    ((Finset.card C.mulStab) : ℤ) -
          (Finset.card (s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab)) =
        (Finset.card (a • C.mulStab \
            (s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab))) := by
      rw [card_sdiff_of_subset
          (subset_trans (mul_subset_mul_left hst)
            (subset_trans (mul_subset_mul_right inter_subset_right) _)),
        card_smul_finset, Int.ofNat_sub]
      · apply le_trans (card_le_card (mul_subset_mul_left hst))
        apply
          le_trans (card_le_card inter_mul_subset)
            (le_of_le_of_eq (card_le_card inter_subset_right) _)
        rw [smul_mul_assoc, mulStab_mul_mulStab, card_smul_finset]
      · simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ (Finset.card ((s ∪ t) * C.mulStab)) -
          (Finset.card ((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab)) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      gcongr (Finset.card ?_)
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose! hx'
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      replace hyst : y ∈ s := by
        apply or_iff_not_imp_right.mp (mem_union.mp hyst)
        contrapose! hsC
        exact not_disjoint_iff.mpr ⟨y, hsC, hyC⟩
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd
lemma inter_mul_sub_card_le {a : α} {s t C : Finset α} (has : a ∈ s)
    (hst : (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab ⊆ C.mulStab) :
    ((Finset.card C.mulStab) : ℤ) -
          (Finset.card (s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab)) -
        (Finset.card (t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab)) ≤
      (Finset.card ((s ∪ t) * C.mulStab)) -
        (Finset.card ((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab)) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    ((Finset.card C.mulStab) : ℤ) -
            (Finset.card (s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab)) -
          (Finset.card (t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab)) ≤
        (Finset.card (a • C.mulStab \
            ((s ∩ a • C.mulStab ∪ t ∩ a • C.mulStab) *
              (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab))) := by
      rw [card_sdiff_of_subset, Int.ofNat_sub (card_le_card _), card_smul_finset]
      · grw [union_mul, le_sub_iff_add_le, card_union_le]
        norm_num
      all_goals
        apply subset_trans (mul_subset_mul_left hst)
        rw [← union_inter_distrib_right]
        refine subset_trans (mul_subset_mul_right inter_subset_right) ?_
        simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ (Finset.card ((s ∪ t) * C.mulStab)) -
          (Finset.card ((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab)) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      apply card_le_card
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose! hx'
      rw [← union_inter_distrib_right]
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd
private lemma card_mul_add_card_lt (hC : C.Nonempty) (hs : s' ⊆ s) (ht : t' ⊆ t)
    (hCst : C ⊆ s * t) (hCst' : Disjoint C (s' * t')) :
    (Finset.card (s' * t')) + (Finset.card s') < (Finset.card (s * t)) + (Finset.card s) :=
  (add_lt_add_of_lt_of_le)
      (by
        rw [← tsub_pos_iff_lt, ← card_sdiff_of_subset (mul_subset_mul hs ht), card_pos]
        exact hC.mono (subset_sdiff.2 ⟨hCst, hCst'⟩)) <|
    card_le_card hs
variable (s t)
theorem mul_kneser :
    (Finset.card (s * (s * t).mulStab)) + (Finset.card (t * (s * t).mulStab))
      ≤ (Finset.card (s * t)) + (Finset.card (s * t).mulStab) := by
  set n : ℕ := (Finset.card (s * t)) + (Finset.card s) with hn
  clear_value n
  induction n using Nat.strong_induction_on generalizing α with | ind n ih =>
  subst hn
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  classical
  obtain hstab | hstab := ne_or_eq (s * t).mulStab 1
  · have image_coe_mul :
      ((s * t).image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) =
        s.image (↑) * t.image (↑) :=
      image_mul (QuotientGroup.mk' _ : α →* α ⧸ stabilizer α (↑(s * t) : Set α))
    suffices hineq :
      (Finset.card (s * t).mulStab) *
          ((Finset.card (s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α)))) +
              (Finset.card (t.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α)))) -  1) ≤
        (Finset.card (s * t)) by
      rw [mul_tsub, mul_one, mul_add, tsub_le_iff_left, card_mulStab_mul_card_image_coe',
        card_mulStab_mul_card_image_coe'] at hineq
      convert! hineq using 1
      exact add_comm _ _
    refine le_of_le_of_eq (mul_le_mul_right ?_ _) (card_mul_card_eq_mulStab_card_mul_coe s t).symm
    have := ih _ ?_ (s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) (t.image (↑)) rfl
    · classical
      simpa only [← image_coe_mul, mulStab_image_coe_quotient (hs.mul ht), mul_one,
        tsub_le_iff_right, card_one] using this
    rw [← image_coe_mul, card_mul_card_eq_mulStab_card_mul_coe]
    exact
      (add_lt_add_of_lt_of_le)
        (lt_mul_left ((hs.mul ht).image _).card_pos <|
          Finset.one_lt_card.2 ((hs.mul ht).mulStab_nontrivial.2 hstab))
        card_image_le
  simp only [hstab, mul_one, card_one] at ih ⊢
  replace ih := fun s' t' h => @ih _ h α _ _ s' t' rfl
  obtain ⟨a, rfl⟩ | ⟨a, ha, b, hb, hab⟩ := hs.exists_eq_singleton_or_nontrivial
  · rw [card_singleton, card_singleton_mul, add_comm]
  have : b / a ∉ t.mulStab := by
    refine fun h => hab (Eq.symm (eq_of_div_eq_one ?_))
    replace h := subset_mulStab_mul_right hs h
    rw [hstab, mem_one] at h
    exact h
  simp only [mem_mulStab' ht, smul_eq_mul, Classical.not_forall, exists_prop] at this
  obtain ⟨c, hc, hbac⟩ := this
  set t' := (a / c) • t with ht'
  clear_value t'
  rw [← inv_smul_eq_iff] at ht'
  subst ht'
  rename' t' => t
  rw [mem_inv_smul_finset_iff, smul_eq_mul, div_mul_cancel] at hc
  rw [div_mul_comm, mem_inv_smul_finset_iff, smul_eq_mul, ← mul_assoc, div_mul_div_cancel',
    div_self', one_mul] at hbac
  rw [smul_finset_nonempty] at ht
  simp only [mul_smul_comm, mulStab_smul, card_smul_finset] at *
  have hst : (s ∩ t).Nonempty := ⟨_, mem_inter.2 ⟨ha, hc⟩⟩
  have hsts : s ∩ t ⊂ s :=
    ⟨inter_subset_left, not_subset.2 ⟨_, hb, fun h => hbac <| inter_subset_right h⟩⟩
  clear! a b
  set convergent : Set (Finset α) :=
    {C | C ⊆ s * t ∧ (Finset.card (s ∩ t)) + (Finset.card ((s ∪ t) * C.mulStab)) ≤ (Finset.card C) + (Finset.card C.mulStab)}
  have convergent_nonempty : convergent.Nonempty := by
    refine ⟨s ∩ t * (s ∪ t), inter_mul_union_subset, (add_le_add_left (card_le_card <|
      subset_mul_left _ <| one_mem_mulStab.2 <| hst.mul <| hs.mono subset_union_left) _).trans <|
        ih (s ∩ t) (s ∪ t) ?_⟩
    exact add_lt_add_of_le_of_lt (card_le_card inter_mul_union_subset) (card_lt_card hsts)
  let C := argminOn (fun C : Finset α => (Finset.card C.mulStab)) _ convergent_nonempty
  set H := C.mulStab with hH
  obtain ⟨hCst, hCcard⟩ : C ∈ convergent := argminOn_mem _ _ _
  have hCmin (D : Finset α) (hDH : D.mulStab ⊂ H) : D ∉ convergent := fun hD ↦
    (card_lt_card hDH).not_ge <| argminOn_le (fun D : Finset α => (Finset.card D.mulStab)) _ hD
  clear_value C
  clear convergent_nonempty
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp [hst.ne_empty] at hCcard
  obtain hCstab | hCstab := eq_singleton_or_nontrivial (one_mem_mulStab.2 hC)
  · simp only [hCstab, card_singleton, card_mul_singleton, card_inter_add_card_union] at hCcard
    grw [hCcard, hCst]
  exfalso
  have : ¬s * t * H ⊆ s * t := by
    rw [mul_subset_left_iff (hs.mul ht), hstab, ← coe_subset, coe_one]
    exact hCstab.coe.not_subset_singleton
  simp_rw [mul_subset_iff_left, Classical.not_forall, mem_mul] at this
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, hab⟩ := this
  set s₁ := s ∩ a • H with hs₁
  set s₂ := s ∩ b • H with hs₂
  set t₁ := t ∩ b • H with ht₁
  set t₂ := t ∩ a • H with ht₂
  have hs₁s : s₁ ⊆ s := inter_subset_left
  have hs₂s : s₂ ⊆ s := inter_subset_left
  have ht₁t : t₁ ⊆ t := inter_subset_left
  have ht₂t : t₂ ⊆ t := inter_subset_left
  have has₁ : a ∈ s₁ := mem_inter.mpr ⟨ha, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hbt₁ : b ∈ t₁ := mem_inter.mpr ⟨hb, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hs₁ne : s₁.Nonempty := ⟨_, has₁⟩
  have ht₁ne : t₁.Nonempty := ⟨_, hbt₁⟩
  set C₁ := C ∪ s₁ * t₁
  set C₂ := C ∪ s₂ * t₂
  set H₁ := (s₁ * t₁).mulStab with hH₁
  set H₂ := (s₂ * t₂).mulStab
  have hC₁st : C₁ ⊆ s * t := union_subset hCst (mul_subset_mul hs₁s ht₁t)
  have hC₂st : C₂ ⊆ s * t := union_subset hCst (mul_subset_mul hs₂s ht₂t)
  have hstabH₁ : s₁ * t₁ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hstabH₂ : s₂ * t₂ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm, mul_comm s₂ t₂]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hCst₁ := disjoint_of_subset_right hstabH₁ (disjoint_smul_mulStab hCst hab)
  have hCst₂ := disjoint_of_subset_right hstabH₂ (disjoint_smul_mulStab hCst hab)
  have hst₁ : (Finset.card (s₁ * t₁)) + (Finset.card s₁) < (Finset.card (s * t)) + (Finset.card s) :=
    card_mul_add_card_lt hC hs₁s ht₁t hCst hCst₁
  have hst₂ : (Finset.card (s₂ * t₂)) + (Finset.card s₂) < (Finset.card (s * t)) + (Finset.card s) :=
    card_mul_add_card_lt hC hs₂s ht₂t hCst hCst₂
  have hC₁stab : C₁.mulStab = H₁ := mulStab_union hs₁ne ht₁ne hab hCst₁
  have hH₁H : H₁ ⊂ H := mulStab_mul_ssubset_mulStab hs₁ne ht₁ne hab
  have aux1₁ :=
    mul_aux1 (ih _ _ hst₁) hCcard
      (not_le.1 fun h => hCmin _ (hC₁stab.trans_ssubset hH₁H) ⟨hC₁st, h⟩) hC₁stab hCst₁
  obtain ht₂ | ht₂ne := t₂.eq_empty_or_nonempty
  · have aux₁_contr :=
      disjoint_mul_sub_card_le b (hs₁s has₁) (disjoint_iff_inter_eq_empty.2 ht₂) hH₁H.subset
    linarith [aux1₁, aux₁_contr, Int.natCast_nonneg (Finset.card (t₁ * (s₁ * t₁).mulStab))]
  obtain hs₂ | hs₂ne := s₂.eq_empty_or_nonempty
  · have aux1₁_contr :
      ((Finset.card C.mulStab) : ℤ) - (Finset.card (t₁ * (s₁ * t₁).mulStab)) ≤
        (Finset.card ((s ∪ t) * C.mulStab)) - (Finset.card ((s ∪ t) * (s₁ * t₁).mulStab)) := by
      simpa [union_comm, mul_comm s₁ t₁] using
        disjoint_mul_sub_card_le a (ht₁t hbt₁) (disjoint_iff_inter_eq_empty.2 hs₂)
          (by rw [mul_comm]; exact hH₁H.subset)
    linarith [aux1₁, aux1₁_contr, Int.natCast_nonneg (Finset.card (s₁ * (s₁ * t₁).mulStab))]
  have hC₂stab : C₂.mulStab = H₂ := mulStab_union hs₂ne ht₂ne (by rwa [mul_comm]) hCst₂
  have hH₂H : H₂ ⊂ H := mulStab_mul_ssubset_mulStab hs₂ne ht₂ne (by rwa [mul_comm])
  have aux1₂ :=
    mul_aux1 (ih _ _ hst₂) hCcard
      (not_le.1 fun h => hCmin _ (hC₂stab.trans_ssubset hH₂H) ⟨hC₂st, h⟩) hC₂stab hCst₂
  obtain habH | habH := eq_or_ne (a • H) (b • H)
  · rw [hH₁, hs₁, ht₁, ← habH, hH] at hH₁H
    refine aux1₁.not_ge ?_
    simp only [hs₁, ht₁, ← habH, inter_mul_sub_card_le (hs₁s has₁) hH₁H.subset, H]
  set S := a • H \ (s₁ ∪ t₂) with hS
  set T := b • H \ (s₂ ∪ t₁) with hT
  have hST : Disjoint S T :=
    (C.pairwiseDisjoint_smul_finset_mulStab (Set.mem_range_self _) (Set.mem_range_self _)
          habH).mono
      sdiff_le sdiff_le
  have hSst : S ⊆ a • H \ (s ∪ t) := by
    simp only [hS, hs₁, ht₂, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hTst : T ⊆ b • H \ (s ∪ t) := by
    simp only [hT, hs₂, ht₁, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hSTst : Disjoint (S ∪ T) (s ∪ t) := (subset_sdiff.1 hSst).2.sup_left (subset_sdiff.1 hTst).2
  have hstconv : s * t ∉ convergent := by
    apply hCmin (s * t)
    rw [hstab]
    refine (hC.mulStab_nontrivial.mp hCstab).symm.ssubset_of_subset ?_
    simp only [one_subset, one_mem_mulStab, hC]
  simp only [Set.mem_ofPred_eq, Subset.rfl, true_and, not_le, hstab, mul_one, card_one,
    convergent] at hstconv
  zify at hstconv
  have hSTcard : ((Finset.card S) : ℤ) + (Finset.card T) + (Finset.card (s ∪ t)) ≤ (Finset.card ((s ∪ t) * H)) := by
    norm_cast
    conv_lhs => rw [← card_union_of_disjoint hST, ← card_union_of_disjoint hSTst, ← mul_one (s ∪ t)]
    refine card_le_card
      (union_subset (union_subset ?_ ?_) <| mul_subset_mul_left <| one_subset.2 hC.one_mem_mulStab)
    · exact hSst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_left _ ha)
    · exact hTst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_right _ hb)
  have hH₁ne : H₁.Nonempty := (hs₁ne.mul ht₁ne).mulStab
  have hH₂ne : H₂.Nonempty := (hs₂ne.mul ht₂ne).mulStab
  have aux2₁ : ((Finset.card s₁) : ℤ) + (Finset.card t₁) + (Finset.card H₁) ≤ (Finset.card H) := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₁H.subset).trans_lt aux1₁) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₁ne.mul ht₁ne) hH₁H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    gcongr _ - (Nat.cast ?_ + Nat.cast ?_) <;> exact card_le_card_mul_right hH₁ne
  have aux2₂ : ((Finset.card s₂) : ℤ) + (Finset.card t₂) + (Finset.card H₂) ≤ (Finset.card H) := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₂H.subset).trans_lt aux1₂) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₂ne.mul ht₂ne) hH₂H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    exact sub_le_sub_left (add_le_add (Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) <|
      Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) _
  have aux3₁ : ((Finset.card S) : ℤ) + (Finset.card T) + (Finset.card s₁) + (Finset.card t₁) - (Finset.card H₁) < (Finset.card H) :=
    calc
      ((Finset.card S) : ℤ) + (Finset.card T) + (Finset.card s₁) + (Finset.card t₁) - (Finset.card H₁)
        < (Finset.card S) + (Finset.card T) + (Finset.card (s ∪ t)) + (Finset.card (s ∩ t)) - (Finset.card (s * t)) + (Finset.card (s₁ * t₁)) := by
        have ih₁ :=
          (add_le_add (card_le_card_mul_right hH₁ne) <| card_le_card_mul_right hH₁ne).trans
            (ih _ _ hst₁)
        zify at ih₁
        linarith [hstconv, ih₁]
      _ ≤ (Finset.card ((s ∪ t) * H)) + (Finset.card (s ∩ t)) - (Finset.card C) := by
        suffices ((Finset.card C) : ℤ) + (Finset.card (s₁ * t₁)) ≤ (Finset.card (s * t)) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₁] using card_le_card hC₁st
      _ ≤ (Finset.card H) := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ (Finset.card C), add_comm _ (Finset.card (s ∩ t))] using hCcard
  have aux3₂ : ((Finset.card S) : ℤ) + (Finset.card T) + (Finset.card s₂) + (Finset.card t₂) - (Finset.card H₂) < (Finset.card H) :=
    calc
      ((Finset.card S) : ℤ) + (Finset.card T) + (Finset.card s₂) + (Finset.card t₂) - (Finset.card H₂)
       < (Finset.card S) + (Finset.card T) + (Finset.card (s ∪ t)) + (Finset.card (s ∩ t)) - (Finset.card (s * t)) + (Finset.card (s₂ * t₂)) := by
        have ih₂ :=
          (add_le_add (card_le_card_mul_right hH₂ne) <| card_le_card_mul_right hH₂ne).trans
            (ih _ _ hst₂)
        zify at hstconv ih₂
        linarith [ih₂]
      _ ≤ (Finset.card ((s ∪ t) * H)) + (Finset.card (s ∩ t)) - (Finset.card C) := by
        suffices ((Finset.card C) : ℤ) + (Finset.card (s₂ * t₂)) ≤ (Finset.card (s * t)) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₂] using card_le_card hC₂st
      _ ≤ (Finset.card H) := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ (Finset.card C), add_comm _ (Finset.card (s ∩ t))] using hCcard
  have aux4₁ : (Finset.card H) ≤ (Finset.card S) + ((Finset.card s₁) + (Finset.card t₂)) := by
    grw [← card_smul_finset a H, card_le_card_sdiff_add_card, card_union_le]
  have aux4₂ : (Finset.card H) ≤ (Finset.card T) + ((Finset.card s₂) + (Finset.card t₁)) := by
    grw [← card_smul_finset b H, card_le_card_sdiff_add_card, card_union_le]
  linarith [aux2₁, aux2₂, aux3₁, aux3₂, aux4₁, aux4₂]
end Finset
end
end


section
open Function MulAction AddAction
open scoped Pointwise
namespace Finset
variable {α : Type*}

def addStab [AddGroup α] [DecidableEq α] (s : Finset α) : Finset α := {a ∈ s - s | a +ᵥ s = s}

section AddGroupLayer
variable [AddGroup α] [DecidableEq α] {s t : Finset α} {a : α}

def toM (s : Finset α) : Finset (Multiplicative α) := s.map Multiplicative.ofAdd.toEmbedding

theorem mem_toM {x : Multiplicative α} : x ∈ toM s ↔ Multiplicative.toAdd x ∈ s := by
  simp [toM, Finset.mem_map_equiv]

theorem ofAdd_mem_toM {y : α} : Multiplicative.ofAdd y ∈ toM s ↔ y ∈ s := by
  rw [mem_toM]; rfl

theorem card_toM : (Finset.card (toM s)) = (Finset.card s) := Finset.card_map _

theorem toM_injective : Function.Injective (toM : Finset α → Finset (Multiplicative α)) :=
  Finset.map_injective _

theorem toM_subset_iff : toM s ⊆ toM t ↔ s ⊆ t := Finset.map_subset_map

theorem toM_add : toM (s + t) = toM s * toM t := by
  ext x
  rw [mem_toM, Finset.mem_add, Finset.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨Multiplicative.ofAdd a, ofAdd_mem_toM.2 ha, Multiplicative.ofAdd b, ofAdd_mem_toM.2 hb, ?_⟩
    rw [← ofAdd_add, hab]; rfl
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨Multiplicative.toAdd a, mem_toM.1 ha, Multiplicative.toAdd b, mem_toM.1 hb, ?_⟩
    rw [← toAdd_mul, hab]

theorem toM_sub : toM (s - t) = toM s / toM t := by
  ext x
  rw [mem_toM, Finset.mem_sub, Finset.mem_div]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨Multiplicative.ofAdd a, ofAdd_mem_toM.2 ha, Multiplicative.ofAdd b, ofAdd_mem_toM.2 hb, ?_⟩
    rw [← ofAdd_sub, hab]; rfl
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨Multiplicative.toAdd a, mem_toM.1 ha, Multiplicative.toAdd b, mem_toM.1 hb, ?_⟩
    rw [← toAdd_div, hab]

theorem toM_vadd : toM (a +ᵥ s) = Multiplicative.ofAdd a • toM s := by
  ext x
  rw [mem_toM, Finset.mem_vadd_finset, Finset.mem_smul_finset]
  constructor
  · rintro ⟨b, hb, hab⟩
    refine ⟨Multiplicative.ofAdd b, ofAdd_mem_toM.2 hb, ?_⟩
    rw [smul_eq_mul, ← ofAdd_add, ← vadd_eq_add, hab]; rfl
  · rintro ⟨b, hb, hab⟩
    refine ⟨Multiplicative.toAdd b, mem_toM.1 hb, ?_⟩
    rw [smul_eq_mul] at hab
    rw [vadd_eq_add, ← hab, toAdd_mul]; rfl

theorem toM_addStab : toM s.addStab = (toM s).mulStab := by
  ext x
  rw [mem_toM, addStab, mulStab, Finset.mem_filter, Finset.mem_filter, ← toM_sub, mem_toM]
  apply and_congr_right
  intro _
  rw [← toM_injective.eq_iff, toM_vadd]
  rfl

theorem toM_nonempty : (toM s).Nonempty ↔ s.Nonempty := Finset.map_nonempty

theorem mem_addStab (hs : s.Nonempty) : a ∈ s.addStab ↔ a +ᵥ s = s := by
  rw [← ofAdd_mem_toM, toM_addStab, Finset.mem_mulStab (toM_nonempty.2 hs), ← toM_vadd,
    toM_injective.eq_iff]

theorem zero_mem_addStab : (0 : α) ∈ s.addStab ↔ s.Nonempty := by
  rw [← ofAdd_mem_toM, toM_addStab, ofAdd_zero, Finset.one_mem_mulStab, toM_nonempty]

protected theorem Nonempty.zero_mem_addStab (h : s.Nonempty) : (0 : α) ∈ s.addStab :=
  zero_mem_addStab.2 h

protected theorem Nonempty.addStab (h : s.Nonempty) : s.addStab.Nonempty := ⟨_, h.zero_mem_addStab⟩

theorem coe_addStab (hs : s.Nonempty) : (s.addStab : Set α) = AddAction.stabilizer α (s : Set α) := by
  ext a
  rw [Finset.mem_coe, mem_addStab hs, SetLike.mem_coe, AddAction.mem_stabilizer_iff, ← Finset.coe_vadd_finset,
    Finset.coe_inj]


end AddGroupLayer

section AddCommGroupLayer
variable [AddCommGroup α] [DecidableEq α] {s t : Finset α}

theorem addStab_idem (s : Finset α) : s.addStab.addStab = s.addStab := by
  apply toM_injective
  simp only [toM_addStab, Finset.mulStab_idem]

@[simp] theorem add_addStab (s : Finset α) : s + s.addStab = s := by
  apply toM_injective
  rw [toM_add, toM_addStab, Finset.mul_mulStab]

@[simp] theorem addStab_add_addStab (s : Finset α) : s.addStab + s.addStab = s.addStab := by
  apply toM_injective
  rw [toM_add, toM_addStab, Finset.mulStab_mul_mulStab]

theorem subset_addStab_add_left (ht : t.Nonempty) : s.addStab ⊆ (s + t).addStab := by
  rw [← toM_subset_iff, toM_addStab, toM_addStab, toM_add]
  exact Finset.subset_mulStab_mul_left (toM_nonempty.2 ht)

theorem subset_addStab_add_right (hs : s.Nonempty) : t.addStab ⊆ (s + t).addStab := by
  rw [← toM_subset_iff, toM_addStab, toM_addStab, toM_add]
  exact Finset.subset_mulStab_mul_right (toM_nonempty.2 hs)

theorem card_addStab_dvd_card_add_addStab (s t : Finset α) : (Finset.card t.addStab) ∣ (Finset.card (s + t.addStab)) := by
  rw [← card_toM, ← card_toM (s := s + t.addStab), toM_addStab, toM_add, toM_addStab]
  exact Finset.card_mulStab_dvd_card_mul_mulStab _ _

theorem add_kneser (s t : Finset α) :
    (Finset.card (s + (s + t).addStab)) + (Finset.card (t + (s + t).addStab)) ≤ (Finset.card (s + t)) + (Finset.card (s + t).addStab) := by
  rw [← card_toM (s := s + (s + t).addStab), ← card_toM (s := t + (s + t).addStab),
    ← card_toM (s := s + t), ← card_toM (s := (s + t).addStab), toM_add, toM_add, toM_addStab,
    toM_add]
  exact Finset.mul_kneser (toM s) (toM t)

end AddCommGroupLayer
end Finset
end

open Finset
open scoped Pointwise

private def freeSet {n : ℕ} (s : Finset (ZMod n)) := ∀ x ∈ s, ∀ y ∈ s, x+y ∉ s
private noncomputable def maximumFree (n : ℕ) [NeZero n] := by
  classical exact ((univ : Finset (ZMod n)).powerset.filter freeSet).sup card

private lemma upper_certificate {n : ℕ} [NeZero n] (s : Finset (ZMod n)) (hs : freeSet s)
    (h : s.Nonempty) : ∃ d u k : ℕ, 0 < d ∧ 0 < u ∧ n=u*d ∧ s.card ≤ u*k ∧ 3*k ≤ d+1 := by
  classical
  let t := s+s
  let H := t.addStab
  let U := s+H
  have ht : t.Nonempty := h.add h
  have hH : H.Nonempty := ht.addStab
  have hz : (0 : ZMod n) ∈ H := ht.zero_mem_addStab
  have hSU : s ⊆ U := by intro x hx; simpa using (add_mem_add hx hz)
  have hdis : Disjoint U t := by
    rw [Finset.disjoint_left]
    intro x hx hxt
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    have hh : b +ᵥ t = t := (mem_addStab ht).mp hb
    have hxt' : a+b ∈ b +ᵥ t := hh.symm ▸ hxt
    obtain ⟨c,hc,hcb⟩ := Finset.mem_vadd_finset.mp hxt'
    change b+c = a+b at hcb
    have he : c=a := by exact add_left_cancel (hcb.trans (add_comm a b))
    obtain ⟨u,hu,v,hv,huv⟩ := mem_add.mp hc
    exact (hs u hu v hv) ((huv.trans he).symm ▸ ha)
  have hsum : U.card+t.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdis]
    simpa using (U ∪ t).card_le_univ
  have hk : U.card+U.card ≤ t.card+H.card := Finset.add_kneser s s
  have hu : H.card ∣ U.card := Finset.card_addStab_dvd_card_add_addStab s t
  have hfull : (univ : Finset (ZMod n))+H = univ := by
    apply eq_univ_of_forall
    intro x
    simpa using (add_mem_add (mem_univ x) hz)
  have hn := Finset.card_addStab_dvd_card_add_addStab (univ : Finset (ZMod n)) t
  change H.card ∣ ((univ : Finset (ZMod n))+H).card at hn
  rw [hfull,Finset.card_univ,ZMod.card] at hn
  obtain ⟨d,hd⟩ := hn
  obtain ⟨k,hK⟩ := hu
  have hu0 := card_pos.mpr hH
  have hn0 := NeZero.pos n
  refine ⟨d,H.card,k,?_,hu0,hd,(card_le_card hSU).trans_eq hK,?_⟩
  · by_contra! hdz
    rw [show d=0 by omega,Nat.mul_zero] at hd
    omega
  have h' : H.card*(3*k) ≤ H.card*(d+1) := by
    calc
      _ = 3*U.card := by rw [hK]; ring
      _ ≤ n+H.card := by omega
      _ = _ := by nlinarith only [hd]
  exact Nat.le_of_mul_le_mul_left h' hu0

private lemma factor_two_mod_three (d : ℕ) : d % 3 = 2 →
    ∃ q, q.Prime ∧ q ∣ d ∧ q % 3 = 2 := by
  induction d using Nat.recOnMul with
  | zero => intro h; omega
  | one => intro h; omega
  | prime p hp => intro h; exact ⟨p,hp,dvd_rfl,h⟩
  | mul a b ha hb =>
    intro h
    rw [Nat.mul_mod] at h
    have he : a % 3 = 2 ∨ b % 3 = 2 := by
      have h₁ := Nat.mod_lt a (by decide : 0 < 3)
      have h₂ := Nat.mod_lt b (by decide : 0 < 3)
      generalize a % 3 = i at *
      generalize b % 3 = j at *
      interval_cases i <;> interval_cases j <;> norm_num at *
    rcases he with he|he
    · obtain ⟨q,hq,hd,hm⟩ := ha he
      exact ⟨q,hq,dvd_mul_of_dvd_left hd _,hm⟩
    · obtain ⟨q,hq,hd,hm⟩ := hb he
      exact ⟨q,hq,dvd_mul_of_dvd_right hd _,hm⟩

private lemma upper_no_two {n : ℕ} [NeZero n] (H : ∀ q ∈ n.primeFactors, q % 3 ≠ 2)
    {s : Finset (ZMod n)} (hs : freeSet s) : s.card ≤ n/3 := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨d,u,k,hd,hu,he,hc,hk⟩ := upper_certificate s hs hne
  have ddiv : d ∣ n := ⟨u,by simpa [Nat.mul_comm] using he⟩
  have hmod : d % 3 ≠ 2 := by
    intro hh
    obtain ⟨q,hq,hqd,hqm⟩ := factor_two_mod_three d hh
    exact H q (Nat.mem_primeFactors.mpr ⟨hq,hqd.trans ddiv,NeZero.ne n⟩) hqm
  have hkd : 3*k ≤ d := by omega
  have := Nat.mul_le_mul_left u hkd
  apply (Nat.le_div_iff_mul_le (by decide)).2
  nlinarith [Nat.mul_le_mul_right 3 hc]

private lemma upper_least {n p : ℕ} [NeZero n] (hp : p.Prime)
    (H : ∀ q ∈ n.primeFactors, q % 3 = 2 → p ≤ q)
    {s : Finset (ZMod n)} (hs : freeSet s) : s.card ≤ n*(p+1)/(3*p) := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨d,u,k,hd,hu,he,hc,hk⟩ := upper_certificate s hs hne
  have ddiv : d ∣ n := ⟨u,by simpa [Nat.mul_comm] using he⟩
  have hb : 3*k*p ≤ d*(p+1) := by
    by_cases hmod : d % 3 = 2
    · obtain ⟨q,hq,hqd,hqm⟩ := factor_two_mod_three d hmod
      have hpq := H q (Nat.mem_primeFactors.mpr ⟨hq,hqd.trans ddiv,NeZero.ne n⟩) hqm
      have hpd := Nat.le_of_dvd hd hqd
      nlinarith [Nat.mul_le_mul_right p hk]
    · have hkd : 3*k ≤ d := by omega
      nlinarith [Nat.mul_le_mul_right p hkd]
  apply (Nat.le_div_iff_mul_le (by have := hp.pos; omega)).2
  have he' := congrArg (fun z => z*(p+1)) he
  change n*(p+1)=(u*d)*(p+1) at he'
  nlinarith [Nat.mul_le_mul_right (3*p) hc, Nat.mul_le_mul_left u hb]


private lemma construct_band (n d l w : ℕ) [NeZero n] (hd : d ∣ n) (hdp : 0 < d)
    (hb : l+w ≤ d) (hlo : w ≤ l) (hhi : l+2*w ≤ d+1) :
    ∃ s : Finset (ZMod n), freeSet s ∧ s.card = (n/d)*w := by
  classical
  let D := range (n/d) ×ˢ range w
  let code (x : ℕ × ℕ) := x.1*d + (l+x.2)
  let castCode (x : ℕ × ℕ) := (code x : ZMod n)
  have hval {x : ℕ × ℕ} (hx : x ∈ D) : code x < n := by
    obtain ⟨hi,hj⟩ := mem_product.mp hx
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    have hb' := Nat.mul_le_mul_right d (show x.1+1 ≤ n/d by omega)
    rw [Nat.add_mul,one_mul,Nat.div_mul_cancel hd] at hb'
    dsimp [code]; omega
  refine ⟨D.image castCode,?_,?_⟩
  · intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
    obtain ⟨c,hc,he⟩ := mem_image.mp hxy
    change (code c : ZMod n) = (code a : ZMod n) + (code b : ZMod n) at he
    rw [← Nat.cast_add] at he
    have hmod := ((ZMod.natCast_eq_natCast_iff ..).mp he).of_dvd hd
    have ha' := mem_range.mp (mem_product.mp ha).2
    have hb' := mem_range.mp (mem_product.mp hb').2
    have hc' := mem_range.mp (mem_product.mp hc).2
    change (c.1*d+(l+c.2)) % d = ((a.1*d+(l+a.2))+(b.1*d+(l+b.2))) % d at hmod
    rw [show a.1*d+(l+a.2)+(b.1*d+(l+b.2))=(a.1+b.1)*d+(l+a.2+(l+b.2)) by ring,
      Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega : l+c.2<d)] at hmod
    by_cases hz : l+a.2+(l+b.2) < d
    · rw [Nat.mod_eq_of_lt hz] at hmod; omega
    · rw [Nat.mod_eq_sub_mod (by omega : d ≤ l+a.2+(l+b.2)),
        Nat.mod_eq_of_lt (by omega : l+a.2+(l+b.2)-d<d)] at hmod
      omega
  · have hinj : Set.InjOn castCode (D : Set (ℕ × ℕ)) := by
      intro a ha b hb' he
      have hv := congrArg ZMod.val he
      change (code a : ZMod n).val = (code b : ZMod n).val at hv
      rw [ZMod.val_natCast_of_lt (hval ha),ZMod.val_natCast_of_lt (hval hb')] at hv
      have ha' := mem_range.mp (mem_product.mp ha).2
      have hb'' := mem_range.mp (mem_product.mp hb').2
      have hrem := congrArg (fun z => z % d) hv
      change (a.1*d+(l+a.2)) % d = (b.1*d+(l+b.2)) % d at hrem
      rw [Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (by omega : l+a.2<d),Nat.mod_eq_of_lt (by omega : l+b.2<d)] at hrem
      have hs : a.2=b.2 := by omega
      dsimp [code] at hv
      rw [hs] at hv
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right hdp (Nat.add_right_cancel hv)) hs
    rw [card_image_of_injOn hinj]
    simp [D]

private lemma maximum_upper {n b : ℕ} [NeZero n]
    (h : ∀ s : Finset (ZMod n), freeSet s → s.card ≤ b) : maximumFree n ≤ b := by
  classical
  apply Finset.sup_le
  intro s hs
  exact h s (mem_filter.mp hs).2

private lemma maximum_lower {n : ℕ} [NeZero n] {s : Finset (ZMod n)}
    (hs : freeSet s) : s.card ≤ maximumFree n := by
  classical
  apply Finset.le_sup (f := Finset.card)
  exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hs⟩

theorem Conjectures.Goldbach.R32SumfreeFormula : (by
    classical
    have mu : (n : ℕ) → [NeZero n] → ℕ := fun n _ =>
      (((Finset.univ : Finset (ZMod n)).powerset).filter
        (fun S : Finset (ZMod n) => ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)).sup Finset.card
    exact (∀ (n : ℕ) [NeZero n], 3 ≤ n → Odd n → (∀ q ∈ n.primeFactors, q % 3 ≠ 2) →
        mu n = n / 3) ∧
      (∀ (n p : ℕ) [NeZero n], 3 ≤ n → Odd n → p.Prime → p ∣ n → p % 3 = 2 →
        (∀ q ∈ n.primeFactors, q % 3 = 2 → p ≤ q) → mu n = n * (p + 1) / (3 * p))) := by
  classical
  constructor
  · intro n _ hn _ h
    trans maximumFree n
    · dsimp only [maximumFree]
      congr 1
      ext S
      simp [freeSet]
    apply le_antisymm (maximum_upper (fun _ hs => upper_no_two h hs))
    obtain ⟨s,hs,hc⟩ := construct_band n n (n/3+1) (n/3) dvd_rfl (by omega)
      (by omega) (by omega) (by omega)
    rw [Nat.div_self (by omega),one_mul] at hc
    exact hc ▸ maximum_lower hs
  · intro n p _ hn _ hp hd hm h
    trans maximumFree n
    · dsimp only [maximumFree]
      congr 1
      ext S
      simp [freeSet]
    apply le_antisymm (maximum_upper (fun _ hs => upper_least hp h hs))
    let k := (p+1)/3
    have hk : 3*k=p+1 := by dsimp [k]; omega
    obtain ⟨s,hs,hc⟩ := construct_band n p k k hd hp.pos (by omega) le_rfl (by omega)
    have he : n*(p+1)/(3*p) = (n/p)*k := by
      apply Nat.div_eq_of_eq_mul_left (by have := hp.pos; omega)
      calc
        _ = ((n/p)*p)*(3*k) := by rw [Nat.div_mul_cancel hd,hk]
        _ = _ := by ring
    rw [he,← hc]
    exact maximum_lower hs
