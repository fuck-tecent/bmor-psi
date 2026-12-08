import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P07
import Conjectures.Erdos.P1162.P10
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P13
import Conjectures.Erdos.P1162.P15
import Conjectures.Erdos.P1162.P21
import Conjectures.Erdos.P1162.P22
import Conjectures.Erdos.P1162.P25
import Conjectures.Erdos.P1162.P26
import Conjectures.Erdos.P1162.P29
import Conjectures.Erdos.P1162.P31
import Conjectures.Erdos.P1162.P32
import Conjectures.Erdos.P1162.P35
import Conjectures.Erdos.P1162.P42
import Conjectures.Erdos.P1162.P43
import Conjectures.Erdos.P1162.P44
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M330
open Equiv

namespace Erdos1162.InnerOrderThirtyTwo

open BinaryPermutationGeneration ExtraspecialBinaryModule TreeSylowEight

private abbrev p330_V := Fin 8 → ZMod 2
private noncomputable abbrev p330_dim (M : Submodule (ZMod 2) p330_V) := Module.finrank (ZMod 2) M

private def rankAxis (i : Fin 19) : ℕ := (axisBasis i).length

private def lowerAugBasis (i : Fin 19) : List (BitVec 8) :=
  (augmentationWitnesses i).map fun (w,v) => actWord w v ^^^ v

private def rankAug (i : Fin 19) : ℕ := (lowerAugBasis i).length

private def lowerAug (i : Fin 19) : Submodule (ZMod 2) p330_V := submoduleOfCodes (lowerAugBasis i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem lowerAug_check (i : Fin 19) :
    ((augmentationWitnesses i).all fun (w,v) =>
      canonicalMask.getLsbD w.val && inMask (axisMask i) v) = true ∧
    (codedSpan (axisBasis i)).Nodup ∧ (codedSpan (lowerAugBasis i)).Nodup ∧
    rankAxis i ≤ rankAug i + 2 := by
  revert i
  decide +kernel

private def headTwoAxis (i : Fin 5) : Fin 19 := ![8,13,14,15,16] i

private theorem headTwoAxis_complete (i : Fin 19) (hi : rankAxis i = rankAug i + 2) :
    ∃ j, headTwoAxis j = i := by
  revert i
  decide +kernel

private def innerWitness (i : Fin 5) : BitVec 8 := ![15,6,5,3,3] i

private def sumWitness (i : Fin 5) : BitVec 8 := ![51,6,5,3,3] i

private theorem productWitness_mem (i : Fin 5) :
    inMask (axisMask (headTwoAxis i)) (innerWitness i) = true ∧
      inMask (axisMask (headTwoAxis i)) (sumWitness i) = true := by
  revert i
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem productWitness_outside_augmentation (j s l : Fin 5) :
    inMask (spanMask (lowerAugBasis (headTwoAxis l))) (innerWitness j &&& sumWitness s) = false := by
  revert j s l
  decide +kernel

private theorem p330_codedSpan_length (L : List (BitVec 8)) :
    (codedSpan L).length = 2^L.length := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    change (codedSpan t ++ (codedSpan t).map (a ^^^ ·)).length = 2^(t.length+1)
    rw [List.length_append,List.length_map,ih,pow_succ]
    omega

private theorem p330_finrank_of_codes (M : Submodule (ZMod 2) p330_V) (L : List (BitVec 8))
    (hL : (codedSpan L).Nodup) (hM : ∀ a, vector a ∈ M ↔ a ∈ codedSpan L) :
    p330_dim M = L.length := by
  have h := card_of_codedSpan M L hL hM
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,p330_codedSpan_length] at h
  exact (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) h

private theorem finrank_of_axisMask (M : Submodule (ZMod 2) p330_V) (i : Fin 19)
    (hM : ∀ a, vector a ∈ M ↔ inMask (axisMask i) a = true) : p330_dim M = rankAxis i :=
  p330_finrank_of_codes M _ (lowerAug_check i).2.1 (fun a => (hM a).trans (inMask_span a _))

private theorem finrank_lowerAug (i : Fin 19) : p330_dim (lowerAug i) = rankAug i :=
  p330_finrank_of_codes (lowerAug i) _ (lowerAug_check i).2.2.1 (mem_submoduleOfCodes _)

private theorem lowerAug_le_augmentation {H : Subgroup Element}
    (hm : IndexTwoCensus.members H = maskRow canonicalMask)
    (M : Submodule (ZMod 2) p330_V) (i : Fin 19)
    (hM : ∀ a, vector a ∈ M ↔ inMask (axisMask i) a = true) :
    lowerAug i ≤ binaryAugmentation (H.map elementPermutation) M := by
  rintro _ ⟨a,ha,rfl⟩
  apply codedSpan_mem _ _ ?_ a ha
  intro x hx
  obtain ⟨⟨w,v⟩,hwv,rfl⟩ := List.mem_map.mp hx
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (lowerAug_check i).1 (w,v) hwv)
  let g : H.map elementPermutation := ⟨elementPermutation ⟨w⟩,⟨_,word_mem_of_bit hm w h.1,rfl⟩⟩
  rw [vector_xor,vector_actWord_eq_shift g w rfl v]
  exact Submodule.subset_span ⟨⟨g⁻¹,⟨vector v,(hM v).mpr h.2⟩⟩,rfl⟩

private theorem no_joint_head_four {H : Subgroup Element}
    (hm : IndexTwoCensus.members H = maskRow canonicalMask)
    (J S L D : Submodule (ZMod 2) p330_V)
    (hJ : Stable (H.map elementPermutation) J) (hS : Stable (H.map elementPermutation) S)
    (hL : Stable (H.map elementPermutation) L)
    (hAug : binaryAugmentation (H.map elementPermutation) L ≤ D)
    (hProd : ∀ a ∈ J, ∀ b ∈ S, a*b ∈ D)
    (hTwo : p330_dim (binaryAugmentation (H.map elementPermutation) J) + 2 ≤ p330_dim J)
    (hFour : 4 + p330_dim (binaryAugmentation (H.map elementPermutation) S) + p330_dim D ≤ p330_dim S + p330_dim L) :
    False := by
  obtain ⟨j,hj⟩ := exists_axisMask hm J hJ
  obtain ⟨s,hs⟩ := exists_axisMask hm S hS
  obtain ⟨l,hl⟩ := exists_axisMask hm L hL
  have hj₀ := finrank_of_axisMask J j hj
  have hs₀ := finrank_of_axisMask S s hs
  have hl₀ := finrank_of_axisMask L l hl
  have hJcap := Submodule.finrank_mono (lowerAug_le_augmentation hm J j hj)
  have hScap := Submodule.finrank_mono (lowerAug_le_augmentation hm S s hs)
  have hLcap := (lowerAug_le_augmentation hm L l hl).trans hAug
  have hLdim := Submodule.finrank_mono hLcap
  change p330_dim (lowerAug j) ≤ p330_dim (binaryAugmentation (H.map elementPermutation) J) at hJcap
  change p330_dim (lowerAug s) ≤ p330_dim (binaryAugmentation (H.map elementPermutation) S) at hScap
  change p330_dim (lowerAug l) ≤ p330_dim D at hLdim
  rw [finrank_lowerAug] at hJcap hScap hLdim
  rw [hj₀] at hTwo
  rw [hs₀,hl₀] at hFour
  have hJle := (lowerAug_check j).2.2.2
  have hSle := (lowerAug_check s).2.2.2
  have hLle := (lowerAug_check l).2.2.2
  obtain ⟨i,hi⟩ := headTwoAxis_complete j (by omega)
  obtain ⟨p,hp⟩ := headTwoAxis_complete s (by omega)
  obtain ⟨q,hq⟩ := headTwoAxis_complete l (by omega)
  have hD : lowerAug l = D := Submodule.eq_of_le_of_finrank_eq hLcap (by
    change p330_dim (lowerAug l) = p330_dim D
    rw [finrank_lowerAug]
    omega)
  have haJ : vector (innerWitness i) ∈ J :=
    (hj _).mpr (hi ▸ (productWitness_mem i).1)
  have hbS : vector (sumWitness p) ∈ S :=
    (hs _).mpr (hp ▸ (productWitness_mem p).2)
  have hmem : vector (innerWitness i &&& sumWitness p) ∈ lowerAug l := by
    rw [vector_and,hD]
    exact hProd _ haJ _ hbS
  have htest := (inMask_span _ _).mpr ((mem_submoduleOfCodes _ _).mp hmem)
  have hfalse := productWitness_outside_augmentation i p q
  rw [hq,htest] at hfalse
  contradiction

end Erdos1162.InnerOrderThirtyTwo

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration InnerOrderThirtyTwo TreeSylowEight

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))

theorem no_four_head_of_canonical_order_thirty_two
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
    (hU : IsPGroup 2 U) {H : Subgroup Element} (htop : E.blockPerm.range = H.map elementPermutation)
    (hm : IndexTwoCensus.members H = maskRow canonicalMask)
    (hTwo : 2 ≤ normalGenerationNumber E.blockKernel) (hFour : 4 ≤ normalGenerationNumber F.blockKernel) : False := by
  let W := F.normalSpace F.blockKernel le_rfl
  let J := E.normalSpace E.blockKernel le_rfl
  let S := E.pairSumLayer W
  let L := E.pairConstantLayer W
  let D := E.pairConstantLayer (binaryAugmentation F.blockPerm.range W)
  have hW : Stable F.blockPerm.range W := F.normalSpace_stable _ _
  have hJ : Stable (H.map elementPermutation) J := htop ▸ E.normalSpace_stable _ _
  have hS : Stable (H.map elementPermutation) S := htop ▸ E.pairSumLayer_stable hW
  have hL : Stable (H.map elementPermutation) L := htop ▸ E.pairConstantLayer_stable hW
  apply no_joint_head_four hm J S L D hJ hS hL
  · rw [← htop]
    exact E.augmentation_pairConstantLayer_le W
  · intro a ha b hb
    exact E.pair_product_mem_constant_augmentation W ha hb
  · rw [← htop]
    change Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range J) + 2 ≤
      Module.finrank (ZMod 2) J
    have he := E.normalGen_add_finrank_augmentation
      (hU.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective) E.blockKernel le_rfl
    change normalGenerationNumber E.blockKernel + Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range J) =
      Module.finrank (ZMod 2) J at he
    omega
  · rw [← htop]
    change 4 + Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range S) +
      Module.finrank (ZMod 2) D ≤ Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L
    have he := F.normalGen_add_pair_augmentation_finrank E hU F.blockKernel le_rfl
    change normalGenerationNumber F.blockKernel + Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range S) +
      Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L at he
    omega

end Erdos1162.CyclicBlockCoordinates
end M330

section M334
namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock BinaryPermutationGeneration

set_option maxRecDepth 10000 in
private theorem p334_codedSpan_length (L : List (BitVec 8)) : (codedSpan L).length = 2^L.length := by
  induction L with
  | nil => decide
  | cons a L ih => simp [codedSpan,ih,pow_succ,Nat.mul_two]

set_option maxRecDepth 10000 in
private theorem p334_rank_submoduleOfCodes (L : List (BitVec 8)) (hnd : (codedSpan L).Nodup) :
    Module.finrank (ZMod 2) (submoduleOfCodes L) = L.length := by
  have h := card_of_codedSpan (submoduleOfCodes L) L hnd (mem_submoduleOfCodes L)
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,p334_codedSpan_length] at h
  exact (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) h

set_option maxRecDepth 10000 in
private theorem p334_catalogue_eq (M : Submodule (ZMod 2) BinaryEightRows) (i : Fin 15)
    (hi : ∀ a : BitVec 8, vector a ∈ M ↔ inMask (moduleMask i) a = true) :
    M = submoduleOfCodes (moduleBasis i) := by
  ext v
  obtain ⟨a,rfl⟩ := vector_surjective v
  rw [hi,moduleMask,inMask_span,mem_submoduleOfCodes]

set_option maxRecDepth 10000 in
private def noDuplicateWords (seen : BitVec 256) : List (BitVec 8) → Bool
  | [] => true
  | a :: t => !inMask seen a && noDuplicateWords (seen ||| maskOf [a]) t

set_option maxRecDepth 10000 in
private theorem noDuplicateWords_sound (L : List (BitVec 8)) (seen : BitVec 256)
    (h : noDuplicateWords seen L = true) :
    L.Nodup ∧ ∀ a ∈ L, inMask seen a = false := by
  induction L generalizing seen with
  | nil => simp
  | cons a t ih =>
    simp only [noDuplicateWords,Bool.and_eq_true] at h
    obtain ⟨ht,htail⟩ := ih _ h.2
    have hseen (b : BitVec 8) (hb : b ∈ t) :
        (inMask seen b || inMask (maskOf [a]) b) = false := by
      simpa only [inMask,BitVec.getLsbD_or] using htail b hb
    refine ⟨List.nodup_cons.mpr ⟨fun ha => ?_,ht⟩,?_⟩
    · have ha' := (inMask_ofList a [a]).mpr List.mem_cons_self
      exact Bool.noConfusion (ha'.symm.trans (Bool.or_eq_false_iff.mp (hseen a ha)).2)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · cases he : inMask seen b <;> simp_all
      · exact (Bool.or_eq_false_iff.mp (hseen b hb)).1

set_option maxRecDepth 10000 in
private theorem catalogue_nodup (i : Fin 15) :
    (codedSpan (moduleBasis i)).Nodup ∧ (codedSpan (augmentationBasis i)).Nodup := by
  have h : ∀ j : Fin 15,
      noDuplicateWords 0 (codedSpan (moduleBasis j)) = true ∧
        noDuplicateWords 0 (codedSpan (augmentationBasis j)) = true := by
    decide +kernel
  exact ⟨(noDuplicateWords_sound _ _ (h i).1).1,(noDuplicateWords_sound _ _ (h i).2).1⟩

set_option maxRecDepth 10000 in
private def p334_productWords (k i : Fin 15) : List (BitVec 8) :=
  (moduleBasis k).flatMap fun a => (moduleBasis i).map (a &&& ·)

set_option maxRecDepth 10000 in
private def extendBasis (state : List (BitVec 8) × List (BitVec 8)) (a : BitVec 8) :
    List (BitVec 8) × List (BitVec 8) :=
  if state.2.contains a then state else (a :: state.1,state.2 ++ state.2.map (a ^^^ ·))

set_option maxRecDepth 10000 in
private def productFloor (k i : Fin 15) : ℕ :=
  if i.val = 5 ∨ i.val = 9 ∨ i.val = 13 then 8
  else if i.val = 1 ∨ i.val + 8 = k.val then 6 else 0

set_option maxRecDepth 10000 in
private def productBasis (k i : Fin 15) : List (BitVec 8) :=
  if productFloor k i = 0 then []
  else ((p334_productWords k i).foldl extendBasis ([],[0])).1.take (productFloor k i)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private theorem productBasis_checked : ∀ k i : Fin 15, ((moduleBasis k).length = 6 ∨ (moduleBasis k).length = 7) →
    productFloor k i ≤ (productBasis k i).length ∧
      noDuplicateWords 0 (codedSpan (productBasis k i)) = true ∧
      ((productBasis k i).all fun a => (p334_productWords k i).contains a) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private def p334_compatible (k i j : Fin 15) : Prop :=
  let L := codedSpan (moduleBasis j)
  ((p334_productWords k i).all fun a => L.contains a) = true

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private theorem layerRank_checked : ∀ k i j : Fin 15, ((moduleBasis k).length = 6 ∨ (moduleBasis k).length = 7) →
    p334_compatible k i j →
    (moduleBasis i).length + (moduleBasis j).length ≤
      2 + (augmentationBasis i).length + max (augmentationBasis j).length (productFloor k i) := by
  unfold p334_compatible
  decide +kernel

set_option maxRecDepth 10000 in
theorem pair_layer_head_le_two_of_large_kernel
    (K S L D : Submodule (ZMod 2) BinaryEightRows)
    (hK : Stable finBlock K) (hS : Stable finBlock S) (hL : Stable finBlock L)
    (hKcard : Nat.card K = 64 ∨ Nat.card K = 128) (hDL : D ≤ L) (hD : binaryAugmentation finBlock L ≤ D)
    (hproducts : ∀ a ∈ K, ∀ b ∈ S, a*b ∈ D) :
    Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L ≤
      2 + Module.finrank (ZMod 2) (binaryAugmentation finBlock S) + Module.finrank (ZMod 2) D := by
  obtain ⟨k,hk⟩ := exists_moduleMask K hK
  obtain ⟨i,hi⟩ := exists_moduleMask S hS
  obtain ⟨j,hj⟩ := exists_moduleMask L hL
  have hKe := p334_catalogue_eq K k hk
  have hSe := p334_catalogue_eq S i hi
  have hLe := p334_catalogue_eq L j hj
  have hAS := augmentation_eq_submoduleOfCodes S i hi
  have hAL := augmentation_eq_submoduleOfCodes L j hj
  have hkl : (moduleBasis k).length = 6 ∨ (moduleBasis k).length = 7 := by
    rw [hKe,Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,
      p334_rank_submoduleOfCodes _ (catalogue_nodup k).1] at hKcard
    have hinj := Nat.pow_right_injective (by decide : 1 < (2 : ℕ))
    exact hKcard.elim (fun h => Or.inl (hinj (show 2^_ = 2^6 from h)))
      (fun h => Or.inr (hinj (show 2^_ = 2^7 from h)))
  have hword (a : BitVec 8) (ha : a ∈ p334_productWords k i) : vector a ∈ D := by
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    rw [vector_and]
    apply hproducts
    · rw [hKe,mem_submoduleOfCodes]
      exact basis_mem_codedSpan hx
    · rw [hSe,mem_submoduleOfCodes]
      exact basis_mem_codedSpan hy
  have hcompat : p334_compatible k i j :=
    List.all_eq_true.mpr fun a ha => List.contains_iff_mem.mpr
      ((inMask_span a _).mp ((hj a).mp (hDL (hword a ha))))
  obtain ⟨hfloor,hcheck,hselected⟩ := productBasis_checked k i hkl
  have hnd := (noDuplicateWords_sound _ _ hcheck).1
  have hPD : submoduleOfCodes (productBasis k i) ≤ D := by
    rintro _ ⟨a,ha,rfl⟩
    exact codedSpan_mem D _ (fun b hb =>
      hword b (List.contains_iff_mem.mp (List.all_eq_true.mp hselected b hb))) a ha
  have hprodRank := Submodule.finrank_mono hPD
  rw [p334_rank_submoduleOfCodes _ hnd] at hprodRank
  have haugRank := Submodule.finrank_mono hD
  rw [hAL,p334_rank_submoduleOfCodes _ (catalogue_nodup j).2] at haugRank
  rw [hAS,hSe,hLe,p334_rank_submoduleOfCodes _ (catalogue_nodup i).1,
    p334_rank_submoduleOfCodes _ (catalogue_nodup j).1,p334_rank_submoduleOfCodes _ (catalogue_nodup i).2]
  exact (layerRank_checked k i j hkl hcompat).trans (Nat.add_le_add_left
    (max_le haugRank (hfloor.trans hprodRank)) _)

set_option maxRecDepth 10000 in
theorem pair_layer_head_le_two_of_kernel_card_64
    (K S L D : Submodule (ZMod 2) BinaryEightRows)
    (hK : Stable finBlock K) (hS : Stable finBlock S) (hL : Stable finBlock L)
    (hKcard : Nat.card K = 64) (hDL : D ≤ L) (hD : binaryAugmentation finBlock L ≤ D)
    (hproducts : ∀ a ∈ K, ∀ b ∈ S, a*b ∈ D) :
    Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L ≤
      2 + Module.finrank (ZMod 2) (binaryAugmentation finBlock S) + Module.finrank (ZMod 2) D :=
  pair_layer_head_le_two_of_large_kernel K S L D hK hS hL (Or.inl hKcard) hDL hD hproducts

end Erdos1162.ExtraspecialBinaryModule

namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryPermutationGeneration ExtraspecialBlock ExtraspecialBinaryModule

set_option maxRecDepth 10000 in
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))

set_option maxRecDepth 10000 in
theorem normalGen_le_two_of_inner_extraspecial_large_kernel (hU : IsPGroup 2 U)
    (hTop : E.blockPerm.range = finBlock) (hKcard : Nat.card E.blockKernel = 64 ∨ Nat.card E.blockKernel = 128)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) : normalGenerationNumber B ≤ 2 := by
  let W := F.normalSpace B hB
  let K := E.normalSpace E.blockKernel le_rfl
  let S := E.pairSumLayer W
  let L := E.pairConstantLayer W
  let D := E.pairConstantLayer (binaryAugmentation F.blockPerm.range W)
  have hW : Stable F.blockPerm.range W := F.normalSpace_stable B hB
  have hK : Stable finBlock K := by
    rw [← hTop]
    exact E.normalSpace_stable E.blockKernel le_rfl
  have hS : Stable finBlock S := by
    rw [← hTop]
    exact E.pairSumLayer_stable hW
  have hL : Stable finBlock L := by
    rw [← hTop]
    exact E.pairConstantLayer_stable hW
  have hDL : D ≤ L := by
    apply Submodule.comap_mono
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨g,v⟩,rfl⟩
    exact W.add_mem (hW g _ v.property) v.property
  have hD : binaryAugmentation finBlock L ≤ D := by
    rw [← hTop]
    exact E.augmentation_pairConstantLayer_le W
  have hproducts : ∀ a ∈ K, ∀ b ∈ S, a*b ∈ D :=
    fun _ ha _ hb => E.pair_product_mem_constant_augmentation W ha hb
  have hKcard' : Nat.card K = 64 ∨ Nat.card K = 128 :=
    (E.card_normalSpace_eq E.blockKernel le_rfl).symm ▸ hKcard
  have hdim := pair_layer_head_le_two_of_large_kernel K S L D hK hS hL hKcard' hDL hD hproducts
  have h := F.normalGen_add_pair_augmentation_finrank E hU B hB
  change normalGenerationNumber B + Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range S) +
    Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L at h
  rw [hTop] at h
  let d := Module.finrank (ZMod 2) (binaryAugmentation finBlock S) + Module.finrank (ZMod 2) D
  have hh : normalGenerationNumber B + d = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L := by
    simpa only [d,Nat.add_assoc] using h
  have hbound : Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L ≤ 2 + d := by
    simpa only [d,Nat.add_assoc] using hdim
  exact Nat.le_of_add_le_add_right (hh.trans_le hbound)

set_option maxRecDepth 10000 in
theorem normalGen_le_two_of_inner_extraspecial_k12 (hU : IsPGroup 2 U)
    (hTop : E.blockPerm.range = finBlock) (hKcard : Nat.card E.blockKernel = 64)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) : normalGenerationNumber B ≤ 2 :=
  F.normalGen_le_two_of_inner_extraspecial_large_kernel E hU hTop (Or.inl hKcard) B hB

set_option maxRecDepth 10000 in
theorem normalGen_le_two_of_inner_extraspecial_parity (hU : IsPGroup 2 U)
    (hTop : E.blockPerm.range = finBlock) (hKcard : Nat.card E.blockKernel = 128)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) : normalGenerationNumber B ≤ 2 :=
  F.normalGen_le_two_of_inner_extraspecial_large_kernel E hU hTop (Or.inr hKcard) B hB

end Erdos1162.CyclicBlockCoordinates
end M334

section M337
namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryPermutationGeneration ExtraspecialBinaryModule ExtraspecialBlock

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

theorem generated_three_of_large_extraspecial_top_kernel
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = finBlock)
    (hrank : normalGenerationNumber F.blockKernel = 2) (hlarge : 8 < Nat.card F.blockKernel)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) :
    Generated U M 3 := by
  let K := F.normalSpace F.blockKernel le_rfl
  let S := F.pairSumLayer M
  let L := F.pairConstantLayer M
  let P := Submodule.span (ZMod 2) (F.pairProducts M)
  have hK : Stable finBlock K := by
    rw [← htop]
    exact F.normalSpace_stable F.blockKernel le_rfl
  have hS : Stable finBlock S := by
    rw [← htop]
    exact F.pairSumLayer_stable hM
  have hL : Stable finBlock L := by
    rw [← htop]
    exact F.pairConstantLayer_stable hM
  rcases generated_one_or_head_two S hS with hs | hs
  · have hs' : Generated F.blockPerm.range S 1 := htop ▸ hs
    have hl' : Generated F.blockPerm.range L 2 := htop ▸ generated_two L hL
    exact F.generated_of_pair_layers M hM hs' hl'
  · have hKhead : Nat.card K = 4 * Nat.card (binaryAugmentation finBlock K) := by
      let D := relativeBurnsideDenominator F.blockKernel
      have hDker : D ≤ F.blockKernel := relativeBurnsideDenominator_le F.blockKernel
      have hA : F.normalSpace D hDker = binaryAugmentation finBlock K := by
        rw [← htop]
        exact F.normalSpace_relativeDenominator_eq_augmentation F.blockKernel le_rfl
      change Nat.card (F.normalSpace F.blockKernel le_rfl) = _
      rw [← hA,F.card_normalSpace_eq,F.card_normalSpace_eq]
      have h := D.relIndex_mul_card (K := F.blockKernel)
      rw [inf_eq_left.mpr hDker] at h
      change (relativeBurnsideDenominator F.blockKernel).relIndex F.blockKernel * Nat.card D =
        Nat.card F.blockKernel at h
      rw [relativeBurnside_relIndex_eq_pow_normalGen hU,hrank] at h
      exact h.symm
    have hlarge' : 8 < Nat.card K := by
      change 8 < Nat.card (F.normalSpace F.blockKernel le_rfl)
      rwa [F.card_normalSpace_eq]
    have hp : ∀ k ∈ K, ∀ s ∈ S, k*s ∈ P := by
      intro k hk s hsm
      exact Submodule.subset_span ⟨k,hk,s,hsm,rfl⟩
    have hspan := sup_span_word_one_eq_top_of_large_head_two K S P hK hS hKhead hs hlarge' hp
    have hs' : Generated F.blockPerm.range S 2 := htop ▸ generated_two S hS
    exact F.generated_of_pair_layers_with_products M hM hs'
      (exists_one_seed_of_span_sup_singleton_eq_top (K := F.blockPerm.range) hspan)

end Erdos1162.CyclicBlockCoordinates
end M337

section M344
namespace Erdos1162.ExtraspecialK14

open Equiv ExtraspecialBinaryModule TreeSylowEight BinaryPermutationGeneration
open ExtraspecialBlock (finBlock)

abbrev Layer := Fin 8 → ZMod 2
abbrev Layers := Layer × Layer

def stateLow : List (BitVec 8) := [3,129,65,33,17,9,5]
def stateHigh : List (BitVec 8) := [15,204,60]
def radicalLow : List (BitVec 8) := [3,149,85,48,12]
def radicalHigh : List (BitVec 8) := [255]

def state : Submodule (ZMod 2) Layers :=
  (submoduleOfCodes stateLow).prod (submoduleOfCodes stateHigh)

def radical : Submodule (ZMod 2) Layers :=
  (submoduleOfCodes radicalLow).prod (submoduleOfCodes radicalHigh)

def sectionWords (c : Fin 64) : BitVec 8 × BitVec 8 :=
  (if c.val.testBit 0 then 1 else 0,
    (if c.val.testBit 1 then 1 else 0) |||
    (if c.val.testBit 2 then 4 else 0) |||
    (if c.val.testBit 3 then 8 else 0) |||
    (if c.val.testBit 4 then 16 else 0) |||
    (if c.val.testBit 5 then 64 else 0))

def sectionValue (c : Fin 64) : Layers := (vector (sectionWords c).1,vector (sectionWords c).2)

def inverseTopWord (i : Fin 3) : Fin 128 := ![0,1,6] i

def sourceOffsetWord (i : Fin 3) : BitVec 8 := ![0,15,60] i

def topPermutation (i : Fin 3) : Perm (Fin 8) := (action (word (inverseTopWord i)))⁻¹

def layerAction (i : Fin 3) : Layers →ₗ[ZMod 2] Layers where
  toFun v :=
    let p := bitAction (inverseTopWord i)
    let b := vector (sourceOffsetWord i)
    (fun j => v.1 (p j) + b (p j) * v.2 (p j),fun j => v.2 (p j))
  map_add' v z := by
    apply Prod.ext <;> funext j
    · simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
      ring
    · rfl
  map_smul' a v := by
    apply Prod.ext <;> funext j
    · let p := bitAction (inverseTopWord i) j
      let b := vector (sourceOffsetWord i) p
      change a * v.1 p + b * (a * v.2 p) = a * (v.1 p + b * v.2 p)
      ring
    · rfl

private def wordAction (i : Fin 3) (v : BitVec 8 × BitVec 8) : BitVec 8 × BitVec 8 :=
  (actWord (inverseTopWord i) (v.1 ^^^ (sourceOffsetWord i &&& v.2)),
    actWord (inverseTopWord i) v.2)

private theorem layerAction_words (i : Fin 3) (a b : BitVec 8) :
    layerAction i (vector a,vector b) =
      (vector (wordAction i (a,b)).1,vector (wordAction i (a,b)).2) := by
  apply Prod.ext <;> funext j
  · let p := bitAction (inverseTopWord i) j
    change vector a p + vector (sourceOffsetWord i) p * vector b p =
      vector (actWord (inverseTopWord i) (a ^^^ (sourceOffsetWord i &&& b))) j
    simp only [vector_actWord,vector_xor,vector_and,Pi.add_apply,Pi.mul_apply,
      action_word_eq_bitAction,p]
  · change vector b (bitAction (inverseTopWord i) j) = vector (actWord (inverseTopWord i) b) j
    simp only [vector_actWord,action_word_eq_bitAction]

private theorem vector_sub_eq_xor (a b : BitVec 8) : vector a - vector b = vector (a ^^^ b) := by
  funext j
  rw [vector_xor,Pi.sub_apply,Pi.add_apply,sub_eq_add_neg]
  rw [show -vector b j = vector b j from (show ∀ x : ZMod 2, -x=x by decide +kernel) _]

private def wordDisplacement (i : Fin 3) (v : BitVec 8 × BitVec 8) : BitVec 8 × BitVec 8 :=
  ((wordAction i v).1 ^^^ v.1,(wordAction i v).2 ^^^ v.2)

private theorem layerAction_sub_words (i : Fin 3) (a b : BitVec 8) :
    layerAction i (vector a,vector b) - (vector a,vector b) =
      (vector (wordDisplacement i (a,b)).1,vector (wordDisplacement i (a,b)).2) := by
  rw [layerAction_words]
  change (vector _ - vector _,vector _ - vector _) = _
  rw [vector_sub_eq_xor,vector_sub_eq_xor]
  rfl

private theorem layerAction_difference_mem_radical (i : Fin 3) (a b : BitVec 8) :
    layerAction i (vector a,vector b) - (vector a,vector b) ∈ radical ↔
      ((wordAction i (a,b)).1 ^^^ a) ∈ codedSpan radicalLow ∧
      ((wordAction i (a,b)).2 ^^^ b) ∈ codedSpan radicalHigh := by
  rw [layerAction_sub_words]
  simp only [radical,Submodule.mem_prod,mem_submoduleOfCodes,wordDisplacement]

private theorem basis_displacements : ∀ i : Fin 3,
    (∀ a ∈ stateLow, (wordAction i (a,0)).1 ^^^ a ∈ codedSpan radicalLow ∧
      (wordAction i (a,0)).2 ^^^ 0 ∈ codedSpan radicalHigh) ∧
    (∀ b ∈ stateHigh, (wordAction i (0,b)).1 ^^^ 0 ∈ codedSpan radicalLow ∧
      (wordAction i (0,b)).2 ^^^ b ∈ codedSpan radicalHigh) := by
  intro i
  fin_cases i <;> simp only [stateLow, stateHigh, List.forall_mem_cons, List.forall_mem_nil, and_true] <;> repeat (first | apply And.intro | decide +kernel)

theorem layerAction_sub_mem_radical (i : Fin 3) (v : Layers) (hv : v ∈ state) :
    layerAction i v - v ∈ radical := by
  let D : Layers →ₗ[ZMod 2] Layers := layerAction i - LinearMap.id
  change D v ∈ radical
  obtain ⟨a,ha⟩ := vector_surjective v.1
  obtain ⟨b,hb⟩ := vector_surjective v.2
  have hparts : v.1 ∈ submoduleOfCodes stateLow ∧ v.2 ∈ submoduleOfCodes stateHigh := hv
  have ha' := (mem_submoduleOfCodes stateLow a).mp (ha ▸ hparts.1)
  have hb' := (mem_submoduleOfCodes stateHigh b).mp (hb ▸ hparts.2)
  have hlow : D (vector a,0) ∈ radical := by
    let R := radical.comap (D.comp (LinearMap.inl (ZMod 2) Layer Layer))
    change vector a ∈ R
    apply codedSpan_mem R stateLow ?_ a ha'
    intro x hx
    change layerAction i (vector x,0) - (vector x,0) ∈ radical
    rw [← vector_zero,layerAction_difference_mem_radical]
    exact (basis_displacements i).1 x hx
  have hhigh : D (0,vector b) ∈ radical := by
    let R := radical.comap (D.comp (LinearMap.inr (ZMod 2) Layer Layer))
    change vector b ∈ R
    apply codedSpan_mem R stateHigh ?_ b hb'
    intro x hx
    change layerAction i (0,vector x) - (0,vector x) ∈ radical
    rw [← vector_zero,layerAction_difference_mem_radical]
    exact (basis_displacements i).2 x hx
  have he : (vector a,0) + (0,vector b) = v := by
    exact Prod.ext (by simp [ha]) (by simp [hb])
  rw [← he,map_add]
  exact radical.add_mem hlow hhigh

private def radicalLowLifts (i : Fin 5) : BitVec 8 × BitVec 8 :=
  ![(3,51), (65,204), (65,0), (0,51), (192,204)] i

private theorem radicalLowLifts_checked : ∀ i : Fin 5,
    let v := radicalLowLifts i
    v.1 ∈ codedSpan stateLow ∧ v.2 ∈ codedSpan stateHigh ∧
      wordDisplacement 1 v = (radicalLow[i.val]'(by exact i.isLt),0) := by
  decide +kernel

private theorem radicalHighLift_checked :
    (240 : BitVec 8) ∈ codedSpan stateHigh ∧ wordDisplacement 1 (0,240) = (0,255) := by
  decide +kernel

theorem state_map_selected_displacement_eq_radical :
    state.map (layerAction 1 - LinearMap.id) = radical := by
  let D : Layers →ₗ[ZMod 2] Layers := layerAction 1 - LinearMap.id
  let A := state.map D
  change A = radical
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact layerAction_sub_mem_radical 1 v hv
  · intro v hv
    obtain ⟨a,ha⟩ := vector_surjective v.1
    obtain ⟨b,hb⟩ := vector_surjective v.2
    have hv' : v.1 ∈ submoduleOfCodes radicalLow ∧ v.2 ∈ submoduleOfCodes radicalHigh := hv
    have ha' := (mem_submoduleOfCodes radicalLow a).mp (ha ▸ hv'.1)
    have hb' := (mem_submoduleOfCodes radicalHigh b).mp (hb ▸ hv'.2)
    have hlow : (vector a,0) ∈ A := by
      let R := A.comap (LinearMap.inl (ZMod 2) Layer Layer)
      change vector a ∈ R
      apply codedSpan_mem R radicalLow ?_ a ha'
      intro x hx
      obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hx
      let i : Fin 5 := ⟨j,hj⟩
      let z := radicalLowLifts i
      obtain ⟨hza,hzb,hzd⟩ := radicalLowLifts_checked i
      have hd : wordDisplacement 1 z = (x,0) := hzd.trans (congrArg (fun y => (y,0)) he)
      change (vector x,0) ∈ A
      refine Submodule.mem_map.mpr ⟨(vector z.1,vector z.2),⟨?_,?_⟩,?_⟩
      · exact (mem_submoduleOfCodes stateLow _).mpr hza
      · exact (mem_submoduleOfCodes stateHigh _).mpr hzb
      · change layerAction 1 (vector z.1,vector z.2) - (vector z.1,vector z.2) = _
        rw [layerAction_sub_words,hd,vector_zero]
    have hhigh : (0,vector b) ∈ A := by
      let R := A.comap (LinearMap.inr (ZMod 2) Layer Layer)
      change vector b ∈ R
      apply codedSpan_mem R radicalHigh ?_ b hb'
      intro x hx
      have h : x = 255 := by simpa [radicalHigh] using hx
      subst x
      change (0,vector 255) ∈ A
      refine Submodule.mem_map.mpr ⟨(vector 0,vector 240),⟨?_,?_⟩,?_⟩
      · rw [vector_zero]
        exact (submoduleOfCodes stateLow).zero_mem
      · exact (mem_submoduleOfCodes stateHigh _).mpr radicalHighLift_checked.1
      · change layerAction 1 (vector 0,vector 240) - (vector 0,vector 240) = _
        rw [layerAction_sub_words,radicalHighLift_checked.2,vector_zero]
    have he : (vector a,0) + (0,vector b) = v := by
      exact Prod.ext (by simp [ha]) (by simp [hb])
    exact he ▸ A.add_mem hlow hhigh

private theorem card_submoduleOfCodes (L : List (BitVec 8)) (hL : (codedSpan L).Nodup) :
    Nat.card (submoduleOfCodes L) = (codedSpan L).length :=
  card_of_codedSpan _ L hL (mem_submoduleOfCodes L)

theorem card_radical : Nat.card radical = 64 := by
  rw [radical,Nat.card_congr (Submodule.prodEquiv _ _).toEquiv,Nat.card_prod,
    card_submoduleOfCodes radicalLow (by decide +kernel),
    card_submoduleOfCodes radicalHigh (by decide +kernel)]
  decide +kernel

theorem card_state : Nat.card state = 1024 := by
  rw [state,Nat.card_congr (Submodule.prodEquiv _ _).toEquiv,Nat.card_prod,
    card_submoduleOfCodes stateLow (by decide +kernel),
    card_submoduleOfCodes stateHigh (by decide +kernel)]
  decide +kernel

private def joinSectionCode (a : Fin 2) (b : Fin 32) : Fin 64 :=
  ⟨a.val + 2*b.val,by have := a.isLt; have := b.isLt; omega⟩

private theorem sectionWords_join : ∀ (a : Fin 2) (b : Fin 32),
    sectionWords (joinSectionCode a b) =
      ((sectionWords (joinSectionCode a 0)).1,(sectionWords (joinSectionCode 0 b)).2) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem sectionWords_cover : ∀ x : Fin 256,
    (∃ a : Fin 2, BitVec.ofFin x ^^^ (sectionWords (joinSectionCode a 0)).1 ∈ codedSpan stateLow) ∧
    (∃ b : Fin 32, BitVec.ofFin x ^^^ (sectionWords (joinSectionCode 0 b)).2 ∈ codedSpan stateHigh) := by
  decide +kernel

theorem exists_sectionValue_sub_mem_state (v : Layers) :
    ∃ c : Fin 64, v - sectionValue c ∈ state := by
  obtain ⟨a,ha⟩ := vector_surjective v.1
  obtain ⟨b,hb⟩ := vector_surjective v.2
  obtain ⟨i,hi⟩ := (sectionWords_cover a.toFin).1
  obtain ⟨j,hj⟩ := (sectionWords_cover b.toFin).2
  refine ⟨joinSectionCode i j,?_⟩
  unfold sectionValue
  rw [sectionWords_join]
  change (v.1 - vector _,v.2 - vector _) ∈ state
  rw [← ha,← hb,vector_sub_eq_xor,vector_sub_eq_xor]
  simpa only [state,Submodule.mem_prod,mem_submoduleOfCodes,BitVec.ofFin_toFin] using And.intro hi hj

theorem topPermutation_mem_finBlock (i : Fin 3) : topPermutation i ∈ finBlock := by
  apply finBlock.inv_mem
  apply (mem_actionWords _).mp
  exact (show ∀ i : Fin 3, inverseTopWord i ∈ actionWords by decide +kernel) i

theorem sourceOffsetWord_in_kernel (i : Fin 3) : inMask k14Masks.1 (sourceOffsetWord i) = true :=
  (show ∀ i : Fin 3, inMask k14Masks.1 (sourceOffsetWord i) = true by decide +kernel) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem words_separated :
    ∀ (c : Fin 64), c ≠ 0 → ∀ (i j : Fin 3), i ≠ j →
      let u := wordAction i (sectionWords c)
      let v := wordAction j (sectionWords c)
      ¬ ((u.1 ^^^ v.1) ∈ codedSpan radicalLow ∧ (u.2 ^^^ v.2) ∈ codedSpan radicalHigh) := by
  decide +kernel

theorem layerAction_separated (c : Fin 64) (hc : c ≠ 0) (i j : Fin 3) (hij : i ≠ j) :
    layerAction i (sectionValue c) - layerAction j (sectionValue c) ∉ radical := by
  unfold sectionValue
  rw [layerAction_words,layerAction_words]
  change (vector _ - vector _,vector _ - vector _) ∉ radical
  rw [vector_sub_eq_xor,vector_sub_eq_xor]
  simpa only [radical,Submodule.mem_prod,mem_submoduleOfCodes] using words_separated c hc i j hij

theorem layerAction_separated_of_not_mem_state (v : Layers) (hv : v ∉ state)
    (i j : Fin 3) (hij : i ≠ j) : layerAction i v - layerAction j v ∉ radical := by
  obtain ⟨c,hc⟩ := exists_sectionValue_sub_mem_state v
  have hne : c ≠ 0 := by
    rintro rfl
    have hz : sectionValue 0 = 0 := by
      change (vector 0,vector 0) = (0,0)
      simp only [vector_zero]
    rw [hz,sub_zero] at hc
    exact hv hc
  let D : Layers →ₗ[ZMod 2] Layers := layerAction i - layerAction j
  intro h
  have hv' : D v ∈ radical := h
  have hd : D (v - sectionValue c) ∈ radical := by
    let w := v - sectionValue c
    change layerAction i w - layerAction j w ∈ radical
    have hi := layerAction_sub_mem_radical i w hc
    have hj := layerAction_sub_mem_radical j w hc
    simpa only [sub_sub_sub_cancel_right] using radical.sub_mem hi hj
  rw [map_sub] at hd
  have hs := radical.sub_mem hv' hd
  rw [sub_sub_cancel] at hs
  exact layerAction_separated c hne i j hij hs

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

def physicalLayers : (X → ZMod 2) →ₗ[ZMod 2] Layers where
  toFun v := (fun i => v (F.coordinateEquiv (i,0)),F.pairSum v)
  map_add' v z := Prod.ext rfl (F.pairSum.map_add v z)
  map_smul' a v := Prod.ext rfl (F.pairSum.map_smul a v)

private theorem physicalLayers_shift
    (u : U) (i : Fin 3) (ht : F.blockPerm u = topPermutation i)
    (hb : F.displacement u = vector (sourceOffsetWord i)) (v : X → ZMod 2) :
    physicalLayers F (shift u v) = layerAction i (physicalLayers F v) := by
  have htop (j : Fin 8) : F.blockPerm u⁻¹ j = bitAction (inverseTopWord i) j := by
    rw [map_inv,ht,topPermutation,inv_inv,action_word_eq_bitAction]
  have hoff (j : Fin 8) : F.displacement u⁻¹ j = vector (sourceOffsetWord i) (bitAction (inverseTopWord i) j) := by
    rw [F.displacement_inv,hb,← map_inv F.blockPerm,htop,ZMod.neg_eq_self_mod_two]
  apply Prod.ext <;> funext j
  · change v ((u⁻¹ : U).val (F.coordinateEquiv (j,0))) =
      v (F.coordinateEquiv (bitAction (inverseTopWord i) j,0)) +
      vector (sourceOffsetWord i) (bitAction (inverseTopWord i) j) *
        (v (F.coordinateEquiv (bitAction (inverseTopWord i) j,0)) +
          v (F.coordinateEquiv (bitAction (inverseTopWord i) j,1)))
    rw [F.apply_coordinateEquiv,htop,hoff,zero_add]
    rcases (show ∀ a : ZMod 2, a=0 ∨ a=1 by decide +kernel)
      (vector (sourceOffsetWord i) (bitAction (inverseTopWord i) j)) with h | h
    · simp [h]
    · rw [h,one_mul]
      have hd : ∀ a b : ZMod 2, a+(a+b)=b := by decide +kernel
      exact (hd _ _).symm
  · change v ((u⁻¹ : U).val (F.coordinateEquiv (j,0))) + v ((u⁻¹ : U).val (F.coordinateEquiv (j,1))) =
      v (F.coordinateEquiv (bitAction (inverseTopWord i) j,0)) +
        v (F.coordinateEquiv (bitAction (inverseTopWord i) j,1))
    rw [F.apply_coordinateEquiv,F.apply_coordinateEquiv,htop,hoff,zero_add]
    rcases (show ∀ a : ZMod 2, a=0 ∨ a=1 by decide +kernel)
      (vector (sourceOffsetWord i) (bitAction (inverseTopWord i) j)) with h | h
    · simp [h]
    · rw [h,show (1 : ZMod 2)+1=0 by decide +kernel,add_comm]

theorem exists_actual_three_rows
    (hzero : F.zeroLiftTop = ⊤) (htop : F.blockPerm.range = finBlock)
    (hK : ∀ a : BitVec 8, vector a ∈ F.normalSpace F.blockKernel le_rfl ↔ inMask k14Masks.1 a = true) :
    ∃ u : Fin 3 → U, ∀ i : Fin 3, ∀ v : X → ZMod 2,
      physicalLayers F (shift (u i) v) = layerAction i (physicalLayers F v) := by
  have hp (i : Fin 3) : topPermutation i ∈ F.blockPerm.range := htop ▸ topPermutation_mem_finBlock i
  have hb (i : Fin 3) : vector (sourceOffsetWord i) ∈ F.normalSpace F.blockKernel le_rfl :=
    (hK _).mpr (sourceOffsetWord_in_kernel i)
  choose u hu using fun i => F.exists_with_top_offset_of_zeroLiftTop hzero
    (topPermutation i) (hp i) (vector (sourceOffsetWord i)) (hb i)
  exact ⟨u,fun i v => physicalLayers_shift F (u i) i (hu i).1 (hu i).2 v⟩

theorem exists_actual_separated_three_rows
    (hzero : F.zeroLiftTop = ⊤) (htop : F.blockPerm.range = finBlock)
    (hK : ∀ a : BitVec 8, vector a ∈ F.normalSpace F.blockKernel le_rfl ↔ inMask k14Masks.1 a = true) :
    ∃ u : Fin 3 → U, ∀ (c : Fin 64), c ≠ 0 → ∀ v : X → ZMod 2,
      physicalLayers F v = sectionValue c → ∀ i j : Fin 3, i ≠ j →
      physicalLayers F (shift (u i) v) - physicalLayers F (shift (u j) v) ∉ radical := by
  obtain ⟨u,hu⟩ := exists_actual_three_rows F hzero htop hK
  refine ⟨u,fun c hc v hv i j hij => ?_⟩
  rw [hu,hu,hv]
  exact layerAction_separated c hc i j hij

theorem exists_actual_separated_three_rows_outside_state
    (hzero : F.zeroLiftTop = ⊤) (htop : F.blockPerm.range = finBlock)
    (hK : ∀ a : BitVec 8, vector a ∈ F.normalSpace F.blockKernel le_rfl ↔ inMask k14Masks.1 a = true) :
    ∃ u : Fin 3 → U, ∀ v : X → ZMod 2, physicalLayers F v ∉ state →
      ∀ i j : Fin 3, i ≠ j →
      physicalLayers F (shift (u i) v) - physicalLayers F (shift (u j) v) ∉ radical := by
  obtain ⟨u,hu⟩ := exists_actual_three_rows F hzero htop hK
  refine ⟨u,fun v hv i j hij => ?_⟩
  rw [hu,hu]
  exact layerAction_separated_of_not_mem_state (physicalLayers F v) hv i j hij

theorem radical_le_map_augmentation
    (hzero : F.zeroLiftTop = ⊤) (htop : F.blockPerm.range = finBlock)
    (hK : ∀ a : BitVec 8, vector a ∈ F.normalSpace F.blockKernel le_rfl ↔ inMask k14Masks.1 a = true)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : state ≤ M.map (physicalLayers F)) :
    radical ≤ (binaryAugmentation U M).map (physicalLayers F) := by
  obtain ⟨u,hu⟩ := exists_actual_three_rows F hzero htop hK
  intro z hz
  rw [← state_map_selected_displacement_eq_radical] at hz
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hz
  obtain ⟨f,hf,rfl⟩ := Submodule.mem_map.mp (hM hv)
  refine Submodule.mem_map.mpr ⟨shift (u 1) f + f,Submodule.subset_span ⟨⟨u 1,⟨f,hf⟩⟩,rfl⟩,?_⟩
  rw [map_add,hu]
  change layerAction 1 (physicalLayers F f) + physicalLayers F f =
    layerAction 1 (physicalLayers F f) - physicalLayers F f
  apply Prod.ext <;> funext i <;> exact (show ∀ x y : ZMod 2, x+y=x-y by decide +kernel) _ _

theorem map_augmentation_eq_radical_of_card_le
    [Finite X] (hzero : F.zeroLiftTop = ⊤) (htop : F.blockPerm.range = finBlock)
    (hK : ∀ a : BitVec 8, vector a ∈ F.normalSpace F.blockKernel le_rfl ↔ inMask k14Masks.1 a = true)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : state ≤ M.map (physicalLayers F))
    (hcard : Nat.card (binaryAugmentation U M) ≤ 64) :
    (binaryAugmentation U M).map (physicalLayers F) = radical := by
  let B := binaryAugmentation U M
  let A := B.map (physicalLayers F)
  have hle : radical ≤ A := radical_le_map_augmentation F hzero htop hK M hM
  let f (x : B) : A := ⟨physicalLayers F x.val,Submodule.mem_map.mpr ⟨x.val,x.property,rfl⟩⟩
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp a.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  have hc : Nat.card A ≤ Nat.card radical := by
    rw [card_radical]
    exact (Nat.card_le_card_of_surjective f hf).trans hcard
  exact SetLike.coe_injective ((Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) hle hc).symm)

end Erdos1162.ExtraspecialK14
end M344

section M348
namespace Erdos1162.ExtraspecialOuterCarry

open Equiv ExtraspecialBinaryModule CyclicBlockCoordinates TreeSylowEight

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev pairLabels : (Fin 8 × ZMod 2) ≃ Fin 16 := eightPairPointIndex

theorem pairLabels_val (i : Fin 8) (b : ZMod 2) :
    (pairLabels (i,b)).val = i.val + 8*b.val := by
  revert i b
  decide +kernel

abbrev pointLabels {X : Type} {T : Subgroup (Perm X)} (E : CyclicBlockCoordinates T 2 (Fin 8)) :
    X ≃ Fin 16 := E.octetPointLabels

def generatorTop (i : Fin 6) : Perm (Fin 8) :=
  Fin.addCases (fun _ : Fin 2 => 1) (fun j : Fin 4 => action (word (carryGenerator j))) i

def generatorOffset (i : Fin 6) : Fin 8 → ZMod 2 :=
  Fin.addCases (fun j : Fin 2 => vector (![15,204] j)) (fun _ : Fin 4 => 0) i

private def generatorTopPoint (i : Fin 6) : Fin 8 → Fin 8 :=
  Fin.addCases (fun _ : Fin 2 => id) (fun j : Fin 4 => bitAction (carryGenerator j)) i

private theorem generatorTop_apply (i : Fin 6) (j : Fin 8) :
    generatorTop i j = generatorTopPoint i j := by
  refine Fin.addCases (m := 2) (n := 4) (fun k => ?_) (fun k => ?_) i
  · simp [generatorTop,generatorTopPoint]
  · simpa only [generatorTop,generatorTopPoint,Fin.addCases_right] using
      action_word_eq_bitAction (carryGenerator k) j

private theorem generatorImages_on_pairs : ∀ (i : Fin 6) (j : Fin 8) (b : ZMod 2),
    generatorImages i (pairLabels (j,b)) =
      pairLabels (generatorTopPoint i j,b + generatorOffset i j) := by
  decide +kernel

theorem generators_apply_pairLabels (i : Fin 6) (j : Fin 8) (b : ZMod 2) :
    generators i (pairLabels (j,b)) =
      pairLabels (generatorTop i j,b + generatorOffset i j) := by
  rw [generatorTop_apply]
  exact generatorImages_on_pairs i j b

private def pureTop : Perm (Fin 8) →* Perm (Fin 16) where
  toFun p := pairLabels.permCongr (p.prodCongr (Equiv.refl (ZMod 2)))
  map_one' := by
    apply Equiv.ext
    intro x
    obtain ⟨⟨j,b⟩,rfl⟩ := pairLabels.surjective x
    simp
  map_mul' p q := by
    apply Equiv.ext
    intro x
    obtain ⟨⟨j,b⟩,rfl⟩ := pairLabels.surjective x
    simp [Perm.mul_apply]

private def p348_flip (w : BitVec 8) : Perm (Fin 16) :=
  pairLabels.permCongr (binaryFibreShift (vector w))

private theorem pureTop_apply (p : Perm (Fin 8)) (j : Fin 8) (b : ZMod 2) :
    pureTop p (pairLabels (j,b)) = pairLabels (p j,b) := by
  simp [pureTop]

private theorem p348_flip_apply (w : BitVec 8) (j : Fin 8) (b : ZMod 2) :
    p348_flip w (pairLabels (j,b)) = pairLabels (j,b+vector w j) := by
  rw [p348_flip,Equiv.permCongr_apply,Equiv.symm_apply_apply,binaryFibreShift_apply]

private theorem flip_zero : p348_flip 0 = 1 := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨j,b⟩,rfl⟩ := pairLabels.surjective x
  rw [p348_flip_apply,vector_zero,Pi.zero_apply,add_zero]
  rfl

private theorem flip_xor (w v : BitVec 8) : p348_flip (w ^^^ v) = p348_flip w * p348_flip v := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨j,b⟩,rfl⟩ := pairLabels.surjective x
  rw [Perm.mul_apply,p348_flip_apply,p348_flip_apply,p348_flip_apply,vector_xor,Pi.add_apply]
  congr 1
  exact Prod.ext rfl (by ac_rfl)

private theorem gen_flip_zero : generators 0 = p348_flip 15 := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨j,b⟩,rfl⟩ := pairLabels.surjective x
  rw [generators_apply_pairLabels,p348_flip_apply]
  rfl

private theorem gen_flip_one : generators 1 = p348_flip 204 := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨j,b⟩,rfl⟩ := pairLabels.surjective x
  rw [generators_apply_pairLabels,p348_flip_apply]
  rfl

private theorem gen_pureTop (i : Fin 4) :
    generators (Fin.natAdd 2 i) = pureTop (action (word (carryGenerator i))) := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨j,b⟩,rfl⟩ := pairLabels.surjective x
  rw [generators_apply_pairLabels,pureTop_apply]
  simp only [generatorTop,generatorOffset,Fin.addCases_right,Pi.zero_apply,add_zero]

private theorem flip_third :
    p348_flip 240 = generators 3 * p348_flip 15 * (generators 3)⁻¹ := by
  apply Equiv.ext
  have h : ∀ q : Fin 16, p348_flip 240 q =
      (generators 3 * p348_flip 15 * (generators 3)⁻¹) q := by decide +kernel
  exact h

private theorem flip_basis_covers : ∀ w : Fin 256,
    inMask k14Masks.1 (BitVec.ofFin w) = true → ∃ a b c : Bool,
      BitVec.ofFin w = ((if a then 15 else 0) ^^^ (if b then 204 else 0) ^^^ (if c then 240 else 0) :
        BitVec 8) := by
  decide +kernel

private theorem flip_mem_closure (w : BitVec 8) (hw : inMask k14Masks.1 w = true) :
    p348_flip w ∈ Subgroup.closure (Set.range generators) := by
  let C := Subgroup.closure (Set.range generators)
  have hG (i : Fin 6) : generators i ∈ C := Subgroup.subset_closure ⟨i,rfl⟩
  have h0 : p348_flip 15 ∈ C := gen_flip_zero ▸ hG 0
  have h1 : p348_flip 204 ∈ C := gen_flip_one ▸ hG 1
  have h2 : p348_flip 240 ∈ C := by
    rw [flip_third]
    exact C.mul_mem (C.mul_mem (hG 3) h0) (C.inv_mem (hG 3))
  obtain ⟨a,b,c,h⟩ := flip_basis_covers w.toFin (by simpa using hw)
  have hif (a : Bool) (z : BitVec 8) (hz : p348_flip z ∈ C) : p348_flip (if a then z else 0) ∈ C := by
    cases a
    · simpa only [Bool.false_eq_true,ite_false,flip_zero] using C.one_mem
    · exact hz
  rw [show w = _ from (BitVec.ofFin_toFin w).symm.trans h,flip_xor,flip_xor]
  exact C.mul_mem (C.mul_mem (hif a 15 h0) (hif b 204 h1)) (hif c 240 h2)

private theorem pureTop_mem_closure (p : Perm (Fin 8)) (hp : p ∈ ExtraspecialBlock.finBlock) :
    pureTop p ∈ Subgroup.closure (Set.range generators) := by
  let C := Subgroup.closure (Set.range generators)
  have h : ExtraspecialBlock.finBlock ≤ C.comap pureTop := by
    rw [← closure_carryGenerator_actions_eq_finBlock]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    change pureTop (action (word (carryGenerator i))) ∈ C
    rw [← gen_pureTop]
    exact Subgroup.subset_closure ⟨_,rfl⟩
  exact h hp

private theorem mapped_apply {X : Type} {T : Subgroup (Perm X)}
    (E : CyclicBlockCoordinates T 2 (Fin 8)) (u : T) (j : Fin 8) (b : ZMod 2) :
    ((pointLabels E).permCongrHom u.val) (pairLabels (j,b)) =
      pairLabels (E.blockPerm u j,b + E.displacement u j) := by
  change pairLabels (E.coordinateEquiv.symm (u.val (E.coordinateEquiv (pairLabels.symm (pairLabels (j,b)))))) = _
  rw [pairLabels.symm_apply_apply,← E.affinePerm_blockPerm_displacement u,
    E.affinePerm_coordinateEquiv,E.coordinateEquiv.symm_apply_apply]

private theorem generatorTop_mem (i : Fin 6) : generatorTop i ∈ ExtraspecialBlock.finBlock := by
  refine Fin.addCases (m := 2) (n := 4) (fun j => ?_) (fun j => ?_) i
  · simpa only [generatorTop,Fin.addCases_left] using ExtraspecialBlock.finBlock.one_mem
  · rw [generatorTop,Fin.addCases_right,← closure_carryGenerator_actions_eq_finBlock]
    exact Subgroup.subset_closure ⟨j,rfl⟩

theorem closure_generators_eq_map_of_zeroLiftTop {X : Type} {T : Subgroup (Perm X)}
    (E : CyclicBlockCoordinates T 2 (Fin 8)) (hzero : E.zeroLiftTop = ⊤)
    (htop : E.blockPerm.range = ExtraspecialBlock.finBlock)
    (hK : ∀ w : BitVec 8, vector w ∈ E.normalSpace E.blockKernel le_rfl ↔
      inMask k14Masks.1 w = true) :
    Subgroup.closure (Set.range generators) = T.map (pointLabels E).permCongrHom := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    have hmem : generatorOffset i ∈ E.normalSpace E.blockKernel le_rfl := by
      refine Fin.addCases (m := 2) (n := 4) (fun j => ?_) (fun j => ?_) i
      · rw [generatorOffset,Fin.addCases_left,hK]
        have h : ∀ j : Fin 2, inMask k14Masks.1 (![15,204] j) = true := by decide +kernel
        exact h j
      · simpa only [generatorOffset,Fin.addCases_right] using
          (E.normalSpace E.blockKernel le_rfl).zero_mem
    obtain ⟨u,hu,hu'⟩ := E.exists_with_top_offset_of_zeroLiftTop hzero _
      (htop.symm ▸ generatorTop_mem i) _ hmem
    refine ⟨u.val,u.property,Equiv.ext fun x => ?_⟩
    obtain ⟨⟨j,b⟩,rfl⟩ := pairLabels.surjective x
    change ((pointLabels E).permCongrHom u.val) (pairLabels (j,b)) = _
    rw [mapped_apply E u,hu,hu',generators_apply_pairLabels]
  · rintro _ ⟨u,hu,rfl⟩
    let v : T := ⟨u,hu⟩
    obtain ⟨w,hw⟩ := vector_surjective (E.displacement v)
    have hp : E.blockPerm v ∈ ExtraspecialBlock.finBlock := htop ▸ ⟨v,rfl⟩
    have hAffine : E.affinePerm (E.blockPerm v) (E.displacement v) ∈ T := by
      rw [E.affinePerm_blockPerm_displacement]
      exact v.property
    have hmem : E.displacement v ∈ E.normalSpace E.blockKernel le_rfl :=
      ((E.affinePerm_mem_iff_of_zeroLiftTop hzero _ _).mp hAffine).2
    have hflip := flip_mem_closure w ((hK w).mp (hw.symm ▸ hmem))
    have he : (pointLabels E).permCongrHom u = pureTop (E.blockPerm v) * p348_flip w := by
      apply Equiv.ext
      intro x
      obtain ⟨⟨j,b⟩,rfl⟩ := pairLabels.surjective x
      change ((pointLabels E).permCongrHom v.val) (pairLabels (j,b)) = _
      rw [mapped_apply E v,Perm.mul_apply,p348_flip_apply,pureTop_apply,hw]
    change (pointLabels E).permCongrHom u ∈ Subgroup.closure (Set.range generators)
    rw [he]
    exact (Subgroup.closure (Set.range generators)).mul_mem (pureTop_mem_closure _ hp) hflip

theorem reindex_top_range_eq_closure_generators {X I : Type} {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
    (hzero : E.zeroLiftTop = ⊤) (htop : E.blockPerm.range = ExtraspecialBlock.finBlock)
    (hK : ∀ w : BitVec 8, vector w ∈ E.normalSpace E.blockKernel le_rfl ↔
      inMask k14Masks.1 w = true) :
    (F.relabelBlocks (pointLabels E)).blockPerm.range = Subgroup.closure (Set.range generators) := by
  rw [closure_generators_eq_map_of_zeroLiftTop E hzero htop hK]
  exact F.reindex_range_blockPerm (pointLabels E)

end Erdos1162.ExtraspecialOuterCarry
end M348

section M362
open Equiv

namespace Erdos1162.CyclicBlockCoordinates

open RegularOuterCarry

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))

theorem normalGen_succ_le_rank_of_regular_outer_carry
    (hU : IsPGroup 2 U) (N : Subgroup U) [N.Normal] (hKN : F.blockKernel ≤ N) (hIndex : N.index = 2)
    (hDen : relativeBurnsideDenominator F.blockKernel = relativeBurnsideDenominator N ⊓ F.blockKernel)
    (u : Fin 6 → U) (hu : ∀ j q, F.blockPerm (u j) q = affineFlipGenerator j q)
    (hGen : Subgroup.closure (Set.range fun j => F.blockPerm.rangeRestrict (u j)) = ⊤)
    (hCase : (F.normalSpace F.blockKernel le_rfl = constantPairSumPointSpace ∧
        F.normalSpace (relativeBurnsideDenominator F.blockKernel) (relativeBurnsideDenominator_le _) = parityZeroPointRadical) ∨
      (F.normalSpace F.blockKernel le_rfl = affinePairSumPointSpace ∧
        F.normalSpace (relativeBurnsideDenominator F.blockKernel) (relativeBurnsideDenominator_le _) = constantPairSumPointSpace)) :
    normalGenerationNumber N + 1 ≤ Group.rank U := by
  let K := F.blockKernel
  let D := relativeBurnsideDenominator K
  let hDK : D ≤ K := relativeBurnsideDenominator_le K
  let M := F.normalSpace K le_rfl
  let R := F.normalSpace D hDK
  let x (j : Fin 6) := F.displacement (u j)
  have hSquareOffset (j : Fin 6) :
      F.displacement ((u j)^2) = wordOffset (squareLetters j) (packSourceOffsets x) := by
    have h := funext (F.regularOuterOffset_evalSignedWord u hu (squareLetters j))
    rwa [show ExtraspecialOuterCarry.evalSignedWord u (squareLetters j) = (u j)^2 by
      simp [squareLetters,ExtraspecialOuterCarry.evalSignedWord,pow_two]] at h
  have hSquare (j : Fin 6) : wordOffset (squareLetters j) (packSourceOffsets x) ∈ M := by
    rw [← hSquareOffset j]
    exact ⟨⟨(u j)^2,F.regularOuterSquare_mem_ker u hu j⟩,rfl⟩
  have hRelator (r : Fin 22) : wordOffset ((relator r).letters) (packSourceOffsets x) ∈ R := by
    let a := ExtraspecialOuterCarry.evalSignedWord u ((relator r).letters)
    have haK : a ∈ K := F.regularOuterRelator_mem_ker u hu r
    have haD : a ∈ D := by
      change a ∈ relativeBurnsideDenominator F.blockKernel
      rw [hDen]
      exact ⟨(commutator_le_relativeBurnside_of_index_two N hIndex)
        (evalSignedWord_relator_letters_mem_commutator u r),haK⟩
    have hl := funext (F.regularOuterOffset_evalSignedWord u hu ((relator r).letters))
    change F.displacement a = wordOffset ((relator r).letters) (packSourceOffsets x) at hl
    rw [← hl]
    exact ⟨⟨a,haD⟩,rfl⟩
  have hCarry (j : Fin 6) : wordOffset (squareLetters j) (packSourceOffsets x) ∈ R := by
    rcases hCase with ⟨hM,hR⟩ | ⟨hM,hR⟩
    · change M = constantPairSumPointSpace at hM
      change R = parityZeroPointRadical at hR
      rw [hR]
      exact square_mem_parityZeroPointRadical x (by simpa only [hM] using hSquare)
        (by simpa only [hR] using hRelator) j
    · change M = affinePairSumPointSpace at hM
      change R = constantPairSumPointSpace at hR
      rw [hR]
      exact square_mem_constantPairSumPointSpace x (by simpa only [hM] using hSquare)
        (by simpa only [hR] using hRelator) j
  apply F.normalGen_succ_le_rank_of_index_two_top_lifts hU N hKN hIndex u hGen
  intro j
  have hc := hCarry j
  rw [← hSquareOffset j] at hc
  change ∃ d : D, F.displacement d.val = F.displacement ((u j)^2) at hc
  obtain ⟨d,hd⟩ := hc
  have he : (⟨d.val,hDK d.property⟩ : K) = ⟨(u j)^2,F.regularOuterSquare_mem_ker u hu j⟩ :=
    F.displacementVector_injective (congrArg Multiplicative.ofAdd hd)
  have he' : d.val = (u j)^2 := congrArg (fun k : K => k.val) he
  exact he' ▸ d.property

end Erdos1162.CyclicBlockCoordinates
end M362

section M384
namespace Erdos1162

open Equiv

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

namespace BinaryRankTenSplitRows.Regular

def innerKernel : Submodule (ZMod 2) BinaryEightRows :=
  (linearMapOfCodes 8 (![135,75,45,30] : Fin 4 → ℕ)).range

theorem offset_preimages : ∀ k : Fin 7, ∃ v : Fin 4 → ZMod 2,
    linearMapOfCodes 8 (![135,75,45,30] : Fin 4 → ℕ) v = RegularPairConfiguration.generatorDisplacement k := by
  decide +kernel

theorem contains_one : linearMapOfCodes 8 (![135,75,45,30] : Fin 4 → ℕ) 1 = (1 : BinaryEightRows) := by
  decide +kernel

theorem top_cases : ∀ k : Fin 7,
    RegularPairConfiguration.generatorPerm k = 1 ∨ ∃ j : Fin 3, RegularPairConfiguration.generatorPerm k = binaryCommonRegularTranslation j := by
  decide +kernel

end BinaryRankTenSplitRows.Regular

namespace BinaryRankTenSplitRows.Extraspecial

def innerKernel : Submodule (ZMod 2) BinaryEightRows :=
  (linearMapOfCodes 8 (![135,102,30] : Fin 3 → ℕ)).range

theorem offset_preimages : ∀ k : Fin 7, ∃ v : Fin 3 → ZMod 2,
    linearMapOfCodes 8 (![135,102,30] : Fin 3 → ℕ) v = ExtraspecialPairConfiguration.generatorDisplacement k := by
  decide +kernel

theorem contains_one : linearMapOfCodes 8 (![135,102,30] : Fin 3 → ℕ) 1 = (1 : BinaryEightRows) := by
  decide +kernel

theorem top_cases : ∀ k : Fin 7,
    ExtraspecialPairConfiguration.generatorPerm k = 1 ∨ (∃ j : Fin 3, ExtraspecialPairConfiguration.generatorPerm k = binaryCommonRegularTranslation j) ∨
      ExtraspecialPairConfiguration.generatorPerm k = ExtraspecialPairConfiguration.generatorPerm 5 ∨ ExtraspecialPairConfiguration.generatorPerm k = ExtraspecialPairConfiguration.generatorPerm 6 := by
  decide +kernel

end BinaryRankTenSplitRows.Extraspecial

namespace CyclicBlockCoordinates

variable {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

theorem hasCommonInnerRows_of_zeroLiftTop (hzero : E.zeroLiftTop = ⊤)
    (hreg : ∀ i : Fin 3, binaryCommonRegularTranslation i ∈ E.blockPerm.range)
    (hone : (1 : BinaryEightRows) ∈ E.normalSpace E.blockKernel le_rfl) : E.HasCommonInnerRows := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact E.exists_with_top_offset_of_zeroLiftTop hzero 1 E.blockPerm.range.one_mem 1 hone
  · exact E.exists_with_top_offset_of_zeroLiftTop hzero _ (hreg j) 0
      ((E.normalSpace E.blockKernel le_rfl).zero_mem)

theorem regular_parity_rows_of_zeroLiftTop (hzero : E.zeroLiftTop = ⊤)
    (hreg : ∀ i : Fin 3, binaryCommonRegularTranslation i ∈ E.blockPerm.range)
    (hK : BinaryRankTenSplitRows.Regular.innerKernel ≤ E.normalSpace E.blockKernel le_rfl) : E.HasCommonInnerRows ∧
      ∀ k : Fin 7, ∃ t : T, E.blockPerm t = RegularPairConfiguration.generatorPerm k ∧ E.displacement t = RegularPairConfiguration.generatorDisplacement k := by
  refine ⟨E.hasCommonInnerRows_of_zeroLiftTop hzero hreg (hK ⟨1,BinaryRankTenSplitRows.Regular.contains_one⟩), ?_⟩
  intro k
  have ht : RegularPairConfiguration.generatorPerm k ∈ E.blockPerm.range := by
    rcases BinaryRankTenSplitRows.Regular.top_cases k with h | ⟨j,h⟩
    · rw [h]
      exact E.blockPerm.range.one_mem
    · rw [h]
      exact hreg j
  exact E.exists_with_top_offset_of_zeroLiftTop hzero _ ht _ (hK (BinaryRankTenSplitRows.Regular.offset_preimages k))

theorem extraspecial_parity_rows_of_zeroLiftTop (hzero : E.zeroLiftTop = ⊤)
    (hreg : ∀ i : Fin 3, binaryCommonRegularTranslation i ∈ E.blockPerm.range)
    (hfive : ExtraspecialPairConfiguration.generatorPerm 5 ∈ E.blockPerm.range)
    (hsix : ExtraspecialPairConfiguration.generatorPerm 6 ∈ E.blockPerm.range)
    (hK : BinaryRankTenSplitRows.Extraspecial.innerKernel ≤ E.normalSpace E.blockKernel le_rfl) : E.HasCommonInnerRows ∧
      ∀ k : Fin 7, ∃ t : T, E.blockPerm t = ExtraspecialPairConfiguration.generatorPerm k ∧ E.displacement t = ExtraspecialPairConfiguration.generatorDisplacement k := by
  refine ⟨E.hasCommonInnerRows_of_zeroLiftTop hzero hreg (hK ⟨1,BinaryRankTenSplitRows.Extraspecial.contains_one⟩), ?_⟩
  intro k
  have ht : ExtraspecialPairConfiguration.generatorPerm k ∈ E.blockPerm.range := by
    rcases BinaryRankTenSplitRows.Extraspecial.top_cases k with h | ⟨j,h⟩ | h | h
    · rw [h]
      exact E.blockPerm.range.one_mem
    · rw [h]
      exact hreg j
    · exact h.symm ▸ hfive
    · exact h.symm ▸ hsix
  exact E.exists_with_top_offset_of_zeroLiftTop hzero _ ht _ (hK (BinaryRankTenSplitRows.Extraspecial.offset_preimages k))

end CyclicBlockCoordinates
end Erdos1162
end M384

section M388
namespace Erdos1162

open Equiv CyclicBlockCoordinates

def affineFunctions (P : Subgroup (Perm (Fin 8))) : Submodule (ZMod 2) (Fin 8 → ZMod 2) where
  carrier := {f | ∀ p : P, ∀ j k, f (p.val j) + f j = f (p.val k) + f k}
  zero_mem' := fun _ _ _ => rfl
  toAddSubmonoid.add_mem' := by
    intro f g hf hg p j k
    simp only [Pi.add_apply, add_add_add_comm (f _) (g _) (f _) (g _), hf p j k, hg p j k]
  smul_mem' := by
    intro c f hf p j k
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, hf p j k]

theorem mem_affineFunctions {P : Subgroup (Perm (Fin 8))} {f : Fin 8 → ZMod 2} :
    f ∈ affineFunctions P ↔ ∀ p : P, ∀ j k, f (p.val j) + f j = f (p.val k) + f k :=
  Iff.rfl

private theorem comp_mem_affineFunctions {P : Subgroup (Perm (Fin 8))} {f : Fin 8 → ZMod 2}
    (hf : f ∈ affineFunctions P) (p : P) : f ∘ p.val ∈ affineFunctions P := by
  apply mem_affineFunctions.mpr
  intro q j k
  have h := mem_affineFunctions.mp hf (p * q * p⁻¹) (p.val j) (p.val k)
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply,
    Function.comp_apply] using h

def affinePairPermutation (p : Perm (Fin 8)) (f : Fin 8 → ZMod 2) : Perm (Fin 16) :=
  eightPairPointIndex.permCongr ((binaryFibreShift f).trans (p.prodCongr (Equiv.refl (ZMod 2))))

theorem affinePairPermutation_apply (p : Perm (Fin 8)) (f : Fin 8 → ZMod 2)
    (j : Fin 8) (b : ZMod 2) :
    affinePairPermutation p f (eightPairPointIndex (j, b)) = eightPairPointIndex (p j, b + f j) := by
  rw [affinePairPermutation, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.trans_apply,
    binaryFibreShift_apply]
  rfl

private theorem affinePairPermutation_mul (p q : Perm (Fin 8)) (f g : Fin 8 → ZMod 2) :
    affinePairPermutation p f * affinePairPermutation q g =
      affinePairPermutation (p * q) (g + f ∘ q) := by
  ext x
  obtain ⟨⟨j, b⟩, rfl⟩ := eightPairPointIndex.surjective x
  simp only [Perm.mul_apply, affinePairPermutation_apply, add_assoc, Pi.add_apply,
    Function.comp_apply]

private theorem affinePairPermutation_one : affinePairPermutation 1 0 = 1 := by
  ext x
  obtain ⟨⟨j, b⟩, rfl⟩ := eightPairPointIndex.surjective x
  simp [affinePairPermutation_apply]

private theorem affinePairPermutation_injective {p q : Perm (Fin 8)} {f g : Fin 8 → ZMod 2}
    (h : affinePairPermutation p f = affinePairPermutation q g) : p = q ∧ f = g := by
  let fibre (j : Fin 8) : Set (Fin 16) := Set.range fun b : ZMod 2 => eightPairPointIndex (j, b)
  have himage (r : Perm (Fin 8)) (u : Fin 8 → ZMod 2) (j : Fin 8) :
      (affinePairPermutation r u) '' fibre j = fibre (r j) := by
    ext x
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨b + u j, (affinePairPermutation_apply r u j b).symm⟩
    · rintro ⟨b, rfl⟩
      refine ⟨eightPairPointIndex (j, b - u j), ⟨_, rfl⟩, ?_⟩
      rw [affinePairPermutation_apply, sub_add_cancel]
  have hp : p = q := by
    apply Equiv.ext
    intro j
    have hsets : fibre (p j) = fibre (q j) := by
      rw [← himage p f j, ← himage q g j, h]
    have hmem : eightPairPointIndex (p j, 0) ∈ fibre (q j) := by
      rw [← hsets]
      exact ⟨0, rfl⟩
    obtain ⟨b, hb⟩ := hmem
    exact (congrArg Prod.fst (eightPairPointIndex.injective hb)).symm
  refine ⟨hp, ?_⟩
  subst q
  let e := p.prodCongr (Equiv.refl (ZMod 2))
  have hsplit : (binaryFibreShift f).trans e = (binaryFibreShift g).trans e :=
    eightPairPointIndex.permCongr.injective h
  have hshift : binaryFibreShift f = binaryFibreShift g :=
    Equiv.ext fun x => e.injective (Equiv.congr_fun hsplit x)
  funext j
  have hbit : 1 + f j = 1 + g j := congrArg Prod.snd (Equiv.congr_fun hshift (j, 1))
  exact add_left_cancel hbit

def affineFlipGroup (P : Subgroup (Perm (Fin 8))) : Subgroup (Perm (Fin 16)) where
  carrier := {s | ∃ p : P, ∃ f ∈ affineFunctions P, affinePairPermutation p.val f = s}
  one_mem' := by
    exact ⟨1, 0, (affineFunctions P).zero_mem, affinePairPermutation_one⟩
  mul_mem' := by
    rintro _ _ ⟨p, f, hf, rfl⟩ ⟨q, g, hg, rfl⟩
    exact ⟨p * q, g + f ∘ q.val, (affineFunctions P).add_mem hg (comp_mem_affineFunctions hf q),
      (affinePairPermutation_mul p.val q.val f g).symm⟩
  inv_mem' := by
    rintro _ ⟨p, f, hf, rfl⟩
    refine ⟨p⁻¹, f ∘ p.val.symm, comp_mem_affineFunctions hf p⁻¹, ?_⟩
    apply eq_inv_of_mul_eq_one_left
    rw [affinePairPermutation_mul, Subgroup.coe_inv, inv_mul_cancel]
    have hzero : f + (f ∘ p.val.symm) ∘ p.val = 0 := by
      funext j
      simp only [Pi.add_apply, Pi.zero_apply, Function.comp_apply, Equiv.symm_apply_apply,
        CharTwo.add_self_eq_zero]
    rw [hzero, affinePairPermutation_one]

theorem mem_affineFlipGroup {P : Subgroup (Perm (Fin 8))} {s : Perm (Fin 16)} :
    s ∈ affineFlipGroup P ↔ ∃ p ∈ P, ∃ f ∈ affineFunctions P, affinePairPermutation p f = s := by
  exact ⟨fun ⟨p, f, hf, he⟩ => ⟨p.val, p.property, f, hf, he⟩,
    fun ⟨p, hp, f, hf, he⟩ => ⟨⟨p, hp⟩, f, hf, he⟩⟩

theorem card_affineFlipGroup_eq (P : Subgroup (Perm (Fin 8))) :
    Nat.card (affineFlipGroup P) = Nat.card P * Nat.card (affineFunctions P) := by
  rw [← Nat.card_prod]
  let f (x : P × affineFunctions P) : affineFlipGroup P :=
    ⟨affinePairPermutation x.1.val x.2.val, x.1, x.2.val, x.2.property, rfl⟩
  have hi : Function.Injective f := by
    intro a b h
    obtain ⟨hp, hf⟩ := affinePairPermutation_injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext hp) (Subtype.ext hf)
  have hs : Function.Surjective f := by
    rintro ⟨s, p, g, hg, rfl⟩
    exact ⟨(p, ⟨g, hg⟩), rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩).symm

namespace CyclicBlockCoordinates

variable {I X : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

theorem permCongr_octetPointLabels_eq_affinePairPermutation (t : T) :
    E.octetPointLabels.permCongr t.val = affinePairPermutation (E.blockPerm t) (E.displacement t) := by
  ext x
  obtain ⟨⟨j, b⟩, rfl⟩ := eightPairPointIndex.surjective x
  rw [Equiv.permCongr_apply, E.octetPointLabels_symm_eightPairPointIndex,
    E.apply_coordinateEquiv, E.octetPointLabels_frame, affinePairPermutation_apply]

theorem map_octetPointLabels_eq_affineFlipGroup {P : Subgroup (Perm (Fin 8))}
    (hzero : ∀ p ∈ E.blockPerm.range, ∃ t : T, E.blockPerm t = p ∧ E.displacement t = 0)
    (htop : E.blockPerm.range = P)
    (hdisp : E.displacementSubmodule E.blockKernel le_rfl = affineFunctions P) :
    T.map E.octetPointLabels.permCongrHom.toMonoidHom = affineFlipGroup P := by
  have hsplit : E.zeroLiftTop = ⊤ := by
    apply top_unique
    intro p _
    obtain ⟨t, ht, ht0⟩ := hzero p.val p.property
    exact ⟨t, Subtype.ext ht, ht0⟩
  have hspace : E.normalSpace E.blockKernel le_rfl = affineFunctions P := by
    rw [← hdisp]
    ext f
    exact ⟨fun ⟨k, hk⟩ => ⟨k.val, k.property, hk⟩, fun ⟨k, hk, he⟩ => ⟨⟨k, hk⟩, he⟩⟩
  ext s
  rw [mem_affineFlipGroup]
  constructor
  · rintro ⟨t, ht, rfl⟩
    let u : T := ⟨t, ht⟩
    change ∃ p ∈ P, ∃ f ∈ affineFunctions P,
      affinePairPermutation p f = E.octetPointLabels.permCongr t
    have hu : E.affinePerm (E.blockPerm u) (E.displacement u) ∈ T := by
      rw [E.affinePerm_blockPerm_displacement]
      exact ht
    obtain ⟨hp, hf⟩ := (E.affinePerm_mem_iff_of_zeroLiftTop hsplit _ _).mp hu
    exact ⟨E.blockPerm u, htop ▸ hp, E.displacement u, hspace ▸ hf,
      (E.permCongr_octetPointLabels_eq_affinePairPermutation u).symm⟩
  · rintro ⟨p, hp, f, hf, rfl⟩
    obtain ⟨t, ht, ht'⟩ := E.exists_with_top_offset_of_zeroLiftTop hsplit p (htop.symm ▸ hp) f
      (hspace.symm ▸ hf)
    refine ⟨t.val, t.property, ?_⟩
    change E.octetPointLabels.permCongr t.val = _
    rw [E.permCongr_octetPointLabels_eq_affinePairPermutation, ht, ht']

theorem reindex_octetPointLabels_range_eq_affineFlipGroup
    {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)
    {P : Subgroup (Perm (Fin 8))}
    (houter : F.blockPerm.range = T)
    (hzero : ∀ p ∈ E.blockPerm.range, ∃ t : T, E.blockPerm t = p ∧ E.displacement t = 0)
    (htop : E.blockPerm.range = P)
    (hdisp : E.displacementSubmodule E.blockKernel le_rfl = affineFunctions P) :
    (F.reindex E.octetPointLabels).blockPerm.range = affineFlipGroup P := by
  rw [F.reindex_range_blockPerm, houter, E.map_octetPointLabels_eq_affineFlipGroup hzero htop hdisp]

end CyclicBlockCoordinates

end Erdos1162
end M388

section M414
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open ElementaryEightCarry

theorem exists_source_orientation_of_regular_eight_carries {X : Type}
    {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))
    (e : Fin 8 ≃ BitVec 3) (c : F.blockPerm.range → BitVec 3)
    (he : ∀ g x, e (g • x) = c g ^^^ e x)
    (u : Fin 3 → U) (hdir : ∀ i, c (F.blockPerm.rangeRestrict (u i)) ≠ 0)
    (hinj : Function.Injective (fun i => c (F.blockPerm.rangeRestrict (u i))))
    (hK : ∀ z : Vector,
      z ∈ (F.normalSpace F.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap ↔ inJ2 z)
    (D : Subgroup U) [D.Normal] (hD : D ≤ F.blockKernel)
    (hD3 : ∀ z ∈ (F.normalSpace D hD).map (elementaryEightLabelMap e).toLinearMap, inJ3 z)
    (hsquare : ∀ i, (u i)^2 ∈ D) (hmixed : ∀ i j, i ≠ j → ⁅u i,u j⁆ ∈ D) :
    ∃ a : Fin 8 → ZMod 2, ∀ i,
      F.displacement (u i) + (fun x => a (F.blockPerm (u i) x)) + a ∈ F.normalSpace F.blockKernel le_rfl := by
  let L := elementaryEightLabelMap e
  let s : Fin 3 → BitVec 3 := fun i => c (F.blockPerm.rangeRestrict (u i))
  let v : Fin 3 → Vector := fun i => L (F.displacement (u i))
  have hs (i : Fin 3) : inJ3 (delta (s i) (v i)) := by
    let z := F.displacement ((u i)^2)
    have hz : z ∈ F.normalSpace D hD := ⟨⟨(u i)^2,hsquare i⟩,rfl⟩
    have hm := hD3 (L z) (Submodule.mem_map.mpr ⟨z,hz,rfl⟩)
    change inJ3 (elementaryEightLabelMap e
      (F.displacement (⟨(u i)^2,hD (hsquare i)⟩ : F.blockKernel))) at hm
    rw [F.bits_square_eq_delta e c he] at hm
    exact hm
  have hm (i j : Fin 3) (hij : i ≠ j) : inJ3 (delta (s j) (v i) + delta (s i) (v j)) :=
    hD3 _ (F.mixed_delta_mem_of_commutator_mem e c he D hD (u i) (u j) (hmixed i j hij))
  obtain ⟨w,hw⟩ := exists_offset_orientation s v hdir hinj hs hm
  let a : Fin 8 → ZMod 2 := fun x => w (e x)
  refine ⟨a,fun i => ?_⟩
  let b := F.displacement (u i) + (fun x => a (F.blockPerm (u i) x)) + a
  change b ∈ F.normalSpace F.blockKernel le_rfl
  have hb : L b = v i + delta (s i) w := by
    funext x
    change F.displacement (u i) (e.symm x) + w (e (F.blockPerm.rangeRestrict (u i) • e.symm x)) + w (e (e.symm x)) =
      F.displacement (u i) (e.symm x) + (w (s i ^^^ x) + w x)
    rw [he,Equiv.apply_symm_apply,add_assoc]
  have hbK : L b ∈ (F.normalSpace F.blockKernel le_rfl).map L.toLinearMap :=
    (hK (L b)).mpr (hb.symm ▸ hw i)
  obtain ⟨y,hy,hyb⟩ := Submodule.mem_map.mp hbK
  exact L.injective hyb ▸ hy

end Erdos1162.CyclicBlockCoordinates
end M414

section M435
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open ElementarySixteenMoment

section Numbering

variable {X I : Type*} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (C : CyclicBlockCoordinates U 2 I) [IsPretransitive C.blockPerm.range I]

private theorem exists_numbered_blockCoordinates
    (hI : Nat.card I = 16) (hsq : ∀ u : U, C.blockPerm u ^ 2 = 1) :
    ∃ (V : Subgroup (Perm (Fin (Nat.card X)))) (D : CyclicBlockCoordinates V 2 (Fin 16))
      (e : U ≃* V) (b : C.blockPerm.range ≃* D.blockPerm.range),
      IsPretransitive D.blockPerm.range (Fin 16) ∧
      (∀ v : V, D.blockPerm v ^ 2 = 1) ∧ C.blockKernel.map e.toMonoidHom = D.blockKernel ∧
      ∀ u : U, b (C.blockPerm.rangeRestrict u) = D.blockPerm.rangeRestrict (e u) := by
  let e := Finite.equivFin X
  let b := Finite.equivFinOfCardEq hI
  let A := C.reindex b
  let V := numberedGroup U e
  let φ := numberedGroupEquiv U e
  let D : CyclicBlockCoordinates V 2 (Fin 16) :=
    { coordinateEquiv := A.coordinateEquiv.trans e
      exists_apply_coordinateEquiv := by
        intro g hg
        change g ∈ (numberedPermHom U e).range at hg
        obtain ⟨u, rfl⟩ := hg
        refine ⟨A.blockPerm u, A.displacement u, fun i a => ?_⟩
        change numberedPermHom U e u (e (A.coordinateEquiv (i, a))) =
          e (A.coordinateEquiv (A.blockPerm u i, a + A.displacement u i))
        rw [numberedPermHom_apply]
        exact congrArg e (A.apply_coordinateEquiv u i a) }
  have hperm (u : U) : D.blockPerm (φ u) =
      numberedPermHom C.blockPerm.range b (C.blockPerm.rangeRestrict u) := by
    apply Equiv.ext
    intro j
    obtain ⟨i, rfl⟩ := b.surjective j
    change (A.coordinateEquiv.symm (e.symm (numberedPermHom U e u (e (A.basePoint (b i)))))).1 =
      numberedPermHom C.blockPerm.range b (C.blockPerm.rangeRestrict u) (b i)
    rw [numberedPermHom_apply, e.symm_apply_apply, numberedPermHom_apply]
    change (C.reindex b).blockPerm u (b i) = b (C.blockPerm u i)
    rw [C.reindex_blockPerm b u, Equiv.permCongr_apply, b.symm_apply_apply]
  have hrange : D.blockPerm.range = numberedGroup C.blockPerm.range b := by
    ext g
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨u, rfl⟩ := φ.surjective v
      exact ⟨C.blockPerm.rangeRestrict u, (hperm u).symm⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨u, rfl⟩ := C.blockPerm.rangeRestrict_surjective t
      exact ⟨φ u, hperm u⟩
  let ψ := (numberedGroupEquiv C.blockPerm.range b).trans (MulEquiv.subgroupCongr hrange.symm)
  have hπ (u : U) : ψ (C.blockPerm.rangeRestrict u) = D.blockPerm.rangeRestrict (φ u) :=
    Subtype.ext (hperm u).symm
  refine ⟨V, D, φ, ψ, ?_, ?_, ?_, hπ⟩
  · rw [hrange]
    infer_instance
  · intro v
    obtain ⟨u, rfl⟩ := φ.surjective v
    rw [hperm]
    change (b.permCongrHom (C.blockPerm u)) ^ 2 = 1
    rw [← map_pow, hsq, map_one]
  · ext v
    obtain ⟨u, rfl⟩ := φ.surjective v
    rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
    change u ∈ C.blockPerm.ker ↔ φ u ∈ D.blockPerm.ker
    rw [← MonoidHom.ker_rangeRestrict C.blockPerm, ← MonoidHom.ker_rangeRestrict D.blockPerm,
      MonoidHom.mem_ker, MonoidHom.mem_ker, ← hπ, ← map_one ψ]
    exact ψ.injective.eq_iff.symm

end Numbering

section NumberedProofs

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (C : CyclicBlockCoordinates U 2 I) [IsPretransitive C.blockPerm.range I]

private theorem normalGenerationNumber_saturation_of_elementary_sixteen_numbered
    (hU : IsPGroup 2 U) (hI : Nat.card I = 16) (hsq : ∀ u : U, C.blockPerm u ^ 2 = 1)
    (hrank : Group.rank U ≤ 9) (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤)
    (hN : 9 ≤ normalGenerationNumber N) :
    let P := N.map C.blockPerm.rangeRestrict
    let B := N ⊓ C.blockKernel
    P ≠ ⊤ ∧ normalGenerationNumber P = 3 ∧ Nat.card P = 8 ∧ P.index = 2 ∧
      normalGenerationNumber B = 6 ∧
      relativeBurnsideDenominator B = relativeBurnsideDenominator N ⊓ B ∧
      ⁅C.blockKernel, N⁆ ≤ relativeBurnsideDenominator B := by
  let f := C.blockPerm.rangeRestrict
  let P := N.map f
  let : P.Normal := Subgroup.Normal.map inferInstance f C.blockPerm.rangeRestrict_surjective
  let : Group.IsNilpotent U := hU.isNilpotent
  have hP : P ≠ ⊤ := by
    intro hfull
    have h := C.normalGenerationNumber_add_one_le_top_of_map_eq_top hU N hfull hproper
    rw [normalGenerationNumber_top_eq_rank] at h
    omega
  obtain ⟨i⟩ : Nonempty I := (Nat.card_pos_iff.mp (show 0 < Nat.card I by omega)).1
  have htop : Nat.card C.blockPerm.range = 16 :=
    (C.card_top_range_of_elementary i hsq).trans hI
  have himage : normalGenerationNumber P ≤ 3 :=
    normalGen_proper_le_log_of_card P hP (by decide : 0 < 4) htop
  have hker : f.ker = C.blockKernel := MonoidHom.ker_rangeRestrict C.blockPerm
  have hB : normalGenerationNumber (N ⊓ f.ker) ≤ 6 := by
    rw [hker]
    exact C.normalGen_le_choose_half_of_le_ker hU 4 hI _ inf_le_right
  have htop₂ := hU.of_surjective f C.blockPerm.rangeRestrict_surjective
  obtain ⟨hBgen, hPgen, hdenom, hcomm⟩ :=
    relativeBurnside_saturation_of_intersection_image f C.blockPerm.rangeRestrict_surjective
      hU N 6 3 hN hB himage
  have hPlo : 8 ≤ Nat.card P := by
    have hdvd := (relativeBurnsideDenominator P).relIndex_dvd_card (K := P)
    rw [relativeBurnside_relIndex_eq_pow_normalGen htop₂ P, hPgen] at hdvd
    exact Nat.le_of_dvd Nat.card_pos hdvd
  have hPidx : 2 ≤ P.index := P.one_lt_index_of_ne_top hP
  have hmul := P.index_mul_card
  rw [htop] at hmul
  have hPcard : Nat.card P = 8 := by
    have h := Nat.mul_le_mul_right (Nat.card P) hPidx
    rw [hmul] at h
    omega
  have hindex : P.index = 2 := by
    rw [hPcard] at hmul
    omega
  rw [hker] at hBgen hdenom hcomm
  exact ⟨hP, hPgen, hPcard, hindex, hBgen, hdenom, hcomm⟩

omit [Finite I] [IsPretransitive C.blockPerm.range I] in

private theorem normalSpace_map_eq_second_and_relativeDenominator_map_eq_third
    (hU : IsPGroup 2 U) (e : I ≃ BitVec 4) (c : C.blockPerm.range → BitVec 4)
    (hc : Function.Surjective c) (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (B : Subgroup U) [B.Normal] (hBK : B ≤ C.blockKernel) (hB : normalGenerationNumber B = 6) :
    let L := elementarySixteenLabelMap e
    let D := relativeBurnsideDenominator B
    (C.normalSpace B hBK).map L.toLinearMap = second ∧
      (C.normalSpace D ((relativeBurnsideDenominator_le B).trans hBK)).map L.toLinearMap = third := by
  let L := elementarySixteenLabelMap e
  let M := C.normalSpace B hBK
  let W := M.map L.toLinearMap
  let D := relativeBurnsideDenominator B
  have hDB : D ≤ B := relativeBurnsideDenominator_le B
  have hDK : D ≤ C.blockKernel := hDB.trans hBK
  have hW := elementarySixteenLabelMap_stable e c hc he (C.normalSpace_stable B hBK)
  have hAug : (C.normalSpace D hDK).map L.toLinearMap = augmentation W := by
    rw [C.normalSpace_relativeDenominator_eq_augmentation B hBK]
    exact elementarySixteenLabelMap_augmentation e c hc he M
  have hcard : Nat.card W = 64 * Nat.card (augmentation W) := by
    rw [← hAug, ← Nat.card_congr (L.submoduleMap M).toEquiv,
      ← Nat.card_congr (L.submoduleMap (C.normalSpace D hDK)).toEquiv,
      C.card_normalSpace_eq B hBK, C.card_normalSpace_eq D hDK]
    have h := D.relIndex_mul_card B
    rw [inf_of_le_left hDB] at h
    change (relativeBurnsideDenominator B).relIndex B * Nat.card D = Nat.card B at h
    rw [relativeBurnside_relIndex_eq_pow_normalGen hU B, hB] at h
    exact h.symm
  change W = second ∧ (C.normalSpace D hDK).map L.toLinearMap = third
  rw [hAug]
  exact ElementarySixteenHeadSix.eq_second_and_augmentation_eq_third W hW hcard

private theorem ten_le_rank_of_nine_le_normalGenerationNumber_of_elementary_sixteen_numbered
    (hU : IsPGroup 2 U) (hI : Nat.card I = 16) (hsq : ∀ u : U, C.blockPerm u ^ 2 = 1)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hN : 9 ≤ normalGenerationNumber N) :
    10 ≤ Group.rank U := by
  by_contra! hrank
  obtain ⟨hP, _, hPcard, hPidx, hB, hdenom, hcomm⟩ :=
    C.normalGenerationNumber_saturation_of_elementary_sixteen_numbered hU hI hsq (by omega) N hproper hN
  let B := N ⊓ C.blockKernel
  let D := relativeBurnsideDenominator B
  let f := C.blockPerm.rangeRestrict
  let P := N.map f
  change Nat.card P = 8 at hPcard
  let : D.Normal := by
    unfold D relativeBurnsideDenominator
    infer_instance
  have hker : f.ker = C.blockKernel := MonoidHom.ker_rangeRestrict C.blockPerm
  have hBK : B ≤ C.blockKernel := inf_le_right
  have hDK : D ≤ C.blockKernel := (relativeBurnsideDenominator_le B).trans hBK
  have htopSq (g : C.blockPerm.range) : g ^ 2 = 1 := by
    obtain ⟨u, rfl⟩ := C.blockPerm.rangeRestrict_surjective g
    exact Subtype.ext (hsq u)
  obtain ⟨i⟩ : Nonempty I := (Nat.card_pos_iff.mp (show 0 < Nat.card I by omega)).1
  obtain ⟨e, c, hc, he⟩ := elementarySixteen_xor_chart i hI htopSq
  let L := elementarySixteenLabelMap e
  obtain ⟨hsecond, hthird⟩ :=
    C.normalSpace_map_eq_second_and_relativeDenominator_map_eq_third hU e c hc he B hBK hB
  change (C.normalSpace D hDK).map L.toLinearMap = third at hthird
  have hci : Function.Injective c := by
    apply (hc.bijective_of_nat_card_le _).1
    rw [C.card_top_range_of_elementary i hsq, hI,
      Nat.card_congr (BitVec.equivFin (m := 4)).toEquiv, Nat.card_fin]
    decide +kernel
  have hcmul (g h : C.blockPerm.range) : c (g * h) = c g ^^^ c h := by
    have h₁ := he (g * h) (e.symm 0#4)
    rw [Equiv.apply_symm_apply, BitVec.xor_zero, mul_smul, he, he,
      Equiv.apply_symm_apply, BitVec.xor_zero] at h₁
    exact h₁.symm
  have hc_one : c 1 = 0 := by
    simpa only [one_mul, BitVec.xor_self, BitVec.ofNat_eq_ofNat] using hcmul 1 1
  obtain ⟨t, p, q, ht, hp, hq, ht0, hp0, hq0, htp, htq, hpq, htpq⟩ :=
    exists_three_xor_directions_of_proper P hP (by omega) c hci hcmul
  obtain ⟨v, hv, rfl⟩ := Subgroup.mem_map.mp hp
  obtain ⟨w, hw, rfl⟩ := Subgroup.mem_map.mp hq
  obtain ⟨u, rfl⟩ := C.blockPerm.rangeRestrict_surjective t
  have hu : u ∉ N := fun h => ht (Subgroup.mem_map_of_mem f h)

  have hKB : C.blockKernel ≤ B := by
    apply C.le_of_normalSpace_le le_rfl hBK
    intro z hz
    change ∃ k : C.blockKernel, C.displacement (k : U) = z at hz
    obtain ⟨k, rfl⟩ := hz
    have hk : (k : U) ∈ C.blockKernel := k.property
    have hkf : c (f k) = 0 := by rw [MonoidHom.mem_ker.mp (hker.symm ▸ hk), hc_one]
    have hdiff (y : U) (hy : y ∈ N) :
        delta (c (f y)) (L (C.displacement k)) ∈ third := by
      have hyk := hcomm (Subgroup.commutator_mem_commutator hk hy)
      have h := C.sixteen_mixed_delta_mem_of_commutator_mem e c he D hDK k y hyk
      change delta (c (f y)) (L (C.displacement k)) +
        delta (c (f k)) (L (C.displacement y)) ∈ _ at h
      have hzero (z : Vector) : delta 0 z = 0 := by
        ext x
        change z (0#4 ^^^ x) + z x = 0
        rw [BitVec.zero_xor]
        exact (show ∀ a : ZMod 2, a + a = 0 by decide +kernel) _
      rw [← hthird]
      simpa only [hkf, hzero, add_zero] using h
    have hvw := mem_second_of_two_deltas_mem_third _ _ hp0 hq0 hpq _
      (hdiff v hv) (hdiff w hw)
    rw [← hsecond] at hvw
    obtain ⟨z, hz, hzk⟩ := Submodule.mem_map.mp hvw
    exact L.injective hzk ▸ hz
  have hKN : C.blockKernel ≤ N := hKB.trans inf_le_left
  have hindex : N.index = 2 := by
    have h := N.index_map_eq C.blockPerm.rangeRestrict_surjective (hker ▸ hKN)
    exact h.symm.trans hPidx
  have hsquare (y : U) : y ^ 2 ∈ C.blockKernel := by
    change C.blockPerm (y ^ 2) = 1
    rw [map_pow, hsq]
  have hsecondSquare (y : U) : delta (c (f y)) (L (C.displacement y)) ∈ second := by
    rw [← C.sixteen_bits_square_eq_delta e c he y (hsquare y), ← hsecond]
    exact Submodule.mem_map.mpr ⟨_, ⟨⟨y ^ 2, hKB (hsquare y)⟩, rfl⟩, rfl⟩

  let : IsMulCommutative C.blockPerm.range :=
    IsMulCommutative.of_comm fun a b =>
      (Commute.of_orderOf_dvd_two (fun g => orderOf_dvd_iff_pow_eq_one.mpr (htopSq g)) a b).eq
  have hmixed (y : U) (hy : y ∈ N) :
      delta (c (f y)) (L (C.displacement u)) + delta (c (f u)) (L (C.displacement y)) ∈ third := by
    have hKNcomm : ⁅u, y⁆ ∈ C.blockKernel := by
      rw [← hker, MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm' _ _
    have hNcomm : ⁅u, y⁆ ∈ relativeBurnsideDenominator N :=
      commutator_le_relativeBurnsideDenominator ⊤ N
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top u) hy)
    have hDcomm : ⁅u, y⁆ ∈ D := by
      change ⁅u, y⁆ ∈ relativeBurnsideDenominator B
      rw [hdenom]
      exact ⟨hNcomm, hKB hKNcomm⟩
    rw [← hthird]
    exact C.sixteen_mixed_delta_mem_of_commutator_mem e c he D hDK u y hDcomm
  have hdelta := square_mem_third_of_mixed _ _ _ ht0 hp0 hq0 htp htq hpq htpq _ _ _
    (hsecondSquare u) (hsecondSquare v) (hsecondSquare w) (hmixed v hv) (hmixed w hw)
  rw [← hthird, ← C.sixteen_bits_square_eq_delta e c he u (hsquare u)] at hdelta
  obtain ⟨z, hz, hdu⟩ := Submodule.mem_map.mp hdelta
  change ∃ d : D, C.displacement (d : U) = z at hz
  obtain ⟨d, rfl⟩ := hz
  have heq : (⟨(d : U), hDK d.property⟩ : C.blockKernel) = ⟨u ^ 2, hsquare u⟩ :=
    C.displacementVector_injective (congrArg Multiplicative.ofAdd (L.injective hdu))
  have hd : (d : U) = u ^ 2 := congrArg Subtype.val heq
  have hDsq : u ^ 2 ∈ D := hd ▸ d.property
  have hNsq := relativeBurnsideDenominator_mono (inf_le_left : B ≤ N) hDsq
  have h := normalGen_succ_le_rank_of_index_two hU N hindex hu hNsq
  omega

private theorem card_center_quotient_le_two_pow_eight_of_elementary_sixteen_numbered
    (C : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive C.blockPerm.range (Fin 16)]
    (hU : IsPGroup 2 U) (hsq : ∀ u : U, C.blockPerm u ^ 2 = 1)
    (hK : Nat.card C.blockKernel ≤ 2 ^ 11) (N : Subgroup U) [N.Normal]
    (hnonab : ¬ ∀ a b : U ⧸ N, a * b = b * a) : Nat.card (Subgroup.center (U ⧸ N)) ≤ 2 ^ 8 := by
  let f := C.blockPerm.rangeRestrict
  let q := QuotientGroup.mk' N
  let Z := Subgroup.center (U ⧸ N)
  let T := Z.comap q
  let B := C.blockKernel ⊓ T
  let P := T.map f
  let : B.Normal := by
    dsimp [B, T, Z]
    infer_instance
  have hker : f.ker = C.blockKernel := MonoidHom.ker_rangeRestrict C.blockPerm
  have hqker : q.ker = N := QuotientGroup.ker_mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hD : relativeBurnsideDenominator B ≤ N := by
    apply Subgroup.normalClosure_le_normal
    rintro _ (⟨⟨g, b⟩, rfl⟩ | ⟨b, rfl⟩)
    · have hcomm : q ⁅g, (b : U)⁆ = 1 := by
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact Subgroup.mem_center_iff.mp b.property.2 (q g)
      exact hqker ▸ MonoidHom.mem_ker.mpr hcomm
    · change (b : U) ^ 2 ∈ N
      rw [C.pow_eq_one_of_mem_blockKernel b.property.1]
      exact N.one_mem
  have hTZ : T.map q = Z := Subgroup.map_comap_eq_self_of_surjective hq Z
  have hZT : Nat.card Z = N.relIndex T := by
    have h := Subgroup.relIndex_ker T q
    rw [hqker, hTZ] at h
    exact h.symm
  have hBT : B.relIndex T = Nat.card P := by
    change (C.blockKernel ⊓ T).relIndex T = Nat.card (T.map f)
    rw [Subgroup.inf_relIndex_right, ← hker]
    exact Subgroup.relIndex_ker T f

  have hbound : Nat.card Z ≤ 2 ^ normalGenerationNumber B * Nat.card P := calc
    Nat.card Z = N.relIndex T := hZT
    _ ≤ (relativeBurnsideDenominator B).relIndex T :=
      Subgroup.relIndex_le_of_le_left hD Subgroup.index_ne_zero_of_finite
    _ = (relativeBurnsideDenominator B).relIndex B * B.relIndex T :=
      (Subgroup.relIndex_mul_relIndex (relativeBurnsideDenominator B) B T
        (relativeBurnsideDenominator_le B) inf_le_right).symm
    _ = 2 ^ normalGenerationNumber B * Nat.card P :=
      congrArg₂ (· * ·) (relativeBurnside_relIndex_eq_pow_normalGen hU B) hBT
  have hsize : Nat.card C.blockPerm.range = 16 :=
    (C.card_top_range_of_elementary 0 hsq).trans (Nat.card_fin 16)
  have hPmul := P.index_mul_card
  rw [hsize] at hPmul
  have hhead : normalGenerationNumber B ≤ 6 :=
    C.normalGen_le_choose_half_of_le_ker hU 4 (Nat.card_fin 16) B inf_le_left
  by_cases hB : normalGenerationNumber B = 6
  · have hBcard : Nat.card B = 2 ^ 11 :=
      C.elementary_normal_kernel_card_eq_2048_of_head_six (Nat.card_fin 16) hU hsq B
        inf_le_left hB
    have hBK : B = C.blockKernel :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (hK.trans_eq hBcard.symm)
    have hKT : C.blockKernel ≤ T := hBK ▸ (inf_le_right : B ≤ T)
    have hPidx : 4 ≤ P.index := by
      change 4 ≤ (T.map f).index
      rw [T.index_map_eq C.blockPerm.rangeRestrict_surjective (hker.symm ▸ hKT)]
      change 4 ≤ (Z.comap q).index
      rw [Z.index_comap_of_surjective hq]
      exact four_le_index_center_of_not_isMulCommutative
        (fun h => hnonab fun a b => mul_comm' a b)
    have hPcard : Nat.card P ≤ 4 := by
      have h : 4 * Nat.card P ≤ 16 := calc
        _ ≤ P.index * Nat.card P := Nat.mul_le_mul_right (Nat.card P) hPidx
        _ = 16 := hPmul
      exact Nat.le_of_mul_le_mul_left (c := 4) h (by decide)
    rw [hB] at hbound
    exact hbound.trans (Nat.mul_le_mul_left (2 ^ 6) hPcard)
  · have hP : P ≠ ⊤ := by
      intro hP
      have hsup : T ⊔ C.blockKernel = ⊤ := by
        rw [← hker, ← Subgroup.comap_map_eq, show T.map f = ⊤ from hP, Subgroup.comap_top]

      let A := C.blockKernel.map q
      have hZA : Z ⊔ A = ⊤ := by
        have h := congrArg (Subgroup.map q) hsup
        rw [Subgroup.map_sup, Subgroup.map_top_of_surjective q hq, hTZ] at h
        exact h
      have hA : A ≤ Subgroup.centralizer (A : Set (U ⧸ N)) :=
        Subgroup.le_centralizer_iff_isMulCommutative.mpr inferInstance
      have hcentralizer : Subgroup.centralizer (A : Set (U ⧸ N)) = ⊤ :=
        top_unique (hZA ▸ sup_le (Subgroup.center_le_centralizer _) hA)
      have hAZ : A ≤ Z := Subgroup.centralizer_eq_top_iff_subset.mp hcentralizer
      have hZtop : Z = ⊤ := (sup_eq_left.mpr hAZ).symm.trans hZA
      exact hnonab fun a b =>
        Subgroup.mem_center_iff.mp (show b ∈ Z from hZtop ▸ Subgroup.mem_top b) a
    have hPidx : 2 ≤ P.index := P.one_lt_index_of_ne_top hP
    have hPcard : Nat.card P ≤ 8 := by
      have h : 2 * Nat.card P ≤ 16 := calc
        _ ≤ P.index * Nat.card P := Nat.mul_le_mul_right (Nat.card P) hPidx
        _ = 16 := hPmul
      exact Nat.le_of_mul_le_mul_left (c := 2) h (by decide)
    have hhead' : normalGenerationNumber B ≤ 5 :=
      Nat.le_of_lt_succ (lt_of_le_of_ne hhead hB)
    have hpow : 2 ^ normalGenerationNumber B ≤ 2 ^ 5 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hhead'
    have hproduct : 2 ^ normalGenerationNumber B * Nat.card P ≤ (2 ^ 5) * 8 :=
      Nat.mul_le_mul hpow hPcard
    exact hbound.trans hproduct

end NumberedProofs

section

variable {X I : Type*} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (C : CyclicBlockCoordinates U 2 I) [IsPretransitive C.blockPerm.range I]

theorem normalGenerationNumber_saturation_of_elementary_sixteen
    (hU : IsPGroup 2 U) (hI : Nat.card I = 16) (hsq : ∀ u : U, C.blockPerm u ^ 2 = 1)
    (hrank : Group.rank U ≤ 9) (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤)
    (hN : 9 ≤ normalGenerationNumber N) :
    let P := N.map C.blockPerm.rangeRestrict
    let B := N ⊓ C.blockKernel
    P ≠ ⊤ ∧ normalGenerationNumber P = 3 ∧ Nat.card P = 8 ∧ P.index = 2 ∧
      normalGenerationNumber B = 6 ∧
      relativeBurnsideDenominator B = relativeBurnsideDenominator N ⊓ B ∧
      ⁅C.blockKernel, N⁆ ≤ relativeBurnsideDenominator B := by
  obtain ⟨V, D, e, b, htrans, hsq', hK, hπ⟩ := C.exists_numbered_blockCoordinates hI hsq
  let : IsPretransitive D.blockPerm.range (Fin 16) := htrans
  let N' := N.map e.toMonoidHom
  let : N'.Normal := Subgroup.Normal.map inferInstance _ e.surjective
  have hproper' : N' ≠ ⊤ := by
    change e.mapSubgroup N ≠ ⊤
    rw [← e.mapSubgroup.map_top, e.mapSubgroup.injective.ne_iff]
    exact hproper
  rw [Group.rank_congr e] at hrank
  rw [← normalGenerationNumber_map_equiv e N] at hN
  obtain ⟨hP, hPgen, hPcard, hPidx, hBgen, hdenom, hcomm⟩ :=
    D.normalGenerationNumber_saturation_of_elementary_sixteen_numbered
      (hU.of_equiv e) (Nat.card_fin 16) hsq' hrank N' hproper' hN
  intro P B
  have hcomp : b.toMonoidHom.comp C.blockPerm.rangeRestrict =
      D.blockPerm.rangeRestrict.comp e.toMonoidHom := MonoidHom.ext hπ
  have hPmap : P.map b.toMonoidHom = N'.map D.blockPerm.rangeRestrict := by
    change (N.map C.blockPerm.rangeRestrict).map b.toMonoidHom =
      (N.map e.toMonoidHom).map D.blockPerm.rangeRestrict
    rw [Subgroup.map_map, Subgroup.map_map, hcomp]
  have hBmap : B.map e.toMonoidHom = N' ⊓ D.blockKernel := by
    change (N ⊓ C.blockKernel).map e.toMonoidHom = _
    rw [Subgroup.map_inf _ _ _ e.injective, hK]
  have hPgen' : normalGenerationNumber P = 3 :=
    (normalGenerationNumber_map_equiv b P).symm.trans
      ((congrArg normalGenerationNumber hPmap).trans hPgen)
  rw [← hPmap, Subgroup.card_map_of_injective (f := b.toMonoidHom) b.injective] at hPcard
  rw [← hPmap, Subgroup.index_map_of_bijective (f := b.toMonoidHom) b.bijective P] at hPidx
  have hBgen' : normalGenerationNumber B = 6 :=
    (normalGenerationNumber_map_equiv e B).symm.trans
      ((congrArg normalGenerationNumber hBmap).trans hBgen)
  refine ⟨?_, hPgen', hPcard, hPidx, hBgen', ?_, ?_⟩
  · intro heq
    exact hP (by rw [← hPmap, heq, Subgroup.map_top_of_surjective _ b.surjective])
  · apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
    rw [map_relativeBurnsideDenominator_of_surjective _ e.surjective, hBmap,
      Subgroup.map_inf _ _ _ e.injective, map_relativeBurnsideDenominator_of_surjective _
        e.surjective, hBmap]
    exact hdenom
  · apply (e.mapSubgroup.le_iff_le).mp
    change (⁅C.blockKernel, N⁆).map e.toMonoidHom ≤
      (relativeBurnsideDenominator B).map e.toMonoidHom
    rw [Subgroup.map_commutator, hK, map_relativeBurnsideDenominator_of_surjective _
      e.surjective, hBmap]
    exact hcomm

theorem ten_le_rank_of_nine_le_normalGenerationNumber_of_elementary_sixteen
    (hU : IsPGroup 2 U) (hI : Nat.card I = 16) (hsq : ∀ u : U, C.blockPerm u ^ 2 = 1)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hN : 9 ≤ normalGenerationNumber N) :
    10 ≤ Group.rank U := by
  obtain ⟨V, D, e, _, htrans, hsq', _, _⟩ := C.exists_numbered_blockCoordinates hI hsq
  let : IsPretransitive D.blockPerm.range (Fin 16) := htrans
  let N' := N.map e.toMonoidHom
  let : N'.Normal := Subgroup.Normal.map inferInstance _ e.surjective
  have hproper' : N' ≠ ⊤ := by
    change e.mapSubgroup N ≠ ⊤
    rw [← e.mapSubgroup.map_top, e.mapSubgroup.injective.ne_iff]
    exact hproper
  rw [Group.rank_congr e]
  rw [← normalGenerationNumber_map_equiv e N] at hN
  exact D.ten_le_rank_of_nine_le_normalGenerationNumber_of_elementary_sixteen_numbered
    (hU.of_equiv e) (Nat.card_fin 16) hsq' N' hproper' hN

theorem card_center_quotient_le_two_pow_eight_of_elementary_sixteen
    (C : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive C.blockPerm.range (Fin 16)]
    (hU : IsPGroup 2 U) (hsq : ∀ u : U, C.blockPerm u ^ 2 = 1)
    (hK : Nat.card C.blockKernel ≤ 2 ^ 11) (N : Subgroup U) [N.Normal]
    (hnonab : ¬ ∀ a b : U ⧸ N, a * b = b * a) : Nat.card (Subgroup.center (U ⧸ N)) ≤ 2 ^ 8 := by
  obtain ⟨V, D, e, _, htrans, hsq', hmap, _⟩ :=
    C.exists_numbered_blockCoordinates (Nat.card_fin 16) hsq
  let : IsPretransitive D.blockPerm.range (Fin 16) := htrans
  let N' := N.map e.toMonoidHom
  let : N'.Normal := Subgroup.Normal.map inferInstance _ e.surjective
  let q : U ⧸ N ≃* V ⧸ N' := QuotientGroup.congr N N' e rfl
  have hnonab' : ¬ ∀ a b : V ⧸ N', a * b = b * a := by
    intro h
    let : IsMulCommutative (V ⧸ N') := IsMulCommutative.of_comm h
    exact hnonab (isMulCommutative_iff.mp q.symm.surjective.isMulCommutative)
  rw [← Subgroup.card_map_of_injective (K := C.blockKernel) (f := e.toMonoidHom) e.injective,
    hmap] at hK
  rw [Nat.card_congr (Subgroup.centerCongr q).toEquiv]
  exact D.card_center_quotient_le_two_pow_eight_of_elementary_sixteen_numbered
    (hU.of_equiv e) hsq' hK N' hnonab'

end

end Erdos1162.CyclicBlockCoordinates
end M435
