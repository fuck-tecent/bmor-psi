import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P15
import Conjectures.Erdos.P1162.P17
import Conjectures.Erdos.P1162.P22
import Conjectures.Erdos.P1162.P24
import Conjectures.Erdos.P1162.P26
import Conjectures.Erdos.P1162.P29
import Conjectures.Erdos.P1162.P30
import Conjectures.Erdos.P1162.P31
import Conjectures.Erdos.P1162.P32
import Conjectures.Erdos.P1162.P33
import Conjectures.Erdos.P1162.P36
import Conjectures.Erdos.P1162.P39
import Conjectures.Erdos.P1162.P40
import Conjectures.Erdos.P1162.P41
import Conjectures.Erdos.P1162.P42
import Conjectures.Erdos.P1162.P43
import Conjectures.Erdos.P1162.P44
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M441
namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock BinaryPermutationGeneration

set_option maxRecDepth 12000 in
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def extraProducts (i j : Fin 15) : List (BitVec 8 × BitVec 8) :=
  if i = 9 ∧ j = 13 then [(15,85),(51,85)]
  else if i = 13 ∧ j = 14 then [(15,17)]
  else []

set_option maxRecDepth 12000 in
private def displacementWords (i j : Fin 15) : List (BitVec 8) :=
  augmentationBasis j ++ (extraProducts i j).map (fun ab => ab.1 &&& ab.2)

set_option maxRecDepth 12000 in
private def p441_compatible (i j : Fin 15) : Bool :=
  (moduleBasis 5).all fun a => (moduleBasis i).all fun b => inMask (moduleMask j) (a &&& b)

set_option maxRecDepth 12000 in
private theorem extraProducts_check : ∀ i j : Fin 15,
    (extraProducts i j).all (fun ab => inMask (moduleMask 5) ab.1 &&
      inMask (moduleMask i) ab.2) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem displacementWords_nodup (i j : Fin 15) :
    (codedSpan (displacementWords i j)).Nodup := by
  by_cases h₁ : i = 9 ∧ j = 13
  · obtain ⟨rfl,rfl⟩ := h₁
    decide +kernel
  by_cases h₂ : i = 13 ∧ j = 14
  · obtain ⟨rfl,rfl⟩ := h₂
    decide +kernel
  simpa only [displacementWords, extraProducts, h₁, h₂, ite_false, List.map_nil, List.append_nil]
    using (catalogue_check j).2.1

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
private theorem large_head_three_check : ∀ i j : Fin 15,
    12 ≤ (moduleBasis i).length + (moduleBasis j).length →
    p441_compatible i j = true →
    3 + (augmentationBasis i).length + (displacementWords i j).length ≤
      (moduleBasis i).length + (moduleBasis j).length →
    i = 9 ∧ j = 14 := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem displacementWords_le
    (D : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (i j : Fin 15)
    (hAug : submoduleOfCodes (augmentationBasis j) ≤ D)
    (hprod : ∀ a ∈ submoduleOfCodes (moduleBasis 5),
      ∀ b ∈ submoduleOfCodes (moduleBasis i), a*b ∈ D) :
    submoduleOfCodes (displacementWords i j) ≤ D := by
  rintro v ⟨a,ha,rfl⟩
  apply codedSpan_mem D _ ?_ a ha
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact hAug ((mem_submoduleOfCodes _ _).mpr (basis_mem_codedSpan hb))
  · obtain ⟨⟨x,y⟩,hxy,rfl⟩ := List.mem_map.mp hb
    have hxy' := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (extraProducts_check i j) (x,y) hxy)
    rw [vector_and]
    exact hprod _ ((mem_submoduleOfCodes _ _).mpr ((inMask_span _ _).mp hxy'.1))
      _ ((mem_submoduleOfCodes _ _).mpr ((inMask_span _ _).mp hxy'.2))

set_option maxRecDepth 12000 in
theorem k14_large_head_three_layers (S L D : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hS : Stable finBlock S) (hL : Stable finBlock L)
    (hD : binaryAugmentation finBlock L ≤ D)
    (hproducts : ∀ a ∈ submoduleOfCodes (moduleBasis 5), ∀ b ∈ S, a*b ∈ L ∧ a*b ∈ D)
    (hlarge : 12 ≤ Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L)
    (hhead : 3 + Module.finrank (ZMod 2) (binaryAugmentation finBlock S) +
      Module.finrank (ZMod 2) D ≤ Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L) :
    S = submoduleOfCodes (moduleBasis 9) ∧ L = ⊤ := by
  obtain ⟨i,hi⟩ := exists_moduleMask S hS
  obtain ⟨j,hj⟩ := exists_moduleMask L hL
  have hSi := catalogue_eq S i hi
  have hLj := catalogue_eq L j hj
  have hAS := augmentation_eq_submoduleOfCodes S i hi
  have hAL := augmentation_eq_submoduleOfCodes L j hj
  have hcomp : p441_compatible i j = true := by
    apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro b hb
    have Ha := (mem_submoduleOfCodes (moduleBasis 5) a).mpr (basis_mem_codedSpan ha)
    have Hb : vector b ∈ S := hSi.symm ▸
      (mem_submoduleOfCodes (moduleBasis i) b).mpr (basis_mem_codedSpan hb)
    exact (hj _).mp (vector_and a b ▸ (hproducts _ Ha _ Hb).1)
  have hDle : submoduleOfCodes (displacementWords i j) ≤ D :=
    displacementWords_le D i j (hAL ▸ hD)
      (fun a ha b hb => (hproducts a ha b (hSi.symm ▸ hb)).2)
  have hDimD := Submodule.finrank_mono hDle
  rw [rank_submoduleOfCodes _ (displacementWords_nodup i j)] at hDimD
  have hDimS : Module.finrank (ZMod 2) S = (moduleBasis i).length := by
    rw [hSi, rank_submoduleOfCodes _ (catalogue_check i).1]
  have hDimL : Module.finrank (ZMod 2) L = (moduleBasis j).length := by
    rw [hLj, rank_submoduleOfCodes _ (catalogue_check j).1]
  have hDimAS : Module.finrank (ZMod 2) (binaryAugmentation finBlock S) =
      (augmentationBasis i).length := by
    rw [hAS, rank_submoduleOfCodes _ (catalogue_check i).2.1]
  rw [hDimS,hDimL] at hlarge
  rw [hDimS,hDimL,hDimAS] at hhead
  obtain ⟨rfl,rfl⟩ := large_head_three_check i j hlarge hcomp (by omega)
  refine ⟨hSi, Submodule.eq_top_of_finrank_eq ?_⟩
  rw [hDimL]
  simp [moduleBasis]

set_option maxRecDepth 12000 in
private theorem three_dimensional_row : ∀ i : Fin 15, (moduleBasis i).length = 3 → i = 5 := by
  decide +kernel

set_option maxRecDepth 12000 in
theorem eq_k14_of_stable_card_eight (K : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hK : Stable finBlock K) (hCard : Nat.card K = 8) :
    K = submoduleOfCodes (moduleBasis 5) := by
  obtain ⟨i,hi⟩ := exists_moduleMask K hK
  rw [catalogue_eq K i hi]
  have hd := rank_submoduleOfCodes (moduleBasis i) (catalogue_check i).1
  have hc := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)
  rw [hCard,Nat.card_zmod,catalogue_eq K i hi,hd] at hc
  have hei : (moduleBasis i).length = 3 :=
    (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) hc.symm
  rw [three_dimensional_row i hei]

set_option maxRecDepth 12000 in
theorem finrank_le_augmentation_add_two (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hM : Stable finBlock M) :
    Module.finrank (ZMod 2) M ≤ Module.finrank (ZMod 2) (binaryAugmentation finBlock M) + 2 := by
  obtain ⟨i,hi⟩ := exists_moduleMask M hM
  obtain ⟨hMnd,hAnd,hcard⟩ := catalogue_check i
  rw [augmentation_eq_submoduleOfCodes M i hi, catalogue_eq M i hi,
    rank_submoduleOfCodes _ hMnd, rank_submoduleOfCodes _ hAnd]
  exact hcard

end Erdos1162.ExtraspecialBinaryModule

namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryPermutationGeneration ExtraspecialBlock ExtraspecialBinaryModule

set_option maxRecDepth 12000 in
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))

set_option maxRecDepth 12000 in
theorem normalGen_le_four_of_inner_extraspecial
    (hU : IsPGroup 2 U) (hTop : E.blockPerm.range = finBlock)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) : normalGenerationNumber B ≤ 4 := by
  let W := F.normalSpace B hB
  let S := E.pairSumLayer W
  let L := E.pairConstantLayer W
  let D := E.pairConstantLayer (binaryAugmentation F.blockPerm.range W)
  have hW := F.normalSpace_stable B hB
  have hS : Stable finBlock S := by rw [← hTop]; exact E.pairSumLayer_stable hW
  have hL : Stable finBlock L := by rw [← hTop]; exact E.pairConstantLayer_stable hW
  have hs := finrank_le_augmentation_add_two S hS
  have hl := finrank_le_augmentation_add_two L hL
  rw [← hTop] at hs hl
  have hp : Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range L) ≤
      Module.finrank (ZMod 2) D :=
    Submodule.finrank_mono (E.augmentation_pairConstantLayer_le W)
  have hEq := F.normalGen_add_pair_augmentation_finrank E hU B hB
  change normalGenerationNumber B + Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range S) +
    Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L at hEq
  omega

set_option maxRecDepth 12000 in
theorem inner_extraspecial_k14_head_three_layers
    (hU : IsPGroup 2 U) (hTop : E.blockPerm.range = finBlock) (hCard : Nat.card E.blockKernel = 8)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) (hhead : 3 ≤ normalGenerationNumber B) :
    let W := F.normalSpace B hB
    Module.finrank (ZMod 2) W ≤ 11 ∨
      E.pairSumLayer W = submoduleOfCodes (moduleBasis 9) ∧
      E.pairConstantLayer W = ⊤ ∧ Module.finrank (ZMod 2) W = 13 := by
  let W := F.normalSpace B hB
  let S := E.pairSumLayer W
  let L := E.pairConstantLayer W
  let D := E.pairConstantLayer (binaryAugmentation F.blockPerm.range W)
  change Module.finrank (ZMod 2) W ≤ 11 ∨
    S = submoduleOfCodes (moduleBasis 9) ∧ L = ⊤ ∧ Module.finrank (ZMod 2) W = 13
  by_cases hsmall : Module.finrank (ZMod 2) W ≤ 11
  · exact Or.inl hsmall
  have hW := F.normalSpace_stable B hB
  have hS : Stable finBlock S := by rw [← hTop]; exact E.pairSumLayer_stable hW
  have hL : Stable finBlock L := by rw [← hTop]; exact E.pairConstantLayer_stable hW
  have hK : E.normalSpace E.blockKernel le_rfl = submoduleOfCodes (moduleBasis 5) :=
    eq_k14_of_stable_card_eight _ (hTop ▸ E.normalSpace_stable E.blockKernel le_rfl)
      ((E.card_normalSpace_eq E.blockKernel le_rfl).trans hCard)
  have hAug : binaryAugmentation finBlock L ≤ D := by
    rw [← hTop]
    exact E.augmentation_pairConstantLayer_le W
  have hp (a : Fin 8 → ZMod 2) (ha : a ∈ submoduleOfCodes (moduleBasis 5))
      (b : Fin 8 → ZMod 2) (hb : b ∈ S) : a*b ∈ L ∧ a*b ∈ D :=
    ⟨E.pair_product_mem_constant_layer W hW (hK.symm ▸ ha) hb,
      E.pair_product_mem_constant_augmentation W (hK.symm ▸ ha) hb⟩
  have hEq := F.normalGen_add_pair_augmentation_finrank E hU B hB
  change normalGenerationNumber B + Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range S) +
    Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L at hEq
  rw [hTop] at hEq
  have hdW : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L :=
    E.finrank_eq_pairSumLayer_add_pairConstantLayer W
  obtain ⟨hSum,hLow⟩ := k14_large_head_three_layers S L D hS hL hAug hp (by omega) (by omega)
  refine Or.inr ⟨hSum,hLow,?_⟩
  rw [hdW,hSum,hLow,finrank_top, Module.finrank_pi, Fintype.card_fin,
    rank_submoduleOfCodes _ (catalogue_check 9).1]
  decide +kernel

end Erdos1162.CyclicBlockCoordinates
end M441

noncomputable section M446
open scoped BigOperators

namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction BinaryPermutationGeneration

local instance : Fintype (BitVec 3) :=
  Fintype.ofEquiv (Fin (2 ^ 3)) BitVec.equivFin.toEquiv.symm

def evenSpace (I : Type*) [Fintype I] : Submodule (ZMod 2) (I → ZMod 2) :=
  (∑ i : I, (LinearMap.proj i : (I → ZMod 2) →ₗ[ZMod 2] ZMod 2)).ker

@[simp] theorem mem_evenSpace {I : Type*} [Fintype I] (v : I → ZMod 2) :
    v ∈ evenSpace I ↔ ∑ i, v i = 0 := by
  simp [evenSpace,LinearMap.sum_apply]

private theorem card_even_eight : Nat.card (evenSpace (Fin 8)) = 128 := by
  let f : (Fin 8 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ∑ i, LinearMap.proj i
  have hs : Function.Surjective f := by
    intro a
    refine ⟨Pi.single 0 a,?_⟩
    simp [f,LinearMap.sum_apply]
  have hdim := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,
    Module.finrank_pi,Fintype.card_fin] at hdim
  change Nat.card f.ker = 128
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,
    show Module.finrank (ZMod 2) f.ker = 7 by omega]
  decide +kernel

variable {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

theorem pairSum_surjective : Function.Surjective E.pairSum := by
  intro v
  let w : I → ZMod 2 := fun i => if (E.coordinateEquiv.symm i).2 = 0 then v (E.coordinateEquiv.symm i).1 else 0
  refine ⟨w,?_⟩
  funext i
  change w (E.coordinateEquiv (i,0)) + w (E.coordinateEquiv (i,1)) = v i
  simp [w]

theorem pairSum_pairConstant_eq_zero (v : Fin 8 → ZMod 2) :
    E.pairSum (E.pairConstant v) = 0 := by
  rw [← LinearMap.mem_ker,E.pairSum_ker_eq_range_pairConstant]
  exact ⟨v,rfl⟩

theorem sum_pairSum [Fintype I] (v : I → ZMod 2) : ∑ j, E.pairSum v j = ∑ i, v i := by
  calc
    _ = ∑ i : Fin 8 × ZMod 2, v (E.coordinateEquiv i) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      change E.pairSum v j = ∑ a : Fin 2, v (E.coordinateEquiv (j,a))
      rw [Fin.sum_univ_two]
      rfl
    _ = _ := Fintype.sum_equiv E.coordinateEquiv _ _ (fun _ => rfl)

theorem pairSum_shift_regular (t : T) (v : I → ZMod 2) :
    E.pairSum (shift t v) = shift (E.blockPerm.rangeRestrict t) (E.pairSum v) := by
  funext i
  change v ((t⁻¹ : T).val (E.coordinateEquiv (i,0))) + v ((t⁻¹ : T).val (E.coordinateEquiv (i,1))) =
    v (E.coordinateEquiv ((E.blockPerm t)⁻¹ i,0)) + v (E.coordinateEquiv ((E.blockPerm t)⁻¹ i,1))
  rw [E.apply_coordinateEquiv,E.apply_coordinateEquiv,map_inv]
  rcases (show ∀ a : ZMod 2,a = 0 ∨ a = 1 by decide +kernel) (E.displacement t⁻¹ i) with h | h
  · rw [h,zero_add,add_zero]
  · rw [h,zero_add,show (1 : ZMod 2)+1 = 0 by decide +kernel,add_comm]

theorem card_pairSum_preimage [Finite I] (A : Submodule (ZMod 2) (Fin 8 → ZMod 2)) :
    Nat.card (A.comap E.pairSum) = Nat.card A * 256 := by
  let M := A.comap E.pairSum
  have hS : E.pairSumLayer M = A := Submodule.map_comap_eq_of_surjective E.pairSum_surjective A
  have hL : E.pairConstantLayer M = ⊤ := by
    apply top_unique
    intro v _
    change E.pairSum (E.pairConstant v) ∈ A
    rw [E.pairSum_pairConstant_eq_zero]
    exact A.zero_mem
  have h := E.finrank_eq_pairSumLayer_add_pairConstantLayer M
  rw [hS,hL,finrank_top,Module.finrank_pi,Fintype.card_fin] at h
  let : Fintype I := Fintype.ofFinite I
  change Nat.card M = _
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := M),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := A),Nat.card_zmod,h,pow_add]
  rfl

private theorem card_pairConstantLayer_le [Finite I] (M : Submodule (ZMod 2) (I → ZMod 2)) :
    Nat.card (E.pairConstantLayer M) ≤ Nat.card M := by
  let : Fintype I := Fintype.ofFinite I
  let f (v : E.pairConstantLayer M) : M := ⟨E.pairConstant v.val,v.property⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h =>
    Subtype.ext (E.pairConstant_injective (congrArg Subtype.val h)))

theorem regular45_tiny_le_pairSum_ker [Finite I] [IsPretransitive E.blockPerm.range (Fin 8)]
    (hInner : E.normalSpace E.blockKernel le_rfl = evenSpace (Fin 8))
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable T M) (hcard : Nat.card M ≤ 8) :
    M ≤ E.pairSum.ker := by
  let A := E.pairConstantLayer M
  have hA : Nat.card A ≤ 8 := (E.card_pairConstantLayer_le M).trans hcard
  have hprod {k s : Fin 8 → ZMod 2} (hk : k ∈ evenSpace (Fin 8))
      (hs : s ∈ E.pairSumLayer M) : (fun i => k i * s i) ∈ A :=
    E.pair_product_mem_constant_layer M hM (hInner.symm ▸ hk) hs
  intro v hv
  rw [LinearMap.mem_ker]
  by_contra hnon
  let s := E.pairSum v
  have hs : s ∈ E.pairSumLayer M := Submodule.mem_map_of_mem hv
  by_cases hone : s = 1
  · have hle : evenSpace (Fin 8) ≤ A := by
      intro k hk
      simpa only [hone,Pi.one_apply,mul_one] using hprod hk hs
    have hc := Nat.card_le_card_of_injective _ (Submodule.inclusion_injective hle)
    rw [card_even_eight] at hc
    omega
  · have hex (w : Fin 8 → ZMod 2) (a : ZMod 2) (h : w ≠ fun _ => a) :
        ∃ i, w i ≠ a := by
      by_contra! h'
      exact h (funext h')
    obtain ⟨i,hi⟩ := hex s 0 hnon
    obtain ⟨j,hj⟩ := hex s 1 hone
    have hbinary : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide +kernel
    have hi' := (hbinary (s i)).resolve_left hi
    have hj' := (hbinary (s j)).resolve_right hj
    have hij : i ≠ j := fun he => zero_ne_one (hj'.symm.trans (he ▸ hi'))
    have hpair : Pi.single i 1 + Pi.single j 1 ∈ evenSpace (Fin 8) := by
      rw [mem_evenSpace]
      simp [Finset.sum_add_distrib,CharTwo.add_self_eq_zero]
    have hsingle : Pi.single i 1 ∈ A := by
      convert hprod hpair hs using 1
      funext q
      by_cases hqi : q = i
      · subst q
        simp [hij,hi']
      · by_cases hqj : q = j
        · subst q
          simp [hij.symm,hj']
        · simp [hqi,hqj]
    have hall (q : Fin 8) : Pi.single q 1 ∈ A := by
      obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq E.blockPerm.range i q
      have hg := E.pairConstantLayer_stable hM g (Pi.single i (1 : ZMod 2)) hsingle
      convert hg using 1
      funext j
      simp only [shift_apply,Pi.single_apply]
      simp only [show j = g • i ↔ g⁻¹ • j = i from ⟨fun h => by rw [h,inv_smul_smul],
        fun h => by rw [← h,smul_inv_smul]⟩]
    have hfull : A = ⊤ := by
      apply top_unique
      intro w _
      rw [← LinearMap.sum_single_apply (φ := fun _ : Fin 8 => ZMod 2) w]
      apply A.sum_mem
      intro q _
      rw [← mul_one (w q), ← smul_eq_mul, Pi.single_smul]
      exact A.smul_mem _ (hall q)
    rw [hfull,Nat.card_congr (Submodule.topEquiv (R := ZMod 2)
      (M := Fin 8 → ZMod 2)).toEquiv,Nat.card_fun,Nat.card_zmod,Nat.card_fin] at hA
    norm_num at hA

private def intervalWord (i : Fin 47) : BitVec 8 :=
  (![255,15,15,15,15,15,15,15,51,15,15,15,15,6,5,3] : Fin 16 → BitVec 8) (Fin.ofNat 16 i.val)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem intervalWord_check : ∀ i : Fin 47,
    (ElementaryEightModule.maskFinset (ElementaryEightModule.regularRows i).mask).card ≤ 8 →
    (∀ w : Fin 256, ElementaryEightModule.maskHas (ElementaryEightModule.regularRows i).mask
      (BitVec.ofFin w) → ∑ j : Fin 8, ElementaryEightModule.decode (BitVec.ofFin w) (BitVec.ofFin j) = 0) ∧
    (∑ j : Fin 8, ElementaryEightModule.decode (intervalWord i) (BitVec.ofFin j)) = 0 ∧
    ¬ ElementaryEightModule.maskHas (ElementaryEightModule.regularRows i).mask (intervalWord i) ∧
    ∀ g : Fin 8, ElementaryEightModule.maskHas (ElementaryEightModule.regularRows i).mask
      (ElementaryEightModule.displacement (BitVec.ofFin g) (intervalWord i)) := by
  decide +kernel

theorem regular45_tiny_even_interval (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3)
    (hc : Function.Surjective c) (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (A : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (hA : Stable E.blockPerm.range A)
    (hcard : Nat.card A ≤ 8) :
    A ≤ evenSpace (Fin 8) ∧ ∃ s ∈ evenSpace (Fin 8), s ∉ A ∧
      ∀ g : E.blockPerm.range, shift g s + s ∈ A := by
  let L := elementaryEightLabelMap e
  let A' := A.map L.toLinearMap
  have hA' := elementaryEightLabelMap_stable e c hc he hA
  obtain ⟨i,hi⟩ := ElementaryEightModule.regular_submodule_row A' hA'
  have hsize : (ElementaryEightModule.maskFinset (ElementaryEightModule.regularRows i).mask).card ≤ 8 :=
    (ElementaryEightModule.card_mask_matches hi).trans_le
      ((Nat.card_congr (L.submoduleMap A).toEquiv).symm.trans_le hcard)
  obtain ⟨hpar,hparS,houtside,hshift⟩ := intervalWord_check i hsize
  let s := L.symm (ElementaryEightModule.decode (intervalWord i))
  have hsum (w : Fin 8 → ZMod 2) : ∑ j : Fin 8, L w (BitVec.ofFin j) = ∑ j, w j :=
    Fintype.sum_equiv (BitVec.equivFin.toEquiv.symm.trans e.symm) _ _ (fun _ => rfl)
  have hmem (w : Fin 8 → ZMod 2) : L w ∈ A' ↔ w ∈ A := by
    constructor
    · rintro ⟨v,hv,h⟩
      exact L.injective h ▸ hv
    · exact fun h => Submodule.mem_map_of_mem h
  refine ⟨?_, s, ?_, ?_, ?_⟩
  · intro w hw
    rw [mem_evenSpace,← hsum w]
    let word := ElementaryEightModule.encode (L w)
    have hword := (hi word).mpr (by rw [ElementaryEightModule.decode_encode]; exact (hmem w).mpr hw)
    have hp : ∑ j : Fin 8, ElementaryEightModule.decode word (BitVec.ofFin j) = 0 :=
      hpar word.toFin hword
    rw [show word = ElementaryEightModule.encode (L w) from rfl,ElementaryEightModule.decode_encode] at hp
    exact hp
  · rw [mem_evenSpace,← hsum s]
    simpa only [s,LinearEquiv.apply_symm_apply] using hparS
  · intro hs
    exact houtside ((hi _).mpr (by simpa only [s,LinearEquiv.apply_symm_apply] using (hmem s).mpr hs))
  · intro g
    apply (hmem _).mp
    have hh : ElementaryEightModule.maskHas (ElementaryEightModule.regularRows i).mask
        (ElementaryEightModule.displacement (c g⁻¹) (intervalWord i)) := hshift (c g⁻¹).toFin
    have hd := (hi _).mp hh
    rw [ElementaryEightModule.decode_displacement] at hd
    rw [map_add,elementaryEightLabelMap_shift e c he]
    change (fun j => L s (c g⁻¹ ^^^ j)) + L s ∈ A'
    rw [show L s = ElementaryEightModule.decode (intervalWord i) from L.apply_symm_apply _]
    exact hd

end Erdos1162.CyclicBlockCoordinates
end M446

section M453
namespace Erdos1162.CyclicBlockCoordinates

open Equiv ElementaryEightModule
open BinaryPermutationGeneration (Stable shift)
open BinaryRegularOuterLayers (basisWords basis_in_row card_row full_row)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance (n : ℕ) : Finite (BitVec n) :=
  Finite.of_injective BitVec.toFin (fun _ _ h => BitVec.eq_of_toNat_eq (congrArg Fin.val h))

abbrev RegularLayerRow (e : Fin 8 ≃ BitVec 3) (M : Submodule K (Fin 8 → K)) (i : Fin 47) : Prop :=
  ∀ w, maskHas (regularRows i).mask w ↔ decode w ∈ M.map (elementaryEightLabelMap e).toLinearMap

private theorem layer_row_finrank (e : Fin 8 ≃ BitVec 3) {M : Submodule K (Fin 8 → K)} {i : Fin 47}
    (h : RegularLayerRow e M i) : Module.finrank K M = (basisWords i).length := by
  have hc := (card_mask_matches h).symm.trans (card_row i)
  have hk : Nat.card K = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [Module.natCard_eq_pow_finrank (K := K), hk] at hc
  rw [← (Submodule.equivMapOfInjective (elementaryEightLabelMap e).toLinearMap
    (elementaryEightLabelMap e).injective M).finrank_eq] at hc
  exact (Nat.pow_right_injective (by decide +kernel : 1 < (2 : ℕ))) hc

private theorem proper_row_subset_parity : ∀ i : Fin 47, i ≠ 46 →
    (regularRows i).mask &&& (regularRows 45).mask = (regularRows i).mask := by
  decide +kernel

private theorem proper_row_mem_parity {i : Fin 47} (hi : i ≠ 46) {w : Word}
    (hw : maskHas (regularRows i).mask w) : maskHas (regularRows 45).mask w := by
  have he := congrArg (fun m : Mask => m.getLsbD w.toNat) (proper_row_subset_parity i hi)
  change (regularRows i).mask.getLsbD w.toNat = true at hw
  change (regularRows 45).mask.getLsbD w.toNat = true
  simpa only [BitVec.getLsbD_and, hw, Bool.true_and] using he

private def hasOddProduct (k s : Fin 47) : Bool :=
  (basisWords k).any fun a => (basisWords s).any fun b => !maskHas (regularRows 45).mask (a &&& b)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem odd_products_checked : ∀ i : Fin 47,
    (8 < (basisWords 45).length + (basisWords i).length → hasOddProduct 45 i = true) ∧
    (8 < (basisWords 27).length + (basisWords i).length → hasOddProduct 27 i = true) := by
  decide +kernel

private theorem p453_decode_and (a b : Word) : decode (a &&& b) = decode a * decode b := by
  funext i
  simp only [decode, BitVec.getLsbD_and, Pi.mul_apply]
  cases a.getLsbD i.toNat <;> cases b.getLsbD i.toNat <;> decide +kernel

variable {I : Type} [Finite I] {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

omit [Finite I] in
private theorem pairProducts_stable (W : Submodule K (I → K)) (hW : Stable T W) :
    Stable E.blockPerm.range (Submodule.span K (E.pairProducts W)) := by
  intro g v hv
  let P := Submodule.span K (E.pairProducts W)
  have h : P ≤ P.comap (shift g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change shift g (fun i => a i * b i) ∈ P
    exact Submodule.subset_span
      ⟨shift g a, E.normalSpace_stable E.blockKernel le_rfl g a ha,
        shift g b, E.pairSumLayer_stable hW g b hb, rfl⟩
  exact h hv

omit [Finite I] in
private theorem products_eq_top_of_large_dimensions (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3)
    (hc : Function.Surjective c) (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (W : Submodule K (I → K)) (hW : Stable T W) {j : Fin 47} (hj : j = 45 ∨ j = 27)
    (hJ : RegularLayerRow e (E.normalSpace E.blockKernel le_rfl) j)
    (hlarge : 8 < Module.finrank K (E.normalSpace E.blockKernel le_rfl) +
      Module.finrank K (E.pairSumLayer W)) :
    Submodule.span K (E.pairProducts W) = ⊤ := by
  let P := Submodule.span K (E.pairProducts W)
  let A := elementaryEightLabelMap e
  obtain ⟨i,hS⟩ := regular_submodule_row _ (elementaryEightLabelMap_stable e c hc he (E.pairSumLayer_stable hW))
  obtain ⟨l,hP⟩ := regular_submodule_row _
    (elementaryEightLabelMap_stable e c hc he (E.pairProducts_stable W hW))
  have hdS := layer_row_finrank e hS
  rw [layer_row_finrank e hJ, hdS] at hlarge
  have hOdd : hasOddProduct j i = true := by
    rcases hj with rfl | rfl
    · exact (odd_products_checked i).1 hlarge
    · exact (odd_products_checked i).2 hlarge
  obtain ⟨a,ha,hh⟩ := List.any_eq_true.mp hOdd
  obtain ⟨b,hb,hOdd⟩ := List.any_eq_true.mp hh
  obtain ⟨x,hx,hxe⟩ := Submodule.mem_map.mp ((hJ a).mp (List.all_eq_true.mp (basis_in_row j) a ha))
  obtain ⟨y,hy,hye⟩ := Submodule.mem_map.mp ((hS b).mp (List.all_eq_true.mp (basis_in_row i) b hb))
  have hp : decode (a &&& b) ∈ P.map A.toLinearMap := by
    refine Submodule.mem_map.mpr ⟨x * y, Submodule.subset_span ⟨x,hx,y,hy,rfl⟩, ?_⟩
    rw [p453_decode_and, ← hxe, ← hye]
    rfl
  have hl : l = 46 := by
    by_contra hn
    have hfalse := proper_row_mem_parity hn ((hP _).mpr hp)
    simp [hfalse] at hOdd
  subst l
  apply top_unique
  intro v _
  obtain ⟨u,hu,hue⟩ := Submodule.mem_map.mp ((hP _).mp (full_row (encode (A v))))
  rw [decode_encode] at hue
  exact A.injective hue ▸ hu

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

private theorem large_head_three_layers_of_dimension_sum
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    {j : Fin 47} (hj : j = 45 ∨ j = 27)
    (hJ : RegularLayerRow e (E.normalSpace E.blockKernel le_rfl) j)
    (hU : IsPGroup 2 U) (hhead : normalGenerationNumber F.blockKernel = 3)
    (hlarge : 8 < Module.finrank K (E.normalSpace E.blockKernel le_rfl) +
      Module.finrank K (E.pairSumLayer (F.normalSpace F.blockKernel le_rfl))) :
    let W := F.normalSpace F.blockKernel le_rfl
    E.pairConstantLayer W = ⊤ ∧
      ((RegularLayerRow e (E.pairSumLayer W) 45 ∧ Module.finrank K W = 15) ∨
        (RegularLayerRow e (E.pairSumLayer W) 27 ∧ Module.finrank K W = 12)) := by
  let W := F.normalSpace F.blockKernel le_rfl
  let S := E.pairSumLayer W
  let L := E.pairConstantLayer W
  let D := E.pairConstantLayer (binaryAugmentation F.blockPerm.range W)
  let A := elementaryEightLabelMap e
  have hW := F.normalSpace_stable F.blockKernel le_rfl
  have hP := E.products_eq_top_of_large_dimensions e c hc he W hW hj hJ hlarge
  have hL : L = ⊤ := top_le_iff.mp (hP ▸ E.pairProducts_span_le_constant_layer W hW)
  have hD : D = ⊤ := top_le_iff.mp (hP ▸ E.pairProducts_span_le_constant_augmentation W)
  have hd := F.normalGen_add_pair_augmentation_finrank E hU F.blockKernel le_rfl
  change normalGenerationNumber F.blockKernel + Module.finrank K (binaryAugmentation E.blockPerm.range S) + Module.finrank K D =
    Module.finrank K S + Module.finrank K L at hd
  rw [hhead, hL, hD] at hd
  have hdim : Module.finrank K S = 3 + Module.finrank K (binaryAugmentation E.blockPerm.range S) := by omega
  have hAug := elementaryEightLabelMap_augmentation e c hc he S
  have hcard (M : Submodule K (Fin 8 → K)) :
      Nat.card (M.map A.toLinearMap) = 2 ^ Module.finrank K M := by
    rw [← Nat.card_congr (Submodule.equivMapOfInjective A.toLinearMap A.injective M).toEquiv,
      Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card (α := K), ZMod.card]
  have hHead : Nat.card (S.map A.toLinearMap) = 8 * Nat.card (augmentation (S.map A.toLinearMap)) := by
    rw [← hAug, hcard, hcard, hdim, pow_add]
    rfl
  obtain ⟨i,hi,hSi⟩ := head_three_rows (S.map A.toLinearMap)
    (elementaryEightLabelMap_stable e c hc he (E.pairSumLayer_stable hW)) hHead
  have hdimS := layer_row_finrank e hSi
  have hdimW := E.finrank_eq_pairSumLayer_add_pairConstantLayer W
  change Module.finrank K W = Module.finrank K S + Module.finrank K L at hdimW
  rw [hL, finrank_top] at hdimW
  have hEight : Module.finrank K (Fin 8 → K) = 8 := by simp
  rw [hEight, hdimS] at hdimW
  refine ⟨hL,?_⟩
  rcases hi with rfl | rfl
  · exact Or.inr ⟨hSi, hdimW.trans (by decide +kernel)⟩
  · exact Or.inl ⟨hSi, hdimW.trans (by decide +kernel)⟩

theorem regular45_large_head_three_layers
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (hJ : RegularLayerRow e (E.normalSpace E.blockKernel le_rfl) 45)
    (hU : IsPGroup 2 U) (hhead : normalGenerationNumber F.blockKernel = 3)
    (hdim : 11 < Module.finrank K (F.normalSpace F.blockKernel le_rfl)) :
    let W := F.normalSpace F.blockKernel le_rfl
    E.pairConstantLayer W = ⊤ ∧
      ((RegularLayerRow e (E.pairSumLayer W) 45 ∧ Module.finrank K W = 15) ∨
        (RegularLayerRow e (E.pairSumLayer W) 27 ∧ Module.finrank K W = 12)) := by
  let W := F.normalSpace F.blockKernel le_rfl
  have hdJ : Module.finrank K (E.normalSpace E.blockKernel le_rfl) = 7 :=
    (layer_row_finrank e hJ).trans (by decide +kernel)
  have hL := (Submodule.finrank_le (E.pairConstantLayer W)).trans
    (show Module.finrank K (Fin 8 → K) ≤ 8 by simp)
  change Module.finrank K (E.pairConstantLayer W) ≤ 8 at hL
  have hW := E.finrank_eq_pairSumLayer_add_pairConstantLayer W
  change Module.finrank K W = Module.finrank K (E.pairSumLayer W) +
    Module.finrank K (E.pairConstantLayer W) at hW
  change 11 < Module.finrank K W at hdim
  have hLarge : 8 < Module.finrank K (E.normalSpace E.blockKernel le_rfl) +
      Module.finrank K (E.pairSumLayer W) := by omega
  exact F.large_head_three_layers_of_dimension_sum E e c hc he (Or.inl rfl) hJ hU hhead hLarge

theorem regular46_large_head_three_layers
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (hJ : RegularLayerRow e (E.normalSpace E.blockKernel le_rfl) 27)
    (hU : IsPGroup 2 U) (hhead : normalGenerationNumber F.blockKernel = 3)
    (hdim : 12 < Module.finrank K (F.normalSpace F.blockKernel le_rfl)) :
    let W := F.normalSpace F.blockKernel le_rfl
    E.pairConstantLayer W = ⊤ ∧ RegularLayerRow e (E.pairSumLayer W) 45 ∧
      Module.finrank K W = 15 := by
  let W := F.normalSpace F.blockKernel le_rfl
  have hdJ : Module.finrank K (E.normalSpace E.blockKernel le_rfl) = 4 :=
    (layer_row_finrank e hJ).trans (by decide +kernel)
  have hL := (Submodule.finrank_le (E.pairConstantLayer W)).trans
    (show Module.finrank K (Fin 8 → K) ≤ 8 by simp)
  change Module.finrank K (E.pairConstantLayer W) ≤ 8 at hL
  have hW := E.finrank_eq_pairSumLayer_add_pairConstantLayer W
  change Module.finrank K W = Module.finrank K (E.pairSumLayer W) +
    Module.finrank K (E.pairConstantLayer W) at hW
  change 12 < Module.finrank K W at hdim
  have hLarge : 8 < Module.finrank K (E.normalSpace E.blockKernel le_rfl) +
      Module.finrank K (E.pairSumLayer W) := by omega
  obtain ⟨hFull,h45 | h27⟩ :=
    F.large_head_three_layers_of_dimension_sum E e c hc he (Or.inr rfl) hJ hU hhead hLarge
  · exact ⟨hFull,h45⟩
  · exact (Nat.ne_of_gt hdim h27.2).elim

end Erdos1162.CyclicBlockCoordinates
end M453

section M507
namespace Erdos1162.BinaryNormalF

theorem normalFTarget_degree_eight : QuotientLogBoundAtDegree 8 := by
  apply normalFTarget_degree_eight_of_excess_one
  intro G hG htrans _ N hN hnonab _
  let : N.Normal := hN
  have hQ : ¬ IsMulCommutative (G ⧸ N) := fun h => hnonab h.is_comm.comm
  simpa only [HasQuotientLogBound, one_mul] using quotientLogBound_of_degree_eight hG htrans N hQ

theorem normalFTarget_of_remaining_cells
    (hprofile : ∀ n : ℕ, 2 < n → ExcessClassificationAtDegree n)
    (h16 : QuotientLogBoundAtDegree 16) (h32 : QuotientLogBoundAtDegree 32) :
    ∀ n : ℕ, 2 < n → QuotientLogBoundAtDegree n :=
  normalFTarget_of_degree_cells hprofile normalFTarget_degree_eight h16 h32

end Erdos1162.BinaryNormalF
end M507

section M531
open Equiv

namespace Erdos1162

open BinaryNormalF

variable {n : ℕ} {G : Subgroup (Perm (Fin n))}

private theorem two_lt_degree_of_noncommutative_quotient (N : Subgroup G) [N.Normal]
    (hQ : ¬ IsMulCommutative (G ⧸ N)) : 2 < n := by
  by_contra! hn
  let : IsMulCommutative (Perm (Fin n)) :=
    Equiv.Perm.isMulCommutative_iff_card_le_two.mpr (by simpa using hn)
  let : IsMulCommutative G :=
    ⟨⟨fun x y => Subtype.ext (mul_comm' x.val y.val)⟩⟩
  exact hQ ⟨⟨fun x y => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N y
    rw [← map_mul, ← map_mul, mul_comm' a b]⟩⟩

private theorem exists_normalGenerationNumber_gt_of_quotient (N : Subgroup G) [N.Normal]
    (h : ∃ V : Subgroup (G ⧸ N), V.Normal ∧ (n : ℝ) / 4 < normalGenerationNumber V) :
    ∃ M : Subgroup G, M.Normal ∧ (n : ℝ) / 4 < normalGenerationNumber M := by
  obtain ⟨V, hV, hbig⟩ := h
  let q := QuotientGroup.mk' N
  have hq := QuotientGroup.mk'_surjective N
  let := hV.comap q
  refine ⟨V.comap q, inferInstance, hbig.trans_le ?_⟩
  have hle := normalGenerationNumber_map_le q hq (V.comap q)
  rw [Subgroup.map_comap_eq_self_of_surjective hq] at hle
  exact_mod_cast hle

theorem normalGenerationNumber_le_of_priority_zero
    (hG : IsPGroup 2 G) (htrans : ∀ x y : Fin n, ∃ g : G, g.val x = y)
    (hclass : 2 < n → ExcessClassificationAtDegree n) (N : Subgroup G) [hN : N.Normal]
    (hzero : priority n G ⟨N, hN⟩ = 0) (hQ : ¬ IsMulCommutative (G ⧸ N))
    (V : Subgroup (G ⧸ N)) [hV : V.Normal] :
    (normalGenerationNumber V : ℝ) ≤ (n : ℝ) / 4 := by
  by_contra! hbig
  obtain ⟨i, hi, hEx, _, _, _⟩ :=
    hclass (two_lt_degree_of_noncommutative_quotient N hQ) G hG htrans
      (exists_normalGenerationNumber_gt_of_quotient N ⟨V, hV, hbig⟩)
  rcases hi with rfl | rfl
  · exact hbig.not_ge (normalGenerationNumber_le_of_priority_eq_zero N hQ hzero hEx V hV)
  · exact not_hasExcess_two_of_priority_eq_zero N hQ hzero hEx

theorem quotientLogBound_of_priority_one
    (hG : IsPGroup 2 G) (htrans : ∀ x y : Fin n, ∃ g : G, g.val x = y)
    (hclass : 2 < n → ExcessClassificationAtDegree n)
    (hbound : 2 < n → QuotientLogBoundAtDegree n) (N : Subgroup G) [hN : N.Normal]
    (hone : priority n G ⟨N, hN⟩ = 1) :
    HasQuotientLogBound (G ⧸ N) 1 ((n : ℝ) / 2) ((n : ℝ) / 4) := by
  obtain ⟨hQ, hEx, hV⟩ := (priority_eq_one_iff N).mp hone
  have hn := two_lt_degree_of_noncommutative_quotient N hQ
  obtain ⟨i, _, hi, _, htop, _⟩ := hclass hn G hG htrans
    (exists_normalGenerationNumber_gt_of_quotient N hV)
  let : Group.IsNilpotent G := hG.isNilpotent
  have hrank := rank_eq_of_hasExcess_one (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) hEx (htop (hi.unique hEx)) hV
  have hnonab : ¬ ∀ x y : G ⧸ N, x * y = y * x := fun hc => hQ ⟨⟨hc⟩⟩
  obtain ⟨F, e, hF, he, hg, hz⟩ := hbound hn G hG htrans 1 (Or.inl rfl) hEx N hnonab
    (fun _ => hrank)
  rcases he with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
  · omega
  · exact ⟨F, hF, hg, hz⟩
  · omega

theorem quotientLogBound_of_priority_two
    (hG : IsPGroup 2 G) (htrans : ∀ x y : Fin n, ∃ g : G, g.val x = y)
    (hbound : 2 < n → QuotientLogBoundAtDegree n) (N : Subgroup G) [hN : N.Normal]
    (htwo : priority n G ⟨N, hN⟩ = 2) :
    HasQuotientLogBound (G ⧸ N) (5 / 4) ((n : ℝ) / 2) ((n : ℝ) / 4) := by
  obtain ⟨hQ, h8, hEx⟩ := (priority_eq_two_iff N).mp htwo
  have hn := two_lt_degree_of_noncommutative_quotient N hQ
  have hnonab : ¬ ∀ x y : G ⧸ N, x * y = y * x := fun hc => hQ ⟨⟨hc⟩⟩
  obtain ⟨F, e, hF, he, hg, hz⟩ := hbound hn G hG htrans 2 (Or.inr rfl) hEx N hnonab
    (fun h => by omega)
  rcases he with ⟨_, h, _, _, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
  · exact (h8 h).elim
  · omega
  · exact ⟨F, hF, hg, hz⟩

end Erdos1162
end M531

noncomputable section M545
namespace Erdos1162.CyclicBlockCoordinates

open AlgebraicNormalForm BinaryMaximalLeadingWidth
open BinaryPermutationGeneration
open BinaryQuadraticRigidity (attainableLabels mem_attainableLabels)

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

theorem generated_le_seven_of_nonelementary_sixteen_kernel_rank_four
    {X I : Type} [Finite X] [Finite I] {U : Subgroup (Equiv.Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [MulAction.IsPretransitive F.blockPerm.range I]
    (hU : IsPGroup 2 U) (h16 : Nat.card I = 16) (hnon : ¬∀ u : U, (F.blockPerm u)^2 = 1)
    (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel) (hRank : 4 ≤ normalGenerationNumber N)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) :
    Generated U M 7 := by
  let : MulAction U I := MulAction.compHom I F.blockPerm
  have hTop := hU.of_surjective _ F.blockPerm.rangeRestrict_surjective
  obtain ⟨T⟩ := nonempty_triangularCoordinates (n := 4) h16 inferInstance hTop
  let e := T.labelEquiv
  let W := F.normalSpace N hN
  let C := ungradedCoordinates e
  let s := attainableLabels C W
  let L := maximalMasks s
  have hW : Stable U W := F.binary_normalSpace_stable N hN
  have hstep (v : I → ZMod 2) (a b : Fin 16) (hab : digitSet b ⊆ digitSet a)
      (hv : IsLeadingCoordinate C v a) : ∃ w ∈ translateSpan U v, IsLeadingCoordinate C w b :=
    exists_leading_translate_of_single_deletions e (F.exists_hasLeading_ungraded_shift_sub_removeIndex T)
      v a b hab hv
  have hspan (v : W) : translateSpan U v.val ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    exact hW u _ v.property
  have hgen : Generated U W L.card :=
    generated_of_maximal_boolean_masks_of_lowering e W hW (fun v _ a b hab hv => hstep v a b hab hv)
  have hLc : 4 ≤ L.card := hRank.trans (F.normalGen_le_of_binary_generated N hN _ hgen)
  have hsub : L ⊆ s := fun _ ha => (Finset.mem_filter.mp ha).1
  have hanti : IsAntichain (fun a b => digitSet a ⊆ digitSet b) (L : Set (Fin 16)) := by
    intro a ha b hb hne hab
    have h := (Finset.mem_filter.mp (show a ∈ maximalMasks s from ha)).2
    exact hne (h b (hsub hb) hab).symm
  have hdown (a b : Fin 16) (hab : digitSet b ⊆ digitSet a) (ha : a ∈ s) : b ∈ s := by
    obtain ⟨v, hv⟩ := (mem_attainableLabels C W a).mp ha
    obtain ⟨w, hw, hwlead⟩ := hstep v.val a b hab hv
    exact (mem_attainableLabels C W b).mpr ⟨⟨w, hspan v hw⟩, hwlead⟩
  have hshear (b : Fin 16) (hb : b ∈ s) :
      ∃ u : F.blockKernel, IsLeadingPosition (ungradedCoordinates e (F.displacement u)) b := by
    obtain ⟨v, hv⟩ := (mem_attainableLabels C W b).mp hb
    have hvW : ∃ n : N, F.displacement (⟨n.val, hN n.property⟩ : F.blockKernel) = v.val := v.property
    obtain ⟨n, hn⟩ := hvW
    exact ⟨⟨n.val, hN n.property⟩, hn.symm ▸ hv⟩
  rcases BinaryFourAntichainShearWidths.exists_ordered_shear_chains_of_four_le_card (fun a => a ∈ s)
    hdown L hanti hLc (fun _ ha => hsub ha) with hsingle | ⟨Allowed, hAllowed, chain, hchain⟩
  · exfalso
    apply hnon
    have hsmall (a : Fin 16) (ha : a ∈ s) : (digitSet a).card ≤ 1 := by
      obtain ⟨b, hb, hab⟩ := exists_maximal_mask_above s ha
      exact (Finset.card_le_card hab).trans_eq (hsingle b hb)
    have hsquare := F.squares_act_trivially_of_singleton_kernel_masks hU e N hN hRank hsmall
    intro u
    exact congrArg Subtype.val (hsquare (F.blockPerm.rangeRestrict u))
  · exact F.generated_of_triangular_leading_shears T Allowed chain hchain
      (fun b hb => hshear b (hAllowed b hb)) M hM

end Erdos1162.CyclicBlockCoordinates
end M545

section M611
open Equiv Filter MulAction
open scoped IsMulCommutative

namespace Erdos1162

open WreathProduct

theorem bounded_commutative_wreath_orbit_step_of_induced
    (hInd : BoundedInducedUniformGeneration) : BoundedCommutativeWreathOrbitStep := by
  intro B m hm
  obtain ⟨M,hM,hMap⟩ := conjRepresentation_quotient_maps_budget B B m hm
  refine ⟨M,hM,?_⟩
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  filter_upwards [bounded_commutative_compression_capacities_of_induced hInd B (1/(M:ℝ))
    (by positivity)] with s hs
  intro A D _ _ _ _ Q ht hD ρ hρ hTop _ N _ hN hMin hCom hr b J
  let f := ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).rangeRestrict
  have hKer : f.ker = ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).ker :=
    MonoidHom.ker_rangeRestrict _
  have capacity (K : Subgroup A) (hEq : K = ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).ker)
      [K.Normal] : ∃ (p : ℕ) (hp : p.Prime), p ≤ B ∧
        ∃ (hComm : IsMulCommutative K) (hPow : ∀ x : K, x^p = 1),
          Nat.card K ≤ p^(B*s) ∧
            (letI : Fact p.Prime := ⟨hp⟩
             letI : IsMulCommutative K := hComm
             letI := zmodModule hPow
             ∃ n : ℕ, (n:ℝ) ≤ 1/(M:ℝ)*s ∧ SubrepresentationsGeneratedByAtMost
               (conjRepresentation K p).dual n) := by
    subst K
    obtain ⟨p,hp,hpB,hK,hpow,hcard,_,hgen⟩ := hs Q ht hD ρ hρ hTop N hN hMin hCom
    exact ⟨p,hp,hpB,hK,hpow,hcard,hgen⟩
  obtain ⟨p,hp,hpB,hK,hpow,hcard,n,hn,hgen⟩ := capacity f.ker hKer
  let : Fact p.Prime := ⟨hp⟩
  let : IsMulCommutative f.ker := hK
  let := zmodModule hpow
  have hnM : M*n ≤ s := by
    rw [one_div_mul_eq_div] at hn
    have h := (le_div_iff₀ hMr).mp hn
    exact_mod_cast (by simpa only [mul_comm] using h : (M:ℝ)*n ≤ s)
  exact hMap hpB f ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).rangeRestrict_surjective
    hpow hgen hcard hnM hr J

end Erdos1162
end M611

section M636
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

def PrimitiveBudgetTerminal (q : ℕ → ℕ) (w : ℕ) (U : Subgroup (Perm (Fin w))) : Prop :=
  Nat.card U ≤ 2^(q w) ∨ (5 ≤ w ∧ alternatingGroup (Fin w) ≤ U)

namespace IsMinimalBlock

variable {A X : Type} [Group A] [MulAction A X] {x : X} {B : Set X}

abbrev Top (_hB : IsMinimalBlock A x B) : Subgroup (Perm (blockSystem A B)) :=
  inducedGroup A (blockSystem A B)

theorem top_pretransitive (hB : IsMinimalBlock A x B) :
    IsPretransitive hB.Top (blockSystem A B) :=
  inferInstance

noncomputable def topNumbering (_hB : IsMinimalBlock A x B) [Finite A] :
    blockSystem A B ≃ Fin (Nat.card (blockSystem A B)) :=
  let e := orbitEquivQuotientStabilizer A B
  e.trans ((Finite.equivFin (A ⧸ stabilizer A B)).trans (finCongr (Nat.card_congr e).symm))

def SatisfiesOrderBudget (_hB : IsMinimalBlock A x B) (q : ℕ → ℕ) [Finite B] : Prop :=
  PrimitiveBudgetTerminal q (Nat.card B)
    (numberedGroup (inducedGroup (stabilizer A B) B) (Finite.equivFin B))

end IsMinimalBlock

def MixedBlockTop (q : ℕ → ℕ) (P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop)
    (w : ℕ) (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (h : IsPretransitive U (Fin w)) (x : Fin w),
    letI := h
    ∃ (B : Set (Fin w)) (hB : IsMinimalBlock U x B),
      hB.SatisfiesOrderBudget q ∧
      P (Nat.card (blockSystem U B)) (numberedGroup hB.Top hB.topNumbering)

def mixedBlockTowerAtDepth (q : ℕ → ℕ) (Base : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop) :
    ℕ → (w : ℕ) → Subgroup (Perm (Fin w)) → Prop
  | 0 => Base
  | k+1 => MixedBlockTop q (mixedBlockTowerAtDepth q Base k)

def DeepMixedBlockTower (q : ℕ → ℕ) (Base : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop)
    (w : ℕ) (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ k : ℕ, mixedBlockTowerAtDepth q Base k w U

theorem deep_mixed_block_tower_iff {q : ℕ → ℕ}
    {Base : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop}
    {w : ℕ} {U : Subgroup (Perm (Fin w))} :
    DeepMixedBlockTower q Base w U ↔ Base w U ∨ MixedBlockTop q (DeepMixedBlockTower q Base) w U := by
  constructor
  · rintro ⟨_ | k,h⟩
    · exact Or.inl h
    · obtain ⟨ht,x,B,hB,hD,hQ⟩ := h
      exact Or.inr ⟨ht,x,B,hB,hD,⟨k,hQ⟩⟩
  · rintro (h | ⟨ht,x,B,hB,hD,k,hQ⟩)
    · exact ⟨0,h⟩
    · exact ⟨k+1,ht,x,B,hB,hD,hQ⟩

private theorem primitive_budget_terminal_of_uniform {q : ℕ → ℕ}
    (h : UniformPrimitiveOrderBudget q) {w : ℕ} (U : Subgroup (Perm (Fin w)))
    (hU : IsPreprimitive U (Fin w)) (hw : 2 ≤ w) : PrimitiveBudgetTerminal q w U := by
  let : IsPreprimitive U (Fin w) := hU
  let e := Finite.equivFin (Fin w)
  rcases h U (Fin w) (by simpa only [Nat.card_fin] using hw) with ho | ⟨hw₅,ha⟩
  · exact Or.inl (by simpa only [Nat.card_fin] using ho)
  · refine Or.inr ⟨by simpa only [Nat.card_fin] using hw₅,?_⟩
    intro σ hσ
    let τ := e.altCongrHom ⟨σ,hσ⟩
    obtain ⟨u,hu⟩ := ha τ.property
    change e.permCongrHom u.val = e.permCongrHom σ at hu
    exact (e.permCongrHom.injective hu) ▸ u.property

private theorem mixed_block_top_of_uniform_step {q : ℕ → ℕ} (h : UniformPrimitiveOrderBudget q)
    {P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop}
    {w : ℕ} (U : Subgroup (Perm (Fin w))) (ht : IsPretransitive U (Fin w))
    (him : ¬ IsPreprimitive U (Fin w)) (hw : 2 ≤ w)
    (hP : ∀ s < w, ∀ Q : Subgroup (Perm (Fin s)), IsPretransitive Q (Fin s) → P s Q) :
    MixedBlockTop q P w U := by
  let : IsPretransitive U (Fin w) := ht
  let : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.mpr hw
  let x : Fin w := ⟨0,by omega⟩
  obtain ⟨B,hB⟩ := exists_isMinimalBlock him x
  have hlt : Nat.card (blockSystem U B) < w := by
    simpa only [Nat.card_fin] using hB.card_blockSystem_lt_card
  have hD : hB.SatisfiesOrderBudget q := by
    rcases original_minimal_block_order_dichotomy h hB with hs | ha
    · have hc := Nat.card_congr
        (numberedGroupEquiv (inducedGroup (stabilizer U B) B) (Finite.equivFin B)).toEquiv
      exact Or.inl (hc.symm.le.trans hs)
    · exact Or.inr ha
  exact ⟨ht,x,B,hB,hD,hP _ hlt _ (isPretransitive_numberedGroup_iff.mpr hB.top_pretransitive)⟩

theorem deep_mixed_block_of_uniform_primitive {q : ℕ → ℕ} (h : UniformPrimitiveOrderBudget q)
    (w : ℕ) (U : Subgroup (Perm (Fin w))) (ht : IsPretransitive U (Fin w)) :
    DeepMixedBlockTower q (PrimitiveBudgetTerminal q) w U := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    apply deep_mixed_block_tower_iff.mpr
    by_cases hw : 2 ≤ w
    · by_cases hp : IsPreprimitive U (Fin w)
      · exact Or.inl (primitive_budget_terminal_of_uniform h U hp hw)
      · exact Or.inr (mixed_block_top_of_uniform_step h U ht hp hw ih)
    · have horder : Nat.card U ≤ 1 := U.card_le_card_group.trans (by
        rw [Nat.card_perm,Nat.card_fin]
        have he : w = 0 ∨ w = 1 := by omega
        rcases he with rfl | rfl <;> decide)
      exact Or.inl (Or.inl (horder.trans (Nat.two_pow_pos (q w))))

theorem mixed_block_top_of_uniform_primitive {q : ℕ → ℕ} (h : UniformPrimitiveOrderBudget q)
    {w : ℕ} (U : Subgroup (Perm (Fin w))) (ht : IsPretransitive U (Fin w))
    (him : ¬ IsPreprimitive U (Fin w)) :
    MixedBlockTop q (DeepMixedBlockTower q (PrimitiveBudgetTerminal q)) w U := by
  have hw : 2 ≤ w := by
    by_contra! hsmall
    have : Subsingleton (Fin w) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact him IsPreprimitive.of_subsingleton
  exact mixed_block_top_of_uniform_step h U ht him hw (fun s _ => deep_mixed_block_of_uniform_primitive h s)

end Erdos1162
end M636

section M662
namespace Erdos1162

open Equiv MulAction WreathProduct
open scoped BigOperators

theorem card_full_simple_wreath_le_transitive_menu
    {P T Q I S : Type} [Group P] [Group T] [Group Q] [MulAction Q I] [IsPretransitive Q I]
    [FaithfulSMul Q I] [Finite P] [Finite T] [Finite Q] [Finite I] [Nonempty I]
    [Group S] [Finite S] [IsSimpleGroup S]
    (φ : P →* T) (hφ : Function.Surjective φ) (eK : φ.ker ≃* S) (hZ : IsCenterless S) :
    Nat.card {H : Subgroup (WreathProduct P Q I) //
      WreathProduct.SurjectiveOnBlockStabilizers H.subtype ∧ Function.Surjective (fun u : H => u.val.right)} ≤
      (Nat.card P ^ (Nat.card I + Nat.log 2 (Nat.card (WreathProduct T Q I))) +
        (Nat.card I * Nat.card (MulAut S))^Nat.card I) *
          Nat.card (transitiveSubgroups (Nat.card (T × I))) := by
  classical
  let W := WreathProduct P Q I
  let V := WreathProduct T Q I
  let π : W →* V := WreathProduct.map φ
  let C := Nat.card P ^ (Nat.card I + Nat.log 2 (Nat.card V)) +
    (Nat.card I * Nat.card (MulAut S))^Nat.card I
  let X := {H : Subgroup W // WreathProduct.SurjectiveOnBlockStabilizers H.subtype ∧
    Function.Surjective (fun u : H => u.val.right)}
  let Menu := {L : Subgroup V // ∀ a b : T × I, ∃ u : L, u.val • a = b}
  let Rows (L : Menu) := {H : X // H.val.map π = L.val}
  let mark (H : X) : Σ L : Menu, Rows L :=
    ⟨⟨H.val.map π,wreath_compressed_image_pretransitive φ hφ H.val H.property.2 H.property.1⟩,
      H,rfl⟩
  have hmark : Function.Injective mark := fun _ _ h =>
    congrArg (fun a : Σ L : Menu, Rows L => a.2.val) h
  let e := Finite.equivFin (T × I)
  let ρ : V →* Perm (Fin (Nat.card (T × I))) :=
    e.permCongrHom.toMonoidHom.comp (WreathProduct.toPerm T Q I T)
  have hρ : Function.Injective ρ := e.permCongrHom.injective.comp
    WreathProduct.toPerm_injective
  let enc (L : Menu) : transitiveSubgroups (Nat.card (T × I)) :=
    ⟨L.val.map ρ,⟨fun a b => by
      obtain ⟨u,hu⟩ := L.property (e.symm a) (e.symm b)
      refine ⟨⟨ρ u.val,⟨u.val,u.property,rfl⟩⟩,?_⟩
      change e (u.val • e.symm a) = b
      rw [hu,Equiv.apply_symm_apply]⟩⟩
  have hmenu := Nat.card_le_card_of_injective enc
    (fun _ _ h => Subtype.ext (Subgroup.map_injective hρ (congrArg Subtype.val h)))
  have hrow (L : Menu) : Nat.card (Rows L) ≤ C := by
    let i₀ : I := Classical.choice inferInstance
    have htrans (i : I) : ∃ z : L.val, z.val.right • i₀ = i := by
      obtain ⟨z,hz⟩ := L.property (1,i₀) (1,i)
      exact ⟨z,congrArg Prod.snd hz⟩
    let f (H : Rows L) : {H : Subgroup W // H.map π = L.val ∧
        WreathProduct.SurjectiveOnBlockStabilizers H.subtype ∧ Function.Surjective (fun u : H => u.val.right)} :=
      ⟨H.val.val,H.property,H.val.property⟩
    have hf : Function.Injective f := by
      intro H H' h
      have hval := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext hval)
    apply (Nat.card_le_card_of_injective f hf).trans
    apply (card_full_simple_wreath_preimages_le φ eK hZ L.val i₀ htrans).trans
    exact Nat.add_le_add_right (Nat.pow_le_pow_right Nat.card_pos
      (Nat.add_le_add_left (Nat.log_mono_right L.val.card_le_card_group) _)) _
  change Nat.card X ≤ C * _
  apply (Nat.card_le_card_of_injective mark hmark).trans
  let : Fintype Menu := Fintype.ofFinite _
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Menu, C := Finset.sum_le_sum fun L _ => hrow L
    _ = C * Nat.card Menu := by
      simp [← Nat.card_eq_fintype_card,mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hmenu

end Erdos1162
end M662

section M680
open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

theorem affine_thirty_two_original_block_comparison {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)] {x : Fin w}
    {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 32)
    (N : Subgroup (inducedGroup (stabilizer U B) B)) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ M : Subgroup (inducedGroup (stabilizer U B) B), M.Normal → M ≤ N → M = ⊥ ∨ M = N) :
    ∃ (L : Subgroup (Perm (Fin (Nat.card (blockSystem U B))))) (D : ℝ) (k : ℕ), 0 ≤ D ∧
      ∀ b (J : Subgroup (Perm (Fin b))),
        (Nat.card (OrbitQuotientMap J U):ℝ) ≤ D*((b+1:ℕ):ℝ)^k*
          (2:ℝ)^((245/64:ℝ)*Nat.card (blockSystem U B)*b)*Nat.card (OrbitQuotientMap J L) := by
  classical
  let I := blockSystem U B
  let s := Nat.card I
  let Q := inducedGroup U I
  let : Fintype I := Fintype.ofFinite _
  let t := Classical.arbitrary (Transversal U hB.canonicalLabelling.baseLabel)
  let ρ := hB.canonicalLabelling.imprimitiveEmbedding t
  have hρ := hB.canonicalLabelling.imprimitiveEmbedding_injective t
  have hTop : Function.Surjective (rightHom.comp ρ) := by
    change Function.Surjective (WreathProduct.blockProjection.comp ρ)
    rw [hB.canonicalLabelling.blockProjection_comp_imprimitiveEmbedding]
    exact toInducedGroup_surjective
  let : IsPretransitive Q I := inferInstance
  obtain ⟨q,r,hr,seeds,hseeds⟩ :=
    exists_cycle_cover_of_pretransitive (Q := Q) (I := I) hB.two_le_card_blockSystem
  obtain ⟨g,hg⟩ := hTop q
  change (ρ g).right = q at hg
  have hcover (i : I) : ∃ j : Fin r, ∃ n : ℕ, (ρ g).right^n • seeds j = i := by
    rw [hg]
    exact hseeds i
  have hfull := hB.canonicalLabelling.surjectiveOnBlockStabilizers_imprimitiveEmbedding t
  obtain ⟨C,k,hcount⟩ := symbolic_wreath_top_comparison_of_cycle_cover ρ hρ hTop hfull g seeds hcover
  have hdiv : Nat.card (inducedGroup (stabilizer U B) B) ∣ affineThirtyTwoOrder :=
    primitive_affine_thirty_two_card_dvd hB.isPreprimitive_inducedGroup
      (⟨x,hB.mem⟩ : B) N hne hmin hsize
  let e : I ≃ Fin s := Finite.equivFin I
  let f : Q →* Perm (Fin s) := e.permCongrHom.toMonoidHom.comp Q.subtype
  have hf : Function.Injective f := e.permCongrHom.injective.comp Subtype.val_injective
  let L := f.range
  let D : ℝ := (C:ℝ)*((312480:ℝ)^Nat.card U)^r
  refine ⟨L,D,k,by positivity,fun b J => ?_⟩
  obtain ⟨M,hM,hchar,hcost⟩ := exists_affineThirtyTwo_character_budget J (Nat.card U) Nat.card_pos
  have h := hcount b J M hM (fun p F _ hF hi => hchar p F hF hi)
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at h
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      (C:ℝ)*((b+1:ℕ):ℝ)^k*
        (((Nat.card (inducedGroup (stabilizer U B) B)).primeFactorsList.map (fun p => M p ^ r)).prod:ℝ)*
          Nat.card (OrbitQuotientMap J L) := by exact_mod_cast h
  have hr' : (2:ℝ)*r ≤ s := by
    have hh : 2*r ≤ s := by change r ≤ s/2 at hr; omega
    exact_mod_cast hh
  have hb := Nat.cast_nonneg (α := ℝ) b
  have he : (2:ℝ)^((245/32:ℝ)*r*b) ≤ (2:ℝ)^((245/64:ℝ)*s*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right hr' hb]
  calc
    _ ≤ (C:ℝ)*((b+1:ℕ):ℝ)^k*
          (((312480:ℝ)^Nat.card U)^r*(2:ℝ)^((245/64:ℝ)*s*b))*
            Nat.card (OrbitQuotientMap J L) := by
      apply hreal.trans
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (hcost r (Nat.card (inducedGroup (stabilizer U B) B)) hdiv).trans (mul_le_mul_of_nonneg_left he (by positivity))
    _ = _ := by dsimp only [D,s]; ring

theorem affine_thirty_two_original_block_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)] {x : Fin w}
    {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 32)
    (N : Subgroup (inducedGroup (stabilizer U B) B)) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ M : Subgroup (inducedGroup (stabilizer U B) B), M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨L,D,k,hD,hcount⟩ := affine_thirty_two_original_block_comparison U hB hsize N hne hmin
  let s := Nat.card (blockSystem U B)
  let η : ℝ := (245/64:ℝ)*s
  have hs : 2 ≤ s := hB.two_le_card_blockSystem
  have hws : 32*s = w := by simpa only [s,hsize,Nat.card_fin] using hB.card_mul_card_blockSystem
  have hw : w/2 = 16*s := by omega
  have hgap : (3/32:ℝ) ≤ ((w/2:ℕ):ℝ)/4-η-(s:ℝ)/8 := by
    rw [hw]
    dsimp only [η]
    push_cast
    linarith only [show (2:ℝ) ≤ s by exact_mod_cast hs]
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence w s k U L D η hD
    (by linarith) (.of_forall hcount) hcoarse
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence (Nat.zero_lt_of_lt x.isLt) U hK ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hrate : (1/64:ℝ) ≤ (((w/2:ℕ):ℝ)/4-η-(s:ℝ)/8)/6 := by linarith
  linarith only [mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α := ℝ) b)]

def HasAffineThirtyTwoOriginalBlockAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (ht : IsPretransitive U (Fin w)) (x : Fin w),
    letI := ht
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧ Nat.card B = 32 ∧
      ∃ N : Subgroup (inducedGroup (stabilizer U B) B), N.Normal ∧ IsMulCommutative N ∧ N ≠ ⊥ ∧
        (∀ M : Subgroup (inducedGroup (stabilizer U B) B), M.Normal → M ≤ N → M = ⊥ ∨ M = N)

def HasBoundedAffineThirtyTwoOriginalBlockAction (W : ℕ) {n : ℕ}
    (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : ℕ), w < W ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasAffineThirtyTwoOriginalBlockAction U ∧ ∃ u, InducesLocalAction H u U

theorem bounded_affine_thirty_two_original_block_forward_row (W : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedAffineThirtyTwoOriginalBlockAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // HasAffineThirtyTwoOriginalBlockAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  have hrow (t : T) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (P t n) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
    obtain ⟨ht,x,B,hB,hsize,N,hN,hComm,hne,hmin⟩ := t.2.property
    let := ht
    let := hN
    let := hComm
    exact affine_thirty_two_original_block_forward_row t.2.val hB hsize N hne hmin hcoarse
  choose K hK hrows using hrow
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrows] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedAffineThirtyTwoOriginalBlockAction W H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t n H}
  have hmark (H : Src) : ∃ t : T, P t n H.val := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,U,hU⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun t : Σ t : T, Rows t => t.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

end Erdos1162
end M680

section M722
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

noncomputable def evenForwardSum (n : ℕ) : ℝ :=
  1 + ∑ m ∈ Finset.range (n+1), subgroupFamilyRatio m (fun _ => True)

theorem one_le_evenForwardSum (n : ℕ) : 1 ≤ evenForwardSum n :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun m _ => familyRatio_nonneg m _)

def EvenFamilyPolynomialForwardBound (P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Even n →
    subgroupFamilyRatio n (P n) ≤ C/((n+1:ℕ):ℝ)^k * evenForwardSum n

theorem EvenFamilyPolynomialForwardBound.mono
    {P Q : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop}
    (hQ : EvenFamilyPolynomialForwardBound Q)
    (h : ∀ n, Even n → ∀ H, P n H → Q n H) : EvenFamilyPolynomialForwardBound P := by
  intro k
  obtain ⟨C,hC,hQ⟩ := hQ k
  refine ⟨C,hC,?_⟩
  filter_upwards [hQ] with n hQ
  intro hn
  exact (familyRatio_mono n (h n hn)).trans (hQ hn)

theorem EvenFamilyPolynomialForwardBound.union
    {P Q : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop}
    (hP : EvenFamilyPolynomialForwardBound P) (hQ : EvenFamilyPolynomialForwardBound Q) :
    EvenFamilyPolynomialForwardBound (fun n H => P n H ∨ Q n H) := by
  intro k
  obtain ⟨A,hA,ha⟩ := hP k
  obtain ⟨B,hB,hb⟩ := hQ k
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [ha,hb] with n ha hb
  intro hn
  rw [← familyRatio_split n (fun H => P n H ∨ Q n H) (P n)]
  calc
    _ ≤ subgroupFamilyRatio n (P n) + subgroupFamilyRatio n (Q n) := add_le_add (familyRatio_mono n (fun _ h => h.2))
        (familyRatio_mono n (fun _ h => h.1.resolve_left h.2))
    _ ≤ A/((n+1:ℕ):ℝ)^k*evenForwardSum n+B/((n+1:ℕ):ℝ)^k*evenForwardSum n := add_le_add (ha hn) (hb hn)
    _ = _ := by ring

theorem EvenFamilyPolynomialForwardBound.of_exponential_average
    {P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop} {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c)
    (hrow : ∀ᶠ n : ℕ in atTop, Even n → subgroupFamilyRatio n (P n) ≤
      C*(2:ℝ)^(-c*n)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) :
    EvenFamilyPolynomialForwardBound P := by
  intro k
  refine ⟨C*(2:ℝ)^k,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,hrow,eventually_shifted_pow_le_mul_two_rpow 1 k hc]
    with n hn hrow hpol
  intro he
  replace hpol : ((n+1:ℕ):ℝ)^k*(2:ℝ)^(-c*n) ≤ ((1+1:ℕ):ℝ)^k*(2:ℝ)^(-(c/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpol (by positivity : (0:ℝ) ≤ (2:ℝ)^(-c*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),show c*n/2+-c*n = -(c/2)*n by ring] at h
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hhalf : (2:ℝ)^(-(c/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _))
  have hb : (2:ℝ)^(-c*n) ≤ (2:ℝ)^k/((n+1:ℕ):ℝ)^k := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    apply hpol.trans
    simpa using mul_le_of_le_one_right (show 0 ≤ (2:ℝ)^k by positivity) hhalf
  have hsum : (∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) ≤ evenForwardSum n := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
      (fun m _ _ => familyRatio_nonneg m _)).trans
    exact le_add_of_nonneg_left zero_le_one
  calc
    _ ≤ C*(2:ℝ)^(-c*n)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := hrow he
    _ ≤ (C*((2:ℝ)^k/((n+1:ℕ):ℝ)^k))*evenForwardSum n :=
      mul_le_mul ((div_le_self (by positivity) hnR).trans (mul_le_mul_of_nonneg_left hb hC))
        hsum (Finset.sum_nonneg fun m _ => familyRatio_nonneg m _) (by positivity)
    _ = _ := by ring

def HasDirectNaturalAlternatingOrbit (W n : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w ∈ Finset.Icc W n, HasNaturalAlternatingAction w H

def OutsideDirectEvenFrontier (W n : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  H ∉ Set.range (configurationEmbedding n) ∧ ¬ HasEvenCriticalOrbitCover H ∧
    ¬ FitsDirectMarkerProfile H ∧ ¬ HasCommonFixedPoint H ∧
    ¬ HasDirectMixedPacketOrbits H ∧ ¬ HasDirectNaturalAlternatingOrbit W n H

theorem even_critical_cover_forward_bound : EvenFamilyPolynomialForwardBound
    (fun n H => HasEvenCriticalOrbitCover H ∧ H ∉ Set.range (configurationEmbedding n)) := by
  intro k
  obtain ⟨C,hC,hrow⟩ := even_noncanonical_orbit_profile_polynomial k
  refine ⟨C,hC,?_⟩
  filter_upwards [hrow] with n hrow
  intro hn
  have hm := familyRatio_mono n
    (P := fun H => HasEvenCriticalOrbitCover H ∧ H ∉ Set.range (configurationEmbedding n))
    (Q := fun H => HasEvenCriticalOrbitCharts H ∧ H ∉ Set.range (configurationEmbedding n))
    (fun _ x => ⟨x.1.hasOrbitCharts,x.2⟩)
  have h := hm.trans (hrow hn)
  exact h.trans (le_mul_of_one_le_right (by positivity) (one_le_evenForwardSum n))

theorem even_noncanonical_polynomial_of_direct_frontier (W : ℕ)
    (hbinary : EvenFamilyPolynomialForwardBound (fun _ H => IsDirectNoncriticalBinary H))
    (hmarker : EvenFamilyPolynomialForwardBound (fun _ H => HasDirectPositiveMarkerDefect H))
    (hpacket : EvenFamilyPolynomialForwardBound (fun _ H => HasDirectMixedPacketOrbits H))
    (halt : EvenFamilyPolynomialForwardBound (HasDirectNaturalAlternatingOrbit W))
    (houtside : EvenFamilyPolynomialForwardBound (OutsideDirectEvenFrontier W)) :
    EvenRemainderHasPolynomialForwardBounds := by
  have hfixed : EvenFamilyPolynomialForwardBound (fun _ H => HasCommonFixedPoint H) :=
    even_common_fixed_point_polynomial
  have hcovered := even_critical_cover_forward_bound.union
    (hmarker.union (hbinary.union (hfixed.union (hpacket.union (halt.union houtside)))))
  unfold EvenRemainderHasPolynomialForwardBounds
  change EvenFamilyPolynomialForwardBound (fun n H => H ∉ Set.range (configurationEmbedding n))
  apply hcovered.mono
  intro n hn H hH
  by_cases hc : HasEvenCriticalOrbitCover H
  · exact Or.inl ⟨hc,hH⟩
  apply Or.inr
  by_cases hm : HasDirectPositiveMarkerDefect H
  · exact Or.inl hm
  apply Or.inr
  by_cases hf : FitsDirectMarkerProfile H
  · exact Or.inl ⟨hf.isDirectFixedPointFreeBinary_of_zero_defect hn hm,hc⟩
  apply Or.inr
  by_cases hx : HasCommonFixedPoint H
  · exact Or.inl hx
  apply Or.inr
  by_cases hp : HasDirectMixedPacketOrbits H
  · exact Or.inl hp
  apply Or.inr
  by_cases ha : HasDirectNaturalAlternatingOrbit W n H
  · exact Or.inl ha
  exact Or.inr ⟨hH,hc,hf,hx,hp,ha⟩

theorem exists_even_direct_frontier_cutoff : ∃ W : ℕ, 5 ≤ W ∧
    (EvenFamilyPolynomialForwardBound (fun _ H => IsDirectNoncriticalBinary H) →
    EvenFamilyPolynomialForwardBound (fun _ H => HasDirectPositiveMarkerDefect H) →
    EvenFamilyPolynomialForwardBound (OutsideDirectEvenFrontier W) →
    EvenRemainderHasPolynomialForwardBounds) := by
  obtain ⟨W,hW⟩ := large_natural_alternating_orbit_recurrence
  refine ⟨max 5 W,le_max_left _ _,?_⟩
  intro hbinary hmarker houtside
  have hpacket : EvenFamilyPolynomialForwardBound (fun _ H => HasDirectMixedPacketOrbits H) := by
    apply EvenFamilyPolynomialForwardBound.of_exponential_average (C := 4) (c := 1/320) (by norm_num) (by norm_num)
    filter_upwards [mixed_packet_recurrence] with n h
    intro _
    rw [show -(1/320:ℝ)*n = -(n:ℝ)/320 by ring]
    exact h
  have halt : EvenFamilyPolynomialForwardBound (HasDirectNaturalAlternatingOrbit W) := by
    apply EvenFamilyPolynomialForwardBound.of_exponential_average (C := 1) (c := 1/256) (by norm_num) (by norm_num)
    filter_upwards [hW] with n hW
    intro _
    rw [one_mul,show -(1/256:ℝ)*n = -(n:ℝ)/256 by ring]
    exact hW
  apply even_noncanonical_polynomial_of_direct_frontier (max 5 W) hbinary hmarker hpacket _ houtside
  apply halt.mono
  intro n _ H h
  obtain ⟨w,hw,h⟩ := h
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hw
  exact ⟨w,Finset.mem_Icc.mpr ⟨(le_max_right ..).trans hlo,hhi⟩,h⟩

end Erdos1162
end M722

section M733
open Equiv

namespace Erdos1162

def HasCyclicFourOrEvenCriticalOrbitCover {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∀ x : Fin n, (∃ S ∈ regularCyclicFourSupports H, x ∈ S) ∨
    ∃ (i : Fin 6) (v : Fin (profileOrbitDegree i) ↪ Fin n),
      i.val < 4 ∧ x ∈ Set.range v ∧ InducesLocalAction H v (profileBlock i).group

private theorem transported_profileChart {n r a : ℕ} (he : 2*r+4*a = n)
    (H : Subgroup (Perm (Fin n))) (u : Fin a × MulZMod4 ↪ Fin n)
    (hact : ∀ g ∈ H, ∀ i, ∃ t : MulZMod4, ∀ z, g (u (i,z)) = u (i,t*z))
    (hfull : ∀ i t, ∃ g ∈ H, ∀ z, g (u (i,z)) = u (i,t*z))
    (hcover : ∀ x : Fin n, x ∉ Set.range u →
      ∃ (i : Fin 6) (v : Fin (profileOrbitDegree i) ↪ Fin n),
        i.val < 4 ∧ x ∈ Set.range v ∧ InducesLocalAction H v (profileBlock i).group) :
    HasRealizedMixedEvenCriticalProfile r a ((subgroupDegreeEquiv he).symm H) := by
  subst n
  change HasRealizedMixedEvenCriticalProfile r a H
  exact exists_criticalCyclicFourProfileChart H u hact hfull hcover

theorem HasCyclicFourOrEvenCriticalOrbitCover.hasRealizedProfile {n : ℕ}
    {H : Subgroup (Perm (Fin n))} (h : HasCyclicFourOrEvenCriticalOrbitCover H) (hn : Even n) :
    let a := Nat.card (regularCyclicFourSupports H)
    let r := n/2 - 2*a
    ∃ he : 2*r+4*a = n,
      HasRealizedMixedEvenCriticalProfile r a ((subgroupDegreeEquiv he).symm H) := by
  let a := Nat.card (regularCyclicFourSupports H)
  let r := n/2 - 2*a
  have he : 2*r+4*a = n := (regularCyclicFourSupports_even_degree H hn).symm
  obtain ⟨u,hu,hact,hfull⟩ := exists_regularCyclicFourPacket_complete_charts H
  refine ⟨he,transported_profileChart he H u hact hfull ?_⟩
  intro x hx
  rcases h x with ⟨S,hS,hxS⟩ | hcrit
  · obtain ⟨i,hi⟩ := (hu S).mp hS
    rw [← hi] at hxS
    obtain ⟨z,hz⟩ := hxS
    exact False.elim (hx ⟨(i,z),hz⟩)
  · exact hcrit

theorem HasCyclicFourOrEvenCriticalOrbitCover.regularSupportCount_pos {n : ℕ}
    {H : Subgroup (Perm (Fin n))} (h : HasCyclicFourOrEvenCriticalOrbitCover H)
    (hcrit : ¬ HasEvenCriticalOrbitCover H) : 0 < Nat.card (regularCyclicFourSupports H) := by
  by_contra hzero
  apply hcrit
  intro x
  rcases h x with ⟨S,hS,_⟩ | hx
  · let : Nonempty (regularCyclicFourSupports H) := ⟨⟨S,hS⟩⟩
    exact (hzero Nat.card_pos).elim
  · exact hx

end Erdos1162
end M733

section M735
open Equiv MulAction

namespace Erdos1162

def HasEvenCriticalOrbitAt {n : ℕ} (H : Subgroup (Perm (Fin n))) (x : Fin n) : Prop :=
  ∃ (i : Fin 6) (u : Fin (profileOrbitDegree i) ↪ Fin n),
    i.val < 4 ∧ x ∈ Set.range u ∧ InducesLocalAction H u (profileBlock i).group

def HasOddCriticalOrbitCover {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∀ x : Fin n, ∃ (i : Fin 6) (u : Fin (profileOrbitDegree i) ↪ Fin n),
    x ∈ Set.range u ∧ InducesLocalAction H u (profileBlock i).group

def IsDirectOddZeroDefectBinaryError (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  HasOrbitCutoff W H ∧ FitsDirectMarkerProfile H ∧ ¬ HasDirectPositiveMarkerDefect H ∧
    ¬ HasOddCriticalOrbitCover H

noncomputable def InducesLocalAction.actualOrbitEquiv {n b : ℕ}
    {H : Subgroup (Perm (Fin n))} {J : Subgroup (Perm (Fin b))}
    {u : Fin b ↪ Fin n} (h : InducesLocalAction H u J) (x : Fin b) :
    orbit J x ≃ orbit H (u x) := by
  let f (y : orbit J x) : orbit H (u x) := ⟨u y.val, by
    obtain ⟨a,ha⟩ := mem_orbit_iff.mp y.property
    obtain ⟨g,hg,he⟩ := h.2 a
    exact mem_orbit_iff.mpr ⟨⟨g,hg⟩, (he x).trans (congrArg u ha)⟩⟩
  refine Equiv.ofBijective f ⟨fun _ _ e => Subtype.ext (u.injective (congrArg Subtype.val e)),?_⟩
  intro y
  obtain ⟨g,hg⟩ := mem_orbit_iff.mp y.property
  obtain ⟨a,ha⟩ := h.1 g.val g.property
  exact ⟨⟨a.val x,mem_orbit_iff.mpr ⟨a,rfl⟩⟩,Subtype.ext ((ha x).symm.trans hg)⟩

private theorem InducesLocalAction.pullback_marked_action {n b v : ℕ}
    {H : Subgroup (Perm (Fin n))} {J : Subgroup (Perm (Fin b))}
    {L : Subgroup (Perm (Fin v))} {u : Fin b ↪ Fin n} {a : Fin v ↪ Fin n}
    (hext : InducesLocalAction H u J) (hmark : InducesLocalAction H a L)
    (hv : ∃ z : Fin v, a z ∈ Set.range u)
    (htrans : ∀ x y : Fin v, ∃ g : L, g.val x = y) :
    ∃ j : Fin v ↪ Fin b, (∀ y, u (j y) = a y) ∧ InducesLocalAction J j L := by
  classical
  obtain ⟨z,j,hj⟩ := hv
  have hex (y : Fin v) : ∃ k : Fin b, u k = a y := by
    obtain ⟨g,hg⟩ := htrans z y
    obtain ⟨p,hp,hpg⟩ := hmark.2 g
    obtain ⟨q,hq⟩ := hext.1 p hp
    refine ⟨q.val j,?_⟩
    rw [← hq j,hj,hpg z,hg]
  choose k hk using hex
  let e : Fin v ↪ Fin b := ⟨k,fun x y h => a.injective ((hk x).symm.trans ((congrArg u h).trans (hk y)))⟩
  refine ⟨e,hk,?_⟩
  constructor
  · intro q hq
    obtain ⟨p,hp,hextp⟩ := hext.2 ⟨q,hq⟩
    obtain ⟨g,hpg⟩ := hmark.1 p hp
    refine ⟨g,fun y => u.injective ?_⟩
    change u (q (k y)) = u (k (g.val y))
    rw [← hextp (k y),hk y,hpg y,hk]
  · intro g
    obtain ⟨p,hp,hpg⟩ := hmark.2 g
    obtain ⟨q,hq⟩ := hext.1 p hp
    refine ⟨q.val,q.property,fun y => u.injective ?_⟩
    change u (q.val (k y)) = u (k (g.val y))
    rw [← hq (k y),hk y,hpg y,hk]

theorem InducesLocalAction.evenCriticalOrbitAt_iff {n b : ℕ}
    {H : Subgroup (Perm (Fin n))} {J : Subgroup (Perm (Fin b))}
    {u : Fin b ↪ Fin n} (hext : InducesLocalAction H u J) (x : Fin b) :
    HasEvenCriticalOrbitAt H (u x) ↔ HasEvenCriticalOrbitAt J x := by
  constructor
  · rintro ⟨i,a,hi,⟨y,hy⟩,hmark⟩
    obtain ⟨j,hj,h⟩ := hext.pullback_marked_action hmark ⟨y,⟨x,hy.symm⟩⟩
      (profileBlock i).transitive
    exact ⟨i,j,hi,⟨y,u.injective ((hj y).trans hy)⟩,h⟩
  · rintro ⟨i,j,hi,⟨y,hy⟩,hmark⟩
    exact ⟨i,j.trans u,hi,⟨y,congrArg u hy⟩,hext.trans_support hmark⟩

theorem exists_marked_full_orbit {n v : ℕ} (H : Subgroup (Perm (Fin n))) (x : Fin n)
    (hcard : Nat.card (orbit H x) = v)
    (hfull : (MulAction.toPermHom H (orbit H x)).range = ⊤) :
    ∃ u : Fin v ↪ Fin n, Set.range u = orbit H x ∧ InducesLocalAction H u (symmetricBlock v) := by
  let e : Fin v ≃ orbit H x := (Finite.equivFinOfCardEq hcard).symm
  let u := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ orbit H x))
  have hrange : Set.range u = orbit H x := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact (e z).property
    · intro hy
      obtain ⟨z,hz⟩ := e.surjective ⟨y,hy⟩
      exact ⟨z,congrArg Subtype.val hz⟩
  have he (g : H) (y : Fin v) :
      g.val (u y) = u (e.symm.permCongrHom (MulAction.toPermHom H (orbit H x) g) y) := by
    change (g • e y).val = (e (e.symm (g • e y))).val
    rw [e.apply_symm_apply]
  refine ⟨u,hrange,?_⟩
  constructor
  · intro g hg
    exact ⟨⟨e.symm.permCongrHom (MulAction.toPermHom H (orbit H x) ⟨g,hg⟩),trivial⟩,
      he ⟨g,hg⟩⟩
  · intro a
    let p := e.permCongrHom a.val
    have hp : p ∈ (MulAction.toPermHom H (orbit H x)).range := by
      rw [hfull]
      trivial
    obtain ⟨g,hg⟩ := hp
    refine ⟨g.val,g.property,fun y => ?_⟩
    have heq := he g y
    rw [hg] at heq
    change g.val (u y) = u (e.permCongrHom.symm (e.permCongrHom a.val) y) at heq
    simpa only [MulEquiv.symm_apply_apply] using heq

theorem FitsDirectMarkerProfile.full_three_orbit {n : ℕ}
    {H : Subgroup (Perm (Fin n))} (h : FitsDirectMarkerProfile H)
    (x : Fin n) (hx : Nat.card (orbit H x) = 3) :
    (MulAction.toPermHom H (orbit H x)).range = ⊤ := by
  let o : orbitRel.Quotient H (Fin n) := Quotient.mk'' x
  rcases h o with hbin | hfull
  · obtain ⟨k,hk⟩ := orbit_card_pow_two_of_binary o hbin
    change Nat.card (orbit H x) = 2^k at hk
    rw [hx] at hk
    cases k with
    | zero => simp at hk
    | succ k => rw [pow_succ] at hk; omega
  · exact hfull.2

private theorem oddCriticalChart_of_card_one {n : ℕ} (H : Subgroup (Perm (Fin n))) (x : Fin n)
    (hx : Nat.card (orbit H x) = 1) :
    ∃ (i : Fin 6) (u : Fin (profileOrbitDegree i) ↪ Fin n),
      x ∈ Set.range u ∧ InducesLocalAction H u (profileBlock i).group := by
  let e : orbit H x ≃ Fin 1 := Finite.equivFinOfCardEq hx
  let : Subsingleton (orbit H x) := e.injective.subsingleton
  have hfull : (MulAction.toPermHom H (orbit H x)).range = ⊤ := by
    exact top_unique fun _ _ => ⟨1,Subsingleton.elim _ _⟩
  obtain ⟨u,hrange,hu⟩ := exists_marked_full_orbit H x hx hfull
  exact ⟨5,u,hrange.symm ▸ mem_orbit_self x,hu⟩

private theorem oddCriticalChart_of_card_three {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (h : FitsDirectMarkerProfile H) (x : Fin n) (hx : Nat.card (orbit H x) = 3) :
    ∃ (i : Fin 6) (u : Fin (profileOrbitDegree i) ↪ Fin n),
      x ∈ Set.range u ∧ InducesLocalAction H u (profileBlock i).group := by
  obtain ⟨u,hrange,hu⟩ := exists_marked_full_orbit H x hx (h.full_three_orbit x hx)
  exact ⟨4,u,hrange.symm ▸ mem_orbit_self x,hu⟩

theorem exists_uncovered_binary_movingPoint {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (hfit : FitsDirectMarkerProfile H) (hcrit : ¬ HasOddCriticalOrbitCover H) :
    ∃ x, 1 < Nat.card (orbit H x) ∧ Nat.card (orbit H x) ≠ 3 ∧ ¬ HasEvenCriticalOrbitAt H x := by
  classical
  unfold HasOddCriticalOrbitCover at hcrit
  obtain ⟨x,hx⟩ := not_forall.mp hcrit
  let : Nonempty (orbit H x) := ⟨⟨x,mem_orbit_self x⟩⟩
  have hp : 0 < Nat.card (orbit H x) := Nat.card_pos
  have h1 : Nat.card (orbit H x) ≠ 1 := fun h => hx (oddCriticalChart_of_card_one H x h)
  have h3 : Nat.card (orbit H x) ≠ 3 := fun h => hx (oddCriticalChart_of_card_three hfit x h)
  exact ⟨x,by omega,h3,fun he => hx (by
    obtain ⟨i,u,_,hxu,hu⟩ := he
    exact ⟨i,u,hxu,hu⟩)⟩

end Erdos1162
end M735

section M755
open scoped BigOperators Classical

namespace Erdos1162

theorem card_realized_mixedEvenCriticalProfile_le (r a : ℕ) :
    Nat.card {H // HasRealizedMixedEvenCriticalProfile r a H} ≤
      (2*r+4*a).descFactorial (4*a)*
      Nat.card (Σ p : ↥(profileFiber r false), ProfileLayout false p.val ×
        {J : Subgroup (ProfileActionProduct p × CyclicFourPower a) //
          HasFullMixedEvenCriticalProjections p a J}) := by
  classical
  let U := Fin (4*a) ↪ Fin (2*r+4*a)
  let P := ↥(profileFiber r false)
  let X := {H // HasRealizedMixedEvenCriticalProfile r a H}
  let F (p : P) := {J : Subgroup (ProfileActionProduct p × CyclicFourPower a) //
    HasFullMixedEvenCriticalProjections p a J}
  let C := U × (Σ p : P, ProfileLayout false p.val × F p)
  let build (c : C) := c.2.2.2.val.map (criticalCyclicFourChartHom c.1 c.2.1 c.2.2.1)
  have hc (H : X) : ∃ c : C, build c = H.val := by
    obtain ⟨u,p,l,J,hJ,hmap⟩ := H.property
    exact ⟨⟨u,p,l,J,hJ⟩,hmap⟩
  let encode (H : X) : C := (hc H).choose
  have hrecover (H : X) : build (encode H) = H.val := (hc H).choose_spec
  have hi : Function.Injective encode := fun H J h =>
    Subtype.ext ((hrecover H).symm.trans ((congrArg build h).trans (hrecover J)))
  have h := Nat.card_le_card_of_injective encode hi
  dsimp only [C,U] at h
  rwa [Nat.card_prod,Nat.card_eq_fintype_card (α := Fin _ ↪ Fin _),Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_fin] at h

theorem realized_mixedEvenCriticalProfile_ratio_le {r a : ℕ} (ha : 0 < a) :
    subgroupFamilyRatio (2*r+4*a) (HasRealizedMixedEvenCriticalProfile r a) ≤
      128*((2*r+4*a : ℕ)+1 : ℝ)^2*(2*((2*r+4*a : ℕ)+1 : ℝ))^(2*a+1)*
        (Nat.card (Submodule (ZMod 2) (Fin a → ZMod 2)) : ℝ)*
        (2 : ℝ)^(92-((2*r+4*a : ℕ) : ℝ)/4) := by
  classical
  let n := 2*r+4*a
  let R := r+2*a
  let T : ℝ := Nat.card (Submodule (ZMod 2) (Fin a → ZMod 2))
  let G : ℝ := Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2))
  let Z : ℝ := (2 : ℝ)^(92-(n : ℝ)/4)
  let P := ↥(profileFiber r false)
  let F (p : P) := {J : Subgroup (ProfileActionProduct p × CyclicFourPower a) //
    HasFullMixedEvenCriticalProjections p a J}
  let W := ∑ p ∈ profileFiber r false, profileWeight p
  let W' := ∑ p ∈ profileFiber R false, profileWeight p
  have hn : n/2 = R := by dsimp only [n,R]; omega
  have hε : decide (n %2=1) = false := by
    have h : n %2 = 0 := by dsimp only [n]; omega
    simp [h]
  have hbenchmark : subgroupCountBenchmark n = (n.factorial : ℝ)*G*W' := by
    rw [benchmark_eq_profileWeight_sum,hn,hε]
  have hfactorial : n.descFactorial (4*a)*(2*r).factorial = n.factorial := by
    have hsub : n-4*a = 2*r := by dsimp only [n]; omega
    rw [mul_comm,← hsub,Nat.factorial_mul_descFactorial (by dsimp only [n]; omega)]
  have hprofile (p : P) : (Nat.card (F p) : ℝ) ≤ 64*T*((n : ℝ)+1)^2*Z*G := by
    have hc : Fintype.card (EvenQuadraticBlock p) ≤ r := by
      rw [← Nat.card_eq_fintype_card,card_evenQuadraticBlock]
      have hp := (mem_profileFiber.mp p.property).2
      unfold profileRank lightDegree at hp
      omega
    have hbound := card_fullMixedEvenCriticalProjections_le ha p
    have hpoly : ((r : ℝ)+a+1)*(Fintype.card (EvenQuadraticBlock p)+1) ≤ ((n : ℝ)+1)^2 := by
      rw [pow_two]
      have hr : (r : ℝ)+a+1 ≤ (n : ℝ)+1 := by
        exact_mod_cast (show r+a+1 ≤ n+1 by dsimp only [n]; omega)
      have hc' : (Fintype.card (EvenQuadraticBlock p) : ℝ)+1 ≤ (n : ℝ)+1 := by
        exact_mod_cast (show Fintype.card (EvenQuadraticBlock p)+1 ≤ n+1 by dsimp only [n]; omega)
      exact mul_le_mul hr hc' (by positivity) (by positivity)
    have hz : (2 : ℝ)^(92-(r+2*a : ℝ)/2) = Z := by
      dsimp only [Z,n]
      push_cast
      congr 1
      ring
    rw [hz] at hbound
    apply hbound.trans
    dsimp only [T,G,R]
    calc
      _ = 64*(Nat.card (Submodule (ZMod 2) (Fin a → ZMod 2)) : ℝ)*
          (((r : ℝ)+a+1)*(Fintype.card (EvenQuadraticBlock p)+1))*Z*
          Nat.card (Submodule (ZMod 2) (Fin (r+2*a) → ZMod 2)) := by ring
      _ ≤ _ := by gcongr
  have hraw := card_realized_mixedEvenCriticalProfile_le r a
  have hraw' : (Nat.card {H // HasRealizedMixedEvenCriticalProfile r a H} : ℝ) ≤
      (n.descFactorial (4*a) : ℝ)*Nat.card (Σ p : P,ProfileLayout false p.val × F p) := by
    exact_mod_cast hraw
  have hcount : (Nat.card {H // HasRealizedMixedEvenCriticalProfile r a H} : ℝ) ≤
      (n.factorial : ℝ)*(64*T*((n : ℝ)+1)^2*Z*G)*W := by
    apply hraw'.trans
    rw [Nat.card_sigma,Nat.cast_sum]
    simp only [Nat.card_prod,Nat.cast_mul]
    simp_rw [card_profileLayout (R := r) (ε := false) (hp := Subtype.property _)]
    calc
      _ ≤ (n.descFactorial (4*a) : ℝ)*∑ p : P,
          ((2*r).factorial : ℝ)*profileWeight p.val*(64*T*((n : ℝ)+1)^2*Z*G) := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hprofile p)
          (mul_nonneg (by positivity) (profileWeight_pos p.val).le)
      _ = _ := by
        rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_coe_sort]
        have hfac := congrArg (fun m : ℕ => (m : ℝ)) hfactorial
        push_cast at hfac
        rw [← hfac]
        change _ = _*_*W
        dsimp only [W]
        ring
  have hweights : W ≤ 2*(2*((n : ℝ)+1))^(2*a+1)*W' := by
    have h := profileWeight_sum_le_shifted r (2*a) false false
    apply h.trans
    have hbase : 2*((R : ℝ)+1) ≤ 2*((n : ℝ)+1) := by
      exact_mod_cast (show 2*(R+1) ≤ 2*(n+1) by dsimp only [R,n]; omega)
    have hW : 0 ≤ W' := Finset.sum_nonneg fun p _ => (profileWeight_pos p).le
    apply mul_le_mul_of_nonneg_right _ hW
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    convert hbase using 1
    ring
  change subgroupFamilyRatio n _ ≤ 128*((n : ℝ)+1)^2*(2*((n : ℝ)+1))^(2*a+1)*T*Z
  rw [subgroupFamilyRatio]
  apply (div_le_iff₀ (subgroupCountBenchmark_pos n)).mpr
  apply (hcount.trans (mul_le_mul_of_nonneg_left hweights (by positivity))).trans_eq
  rw [hbenchmark]
  ring

end Erdos1162
end M755
