import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P03
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P07
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P13
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P17
import Conjectures.Erdos.P1162.P21
import Conjectures.Erdos.P1162.P22
import Conjectures.Erdos.P1162.P24
import Conjectures.Erdos.P1162.P26
import Conjectures.Erdos.P1162.P29
import Conjectures.Erdos.P1162.P31
import Conjectures.Erdos.P1162.P33
import Conjectures.Erdos.P1162.P34
import Conjectures.Erdos.P1162.P35
import Conjectures.Erdos.P1162.P36
import Conjectures.Erdos.P1162.P41
import Conjectures.Erdos.P1162.P42
import Conjectures.Erdos.P1162.P43
import Conjectures.Erdos.P1162.P44
import Conjectures.Erdos.P1162.P45
import Conjectures.Erdos.P1162.P46
import Conjectures.Erdos.P1162.P47
import Conjectures.Erdos.P1162.P48
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M338
namespace Erdos1162

open Equiv BinaryPermutationGeneration ExtraspecialBlock ExtraspecialBinaryModule

set_option maxRecDepth 12000 in
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

namespace ExtraspecialBinaryModule

set_option maxRecDepth 12000 in
private theorem rowCount_checked : ∀ i : Fin 15,
    (codedSpan (moduleBasis i)).Nodup ∧
      ((codedSpan (moduleBasis i)).length = 32 → i = 9) := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem card_stable_row
    (M : Submodule (ZMod 2) BinaryEightRows) {i : Fin 15}
    (hi : ∀ a : BitVec 8, vector a ∈ M ↔ inMask (moduleMask i) a = true) :
    Nat.card M = (codedSpan (moduleBasis i)).length :=
  card_of_codedSpan M (moduleBasis i) (rowCount_checked i).1
    (fun a => (hi a).trans (inMask_span a _))

set_option maxRecDepth 12000 in
private def p338_productPairs (j : Fin 3) : List (BitVec 8 × BitVec 8) := ![
  [(3,15),(3,86),(12,15),(12,86),(48,51),(48,86),(85,86),(149,149)],
  [(3,15),(3,85),(12,15),(12,85),(48,51),(48,85),(85,85),(149,150)],
  [(3,3),(12,12),(48,48),(85,3),(85,12),(85,48),(85,192),(149,192)]]
  j

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private theorem productPairs_checked : ∀ j : Fin 3,
    ((p338_productPairs j).all fun ab => inMask (moduleMask 9) ab.1) = true ∧
      spanMask ((p338_productPairs j).map fun ab => ab.1 &&& ab.2) = BitVec.allOnes 256 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private theorem productPairs_cover : ∀ i : Fin 15, 8 < (codedSpan (moduleBasis i)).length →
    ∃ j : Fin 3, ((p338_productPairs j).all fun ab => inMask (moduleMask i) ab.2) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
theorem eq_top_of_k13_products
    (K S P : Submodule (ZMod 2) BinaryEightRows)
    (hK : Stable finBlock K) (hS : Stable finBlock S)
    (hKcard : Nat.card K = 32) (hScard : 8 < Nat.card S)
    (hP : ∀ a ∈ K, ∀ b ∈ S, a*b ∈ P) : P = ⊤ := by
  obtain ⟨k,hk⟩ := exists_moduleMask K hK
  obtain ⟨i,hi⟩ := exists_moduleMask S hS
  have hk9 : k = 9 := (rowCount_checked k).2 ((card_stable_row K hk).symm.trans hKcard)
  subst k
  obtain ⟨j,hj⟩ := productPairs_cover i (card_stable_row S hi ▸ hScard)
  obtain ⟨hjK,hspan⟩ := productPairs_checked j
  apply top_unique
  intro v _
  obtain ⟨a,rfl⟩ := vector_surjective v
  have ha : inMask (spanMask ((p338_productPairs j).map fun ab => ab.1 &&& ab.2)) a = true := by
    rw [hspan]
    change (BitVec.allOnes 256).getLsbD a.toNat = true
    rw [BitVec.getLsbD_allOnes, decide_eq_true_eq]
    exact a.isLt
  apply codedSpan_mem P _ ?_ a ((inMask_span _ _).mp ha)
  intro p hp
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := List.mem_map.mp hp
  rw [vector_and]
  exact hP _ ((hk x).mpr (List.all_eq_true.mp hjK (x,y) hxy))
    _ ((hi y).mpr (List.all_eq_true.mp hj (x,y) hxy))

end ExtraspecialBinaryModule

namespace CyclicBlockCoordinates

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))

set_option maxRecDepth 12000 in
theorem normalGen_le_three_of_inner_extraspecial_k13
    (hU : IsPGroup 2 U) (hrank : 6 ≤ Group.rank F.blockPerm.range)
    (hTop : E.blockPerm.range = finBlock) (hKcard : Nat.card E.blockKernel = 32)
    (A : Subgroup U) [A.Normal] (hA : A ≤ F.blockKernel) : normalGenerationNumber A ≤ 3 := by
  have hT := hU.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  have hKrank := (E.extraspecial_rank_six_card_profile hT hTop hrank).1
  apply F.normalGen_le_of_top_module_seeds A hA
  exact E.generated_three_of_large_extraspecial_top_kernel hT hTop hKrank
    (by rw [hKcard]; decide) _ (F.normalSpace_stable A hA)

omit [Finite X] in

set_option maxRecDepth 12000 in
theorem finrank_le_eleven_of_inner_extraspecial_k13_not_generated_two
    (hTop : E.blockPerm.range = finBlock) (hKcard : Nat.card E.blockKernel = 32)
    (W : Submodule (ZMod 2) (I → ZMod 2)) (hW : Stable F.blockPerm.range W)
    (hwide : ¬ Generated F.blockPerm.range W 2) : Module.finrank (ZMod 2) W ≤ 11 := by
  by_contra! hdim
  let K := E.normalSpace E.blockKernel le_rfl
  let S := E.pairSumLayer W
  let L := E.pairConstantLayer W
  let P := Submodule.span (ZMod 2) (E.pairProducts W)
  have hK : Stable finBlock K := by
    rw [← hTop]
    exact E.normalSpace_stable E.blockKernel le_rfl
  have hS : Stable finBlock S := by
    rw [← hTop]
    exact E.pairSumLayer_stable hW
  have hKcard' : Nat.card K = 32 :=
    (E.card_normalSpace_eq E.blockKernel le_rfl).trans hKcard
  have hL : Module.finrank (ZMod 2) L ≤ 8 := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le L
  have hsum : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L :=
    E.finrank_eq_pairSumLayer_add_pairConstantLayer W
  have hScard : 8 < Nat.card S := by
    have hSdim : 4 ≤ Module.finrank (ZMod 2) S := by omega
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    exact (by decide : 8 < 2^4).trans_le (Nat.pow_le_pow_right (by decide) hSdim)
  have hP : P = ⊤ := eq_top_of_k13_products K S P hK hS hKcard' hScard
    (fun a ha b hb => Submodule.subset_span ⟨a,ha,b,hb,rfl⟩)
  have hs : Generated E.blockPerm.range S 2 := hTop ▸ generated_two S hS
  apply hwide
  have hw := E.generated_of_pair_layers_with_products W hW (b := 0) hs
    ⟨Fin.elim0, by
      change L ≤ _ ⊔ P
      rw [hP, sup_top_eq]
      exact le_top⟩
  exact hw

omit [Finite X] in

set_option maxRecDepth 12000 in
theorem kernel_finrank_le_eleven_of_inner_extraspecial_k13
    (hTop : E.blockPerm.range = finBlock) (hKcard : Nat.card E.blockKernel = 32)
    (hhead : 3 ≤ normalGenerationNumber F.blockKernel) :
    Module.finrank (ZMod 2) (F.normalSpace F.blockKernel le_rfl) ≤ 11 := by
  apply F.finrank_le_eleven_of_inner_extraspecial_k13_not_generated_two E hTop hKcard
    _ (F.normalSpace_stable F.blockKernel le_rfl)
  intro h
  have hhead' := F.normalGen_le_of_top_module_seeds F.blockKernel le_rfl h
  omega

end CyclicBlockCoordinates
end Erdos1162
end M338

section M345
namespace Erdos1162.ExtraspecialK14

open Equiv BinaryPermutationGeneration ExtraspecialBinaryModule
open ExtraspecialBlock (finBlock)

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

theorem physicalLayers_injective : Function.Injective (physicalLayers F) := by
  intro f g h
  funext x
  obtain ⟨⟨i,a⟩,rfl⟩ := F.coordinateEquiv.surjective x
  have h0 : f (F.coordinateEquiv (i,0)) = g (F.coordinateEquiv (i,0)) := congrFun (congrArg Prod.fst h) i
  have hsum : f (F.coordinateEquiv (i,0)) + f (F.coordinateEquiv (i,1)) =
      g (F.coordinateEquiv (i,0)) + g (F.coordinateEquiv (i,1)) := congrFun (congrArg Prod.snd h) i
  rcases (show ∀ a : ZMod 2, a=0 ∨ a=1 by decide +kernel) a with rfl | rfl
  · exact h0
  · rw [h0] at hsum
    exact add_left_cancel hsum

theorem three_orbit_witnesses_of_state [Finite X]
    (hzero : F.zeroLiftTop = ⊤) (htop : F.blockPerm.range = finBlock)
    (hK : ∀ a : BitVec 8, vector a ∈ F.normalSpace F.blockKernel le_rfl ↔ inMask k14Masks.1 a = true)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : M.map (physicalLayers F) = state)
    (hcard : Nat.card (binaryAugmentation U M) ≤ 64) :
    ∀ v : X → ZMod 2, v ∉ M → ∃ u : Fin 3 → U, ∀ i j, i ≠ j →
      shift (u i) v + shift (u j) v ∉ binaryAugmentation U M := by
  have hAug := map_augmentation_eq_radical_of_card_le F hzero htop hK M hM.ge hcard
  obtain ⟨u,hu⟩ := exists_actual_separated_three_rows_outside_state F hzero htop hK
  intro v hv
  have hv' : physicalLayers F v ∉ state := by
    rw [← hM]
    intro he
    obtain ⟨w,hw,hwv⟩ := Submodule.mem_map.mp he
    exact hv (physicalLayers_injective F hwv ▸ hw)
  refine ⟨u,fun i j hij h => ?_⟩
  have hmap : physicalLayers F (shift (u i) v + shift (u j) v) ∈ radical := by
    rw [← hAug]
    exact Submodule.mem_map.mpr ⟨_,h,rfl⟩
  have he : shift (u i) v + shift (u j) v = shift (u i) v - shift (u j) v :=
    funext fun x => (show ∀ a b : ZMod 2, a+b=a-b by decide +kernel) _ _
  rw [he,map_sub] at hmap
  exact hu v hv' i j hij hmap

end Erdos1162.ExtraspecialK14
end M345

section M353
namespace Erdos1162.ExtraspecialOuterCarry

open Equiv ExtraspecialBinaryModule ExtraspecialK14

private theorem stateLow_check : ∀ a : Fin 256,
    BitVec.ofFin a ∈ codedSpan stateLow ↔ (∑ i, vector (BitVec.ofFin a) i) = 0 := by
  decide +kernel

private theorem stateHigh_check : ∀ a : Fin 256,
    BitVec.ofFin a ∈ codedSpan stateHigh ↔ inMask k14Masks.1 (BitVec.ofFin a) = true := by
  decide +kernel

private theorem radicalLow_check : ∀ a : Fin 256,
    BitVec.ofFin a ∈ codedSpan radicalLow ↔
      ((codedSpan stateHigh).all fun w => decide ((∑ i, vector w i * vector (BitVec.ofFin a) i) = 0)) =
        true := by
  decide +kernel

private theorem radicalHigh_check : ∀ a : Fin 256,
    BitVec.ofFin a ∈ codedSpan radicalHigh ↔ inMask k14Masks.2 (BitVec.ofFin a) = true := by
  decide +kernel

private theorem stateLow_mem_iff (v : Layer) :
    v ∈ submoduleOfCodes stateLow ↔ (∑ i, v i) = 0 := by
  obtain ⟨a,rfl⟩ := vector_surjective v
  rw [mem_submoduleOfCodes]
  simpa only [BitVec.ofFin_toFin] using stateLow_check a.toFin

private theorem stateHigh_mem_iff (v : Layer) :
    v ∈ submoduleOfCodes stateHigh ↔ carryMaskMem k14Masks.1 v := by
  apply (carryMaskMem_iff (M := submoduleOfCodes stateHigh) ?_).symm
  intro a
  rw [mem_submoduleOfCodes]
  simpa only [BitVec.ofFin_toFin] using stateHigh_check a.toFin

private theorem radicalLow_mem_iff (v : Layer) :
    v ∈ submoduleOfCodes radicalLow ↔ orthogonalK14 v := by
  obtain ⟨a,rfl⟩ := vector_surjective v
  rw [mem_submoduleOfCodes]
  have hc := radicalLow_check a.toFin
  rw [BitVec.ofFin_toFin] at hc
  rw [hc]
  constructor
  · intro h w hw
    have hm := stateHigh_check w.toFin
    rw [BitVec.ofFin_toFin] at hm
    exact of_decide_eq_true (List.all_eq_true.mp h w (hm.mpr hw))
  · intro h
    apply List.all_eq_true.mpr
    intro w hw
    have hm := stateHigh_check w.toFin
    rw [BitVec.ofFin_toFin] at hm
    exact decide_eq_true (h w (hm.mp hw))

private theorem radicalHigh_mem_iff (v : Layer) :
    v ∈ submoduleOfCodes radicalHigh ↔ carryMaskMem k14Masks.2 v := by
  apply (carryMaskMem_iff (M := submoduleOfCodes radicalHigh) ?_).symm
  intro a
  rw [mem_submoduleOfCodes]
  simpa only [BitVec.ofFin_toFin] using radicalHigh_check a.toFin

variable {X : Type} {U : Subgroup (Perm X)} (E : CyclicBlockCoordinates U 2 (Fin 8))

private theorem physicalLayers_eq (v : X → ZMod 2) :
    physicalLayers E v =
      (zeroLayer (E.octetPointCoordinates v),sumLayer (E.octetPointCoordinates v)) := by
  apply Prod.ext <;> funext i
  · change v (E.coordinateEquiv (i,0)) = v (E.octetPointLabels.symm (eightPairPointIndex (i,0)))
    rw [E.octetPointLabels_symm_eightPairPointIndex]
  · change v (E.coordinateEquiv (i,0)) + v (E.coordinateEquiv (i,1)) =
      v (E.octetPointLabels.symm (eightPairPointIndex (i,0))) +
        v (E.octetPointLabels.symm (eightPairPointIndex (i,1)))
    rw [E.octetPointLabels_symm_eightPairPointIndex,E.octetPointLabels_symm_eightPairPointIndex]

theorem pointState_iff_physicalLayers (v : X → ZMod 2) :
    pointState (E.octetPointCoordinates v) ↔ physicalLayers E v ∈ state := by
  rw [pointState_iff_zeroLayer_sumLayer,physicalLayers_eq E]
  simp only [state,Submodule.mem_prod,stateLow_mem_iff,stateHigh_mem_iff]

theorem pointRadical_iff_physicalLayers (v : X → ZMod 2) :
    pointRadical (E.octetPointCoordinates v) ↔ physicalLayers E v ∈ radical := by
  rw [pointRadical_iff_zeroLayer_sumLayer,physicalLayers_eq E]
  simp only [radical,Submodule.mem_prod,radicalLow_mem_iff,radicalHigh_mem_iff]

end Erdos1162.ExtraspecialOuterCarry
end M353

section M387
namespace Erdos1162.RegularOuterCarry

open Equiv BinaryPermutationGeneration

def fullConstantStateColumnMasks : Fin 12 → ℕ :=
  ![65280,43520,52224,61440,32896,16448,8224,4112,2056,1028,514,257]

def fullConstantRadicalColumnMasks : Fin 8 → ℕ :=
  ![65280,33153,16705,8481,4369,2313,1285,771]

def fullConstantStateColumns (j : Fin 12) : Vector := digitVector 16 (fullConstantStateColumnMasks j)

def fullConstantRadicalColumns (j : Fin 8) : Vector := digitVector 16 (fullConstantRadicalColumnMasks j)

private def pointChecks {n : ℕ} (rows : Fin n → BitVec 16) : Vector →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  LinearMap.pi fun j => (rowFunctional (rows j)).comp layerCoordinateMap

private theorem pointChecks_ker {n : ℕ} (rows : Fin n → BitVec 16) :
    (pointChecks rows).ker = (annihilatorSpace rows).comap layerCoordinateMap := by
  ext v
  rw [LinearMap.mem_ker,Submodule.mem_comap,mem_annihilatorSpace,funext_iff]
  rfl

private theorem range_eq_ker_of_projection {d m n : ℕ}
    (D : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2))
    (L : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (A : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (C : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2))
    (hD : A.comp D = 0) (hDC : D.comp L + C.comp A = LinearMap.id) : D.range = A.ker := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun hD a)
  · intro v hv
    refine ⟨L v,?_⟩
    have he := DFunLike.congr_fun hDC v
    change D (L v) + C (A v) = v at he
    rwa [LinearMap.mem_ker.mp hv,map_zero,add_zero] at he

private def stateCoordinates : Vector →ₗ[ZMod 2] (Fin 12 → ZMod 2) :=
  linearMapOfCodes 12 ![2048,1024,512,265,128,69,35,30,0,0,0,9,0,5,3,14]

private def p387_radicalCoordinates : Vector →ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  linearMapOfCodes 8 ![0,128,64,32,16,8,4,3,0,0,0,0,0,0,0,1]

private def stateQuotientSection : (Fin 4 → ZMod 2) →ₗ[ZMod 2] Vector :=
  linearMapOfCodes 16 ![256,768,1280,4352]

private def radicalQuotientSection : (Fin 8 → ZMod 2) →ₗ[ZMod 2] Vector :=
  linearMapOfCodes 16 ![257,512,1024,2048,4096,8192,16384,32512]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in

theorem affinePairSumPointSpace_eq_span :
    affinePairSumPointSpace = Submodule.span (ZMod 2) (Set.range fullConstantStateColumns) := by
  let D : (Fin 12 → ZMod 2) →ₗ[ZMod 2] Vector := linearMapOfCodes 16 fullConstantStateColumnMasks
  have hD : (pointChecks affinePairSumRows).comp D = 0 := by
    apply (Pi.basisFun _ _).ext
    simp only [Pi.basisFun_apply]
    decide +kernel
  have hI : D.comp stateCoordinates + stateQuotientSection.comp (pointChecks affinePairSumRows) =
      LinearMap.id := by
    apply (Pi.basisFun _ _).ext
    simp only [Pi.basisFun_apply]
    decide +kernel
  have hker : (pointChecks affinePairSumRows).ker = affinePairSumPointSpace := pointChecks_ker _
  rw [← hker, ← range_eq_ker_of_projection D _ _ _ hD hI]
  exact range_linearMapOfCodes 16 fullConstantStateColumnMasks

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in

theorem constantPairSumPointSpace_eq_span :
    constantPairSumPointSpace = Submodule.span (ZMod 2) (Set.range fullConstantRadicalColumns) := by
  let D : (Fin 8 → ZMod 2) →ₗ[ZMod 2] Vector := linearMapOfCodes 16 fullConstantRadicalColumnMasks
  have hD : (pointChecks constantPairSumRows).comp D = 0 := by
    apply (Pi.basisFun _ _).ext
    simp only [Pi.basisFun_apply]
    decide +kernel
  have hI : D.comp p387_radicalCoordinates + radicalQuotientSection.comp (pointChecks constantPairSumRows) =
      LinearMap.id := by
    apply (Pi.basisFun _ _).ext
    simp only [Pi.basisFun_apply]
    decide +kernel
  have hker : (pointChecks constantPairSumRows).ker = constantPairSumPointSpace := pointChecks_ker _
  rw [← hker, ← range_eq_ker_of_projection D _ _ _ hD hI]
  exact range_linearMapOfCodes 16 fullConstantRadicalColumnMasks

def carryPairLabel (j : Fin 8) : Fin 8 :=
  ⟨((pairLabel j 0).val + 2 * (pairLabel j 1).val + 4 * (pairLabel j 2).val) % 8,
    Nat.mod_lt _ (by decide)⟩

def carryPointLabels : Fin 16 ≃ Fin 16 where
  toFun q := let (j,b) := eightPairPointIndex.symm q
    eightPairPointIndex (carryPairLabel j,b)
  invFun := BinaryRegularParityZeroOrbitWitness.carryPointLabel
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def pointPairSum : Vector →ₗ[ZMod 2] BinaryEightRows where
  toFun v i := v (Fin.castAdd 8 (carryPairLabel i)) + v (Fin.natAdd 8 (carryPairLabel i))
  map_add' x y := by
    funext i
    exact add_add_add_comm _ _ _ _
  map_smul' c v := by
    funext i
    exact (mul_add c _ _).symm

private def sumLayerChecks : BinaryEightRows →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
  linearMapOfCodes 4 ![1,7,5,11,9,15,13,3]

private theorem sumLayerChecks_ker : sumLayerChecks.ker = BinaryRankTenSplitRows.Regular.innerKernel := by
  let D : (Fin 4 → ZMod 2) →ₗ[ZMod 2] BinaryEightRows := linearMapOfCodes 8 ![135,75,45,30]
  let L : BinaryEightRows →ₗ[ZMod 2] (Fin 4 → ZMod 2) := linearMapOfCodes 4 ![0,0,0,0,8,4,2,1]
  let C : (Fin 4 → ZMod 2) →ₗ[ZMod 2] BinaryEightRows := linearMapOfCodes 8 ![1,6,5,15]
  have hD : sumLayerChecks.comp D = 0 := by
    apply (Pi.basisFun _ _).ext
    simp only [Pi.basisFun_apply]
    decide +kernel
  have hI : D.comp L + C.comp sumLayerChecks = LinearMap.id := by
    apply (Pi.basisFun _ _).ext
    simp only [Pi.basisFun_apply]
    decide +kernel
  exact (range_eq_ker_of_projection D L sumLayerChecks C hD hI).symm

theorem affinePairSumPointSpace_eq_comap_innerKernel :
    affinePairSumPointSpace = BinaryRankTenSplitRows.Regular.innerKernel.comap pointPairSum := by
  have hchecks : sumLayerChecks.comp pointPairSum = pointChecks affinePairSumRows := by
    apply (Pi.basisFun _ _).ext
    simp only [Pi.basisFun_apply]
    decide +kernel
  have hker : (pointChecks affinePairSumRows).ker = affinePairSumPointSpace := pointChecks_ker _
  rw [← hker,← hchecks,LinearMap.ker_comp,sumLayerChecks_ker]

theorem mem_affinePairSumPointSpace_iff_pairSum (v : Vector) :
    v ∈ affinePairSumPointSpace ↔ pointPairSum v ∈ BinaryRankTenSplitRows.Regular.innerKernel := by
  rw [affinePairSumPointSpace_eq_comap_innerKernel,Submodule.mem_comap]

private theorem carryPointLabels_zero : ∀ i : Fin 8,
    carryPointLabels (eightPairPointIndex (i,0)) = Fin.castAdd 8 (carryPairLabel i) := by
  decide +kernel

private theorem carryPointLabels_one : ∀ i : Fin 8,
    carryPointLabels (eightPairPointIndex (i,1)) = Fin.natAdd 8 (carryPairLabel i) := by
  decide +kernel

private theorem pointPairSum_carryPointCoordinates {I : Type} {T : Subgroup (Perm I)}
    (E : CyclicBlockCoordinates T 2 (Fin 8)) (v : I → ZMod 2) :
    pointPairSum (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
      (E.octetPointLabels.trans carryPointLabels).symm v) = E.pairSum v := by
  funext i
  change v ((E.octetPointLabels.trans carryPointLabels).symm (Fin.castAdd 8 (carryPairLabel i))) +
    v ((E.octetPointLabels.trans carryPointLabels).symm (Fin.natAdd 8 (carryPairLabel i))) =
    v (E.coordinateEquiv (i,0)) + v (E.coordinateEquiv (i,1))
  rw [← carryPointLabels_zero, ← carryPointLabels_one]
  simp only [Equiv.symm_trans_apply, Equiv.symm_apply_apply,
    E.octetPointLabels_symm_eightPairPointIndex]

theorem map_carryPointCoordinates_eq_affinePairSumPointSpace_of_pair_layers
    {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))
    (M : Submodule (ZMod 2) (I → ZMod 2))
    (hL : E.pairConstantLayer M = ⊤) (hS : E.pairSumLayer M = BinaryRankTenSplitRows.Regular.innerKernel) :
    M.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
      (E.octetPointLabels.trans carryPointLabels).symm).toLinearMap = affinePairSumPointSpace := by
  let L := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (E.octetPointLabels.trans carryPointLabels).symm
  have hw (v : I → ZMod 2) : v ∈ M ↔ E.pairSum v ∈ BinaryRankTenSplitRows.Regular.innerKernel := by
    rw [← hS]
    constructor
    · exact fun hv => Submodule.mem_map.mpr ⟨v,hv,rfl⟩
    · rintro ⟨w,hw,he⟩
      have hz : v-w ∈ E.pairSum.ker := by
        rw [LinearMap.mem_ker,map_sub,he,sub_self]
      rw [E.pairSum_ker_eq_range_pairConstant] at hz
      obtain ⟨q,hq⟩ := hz
      have hqL : q ∈ E.pairConstantLayer M := hL.symm ▸ Submodule.mem_top
      have hk : v-w ∈ M := hq ▸ hqL
      simpa only [sub_add_cancel] using M.add_mem hk hw
  ext v
  rw [mem_affinePairSumPointSpace_iff_pairSum]
  constructor
  · rintro ⟨w,hw',rfl⟩
    change pointPairSum (L w) ∈ _
    rw [pointPairSum_carryPointCoordinates]
    exact (hw w).mp hw'
  · intro hv
    let w := L.symm v
    have he : L w = v := L.apply_symm_apply v
    refine Submodule.mem_map.mpr ⟨w,(hw w).mpr ?_,he⟩
    rw [← pointPairSum_carryPointCoordinates,he]
    exact hv

theorem normalSpace_reindexBlocks_eq_affinePairSumPointSpace_of_pair_layers
    {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) (B : Subgroup U) (hB : B ≤ F.blockKernel)
    (hL : E.pairConstantLayer (F.normalSpace B hB) = ⊤)
    (hS : E.pairSumLayer (F.normalSpace B hB) = BinaryRankTenSplitRows.Regular.innerKernel) :
    (F.relabelBlocks (E.octetPointLabels.trans carryPointLabels)).normalSpace B
      ((F.top_ker_reindexBlocks (E.octetPointLabels.trans carryPointLabels)).symm ▸ hB) = affinePairSumPointSpace :=
  (F.normalSpace_reindexBlocks (E.octetPointLabels.trans carryPointLabels) B hB).trans
    (map_carryPointCoordinates_eq_affinePairSumPointSpace_of_pair_layers E _ hL hS)

private def columnDisplacement (i : Fin 6) (j : Fin 12) : Vector :=
  fun x => fullConstantStateColumns j (affineFlipGenerator i x) + fullConstantStateColumns j x

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem displacements_in_radical : ∀ i j,
    pointChecks constantPairSumRows (columnDisplacement i j) = 0 := by
  decide +kernel

private def radicalWitness (j : Fin 8) : List (Fin 6 × Fin 12) := ![
  [(3,1)], [(0,2),(3,10),(4,8)], [(4,9),(5,5)], [(3,10),(5,6)],
  [(5,7)], [(3,10),(4,8)], [(4,9)], [(3,10)] ] j

private theorem radicalWitness_checked : ∀ j : Fin 8,
    ((radicalWitness j).map fun p => columnDisplacement p.1 p.2).sum = fullConstantRadicalColumns j := by
  decide +kernel

private theorem shift_eq_affineFlipGenerator {G : Subgroup (Perm (Fin 16))} (g : Fin 6 → G)
    (hg : ∀ i x, (g i).val x = affineFlipGenerator i x) (i : Fin 6) (v : Vector) :
    shift (g i) v = fun x => v (affineFlipGenerator i x) := by
  funext x
  change v (((g i)⁻¹ : G).val x) = v (affineFlipGenerator i x)
  apply congrArg v
  apply (g i).val.injective
  change (g i).val ((g i).val.symm x) = (g i).val (affineFlipGenerator i x)
  rw [Equiv.apply_symm_apply,hg,generator_involution]

theorem binaryAugmentation_affinePairSumPointSpace_eq_radical_of_generators
    {G : Subgroup (Perm (Fin 16))} (g : Fin 6 → G)
    (hg : ∀ i x, (g i).val x = affineFlipGenerator i x)
    (hGen : Subgroup.closure (Set.range g) = ⊤)
    (hStable : Stable G affinePairSumPointSpace) :
    binaryAugmentation G affinePairSumPointSpace = constantPairSumPointSpace := by
  apply le_antisymm
  · apply binaryAugmentation_le_of_spanning_displacements hStable g hGen fullConstantStateColumns
      affinePairSumPointSpace_eq_span.symm
    intro i j
    have hker : (pointChecks constantPairSumRows).ker = constantPairSumPointSpace := pointChecks_ker _
    rw [shift_eq_affineFlipGenerator g hg,← hker]
    exact LinearMap.mem_ker.mpr (displacements_in_radical i j)
  · rw [constantPairSumPointSpace_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [← radicalWitness_checked j]
    apply (binaryAugmentation G affinePairSumPointSpace).toAddSubmonoid.list_sum_mem
    intro x hx
    obtain ⟨⟨i,k⟩,_,rfl⟩ := List.mem_map.mp hx
    have hw : fullConstantStateColumns k ∈ affinePairSumPointSpace := by
      rw [affinePairSumPointSpace_eq_span]
      exact Submodule.subset_span ⟨k,rfl⟩
    change columnDisplacement i k ∈ binaryAugmentation G affinePairSumPointSpace
    unfold columnDisplacement
    have he := shift_eq_affineFlipGenerator g hg i (fullConstantStateColumns k)
    change (fun x => (fun y => fullConstantStateColumns k (affineFlipGenerator i y)) x +
      fullConstantStateColumns k x) ∈ _
    rw [← he]
    exact Submodule.subset_span ⟨⟨g i, ⟨fullConstantStateColumns k,hw⟩⟩, rfl⟩

theorem normalSpace_relativeDenominator_eq_constantPairSumPointSpace
    {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))
    (u : Fin 6 → U) (hu : ∀ j q, F.blockPerm (u j) q = affineFlipGenerator j q)
    (hGen : Subgroup.closure (Set.range fun j => F.blockPerm.rangeRestrict (u j)) = ⊤)
    (hM : F.normalSpace F.blockKernel le_rfl = affinePairSumPointSpace) :
    F.normalSpace (relativeBurnsideDenominator F.blockKernel) (relativeBurnsideDenominator_le _) =
      constantPairSumPointSpace := by
  have hS := F.normalSpace_stable F.blockKernel le_rfl
  rw [hM] at hS
  rw [F.normalSpace_relativeDenominator_eq_augmentation F.blockKernel le_rfl,hM]
  exact binaryAugmentation_affinePairSumPointSpace_eq_radical_of_generators
    (fun j => F.blockPerm.rangeRestrict (u j)) hu hGen hS

end Erdos1162.RegularOuterCarry
end M387

section M389
namespace Erdos1162

open Equiv
open scoped BigOperators

def affineFunctionInChart (e : Fin 8 ≃ (Fin 3 → ZMod 2))
    (a : ZMod 2 × (Fin 3 → ZMod 2)) (j : Fin 8) : ZMod 2 :=
  a.1 + ∑ i, a.2 i * e j i

theorem mem_affineFunctions_iff_exists_coefficients {P : Subgroup (Perm (Fin 8))}
    (e : Fin 8 ≃ (Fin 3 → ZMod 2)) (d : P → (Fin 3 → ZMod 2))
    (hd : Function.Surjective d)
    (he : ∀ (p : P) (j : Fin 8), e (p.val j) = e j + d p)
    {f : Fin 8 → ZMod 2} :
    f ∈ affineFunctions P ↔ ∃ a, affineFunctionInChart e a = f := by
  rw [mem_affineFunctions]
  constructor
  · intro hf
    let f₀ := f (e.symm 0)
    have hdiff (v w : Fin 3 → ZMod 2) :
        f (e.symm (v + w)) + f (e.symm v) = f (e.symm w) + f₀ := by
      obtain ⟨p, rfl⟩ := hd w
      have hp (y : Fin 3 → ZMod 2) : p.val (e.symm y) = e.symm (y + d p) := by
        apply e.injective
        simp only [he, Equiv.apply_symm_apply]
      simpa only [hp, zero_add] using hf p (e.symm v) (e.symm 0)
    let L₀ : (Fin 3 → ZMod 2) →+ ZMod 2 :=
      { toFun := fun v => f (e.symm v) + f₀
        map_zero' := CharTwo.add_self_eq_zero _
        map_add' := fun v w => by
          change f (e.symm (v + w)) + f₀ =
            (f (e.symm v) + f₀) + (f (e.symm w) + f₀)
          calc
            _ = (f (e.symm (v + w)) + f (e.symm v)) + (f (e.symm v) + f₀) := by
              rw [add_assoc, ← add_assoc (f (e.symm v)), CharTwo.add_self_eq_zero, zero_add]
            _ = _ := by rw [hdiff]; ac_rfl }
    let L := L₀.toZModLinearMap 2
    refine ⟨(f₀, fun i => L (Pi.single i 1)), funext fun j => ?_⟩
    have hsum : ∑ i : Fin 3, e j i • Pi.single i (1 : ZMod 2) = e j := by
      simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using
        (Pi.basisFun (ZMod 2) (Fin 3)).sum_repr (e j)
    have hL := congrArg L hsum
    simp only [map_sum, map_smul, smul_eq_mul] at hL
    change f₀ + (∑ i : Fin 3, L (Pi.single i 1) * e j i) = f j
    simp only [mul_comm (L (Pi.single _ 1)), hL]
    change f₀ + (f (e.symm (e j)) + f₀) = f j
    rw [e.symm_apply_apply, add_comm (f j), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · rintro ⟨a, rfl⟩ p j k
    have hplus (x : Fin 8) :
        affineFunctionInChart e a (p.val x) =
          affineFunctionInChart e a x + ∑ i, a.2 i * d p i := by
      simp only [affineFunctionInChart, he, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_assoc]
    have hconst (x : Fin 8) :
        affineFunctionInChart e a (p.val x) + affineFunctionInChart e a x =
          ∑ i, a.2 i * d p i := by
      rw [hplus, add_comm (affineFunctionInChart e a x), add_assoc, CharTwo.add_self_eq_zero, add_zero]
    exact (hconst j).trans (hconst k).symm

private theorem affineFunctionInChart_injective (e : Fin 8 ≃ (Fin 3 → ZMod 2)) :
    Function.Injective (affineFunctionInChart e) := by
  intro a b h
  have h0 : a.1 = b.1 := by
    simpa [affineFunctionInChart] using congrFun h (e.symm 0)
  apply Prod.ext h0
  funext i
  have he := congrFun h (e.symm (Pi.single i 1))
  rw [affineFunctionInChart, affineFunctionInChart, e.apply_symm_apply, h0] at he
  simpa [Pi.single_apply, Finset.sum_ite_eq'] using he

theorem finrank_affineFunctions (P : Subgroup (Perm (Fin 8)))
    [MulAction.IsPretransitive P (Fin 8)] (hsq : ∀ p : P, p ^ 2 = 1) :
    Module.finrank (ZMod 2) (affineFunctions P) = 4 := by
  obtain ⟨e, c, he⟩ := elementaryBinary_action_chart (G := P) (0 : Fin 8) 3
    (by simp) hsq
  let d : P → (Fin 3 → ZMod 2) := fun p => (c p).toAdd
  have hd : Function.Surjective d := fun y => c.surjective (Multiplicative.ofAdd y)
  have he' (p : P) (j : Fin 8) : e (p.val j) = e j + d p := (he p j).trans (add_comm _ _)
  let f (a : ZMod 2 × (Fin 3 → ZMod 2)) : affineFunctions P :=
    ⟨affineFunctionInChart e a, (mem_affineFunctions_iff_exists_coefficients e d hd he').mpr ⟨a, rfl⟩⟩
  have hf : Function.Bijective f :=
    ⟨fun _ _ h => affineFunctionInChart_injective e (congrArg Subtype.val h), fun g => by
      obtain ⟨a, ha⟩ := (mem_affineFunctions_iff_exists_coefficients e d hd he').mp g.property
      exact ⟨a, Subtype.ext ha⟩⟩
  have hcard : Nat.card (affineFunctions P) = 2 ^ 4 := by
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_fun]
    simp
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] at hcard
  exact (Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ))) hcard

theorem card_affineFlipGroup (P : Subgroup (Perm (Fin 8))) [MulAction.IsPretransitive P (Fin 8)]
    (hP : Nat.card P = 8) (hsq : ∀ p : P, p ^ 2 = 1) :
    Nat.card (affineFlipGroup P) = 128 := by
  rw [card_affineFlipGroup_eq, hP, Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_affineFunctions P hsq]
  simp

def affineOrbitIndicators (P : Subgroup (Perm (Fin 8))) : Set (Fin 8 → ZMod 2) :=
  {f | f = (fun _ => 1) ∨ ∃ H : Subgroup P, H.index = 2 ∧ ∃ x : Fin 8,
    f = Set.indicator (MulAction.orbit H x) (fun _ => 1)}

theorem span_affineOrbitIndicators_eq_affineFunctions (P : Subgroup (Perm (Fin 8)))
    [MulAction.IsPretransitive P (Fin 8)] (hsq : ∀ p : P, p ^ 2 = 1) :
    Submodule.span (ZMod 2) (affineOrbitIndicators P) = affineFunctions P := by
  classical
  obtain ⟨e, c, he⟩ := elementaryBinary_action_chart (G := P) (0 : Fin 8) 3 (by simp) hsq
  have hregular (x : Fin 8) : Function.Injective (fun p : P => p • x) := by
    intro p q h
    have h' : (c p).toAdd + e x = (c q).toAdd + e x :=
      (he p x).symm.trans ((congrArg e h).trans (he q x))
    have heq : (c p).toAdd = (c q).toAdd := add_right_cancel h'
    exact c.injective heq
  have horbit (H : Subgroup P) (x : Fin 8) (p : P) :
      p • x ∈ MulAction.orbit H x ↔ p ∈ H := by
    rw [MulAction.mem_orbit_iff]
    exact ⟨fun ⟨q, hq⟩ => hregular x hq ▸ q.property, fun hp => ⟨⟨p, hp⟩, rfl⟩⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro f hf
    apply mem_affineFunctions.mpr
    intro p j k
    rcases hf with rfl | ⟨H, hH, x, rfl⟩
    · rfl
    · have hdiff (y : Fin 8) : Set.indicator (MulAction.orbit H x) (fun _ => (1 : ZMod 2))
          (p.val y) + Set.indicator (MulAction.orbit H x) (fun _ => (1 : ZMod 2)) y =
          if p ∈ H then 0 else 1 := by
        obtain ⟨q, rfl⟩ := MulAction.exists_smul_eq P x y
        change Set.indicator (MulAction.orbit H x) (fun _ => (1 : ZMod 2)) ((p * q) • x) +
          Set.indicator (MulAction.orbit H x) (fun _ => (1 : ZMod 2)) (q • x) = _
        rw [Set.indicator_apply, Set.indicator_apply, horbit, horbit, H.mul_mem_iff_of_index_two hH]
        by_cases hp : p ∈ H <;> by_cases hq : q ∈ H <;>
          simp [hp, hq, CharTwo.add_self_eq_zero]
      exact (hdiff j).trans (hdiff k).symm
  · intro f hf
    let d : P → (Fin 3 → ZMod 2) := fun p => (c p).toAdd
    have hd : Function.Surjective d := fun y => c.surjective (Multiplicative.ofAdd y)
    have he' (p : P) (j : Fin 8) : e (p.val j) = e j + d p := (he p j).trans (add_comm _ _)
    obtain ⟨a, rfl⟩ := (mem_affineFunctions_iff_exists_coefficients e d hd he').mp hf
    let S := Submodule.span (ZMod 2) (affineOrbitIndicators P)
    have hconstant : (fun _ : Fin 8 => (1 : ZMod 2)) ∈ S := Submodule.subset_span (Or.inl rfl)
    have hcoordinate (i : Fin 3) : (fun j : Fin 8 => e j i) ∈ S := by
      let m : P →* Multiplicative (ZMod 2) :=
        { toFun := fun p => Multiplicative.ofAdd (d p i)
          map_one' := by
            change Multiplicative.ofAdd ((c 1).toAdd i) = _
            rw [map_one]
            rfl
          map_mul' := fun p q => by
            change Multiplicative.ofAdd ((c (p * q)).toAdd i) = _
            rw [map_mul]
            rfl }
      have hm : Function.Surjective m := by
        intro b
        obtain ⟨p, hp⟩ := hd (Pi.single i b.toAdd)
        exact ⟨p, by simp [m, hp]⟩
      let H := m.ker
      have hH : H.index = 2 := by
        rw [Subgroup.index_ker, m.range_eq_top_of_surjective hm, Subgroup.card_top]
        simp
      let x := e.symm (Pi.single i 1)
      have hx : e x i = 1 := by simp [x]
      have hvalue (p : P) : e (p • x) i = d p i + 1 := by
        rw [he, Pi.add_apply, hx]
      apply Submodule.subset_span
      refine Or.inr ⟨H, hH, x, funext fun j => ?_⟩
      obtain ⟨p, rfl⟩ := MulAction.exists_smul_eq P x j
      have hbit : ∀ b : ZMod 2, b + 1 = if b = 0 then 1 else 0 := by decide +kernel
      rw [hvalue, Set.indicator_apply, horbit, hbit]
      by_cases hp : p ∈ H
      · have hp' : d p i = 0 := hp
        simp [hp, hp']
      · have hp' : d p i ≠ 0 := hp
        simp [hp, hp']
    have hf : affineFunctionInChart e a =
        a.1 • (fun _ : Fin 8 => (1 : ZMod 2)) +
          ∑ i : Fin 3, a.2 i • (fun j : Fin 8 => e j i) := by
      funext j
      simp [affineFunctionInChart, Finset.sum_apply, smul_eq_mul]
    rw [hf]
    exact S.add_mem (S.smul_mem _ hconstant) (S.sum_mem (fun i _ => S.smul_mem _ (hcoordinate i)))

end Erdos1162
end M389

section M394
namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryPermutationGeneration
open BinaryRegularParityZeroOrbitWitness (act exists_three_rows state radical)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem orbit_top_cases : ∀ r : Fin 7,
    BinaryRegularParityZeroOrbitWitness.top r = 1 ∨
      BinaryRegularParityZeroOrbitWitness.top r = binaryCommonRegularTranslation 0 ∨
      BinaryRegularParityZeroOrbitWitness.top r = binaryCommonRegularTranslation 1 * binaryCommonRegularTranslation 2 := by
  decide +kernel

private theorem orbit_offset_preimages : ∀ r : Fin 7, ∃ v : Fin 4 → ZMod 2,
    linearMapOfCodes 8 (![135,75,45,30] : Fin 4 → ℕ) v = BinaryRegularParityZeroOrbitWitness.offset r := by
  decide +kernel

theorem exists_actual_parity_zero_three_orbit_witnesses {I : Type} {T : Subgroup (Perm I)}
    (E : CyclicBlockCoordinates T 2 (Fin 8)) (hzero : E.zeroLiftTop = ⊤)
    (hreg : ∀ i : Fin 3, binaryCommonRegularTranslation i ∈ E.blockPerm.range)
    (hK : BinaryRankTenSplitRows.Regular.innerKernel ≤ E.normalSpace E.blockKernel le_rfl)
    (v : I → ZMod 2) (hv : E.pairCoordinates v ∉ state) :
    ∃ g : Fin 3 → T, ∀ i j : Fin 3, i ≠ j →
      E.pairCoordinates (shift (g i) v + shift (g j) v) ∉ radical := by
  obtain ⟨r,hr⟩ := exists_three_rows (E.pairCoordinates v) hv
  have hLift (k : Fin 7) : ∃ g : T,
      E.blockPerm g⁻¹ = BinaryRegularParityZeroOrbitWitness.top k ∧
        E.displacement g⁻¹ = BinaryRegularParityZeroOrbitWitness.offset k := by
    have ht : BinaryRegularParityZeroOrbitWitness.top k ∈ E.blockPerm.range := by
      rcases orbit_top_cases k with h | h | h
      · exact h.symm ▸ E.blockPerm.range.one_mem
      · exact h.symm ▸ hreg 0
      · exact h.symm ▸ E.blockPerm.range.mul_mem (hreg 1) (hreg 2)
    obtain ⟨g,hg,ha⟩ := E.exists_with_top_offset_of_zeroLiftTop hzero _ ht _
      (hK (orbit_offset_preimages k))
    exact ⟨g⁻¹, by simpa only [inv_inv] using hg, by simpa only [inv_inv] using ha⟩
  choose g hg ha using hLift
  have hshift (k : Fin 7) : E.pairCoordinates (shift (g k) v) = act k (E.pairCoordinates v) :=
    E.pairCoordinates_shift (g k) _ _ (hg k) (ha k) v
  refine ⟨fun i => g (r i), ?_⟩
  intro i j hij
  simpa only [map_add, hshift] using hr i j hij

end Erdos1162.CyclicBlockCoordinates
end M394

noncomputable section M399
namespace Erdos1162.ExtraspecialBinaryModule

open Equiv ExtraspecialBlock

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def pinnedToDirect : Perm (Fin 8) where
  toFun := ![0, 2, 3, 4, 5, 6, 7, 1]
  invFun := ![0, 7, 1, 2, 3, 4, 5, 6]
  left_inv := by decide
  right_inv := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def pinnedCoordinateMap : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) pinnedToDirect

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def pinnedTop : Subgroup (Perm (Fin 8)) :=
  finBlock.map (MulAut.conj pinnedToDirect.symm).toMonoidHom

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mem_pinnedTop_of_word (g : Perm (Fin 8)) (w : Fin 128)
    (hw : blockWordMask.testBit w.val = true)
    (he : ∀ x : Fin 8, pinnedToDirect (g (pinnedToDirect.symm x)) = TreeSylowEight.bitAction w x) :
    g ∈ pinnedTop := by
  have hc : MulAut.conj pinnedToDirect g ∈ finBlock := by
    apply mem_finBlock_iff_exists_masked_word.mpr
    refine ⟨w, hw, Equiv.ext fun x => ?_⟩
    change pinnedToDirect (g (pinnedToDirect.symm x)) = TreeSylowEight.action (TreeSylowEight.word w) x
    rw [TreeSylowEight.action_word_eq_bitAction, he]
  refine ⟨MulAut.conj pinnedToDirect g, hc, Equiv.ext fun x => ?_⟩
  change pinnedToDirect.symm (pinnedToDirect (g (pinnedToDirect.symm (pinnedToDirect x)))) = g x
  simp only [Equiv.symm_apply_apply]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def regularWords : Fin 3 → Fin 128 := ![120, 30, 41]
private def extraspecialWords : Fin 7 → Fin 128 := ![0, 0, 0, 30, 41, 80, 96]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem common_regularTranslation_mem_pinnedTop (i : Fin 3) :
    binaryCommonRegularTranslation i ∈ pinnedTop := by
  apply mem_pinnedTop_of_word _ (regularWords i)
  · have h : ∀ i : Fin 3, blockWordMask.testBit (regularWords i).val = true := by decide +kernel
    exact h i
  · have h : ∀ (i : Fin 3) (x : Fin 8),
        pinnedToDirect (binaryCommonRegularTranslation i (pinnedToDirect.symm x)) =
          TreeSylowEight.bitAction (regularWords i) x := by decide +kernel
    exact h i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem extraspecial_generatorPerm_mem_pinnedTop (i : Fin 7) : ExtraspecialPairConfiguration.generatorPerm i ∈ pinnedTop := by
  apply mem_pinnedTop_of_word _ (extraspecialWords i)
  · have h : ∀ i : Fin 7, blockWordMask.testBit (extraspecialWords i).val = true := by decide +kernel
    exact h i
  · have h : ∀ (i : Fin 7) (x : Fin 8),
        pinnedToDirect (ExtraspecialPairConfiguration.generatorPerm i (pinnedToDirect.symm x)) =
          TreeSylowEight.bitAction (extraspecialWords i) x := by decide +kernel
    exact h i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mem_pinned_map (i : Fin 15) (a : BitVec 8) :
    pinnedCoordinateMap (vector a) ∈
      (submoduleOfCodes (moduleBasis i)).map pinnedCoordinateMap.toLinearMap ↔
      inMask (moduleMask i) a = true := by
  rw [Submodule.mem_map, moduleMask, inMask_span, ← mem_submoduleOfCodes]
  constructor
  · rintro ⟨v, hv, he⟩
    have h := pinnedCoordinateMap.injective he
    exact h ▸ hv
  · exact fun ha => ⟨vector a, ha, rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def sumMap : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Extraspecial.sumBasis

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def sumCoefficients (v : Fin 8 → ZMod 2) : Fin 3 → ZMod 2 := ![v 0, v 5 + v 3, v 3 + v 0]

set_option maxRecDepth 10000 in
private theorem sumCoefficients_left : ∀ c : Fin 3 → ZMod 2, sumCoefficients (sumMap c) = c := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem k14_check : ∀ a : Fin 256,
    inMask (moduleMask 5) (BitVec.ofFin a) = true ↔
      sumMap (sumCoefficients (pinnedCoordinateMap (vector (BitVec.ofFin a)))) =
        pinnedCoordinateMap (vector (BitVec.ofFin a)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem parity_check : ∀ a : Fin 256,
    inMask (moduleMask 13) (BitVec.ofFin a) = true ↔
      BinaryParityGraph.parity (pinnedCoordinateMap (vector (BitVec.ofFin a))) = 0 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem k14_map_pinned_sum : (submoduleOfCodes (moduleBasis 5)).map pinnedCoordinateMap.toLinearMap =
    (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Extraspecial.sumBasis).range := by
  ext v
  obtain ⟨a, ha⟩ := vector_surjective (pinnedCoordinateMap.symm v)
  have hv : pinnedCoordinateMap (vector a) = v := (congrArg pinnedCoordinateMap ha).trans
    (pinnedCoordinateMap.apply_symm_apply v)
  rw [← hv, mem_pinned_map]
  have h := k14_check a.toFin
  rw [BitVec.ofFin_toFin] at h
  constructor
  · intro ha
    exact ⟨sumCoefficients (pinnedCoordinateMap (vector a)), h.mp ha⟩
  · rintro ⟨c, hc⟩
    apply h.mpr
    change sumMap c = pinnedCoordinateMap (vector a) at hc
    rw [← hc, sumCoefficients_left]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem parity_map_pinned : (submoduleOfCodes (moduleBasis 13)).map pinnedCoordinateMap.toLinearMap =
    BinaryParityGraph.parity.ker := by
  ext v
  obtain ⟨a, ha⟩ := vector_surjective (pinnedCoordinateMap.symm v)
  have hv : pinnedCoordinateMap (vector a) = v := (congrArg pinnedCoordinateMap ha).trans
    (pinnedCoordinateMap.apply_symm_apply v)
  rw [← hv, mem_pinned_map, LinearMap.mem_ker]
  have h := parity_check a.toFin
  simpa only [BitVec.ofFin_toFin] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem pinned_innerKernel_eq_sum_range : BinaryRankTenSplitRows.Extraspecial.innerKernel =
    (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Extraspecial.sumBasis).range := by
  let innerMap := linearMapOfCodes 8 (![135, 102, 30] : Fin 3 → ℕ)
  change innerMap.range = sumMap.range
  have hInner : ∀ c : Fin 3 → ZMod 2,
      sumMap (sumCoefficients (innerMap c)) = innerMap c := by decide +kernel
  have hSum : ∀ c : Fin 3 → ZMod 2,
      innerMap ![c 0, c 0 + c 1 + c 2, c 0 + c 2] = sumMap c := by decide +kernel
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    exact ⟨sumCoefficients (innerMap c), hInner c⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨_, hSum c⟩

end Erdos1162.ExtraspecialBinaryModule
end M399

section M424
open scoped BigOperators

namespace Erdos1162

open Equiv ElementaryEightModule

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def regularCommonXorLabel : Fin 8 ≃ BitVec 3 where
  toFun := ![0, 3, 2, 5, 4, 7, 6, 1]
  invFun b := ![0, 7, 2, 1, 4, 3, 6, 5] b.toFin
  left_inv := by decide +kernel
  right_inv := by
    show ∀ b : BitVec 3,
      (![0, 3, 2, 5, 4, 7, 6, 1] : Fin 8 → BitVec 3)
        ((![0, 7, 2, 1, 4, 3, 6, 5] : Fin 8 → Fin 8) b.toFin) = b
    decide +kernel

def regularCommonDirection : Fin 3 → BitVec 3 := ![1, 2, 4]

private theorem regularCommonXorLabel_translation : ∀ (i : Fin 3) (j : Fin 8),
    regularCommonXorLabel (binaryCommonRegularTranslation i j) =
      regularCommonDirection i ^^^ regularCommonXorLabel j := by
  decide +kernel

private theorem regularCommonKernel_words : ∀ a : Fin 4 → ZMod 2,
    maskHas (regularRows 27).mask
      (encode (elementaryEightLabelMap regularCommonXorLabel
        (linearMapOfCodes 8 (![135,75,45,30] : Fin 4 → ℕ) a))) := by
  decide +kernel

def regularCommonRelabel (e : Fin 8 ≃ BitVec 3) : Fin 8 ≃ Fin 8 :=
  e.trans regularCommonXorLabel.symm

private theorem regularCommonRelabel_apply (e : Fin 8 ≃ BitVec 3) (x : Fin 8) :
    regularCommonXorLabel (regularCommonRelabel e x) = e x :=
  regularCommonXorLabel.apply_symm_apply (e x)

private theorem regularCommonRelabel_symm_apply (e : Fin 8 ≃ BitVec 3) (x : Fin 8) :
    e ((regularCommonRelabel e).symm x) = regularCommonXorLabel x :=
  e.apply_symm_apply (regularCommonXorLabel x)

private theorem one_span_relabel (q : Fin 8 ≃ Fin 8) :
    (Submodule.span (ZMod 2) ({1} : Set BinaryEightRows)).map
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) q.symm).toLinearMap =
      Submodule.span (ZMod 2) ({1} : Set BinaryEightRows) := by
  rw [Submodule.map_span, Set.image_singleton]
  rfl

private theorem parity_relabel (q : Fin 8 ≃ Fin 8) :
    BinaryParityGraph.parity.ker.map
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) q.symm).toLinearMap = BinaryParityGraph.parity.ker := by
  let A := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) q.symm
  have hA (v : BinaryEightRows) : BinaryParityGraph.parity (A v) = BinaryParityGraph.parity v := by
    change (∑ i : Fin 8, v (q.symm i)) = ∑ i : Fin 8, v i
    exact Equiv.sum_comp q.symm v
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    exact LinearMap.mem_ker.mpr ((hA w).trans (LinearMap.mem_ker.mp hw))
  · intro hv
    obtain ⟨w, rfl⟩ := A.surjective v
    exact Submodule.mem_map.mpr ⟨w, LinearMap.mem_ker.mpr
      ((hA w).symm.trans (LinearMap.mem_ker.mp hv)), rfl⟩

private theorem one_span_eq_regular_sum_range :
    Submodule.span (ZMod 2) ({1} : Set BinaryEightRows) =
      (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Regular.sumBasis).range := by
  rw [Fintype.range_linearCombination]
  congr 1
  have h : ∀ j : Fin 1, BinaryParityGraphCommonShears.Regular.sumBasis j = 1 := by
    decide +kernel
  ext v
  constructor
  · rintro rfl
    exact ⟨0, h 0⟩
  · rintro ⟨j, rfl⟩
    exact h j

namespace CyclicBlockCoordinates

variable {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))
  (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3)

theorem common_regular_top_reindex (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i) (j : Fin 3) :
    binaryCommonRegularTranslation j ∈ (E.relabelBlocks (regularCommonRelabel e)).blockPerm.range := by
  let q := regularCommonRelabel e
  obtain ⟨g, hg⟩ := hc (regularCommonDirection j)
  obtain ⟨t, ht⟩ := E.blockPerm.rangeRestrict_surjective g
  have htop : E.blockPerm t = g.val := congrArg Subtype.val ht
  refine ⟨t, ?_⟩
  apply Equiv.ext
  intro i
  apply regularCommonXorLabel.injective
  change regularCommonXorLabel (q (E.blockPerm t (q.symm i))) = _
  rw [regularCommonRelabel_apply e, htop]
  change e (g • q.symm i) = _
  rw [he, hg, regularCommonRelabel_symm_apply e]
  exact (regularCommonXorLabel_translation j i).symm

theorem common_regular_kernel_reindex
    (hK : ∀ w, maskHas (regularRows 27).mask w ↔
      decode w ∈ (E.normalSpace E.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap) :
    BinaryRankTenSplitRows.Regular.innerKernel ≤ (E.relabelBlocks (regularCommonRelabel e)).normalSpace
      (E.relabelBlocks (regularCommonRelabel e)).blockKernel le_rfl := by
  let q := regularCommonRelabel e
  intro v hv
  obtain ⟨a, rfl⟩ := hv
  let z : BinaryEightRows := linearMapOfCodes 8 (![135,75,45,30] : Fin 4 → ℕ) a
  let v : BinaryEightRows := fun i => z (q i)
  let w := encode (elementaryEightLabelMap regularCommonXorLabel z)
  have hw : decode w ∈ (E.normalSpace E.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap :=
    (hK w).mp (regularCommonKernel_words a)
  have hEq : elementaryEightLabelMap e v = decode w := by
    dsimp only [w]
    rw [decode_encode]
    funext i
    change z (q (e.symm i)) = z (regularCommonXorLabel.symm i)
    change z (regularCommonXorLabel.symm (e (e.symm i))) = z (regularCommonXorLabel.symm i)
    rw [e.apply_symm_apply]
  obtain ⟨u, hu, hu'⟩ := Submodule.mem_map.mp hw
  have hv : v ∈ E.normalSpace E.blockKernel le_rfl :=
    (elementaryEightLabelMap e).injective (hu'.trans hEq.symm) ▸ hu
  rw [E.normalSpace_top_reindexBlocks]
  refine Submodule.mem_map.mpr ⟨v, hv, ?_⟩
  funext i
  change z (q (q.symm i)) = z i
  rw [q.apply_symm_apply]

variable {X : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}

theorem regular_inner_layers_at_pinned_frame (F : CyclicBlockCoordinates U 2 I)
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) (hzero : E.zeroLiftTop = ⊤)
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (hK : ∀ w, maskHas (regularRows 27).mask w ↔
      decode w ∈ (E.normalSpace E.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap)
    (hU : IsPGroup 2 U) (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) (hB4 : 4 ≤ normalGenerationNumber B) :
    let W := F.normalSpace B hB
    let P := E.relabelBlocks (regularCommonRelabel e)
    P.HasCommonInnerRows ∧
      ((P.pairConstantLayer W = ⊤ ∧ P.pairSumLayer W = P.normalSpace P.blockKernel le_rfl) ∨
        (P.pairConstantLayer W = BinaryParityGraph.parity.ker ∧
          P.pairSumLayer W = (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Regular.sumBasis).range ∧
          ∀ k : Fin 7, ∃ t : F.blockPerm.range, P.blockPerm t = RegularPairConfiguration.generatorPerm k ∧ P.displacement t = RegularPairConfiguration.generatorDisplacement k)) := by
  let W := F.normalSpace B hB
  let S := E.pairSumLayer W
  let L := E.pairConstantLayer W
  let q := regularCommonRelabel e
  let P := E.relabelBlocks q
  have hd := F.normalGen_add_pair_augmentation_finrank E hU B hB
  change normalGenerationNumber B + Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range S) +
    Module.finrank (ZMod 2) (E.pairConstantLayer (binaryAugmentation F.blockPerm.range W)) =
    Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L at hd
  have hp := Submodule.finrank_mono
    (sup_le (E.augmentation_pairConstantLayer_le W) (E.pairProducts_span_le_constant_augmentation W))
  have hbudget : Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range S) +
      Module.finrank (ZMod 2) ↥(binaryAugmentation E.blockPerm.range L ⊔ Submodule.span (ZMod 2) (E.pairProducts W)) + 4 ≤
      Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L := by
    change Module.finrank (ZMod 2) ↥(binaryAugmentation E.blockPerm.range L ⊔ Submodule.span (ZMod 2) (E.pairProducts W)) ≤
      Module.finrank (ZMod 2) (E.pairConstantLayer (binaryAugmentation F.blockPerm.range W)) at hp
    omega
  have hKP := E.common_regular_kernel_reindex e hK
  obtain ⟨hrows,hdisp⟩ := P.regular_parity_rows_of_zeroLiftTop (E.zeroLiftTop_reindexBlocks q hzero)
    (E.common_regular_top_reindex e c hc he) hKP
  refine ⟨hrows, ?_⟩
  rcases BinaryRegularOuterLayers.regular_layers_of_rank_budget E e c hc he W
      (F.normalSpace_stable B hB) hK hbudget with ⟨hSc,hLp⟩ | ⟨hSk,hLt⟩
  · right
    refine ⟨?_, ?_, hdisp⟩
    · change (E.relabelBlocks q).pairConstantLayer W = _
      rw [E.pairConstantLayer_reindexBlocks, hLp, parity_relabel]
    · change (E.relabelBlocks q).pairSumLayer W = _
      rw [E.pairSumLayer_reindexBlocks, hSc, one_span_relabel, one_span_eq_regular_sum_range]
  · left
    constructor
    · change (E.relabelBlocks q).pairConstantLayer W = _
      rw [E.pairConstantLayer_reindexBlocks, hLt, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr (LinearEquiv.surjective _)
    · change (E.relabelBlocks q).pairSumLayer W = _
      rw [E.pairSumLayer_reindexBlocks, E.normalSpace_top_reindexBlocks, hSk]

theorem exists_regular_inner_layer_model (F : CyclicBlockCoordinates U 2 I)
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) (hzero : E.zeroLiftTop = ⊤)
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (hK : ∀ w, maskHas (regularRows 27).mask w ↔
      decode w ∈ (E.normalSpace E.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap)
    (hU : IsPGroup 2 U) (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) (hB4 : 4 ≤ normalGenerationNumber B) :
    let W := F.normalSpace B hB
    ∃ P : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8), P.HasCommonInnerRows ∧
      ((P.pairConstantLayer W = ⊤ ∧ (1 : BinaryEightRows) ∈ P.pairSumLayer W) ∨
        (P.pairConstantLayer W = BinaryParityGraph.parity.ker ∧
          P.pairSumLayer W = (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Regular.sumBasis).range ∧
          ∀ k : Fin 7, ∃ t : F.blockPerm.range, P.blockPerm t = RegularPairConfiguration.generatorPerm k ∧ P.displacement t = RegularPairConfiguration.generatorDisplacement k)) := by
  let q := regularCommonRelabel e
  let P := E.relabelBlocks q
  obtain ⟨hrows, hcases⟩ := F.regular_inner_layers_at_pinned_frame E hzero e c hc he hK hU B hB hB4
  refine ⟨P, hrows, ?_⟩
  rcases hcases with ⟨hL,hS⟩ | hparity
  · refine Or.inl ⟨hL,?_⟩
    rw [hS]
    exact E.common_regular_kernel_reindex e hK ⟨1,BinaryRankTenSplitRows.Regular.contains_one⟩
  · exact Or.inr hparity

end CyclicBlockCoordinates
end Erdos1162
end M424

noncomputable section M447
open scoped BigOperators commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction BinaryPermutationGeneration

theorem exists_regular45_derived_constant_flip {I : Type} {T : Subgroup (Perm I)}
    (E : CyclicBlockCoordinates T 2 (Fin 8))
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3)
    (hc : Function.Surjective c) (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (hInner : E.normalSpace E.blockKernel le_rfl = evenSpace (Fin 8)) :
    ∃ z : E.blockKernel, E.displacement z = 1 ∧ z.val ∈ Subgroup.center T ∧ z.val ∈ commutator T := by
  let L := elementaryEightLabelMap e
  let v := L.symm (ElementaryEightModule.decode 85)
  have hsum (w : Fin 8 → ZMod 2) : ∑ j : Fin 8, L w (BitVec.ofFin j) = ∑ j, w j :=
    Fintype.sum_equiv (BitVec.equivFin.toEquiv.symm.trans e.symm) _ _ (fun _ => rfl)
  have hv : v ∈ E.normalSpace E.blockKernel le_rfl := by
    rw [hInner,mem_evenSpace,← hsum v]
    simp only [v,LinearEquiv.apply_symm_apply]
    decide +kernel
  change ∃ k : E.blockKernel, E.displacement k = v at hv
  obtain ⟨k,hk⟩ := hv
  obtain ⟨g,hg⟩ := hc 1
  obtain ⟨t,ht⟩ := E.blockPerm.rangeRestrict_surjective g⁻¹
  let z := MulAut.conjNormal t k * k⁻¹
  have hword : ElementaryEightModule.displacement 1 85 = 255 := by decide +kernel
  have hones : ElementaryEightModule.decode 255 = 1 := by
    have hh : ∀ j : Fin 8, ElementaryEightModule.decode 255 (BitVec.ofFin j) = 1 := by decide +kernel
    exact funext (fun i => hh i.toFin)
  have hbits : E.displacement z = 1 := by
    apply L.injective
    change L (E.displacement (↑(MulAut.conjNormal t k * k⁻¹) : T)) = (1 : BitVec 3 → ZMod 2)
    rw [E.bits_commutator_eq_top_difference,show E.displacement k = v from hk,map_add,
      elementaryEightLabelMap_shift e c he,ht,inv_inv,hg]
    change (fun i => L v (1 ^^^ i)) + L v = 1
    simp only [v,LinearEquiv.apply_symm_apply]
    change (fun i => ElementaryEightModule.decode 85 (1 ^^^ i) +
      ElementaryEightModule.decode 85 i) = 1
    rw [← ElementaryEightModule.decode_displacement,hword,hones]
  refine ⟨z,hbits,?_,?_⟩
  · apply Subgroup.mem_center_iff.mpr
    intro a
    have hb : E.displacement (MulAut.conjNormal a z) = E.displacement z := by
      rw [hbits]
      funext j
      change E.displacement (a * z.val * a⁻¹) j = 1
      rw [E.displacement_conj a z.property, hbits]
      rfl
    have hconj : MulAut.conjNormal a z = z := E.displacementVector_injective (congrArg Multiplicative.ofAdd hb)
    have hh : a*z.val*a⁻¹ = z.val := congrArg Subtype.val hconj
    exact mul_inv_eq_iff_eq_mul.mp hh
  · exact Subgroup.commutator_mem_commutator (Subgroup.mem_top t) (Subgroup.mem_top k.val)

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

def flipSubgroup (C : Submodule (ZMod 2) (I → ZMod 2)) : Subgroup U :=
  (C.toAddSubgroup.toSubgroup.comap F.displacementVector).map F.blockKernel.subtype

theorem flipSubgroup_le_ker (C : Submodule (ZMod 2) (I → ZMod 2)) : F.flipSubgroup C ≤ F.blockKernel := by
  rintro _ ⟨k,_,rfl⟩
  exact k.property

theorem mem_flipSubgroup (C : Submodule (ZMod 2) (I → ZMod 2)) (k : F.blockKernel) :
    k.val ∈ F.flipSubgroup C ↔ F.displacement k ∈ C := by
  constructor
  · rintro ⟨l,hl,he⟩
    change F.displacement l ∈ C at hl
    exact Subtype.ext he ▸ hl
  · exact fun hk => ⟨k,hk,rfl⟩

theorem flipSubgroup_normal (C : Submodule (ZMod 2) (I → ZMod 2)) (hC : Stable F.blockPerm.range C) :
    (F.flipSubgroup C).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨k,hk,rfl⟩ u
  refine ⟨MulAut.conjNormal u k,?_,rfl⟩
  change F.displacement (MulAut.conjNormal u k) ∈ C
  have he : F.displacement (MulAut.conjNormal u k) = shift (F.blockPerm.rangeRestrict u) (F.displacement k) :=
    F.displacement_conj_eq_comp u k.property
  rw [he]
  exact hC _ _ hk

theorem normalSpace_flipSubgroup (C : Submodule (ZMod 2) (I → ZMod 2))
    (hC : C ≤ F.normalSpace F.blockKernel le_rfl) :
    F.normalSpace (F.flipSubgroup C) (F.flipSubgroup_le_ker C) = C := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact (F.mem_flipSubgroup C ⟨v.val,F.flipSubgroup_le_ker C v.property⟩).mp v.property
  · intro v hv
    obtain ⟨k,rfl⟩ := hC hv
    exact ⟨⟨k.val,(F.mem_flipSubgroup C k).mpr hv⟩,rfl⟩

theorem commutator_mem_of_bits_displacement (C : Submodule (ZMod 2) (I → ZMod 2))
    (u : U) (k : F.blockKernel) (h : shift (F.blockPerm.rangeRestrict u) (F.displacement k) + F.displacement k ∈ C) :
    ⁅u,k.val⁆ ∈ F.flipSubgroup C := by
  apply (F.mem_flipSubgroup C (MulAut.conjNormal u k * k⁻¹)).mpr
  rw [F.bits_commutator_eq_top_difference]
  exact h

theorem bits_displacement_mem_of_commutator_mem (N : Subgroup U) (hN : N ≤ F.blockKernel)
    (u : U) (k : F.blockKernel) (h : ⁅u,k.val⁆ ∈ N) :
    shift (F.blockPerm.rangeRestrict u) (F.displacement k) + F.displacement k ∈ F.normalSpace N hN := by
  rw [← F.bits_commutator_eq_top_difference]
  exact ⟨⟨⁅u,k.val⁆,h⟩,rfl⟩

end Erdos1162.CyclicBlockCoordinates
end M447

section M454
open scoped BigOperators

namespace Erdos1162.CyclicBlockCoordinates

open Equiv ElementaryEightModule
open BinaryRegularOuterLayers (naturalXorLabel parity_row)

theorem regularRow45_eq_evenSpace (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (e : Fin 8 ≃ BitVec 3) (hrow : RegularLayerRow e M 45) : M = evenSpace (Fin 8) := by
  let L := elementaryEightLabelMap e
  ext v
  rw [mem_evenSpace]
  let w := encode (L v)
  have hsum : ∑ i : Fin 8, L v (naturalXorLabel i) = ∑ i, v i :=
    Fintype.sum_equiv (naturalXorLabel.trans e.symm) _ _ (fun _ => rfl)
  have hc := parity_row w
  rw [hrow w, show decode w = L v from decode_encode _, hsum] at hc
  refine Iff.trans ?_ hc
  constructor
  · exact Submodule.mem_map_of_mem
  · intro hv
    obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp hv
    exact L.injective he ▸ hu

theorem eq_evenSpace_of_full_pair_layers {I : Type} [Fintype I] {T : Subgroup (Perm I)}
    (E : CyclicBlockCoordinates T 2 (Fin 8)) (W : Submodule (ZMod 2) (I → ZMod 2))
    (hL : E.pairConstantLayer W = ⊤) (hS : E.pairSumLayer W = evenSpace (Fin 8)) :
    W = evenSpace I := by
  apply le_antisymm
  · intro v hv
    rw [mem_evenSpace, ← E.sum_pairSum]
    apply (mem_evenSpace _).mp
    rw [← hS]
    exact Submodule.mem_map_of_mem hv
  · intro v hv
    have hs : E.pairSum v ∈ E.pairSumLayer W := by
      rw [hS, mem_evenSpace, E.sum_pairSum]
      exact (mem_evenSpace v).mp hv
    obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp hs
    have hd : v - u ∈ E.pairSum.ker := by
      rw [LinearMap.mem_ker, map_sub, he, sub_self]
    rw [E.pairSum_ker_eq_range_pairConstant] at hd
    obtain ⟨a,ha⟩ := hd
    have hmem : a ∈ E.pairConstantLayer W := by
      rw [hL]
      exact Submodule.mem_top
    have hvsub : v - u ∈ W := ha ▸ hmem
    simpa only [sub_add_cancel] using W.add_mem hvsub hu

end Erdos1162.CyclicBlockCoordinates
end M454

section M457
open Equiv MulAction

namespace Erdos1162

theorem binary_pow_rank_le_card_abelianization {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) : 2^Group.rank G ≤ Nat.card (Group.Abelianization G) := by
  let D := relativeBurnsideDenominator (⊤ : Subgroup G)
  let : Group.IsNilpotent G := hG.isNilpotent
  have hC : commutator G ≤ D := commutator_le_relativeBurnsideDenominator ⊤ ⊤
  have he := relativeBurnside_relIndex_eq_pow_normalGen hG (⊤ : Subgroup G)
  rw [Subgroup.relIndex_top_right,normalGenerationNumber_top_eq_rank] at he
  have h := Nat.le_of_dvd (Nat.card_pos (α := G ⧸ commutator G))
    (Subgroup.index_dvd_of_le hC)
  exact he ▸ h

namespace CyclicBlockCoordinates

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]

theorem elementary_top_normalF32 (hU : IsPGroup 2 U) (hrank : 9 ≤ Group.rank U)
    (hpow : ∀ t : F.blockPerm.range, t^2 = 1) (N : Subgroup U) [N.Normal]
    (hnonab : ¬ ∀ a b : U ⧸ N, a*b=b*a) {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 5/4) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧
      commutatorLog V + e*centralizerLog V ≤ 16 ∧
      centralizerLog V ≤ 8 := by
  have hsq (u : U) : (F.blockPerm u)^2 = 1 := congrArg Subtype.val (hpow (F.blockPerm.rangeRestrict u))
  have hTop := F.card_top_range_of_elementary (0 : Fin 16) hsq
  rw [Nat.card_fin] at hTop
  have hK := F.rank_nine_elementary_kernel_card_le_2048 (by simp) hU hrank hsq
  have hZ := F.card_center_quotient_le_two_pow_eight_of_elementary_sixteen hU hsq hK N hnonab
  have hSize := Subgroup.card_ker_mul_card_range F.blockPerm
  change Nat.card F.blockKernel * Nat.card F.blockPerm.range = Nat.card U at hSize
  rw [hTop] at hSize
  have hAb : 512 ≤ Nat.card (Group.Abelianization U) :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hrank).trans
      (binary_pow_rank_le_card_abelianization hU)
  have hDerived := (commutator U).card_mul_index
  change Nat.card (commutator U) * Nat.card (Group.Abelianization U) = Nat.card U at hDerived
  have hDerivedAb := Nat.mul_le_mul_left (Nat.card (commutator U)) hAb
  rw [hDerived] at hDerivedAb
  have hD : Nat.card (commutator U) ≤ 64 := by omega
  have hQ : Nat.card (commutator (U ⧸ N)) ≤ 64 := by
    rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N)]
    exact (Nat.le_of_dvd Nat.card_pos ((commutator U).card_map_dvd (QuotientGroup.mk' N))).trans hD
  exact BinaryNormalF.degreeThirtyTwo_top_packet_of_card_bounds hQ hZ he0 he

end CyclicBlockCoordinates

namespace BinaryNormalF

theorem degreeThirtyTwo_elementary_rank_nine_normalF : ElementaryRankNineUnitWitness := by
  intro G hG _ hrank F hF hsq N _ _ hnonab
  let : IsPretransitive F.blockPerm.range (Fin 16) := hF
  have hpow (t : F.blockPerm.range) : t^2 = 1 := by
    obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective t
    exact Subtype.ext (hsq u)
  simpa only [HasUnitWitness,one_mul] using F.elementary_top_normalF32 hG hrank.ge hpow N hnonab
    (e := 1) (by norm_num) (by norm_num)

end BinaryNormalF

end Erdos1162
end M457

noncomputable section M532
open Equiv
open scoped Classical BigOperators

namespace Erdos1162.BinaryChosenLocalClassification

open BinaryNormalF BinaryPositiveEpimorphism ActualNormalWordHistory

def DegreeSixteenExcessTwoProperPrice : Prop :=
  ∀ (G : Subgroup (Perm (Fin 16))), IsPGroup 2 G →
    (∀ x y : Fin 16, ∃ g : G, g.val x = y) → HasExcess G 16 2 →
    ∀ M : Subgroup G, M.Normal → M ≠ ⊤ → normalGenerationNumber M ≤ 5

private theorem proper_normal_quarter_of_no_excess_two
    (hprofile : ∀ n : ℕ, 2 < n → ExcessClassificationAtDegree n)
    {n : ℕ} (G : Subgroup (Perm (Fin n))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin n)] (hno : ¬ HasExcess G n 2)
    (M : Subgroup G) [M.Normal] (hproper : M ≠ ⊤) :
    (normalGenerationNumber M : ℝ) ≤ (n : ℝ) / 4 := by
  by_cases hn : 2 < n
  · by_contra! hhigh
    obtain ⟨i, hi, hE, _, hwhole, _⟩ := hprofile n hn G hG
      (fun x y => MulAction.exists_smul_eq G x y) ⟨M, inferInstance, hhigh⟩
    have hOne : i = 1 := hi.resolve_right fun ht => hno (ht ▸ hE)
    exact hproper (hwhole hOne M inferInstance hhigh)
  · exact smallBinary_proper_normal_price_quarter (by omega) G hG M hproper (fun _ => hno)

private theorem proper_normal_price_sixteen
    (hprofile : ∀ n : ℕ, 2 < n → ExcessClassificationAtDegree n)
    (hproper16 : DegreeSixteenExcessTwoProperPrice) {n : ℕ} (hn : n = 16)
    (G : Subgroup (Perm (Fin n))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin n)] (M : Subgroup G) [M.Normal] (hproper : M ≠ ⊤) :
    normalGenerationNumber M ≤ 5 := by
  subst n
  by_cases hEx : HasExcess G 16 2
  · exact hproper16 G hG (fun x y => MulAction.exists_smul_eq G x y) hEx M inferInstance hproper
  · have h := proper_normal_quarter_of_no_excess_two hprofile G hG hEx M hproper
    norm_num at h
    omega

private theorem normal_price_quarter_add_two
    (hprofile : ∀ n : ℕ, 2 < n → ExcessClassificationAtDegree n)
    {n : ℕ} (hn : 2 < n) (G : Subgroup (Perm (Fin n))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin n)] (M : Subgroup G) [M.Normal] :
    (normalGenerationNumber M : ℝ) ≤ (n : ℝ) / 4 + 2 := by
  by_cases hhigh : (n : ℝ) / 4 < normalGenerationNumber M
  · obtain ⟨i, hi, hE, _, _, _⟩ := hprofile n hn G hG
      (fun x y => MulAction.exists_smul_eq G x y) ⟨M, inferInstance, hhigh⟩
    have h := hE.2 M inferInstance
    rcases hi with rfl | rfl <;> norm_num at h <;> linarith
  · linarith only [le_of_not_gt hhigh]

theorem binary_chosen_local_count_of_classifications (C : ℕ)
    (hprofile : ∀ n : ℕ, 2 < n → ExcessClassificationAtDegree n)
    (hNormalF : ∀ n : ℕ, 2 < n → QuotientLogBoundAtDegree n)
    (hproper16 : DegreeSixteenExcessTwoProperPrice) :
    BinaryChosenLocalCount C (surjCountExponent C : ℝ) := by
  intro B t n U R hR hchosen hpos hcut hU htrans hB
  let F := fun i => ↥(U i)
  let hR₀ (i : Fin (t+1)) := hR i 0
  let N := currentNormals F R hR₀
  let (i : Fin (t+1)) : (N i).val.Normal := (N i).property
  let Ns := currentTailNormals F R hR₀
  let (i : Fin t) : (Ns i).val.Normal := (Ns i).property
  let W := fun i : Fin t => U i.succ ⧸ (Ns i).val
  let p := Erdos1162.priority (n 0) (U 0) (N 0)
  have hmax (i : Fin (t+1)) : Erdos1162.priority (n i) (U i) (N i) ≤ p := by
    exact hchosen.maximal 0 i (Nat.zero_le _)
  have hThree : p ≤ 3 := priority_le_three (N 0).val
  have hpre (i : Fin (t+1)) : MulAction.IsPretransitive (U i) (Fin (n i)) := ⟨htrans i⟩
  have finish (e : ℝ) (hs : LiteralSuffixRankBudget n U R hR₀ e)
      (hT : HasQuotientLogBound (U 0 ⧸ (N 0).val) e ((n 0 : ℝ) / 2) ((n 0 : ℝ) / 4)) :
      PositiveEpiBound F n R hR₀ (((B : ℝ) + 2) ^ (surjCountExponent C : ℝ)) := by
    have : (R.chain 0 0).Normal := hR₀ 0
    change HasQuotientLogBound (U 0 ⧸ R.chain 0 0) e ((n 0 : ℝ) / 2) ((n 0 : ℝ) / 4) at hT
    obtain ⟨QF, hQF, hc, hz⟩ := hT
    have : QF.Normal := hQF
    have hE := positiveEpiBound_of_literalSuffixBudgets n U R hR₀ C B hcut hU hpre hB
      QF e (by simpa only [add_comm] using hc) hz hs
    exact positiveEpiBound_polynomial F n R hR₀ C B hE
  have hcases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hcases with hzero | hone | htwo | hthree
  · left
    intro i M hM
    have hp : Erdos1162.priority (n i.val) (U i.val) (N i.val) = 0 := by
      have h := hmax i.val
      omega
    have : (R.chain i.val 0).Normal := hR₀ i.val
    have : M.Normal := hM
    exact normalGenerationNumber_le_of_priority_zero (hU i.val) (htrans i.val) (hprofile (n i.val))
      (R.chain i.val 0) hp (fun h => i.property h.is_comm.comm) M
  · right
    have hT := quotientLogBound_of_priority_one (hU 0) (htrans 0) (hprofile (n 0))
      (hNormalF (n 0)) (N 0).val hone
    apply finish 1 ?_ hT
    apply literalSuffixRankBudget_of_prices n U R hR₀ hpos hU hpre 1
    change DependentProperPrice W (fun i => n i.succ) (fun i => U i.succ) 1
    intro i hna M hM hproper
    let : M.Normal := hM
    let : MulAction.IsPretransitive (U i.succ) (Fin (n i.succ)) := hpre i.succ
    have hno : ¬ HasExcess (U i.succ) (n i.succ) 2 := by
      intro hE
      have hQ : ¬ IsMulCommutative (U i.succ ⧸ (N i.succ).val) := fun h => hna h.is_comm.comm
      have hp : 2 ≤ Erdos1162.priority (n i.succ) (U i.succ) (N i.succ) := by
        by_cases h8 : n i.succ = 8
        · rw [(priority_eq_three_iff (N i.succ).val).mpr ⟨hQ, h8, hE⟩]
          decide
        · rw [(priority_eq_two_iff (N i.succ).val).mpr ⟨hQ, h8, hE⟩]
      have h := hmax i.succ
      omega
    simpa only [one_mul] using proper_normal_quarter_of_no_excess_two hprofile (U i.succ)
      (hU i.succ) hno M hproper
  · right
    have hT := quotientLogBound_of_priority_two (hU 0) (htrans 0) (hNormalF (n 0)) (N 0).val htwo
    apply finish (5/4) ?_ hT
    apply literalSuffixRankBudget_of_prices n U R hR₀ hpos hU hpre (5/4)
    change DependentProperPrice W (fun i => n i.succ) (fun i => U i.succ) (5/4)
    apply dependentProperPrice_fiveQuarters W (fun i => n i.succ) (fun i => U i.succ)
      (fun i => hpos i.succ) (fun i => hU i.succ) (fun i => hpre i.succ)
    · intro i hna hE
      have hp : Erdos1162.priority (n i.succ) (U i.succ) (N i.succ) = 3 :=
        (priority_eq_three_iff (N i.succ).val).mpr ⟨fun h => hna h.is_comm.comm, hE.2, hE.1⟩
      have h := hmax i.succ
      omega
    · intro i hi M hM hproper
      let : M.Normal := hM
      let : MulAction.IsPretransitive (U i.succ) (Fin (n i.succ)) := hpre i.succ
      exact proper_normal_price_sixteen hprofile hproper16 hi (U i.succ) (hU i.succ) M hproper
    · intro i hi M hM
      let : M.Normal := hM
      let : MulAction.IsPretransitive (U i.succ) (Fin (n i.succ)) := hpre i.succ
      exact normal_price_quarter_add_two hprofile (by omega) (U i.succ) (hU i.succ) M
  · right
    have htrans' (x y : Fin (n 0)) : ∃ g ∈ U 0, g x = y := by
      obtain ⟨g, hg⟩ := htrans 0 x y
      exact ⟨g.val, g.property, hg⟩
    obtain ⟨hc, hz⟩ := commutatorLog_add_three_mul_centralizerLog_le_of_priority_eq_three
      (hU 0) htrans' (N 0).val hthree
    exact finish 3 (literalSuffixRankBudget_three n U R hR₀ hpos hU hpre) ⟨⊤, inferInstance, hc, hz⟩

theorem canonical_binary_fixed_word_of_classifications (C : ℕ)
    (hprofile : ∀ n : ℕ, 2 < n → ExcessClassificationAtDegree n)
    (hNormalF : ∀ n : ℕ, 2 < n → QuotientLogBoundAtDegree n)
    (hproper16 : DegreeSixteenExcessTwoProperPrice) :
    CanonicalBinaryFixedWordBound C
      ((surjCountExponent C : ℝ) + (3+2^(2^C)+C^2 : ℕ) + ((2^C.factorial : ℕ)+1)) :=
  canonical_binary_fixed_word_of_local_count (Nat.cast_nonneg _) <|
    binary_chosen_local_count_of_classifications C hprofile hNormalF hproper16

theorem canonical_binary_fixed_word_of_remaining_cells (C : ℕ)
    (h16 : ExcessClassificationAtDegree 16) (h32 : ExcessClassificationAtDegree 32)
    (hlarge : ∀ n : ℕ, 64 ≤ n → ∀ (G : Subgroup (Perm (Fin n))), IsPGroup 2 G →
      (∀ x y : Fin n, ∃ g : G, g.val x = y) →
      ∀ N : Subgroup G, N.Normal → normalGenerationNumber N ≤ n/4)
    (hF16 : QuotientLogBoundAtDegree 16) (hF32 : QuotientLogBoundAtDegree 32)
    (hproper16 : DegreeSixteenExcessTwoProperPrice) :
    CanonicalBinaryFixedWordBound C
      ((surjCountExponent C : ℝ) + (3+2^(2^C)+C^2 : ℕ) + ((2^C.factorial : ℕ)+1)) := by
  have hprofile := excessProfile_of_remaining_degrees h16 h32 hlarge
  intro t
  exact @canonical_binary_fixed_word_of_classifications C hprofile
    (normalFTarget_of_remaining_cells hprofile hF16 hF32) hproper16 t

end Erdos1162.BinaryChosenLocalClassification
end M532

section M637
open Equiv Filter MulAction

namespace Erdos1162

def TransitiveFamilySublinearRank (P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ w : ℕ in atTop, ∀ U : Subgroup (Perm (Fin w)),
    IsPretransitive U (Fin w) → P w U → (Group.rank U:ℝ) ≤ ε*w

private theorem rank_of_small_order {w k : ℕ} (U : Subgroup (Perm (Fin w))) (h : Nat.card U ≤ 2^k) :
    Group.rank U ≤ k :=
  (rank_le_natLog_card U).trans ((Nat.log_mono_right h).trans_eq (Nat.log_pow (by decide) _))

private theorem rank_of_natural_alternating {w : ℕ} (hw : 5 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : alternatingGroup (Fin w) ≤ U) :
    Group.rank U ≤ 4 := by
  classical
  let : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let x : Fin w := ⟨0,by omega⟩
  let r := finRotate w
  let s := Equiv.swap x (r x)
  have hgen : Subgroup.closure ({r,s} : Set (Perm (Fin w))) = ⊤ :=
    Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le (by omega))
      (support_finRotate_of_le (by omega)) x
  have hrank : Group.rank (Perm (Fin w)) ≤ 2 := by
    have h := Group.rank_le (S := {r,s}) (by simpa using hgen)
    exact h.trans ((Finset.card_insert_le ..).trans (by simp))
  have hindex : U.index ≤ 2 := Nat.le_of_dvd (by decide)
    (alternatingGroup.index_eq_two (α := Fin w) ▸ Subgroup.index_dvd_of_le hU)
  exact U.rank_le_index_mul_rank.trans (Nat.mul_le_mul hindex hrank)

theorem primitive_budget_terminal_sublinear_rank {q : ℕ → ℕ} (hq : BlockOrderLogSublinear q) :
    TransitiveFamilySublinearRank (PrimitiveBudgetTerminal q) := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_ge (4/ε)
  filter_upwards [hq ε hε,eventually_ge_atTop N] with w hw hn
  intro U _ hU
  rcases hU with hs | ⟨hdeg,hnat⟩
  · have hr : (Group.rank U:ℝ) ≤ q w := by exact_mod_cast rank_of_small_order U hs
    have hlog : (1:ℝ) ≤ Nat.log 2 w+1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 w)]
    exact hr.trans ((le_mul_of_one_le_right (by positivity) hlog).trans hw)
  · have h4 : (4:ℝ) ≤ ε*w := by
      have hN' : (N:ℝ) ≤ w := by exact_mod_cast hn
      have he := (div_le_iff₀ hε).mp (hN.trans hN')
      simpa only [mul_comm] using he
    exact (by exact_mod_cast rank_of_natural_alternating hdeg U hnat : (Group.rank U:ℝ) ≤ 4).trans h4

private theorem natural_alternating_eq_or_top {w : ℕ} (hw : 2 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : alternatingGroup (Fin w) ≤ U) :
    U = alternatingGroup (Fin w) ∨ U = ⊤ := by
  let : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.mpr hw
  have hdiv : U.index ∣ 2 := alternatingGroup.index_eq_two (α := Fin w) ▸ Subgroup.index_dvd_of_le hU
  rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h
  · exact Or.inr (Subgroup.index_eq_one.mp h)
  · left
    have hm := Subgroup.relIndex_mul_index hU
    rw [h,alternatingGroup.index_eq_two] at hm
    exact le_antisymm (Subgroup.relIndex_eq_one.mp (by omega : (alternatingGroup (Fin w)).relIndex U = 1)) hU

private theorem primitive_budget_terminal_card_le (q : ℕ → ℕ) {w : ℕ} (hw : 2 ≤ w) :
    Nat.card {U : Subgroup (Perm (Fin w)) // IsPretransitive U (Fin w) ∧ PrimitiveBudgetTerminal q w U} ≤
      w.factorial^(q w)+2 := by
  classical
  let R := {U : Subgroup (Perm (Fin w)) // Group.rank U ≤ q w}
  let A := {U : Subgroup (Perm (Fin w)) // IsPretransitive U (Fin w) ∧ PrimitiveBudgetTerminal q w U}
  let encode (U : A) : R ⊕ Bool :=
    if h : Nat.card U.val ≤ 2^(q w) then .inl ⟨U.val,rank_of_small_order U.val h⟩
    else .inr (decide (U.val = ⊤))
  let recover : R ⊕ Bool → Subgroup (Perm (Fin w)) :=
    Sum.elim Subtype.val (fun b => if b then ⊤ else alternatingGroup (Fin w))
  have hrec (U : A) : recover (encode U) = U.val := by
    dsimp only [encode]
    split_ifs with hs
    · rfl
    · rcases natural_alternating_eq_or_top hw U.val (U.property.2.resolve_left hs).2 with h | h
      · by_cases ht : U.val = ⊤
        · simp [recover,ht]
        · change (if decide (U.val = ⊤) = true then ⊤ else alternatingGroup (Fin w)) = U.val
          rw [decide_eq_false ht]
          simp [h]
      · simp [recover,h]
  have hcode : Function.Injective encode := fun U V he =>
    Subtype.ext ((hrec U).symm.trans ((congrArg recover he).trans (hrec V)))
  have hcard := Nat.card_le_card_of_injective encode hcode
  have hR : Nat.card R ≤ w.factorial^(q w) := by
    simpa only [Nat.card_perm,Nat.card_fin] using card_subgroup_rank_le_le_pow (Perm (Fin w)) (q w)
  rw [Nat.card_sum,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool] at hcard
  exact hcard.trans (Nat.add_le_add_right hR _)

theorem primitive_budget_terminal_subquadratic {q : ℕ → ℕ} (hq : BlockOrderLogSublinear q) :
    HasSubquadraticExponent (fun w => Nat.card
      {U : Subgroup (Perm (Fin w)) // IsPretransitive U (Fin w) ∧ PrimitiveBudgetTerminal q w U}) := by
  apply hasSubquadraticExponent_of_eventually_le
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_ge (2/ε)
  filter_upwards [hq (ε/2) (by positivity),eventually_ge_atTop (max N 2)] with w hw hn
  have hw₂ : 2 ≤ w := (le_max_right N 2).trans hn
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
  have hNat : w.factorial^(q w) ≤ 2^(q w*w*(Nat.log 2 w+1)) := by
    have hfact : w.factorial ≤ 2^(w*(Nat.log 2 w+1)) := by
      calc
        _ ≤ w^w := Nat.factorial_le_pow w
        _ ≤ (2^(Nat.log 2 w+1))^w := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) w).le _
        _ = _ := by rw [← pow_mul,Nat.mul_comm]
    exact (Nat.pow_le_pow_left hfact _).trans_eq (by rw [← pow_mul]; ring)
  have hpow : (w.factorial:ℝ)^(q w) ≤ (2:ℝ)^((ε/2)*(w:ℝ)^2) := by
    refine (show (w.factorial:ℝ)^(q w) ≤ (2:ℝ)^(q w*w*(Nat.log 2 w+1)) by exact_mod_cast hNat).trans ?_
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) w)]
  have hN' : (N:ℝ) ≤ w := by exact_mod_cast (le_max_left N 2).trans hn
  have htwo : (2:ℝ) ≤ (2:ℝ)^((ε/2)*(w:ℝ)^2) := by
    calc
      (2:ℝ) = (2:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h := (div_le_iff₀ hε).mp (hN.trans hN')
        have hs : (w:ℝ) ≤ (w:ℝ)^2 := by
          nlinarith only [mul_le_mul_of_nonneg_right hw' (Nat.cast_nonneg (α := ℝ) w)]
        nlinarith only [h,mul_le_mul_of_nonneg_left hs hε.le]
  have hcard := primitive_budget_terminal_card_le q hw₂
  calc
    _ ≤ (w.factorial:ℝ)^(q w)+2 := by exact_mod_cast hcard
    _ ≤ (2:ℝ)^((ε/2)*(w:ℝ)^2) + (2:ℝ)^((ε/2)*(w:ℝ)^2) := add_le_add hpow htwo
    _ ≤ (2:ℝ)^((ε/2)*(w:ℝ)^2) * (2:ℝ)^((ε/2)*(w:ℝ)^2) := by
      rw [← mul_two]
      exact mul_le_mul_of_nonneg_left htwo (by positivity)
    _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]; congr 1; ring

end Erdos1162
end M637

section M663
namespace Erdos1162

open Equiv Filter MulAction WreathProduct

theorem card_natural_alternating_wreath_le_compressed_menu {r s : ℕ} (hr : 5 ≤ r) (hs : 0 < s)
    (P : Subgroup (Perm (Fin r))) (Q : Subgroup (Perm (Fin s))) [IsPretransitive Q (Fin s)]
    (hP : alternatingGroup (Fin r) ≤ P) :
    ∃ t ∈ Finset.Icc s (2*s),
      Nat.card {H : Subgroup (WreathProduct P Q (Fin s)) //
        WreathProduct.SurjectiveOnBlockStabilizers H.subtype ∧ Function.Surjective (fun u : H => u.val.right)} ≤
        2^(6*(r*s)*(Nat.log 2 (r*s)+1)^2)*Nat.card (transitiveSubgroups t) := by
  classical
  let : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  let φ := naturalAlternatingSign P.subtype
  let M := (Perm.sign.comp P.subtype).range
  let S := alternatingGroup (Fin r)
  let V := WreathProduct M Q (Fin s)
  let t := Nat.card (M × Fin s)
  let : IsSimpleGroup S := alternatingGroup.isSimpleGroup (by simpa only [Nat.card_fin] using hr)
  have hZ : IsCenterless S := ⟨alternatingGroup.center_eq_bot (by rw [Nat.card_fin]; omega)⟩
  have hM : Nat.card M ≤ 2 := naturalAlternatingSign_card_le_two P.subtype
  have hφ : Function.Surjective φ := MonoidHom.rangeRestrict_surjective _
  have hp : alternatingGroup (Fin r) ≤ P.subtype.range := by simpa only [Subgroup.range_subtype] using hP
  let k := naturalAlternatingSignKerEquiv P.subtype P.subtype_injective hp
  have ht : t = Nat.card M*s := by dsimp only [t]; rw [Nat.card_prod,Nat.card_fin]
  have htlo : s ≤ t := by
    rw [ht]
    exact Nat.le_mul_of_pos_left _ Nat.card_pos
  have hthi : t ≤ 2*s := by rw [ht]; exact Nat.mul_le_mul_right _ hM
  refine ⟨t,Finset.mem_Icc.mpr ⟨htlo,hthi⟩,?_⟩
  apply (card_full_simple_wreath_le_transitive_menu φ hφ k hZ).trans
  apply Nat.mul_le_mul_right
  let w := r*s
  let l := Nat.log 2 w+1
  have hw : 0 < w := Nat.mul_pos (by omega) hs
  have hl : 1 ≤ l := Nat.succ_pos _
  have hwl : w ≤ 2^l := (Nat.lt_pow_succ_log_self (by decide) w).le
  have hrw : r ≤ w := Nat.le_mul_of_pos_right _ hs
  have hsw : s ≤ w := Nat.le_mul_of_pos_left _ (by omega)
  have hfac (m : ℕ) (hm : m ≤ w) : m.factorial ≤ 2^(l*m) := by
    rw [pow_mul]
    exact m.factorial_le_pow.trans (Nat.pow_le_pow_left (hm.trans hwl) _)
  have hP' : Nat.card P ≤ 2^(l*r) :=
    (show Nat.card P ≤ r.factorial by simpa only [Nat.card_perm,Nat.card_fin] using P.card_le_card_group).trans (hfac r hrw)
  have hQ' : Nat.card Q ≤ 2^(l*s) :=
    (show Nat.card Q ≤ s.factorial by simpa only [Nat.card_perm,Nat.card_fin] using Q.card_le_card_group).trans (hfac s hsw)
  have hV : Nat.card V ≤ 2^((l+1)*s) := by
    rw [WreathProduct.card,Nat.card_fin]
    calc
      _ ≤ 2^s*2^(l*s) := Nat.mul_le_mul (Nat.pow_le_pow_left hM _) hQ'
      _ = _ := by rw [← pow_add]; congr 1; ring
  have hlog : Nat.log 2 (Nat.card V) ≤ (l+1)*s := by
    exact (Nat.log_mono_right hV).trans_eq (Nat.log_pow (by decide) _)
  have he₁ : l*r*(s+(l+1)*s) ≤ 5*w*l^2 := calc
    _ = (r*s)*(l*(l+2)) := by ring
    _ ≤ (r*s)*(5*l^2) := Nat.mul_le_mul_left _ (by
      nlinarith only [Nat.mul_le_mul_left l hl,Nat.zero_le (l*l)])
    _ = _ := by dsimp [w]; ring
  have h₁ : Nat.card P^(s+Nat.log 2 (Nat.card V)) ≤ 2^(5*w*l^2) := calc
    _ ≤ (2^(l*r))^(s+(l+1)*s) := (Nat.pow_le_pow_left hP' _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.add_le_add_left hlog _))
    _ = 2^(l*r*(s+(l+1)*s)) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he₁
  have hAut : Nat.card (MulAut S) ≤ 2^(4*l*r) := by
    apply (natural_alternating_automorphism_card_le hr).trans
    apply (Nat.pow_le_pow_left (hfac r hrw) _).trans_eq
    rw [← pow_mul]
    congr 1
    ring
  have h₂ : (s*Nat.card (MulAut S))^s ≤ 2^(5*w*l^2) := calc
    _ ≤ (2^l*2^(4*l*r))^s := Nat.pow_le_pow_left (Nat.mul_le_mul (hsw.trans hwl) hAut) _
    _ = 2^((l+4*l*r)*s) := by rw [← pow_add,← pow_mul]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have hmul := Nat.mul_le_mul_left l hl
      have hlr : l ≤ l*r := Nat.le_mul_of_pos_right _ (by omega)
      change (l+4*l*r)*s ≤ 5*(r*s)*l^2
      nlinarith only [Nat.mul_le_mul_right s hlr,Nat.mul_le_mul_right (r*s) hmul]
  have hthird : 1+5*w*l^2 ≤ 6*w*l^2 := by
    have hpos : 1 ≤ w*l^2 := Nat.succ_le_of_lt (Nat.mul_pos hw (by positivity))
    nlinarith only [hpos]
  change Nat.card P^(Nat.card (Fin s)+Nat.log 2 (Nat.card V)) +
    (Nat.card (Fin s)*Nat.card (MulAut S))^Nat.card (Fin s) ≤ 2^(6*w*l^2)
  rw [Nat.card_fin]
  calc
    _ ≤ 2^(5*w*l^2)+2^(5*w*l^2) := Nat.add_le_add h₁ h₂
    _ = 2^(1+5*w*l^2) := by rw [pow_add,pow_one,two_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hthird

end Erdos1162
end M663

section M723
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

local instance finiteCyclicOrbitMonoidHom {A B : Type} [Monoid A] [Monoid B]
    [Finite A] [Finite B] : Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

theorem permutation_hom_to_cyclic_le {b : ℕ} (J : Subgroup (Perm (Fin b)))
    (T : Type) [Group T] [Finite T] [IsCyclic T] :
    (Nat.card (J →* T) : ℝ) ≤ (2 : ℝ) ^ ((8 / 15 : ℝ) * b) := by
  let : CommGroup T := IsCyclic.commGroup
  have hcount : Nat.card (J →* T) ≤ Nat.card (Group.Abelianization J) :=
    (Nat.card_congr (Group.Abelianization.lift : (J →* T) ≃ (Group.Abelianization J →* T))).le.trans
      card_hom_to_cyclic_le
  apply natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le
  exact (Nat.pow_le_pow_left hcount 3).trans (by
    simpa only [Nat.card_fin] using card_abelianization_pow_three_le_three_pow (G := J) (Y := Fin b))

theorem cyclic_orbit_axis_maps_le {b w : ℕ} (J : Subgroup (Perm (Fin b)))
    {U : Subgroup (Perm (Fin w))} (N : Subgroup U) [N.Normal] [IsCyclic (U ⧸ N)] :
    (Nat.card {f : J →* U ⧸ N // Function.Surjective f} : ℝ) ≤
      (2 : ℝ) ^ ((8 / 15 : ℝ) * b) := by
  have hcount : Nat.card {f : J →* U ⧸ N // Function.Surjective f} ≤
      Nat.card (J →* U ⧸ N) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact (by exact_mod_cast hcount : (Nat.card {f : J →* U ⧸ N // Function.Surjective f} : ℝ) ≤
    Nat.card (J →* U ⧸ N)).trans (permutation_hom_to_cyclic_le J (U ⧸ N))

theorem cyclic_orbit_quotient_maps_le {b w : ℕ} (J : Subgroup (Perm (Fin b)))
    (U : Subgroup (Perm (Fin w))) [IsCyclic U] :
    (Nat.card (OrbitQuotientMap J U) : ℝ) ≤
      Nat.card {N : Subgroup U // N.Normal} * (2 : ℝ) ^ ((8 / 15 : ℝ) * b) := by
  classical
  let : Fintype {N : Subgroup U // N.Normal} := Fintype.ofFinite _
  rw [OrbitQuotientMap, Nat.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _ : {N : Subgroup U // N.Normal}, (2 : ℝ) ^ ((8 / 15 : ℝ) * b) := by
      apply Finset.sum_le_sum
      intro N _
      let : N.val.Normal := N.property
      let : IsCyclic (U ⧸ N.val) :=
        isCyclic_of_surjective (QuotientGroup.mk' N.val) (QuotientGroup.mk'_surjective N.val)
      exact cyclic_orbit_axis_maps_le J N.val
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

theorem cyclic_local_action_recurrence {w : ℕ} (hw : 6 ≤ w)
    (U : Subgroup (Perm (Fin w))) [IsCyclic U] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*
          ((Nat.card (Subgroup (Perm (Fin b))):ℝ)/subgroupCountBenchmark b) := by
  classical
  let D : ℝ := Nat.card {N : Subgroup U // N.Normal}
  have hwR : (3 : ℝ) ≤ (w / 2 : ℕ) := by
    exact_mod_cast (show 3 ≤ w / 2 by omega)
  obtain ⟨K,hK,hrow⟩ := strict_width_cold_budget w D (8 / 15)
    (by dsimp [D]; positivity) (by linarith)
  refine ⟨K,hK,?_⟩
  filter_upwards [hrow] with b hb
  have hcount := card_subgroups_with_local_action_le_sum b w U
  have hreal : (Nat.card {H : Subgroup (Perm (Fin (b+w))) // ∃ u, InducesLocalAction H u U} : ℝ) ≤
      ((b+w).descFactorial w : ℝ) *
        ∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J U) : ℝ) := by
    exact_mod_cast hcount
  have hexp : (2:ℝ)^(-((((w/2:ℕ):ℝ)/4-8/15)/2)*b) ≤
      (2:ℝ)^(-(1/64:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith
  rw [subgroupFamilyRatio]
  calc
    _ ≤ (((b+w).descFactorial w : ℝ) *
        ∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J U) : ℝ)) /
          subgroupCountBenchmark (b+w) :=
      div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos _).le
    _ ≤ ((b+w).descFactorial w : ℝ) * (D * (2 : ℝ) ^ ((8/15 : ℝ)*b)) *
          Nat.card (Subgroup (Perm (Fin b))) / subgroupCountBenchmark (b+w) := by
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ ≤ ∑ _ : Subgroup (Perm (Fin b)), D * (2 : ℝ) ^ ((8/15 : ℝ)*b) :=
          Finset.sum_le_sum (fun J _ => cyclic_orbit_quotient_maps_le J U)
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, mul_comm]
    _ ≤ _ := hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK)
      (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le))

theorem cyclic_local_action_even_polynomial {w : ℕ} (hw : 6 ≤ w)
    (U : Subgroup (Perm (Fin w))) [IsCyclic U] :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  obtain ⟨K,hK,hrow⟩ := cyclic_local_action_recurrence hw U
  have hforward := forward_row_of_strict_quotient_recurrence (show 0 < w by omega) U hK hrow
  apply EvenFamilyPolynomialForwardBound.of_exponential_average hK
    (c := 1/256) (by norm_num)
  filter_upwards [hforward] with n hn
  exact fun _ => hn

abbrev HasCyclicTransitiveOrbit {n : ℕ} (w : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  HasTransitiveOrbitWith w (fun U => IsCyclic U) H

theorem hasCyclicTransitiveOrbit_of_actual_orbit {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (x : Fin n)
    (hcyclic : IsCyclic (MulAction.toPermHom H (orbit H x)).range) :
    HasCyclicTransitiveOrbit (Nat.card (orbit H x)) H := by
  let e := Finite.equivFin (orbit H x)
  let f := MulAction.toPermHom H (orbit H x)
  let ρ := e.permCongrHom.toMonoidHom.comp f
  let u := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ orbit H x))
  have h (g : H) (i : Fin (Nat.card (orbit H x))) : g.val (u i) = u (ρ g i) := by
    change g.val (e.symm i).val = (e.symm (e (g • e.symm i))).val
    rw [e.symm_apply_apply]
    rfl
  have ht : IsPretransitive ρ.range (Fin (Nat.card (orbit H x))) := by
    constructor
    intro i j
    obtain ⟨g,hg⟩ := exists_smul_eq H (e.symm i) (e.symm j)
    refine ⟨ρ.rangeRestrict g,?_⟩
    change e (g • e.symm i) = j
    rw [hg,e.apply_symm_apply]
  let : IsCyclic f.range := hcyclic
  have hc : IsCyclic ρ.range := by
    rw [show ρ.range = f.range.map e.permCongrHom.toMonoidHom from MonoidHom.range_comp _ _]
    exact isCyclic_of_surjective (e.permCongrHom.toMonoidHom.subgroupMap f.range)
      (e.permCongrHom.toMonoidHom.subgroupMap_surjective f.range)
  refine ⟨ρ.range,⟨ht,hc⟩,u,?_,?_⟩
  · intro g hg
    let k : H := ⟨g,hg⟩
    exact ⟨ρ.rangeRestrict k,h k⟩
  · intro p
    obtain ⟨g,rfl⟩ := ρ.rangeRestrict_surjective p
    exact ⟨g.val,g.property,h g⟩

theorem even_family_polynomial_exists_finite {T : Type} [Finite T]
    (P : T → (n : ℕ) → Subgroup (Perm (Fin n)) → Prop)
    (hP : ∀ t, EvenFamilyPolynomialForwardBound (P t)) :
    EvenFamilyPolynomialForwardBound (fun n H => ∃ t, P t n H) := by
  classical
  let : Fintype T := Fintype.ofFinite _
  intro k
  choose K hK hrow using fun t => hP t k
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  intro he
  let Src := {H : Subgroup (Perm (Fin n)) // ∃ t, P t n H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t n H}
  let mark (H : Src) : Σ t : T, Rows t := ⟨H.property.choose,H.val,H.property.choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src : ℝ) ≤ ∑ t, (Nat.card (Rows t) : ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t he)).trans_eq
  rw [← Finset.sum_mul, ← Finset.sum_div]

theorem cyclic_transitive_orbit_even_polynomial {w : ℕ} (hw : 6 ≤ w) :
    EvenFamilyPolynomialForwardBound (fun _ H => HasCyclicTransitiveOrbit w H) := by
  let T := {U : Subgroup (Perm (Fin w)) // IsCyclic U}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  have hrows := even_family_polynomial_exists_finite P (fun t => by
    let : IsCyclic t.val := t.property
    exact cyclic_local_action_even_polynomial hw t.val)
  apply hrows.mono
  intro n _ H hH
  obtain ⟨U,⟨_,hc⟩,u,hu⟩ := hH
  exact ⟨⟨U,hc⟩,u,hu⟩

theorem bounded_cyclic_transitive_orbit_even_polynomial (W : ℕ) :
    EvenFamilyPolynomialForwardBound
      (fun _ H => ∃ w, 6 ≤ w ∧ w < W ∧ HasCyclicTransitiveOrbit w H) := by
  let T := {w : Fin W // 6 ≤ w.val}
  have hrows := even_family_polynomial_exists_finite
    (fun t : T => fun _ H => HasCyclicTransitiveOrbit t.val.val H)
    (fun t => cyclic_transitive_orbit_even_polynomial t.property)
  apply hrows.mono
  intro n _ H hH
  obtain ⟨w,hw,hW,h⟩ := hH
  exact ⟨⟨⟨w,hW⟩,hw⟩,h⟩

end Erdos1162
end M723

section M740
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

def OddFamilyPolynomialForwardBound (P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Odd n →
    subgroupFamilyRatio n (P n) ≤ C/((n+1:ℕ):ℝ)^k *
      (1+∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True))

theorem odd_family_polynomial_of_predecessor_card_le
    (P Q : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop) (D p : ℕ)
    (hcard : ∀ᶠ n : ℕ in atTop, Odd n →
      Nat.card {H : Subgroup (Perm (Fin n)) // Q n H} ≤
        D*(n+1)^p*Nat.card {J : Subgroup (Perm (Fin (n-1))) // P (n-1) J})
    (hP : EvenFamilyPolynomialForwardBound P) : OddFamilyPolynomialForwardBound Q := by
  apply odd_forward_row_of_even_predecessor
    (fun n => subgroupFamilyRatio n (fun _ => True))
    (fun n => subgroupFamilyRatio n (P n)) (fun n => subgroupFamilyRatio n (Q n))
    (fun n => familyRatio_nonneg n _) (p+3) (64*(D:ℝ)) (by positivity) ?_ hP
  filter_upwards [hcard,eventually_ge_atTop 1] with n hcard hn hodd
  let m := n-1
  let N : ℝ := ((n+1:ℕ):ℝ)
  have hm : m+1 = n := Nat.sub_add_cancel hn
  have hparity : m % 2 = 0 := by
    obtain ⟨i,hi⟩ := hodd
    dsimp [m]
    omega
  have hshift : (m:ℝ)+2 = N := by
    have h : ((m+1:ℕ):ℝ) = n := by exact_mod_cast hm
    push_cast at h
    dsimp [N]
    push_cast
    linarith only [h]
  have hbench := benchmark_predecessor_div_le_parity m
  rw [hm,hparity,hshift] at hbench
  simp only [Nat.cast_zero,zero_div,neg_zero,zero_mul,Real.rpow_zero,mul_one] at hbench
  have hB := subgroupCountBenchmark_pos n
  have hBm := subgroupCountBenchmark_pos m
  have hcount : (Nat.card {H : Subgroup (Perm (Fin n)) // Q n H}:ℝ) ≤
      (D:ℝ)*N^p*(Nat.card {J : Subgroup (Perm (Fin m)) // P m J}:ℝ) := by
    dsimp only [m,N]
    exact_mod_cast hcard hodd
  calc
    _ ≤ (D:ℝ)*N^p*(Nat.card {J : Subgroup (Perm (Fin m)) // P m J}:ℝ) /
          subgroupCountBenchmark n := by
      unfold subgroupFamilyRatio
      exact div_le_div_of_nonneg_right hcount hB.le
    _ = (D:ℝ)*N^p*(subgroupCountBenchmark m / subgroupCountBenchmark n) *
          subgroupFamilyRatio m (P m) := by
      unfold subgroupFamilyRatio
      field_simp [hB.ne',hBm.ne']
    _ ≤ (D:ℝ)*N^p*(64*N^3)*subgroupFamilyRatio m (P m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbench (by positivity))
        (familyRatio_nonneg ..)
    _ = _ := by rw [pow_add]; ring

theorem direct_odd_zero_defect_marker_counts {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (hn : Odd n) (hfit : FitsDirectMarkerProfile H) (hzero : ¬ HasDirectPositiveMarkerDefect H) :
    (actualOrbitCount H 1 = 1 ∧ actualOrbitCount H 3 = 0) ∨
      (actualOrbitCount H 1 = 0 ∧ actualOrbitCount H 3 = 1) := by
  have hnot : ¬ 1 ≤ (actualOrbitCount H 3 + actualOrbitCount H 1 - n % 2) / 2 :=
    fun h => hzero ⟨hfit,h⟩
  have hparity := hfit.orbitCount_modEq
  change n % 2 = (actualOrbitCount H 3 + actualOrbitCount H 1) % 2 at hparity
  obtain ⟨a,ha⟩ := hn
  omega

end Erdos1162
end M740

section M746
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

theorem cyclic_four_packet_recurrence (k n : ℕ) (hn : 2^k ≤ n) :
    subgroupFamilyRatio n HasLargeCyclicFourPacket ≤
      64/((n+1:ℕ):ℝ)^k * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let R (b : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ a, 64*(Nat.log 2 n+1) ≤ a ∧
    ∃ he : b+4*a = n, HasCyclicFourPacket b a ((subgroupDegreeEquiv he).symm H)
  let A (b : Fin n) := {H : Subgroup (Perm (Fin n)) // R b.val H}
  let X := {H : Subgroup (Perm (Fin n)) // HasLargeCyclicFourPacket H}
  let mark (H : X) : Σ b : Fin n, A b := by
    let a := H.property.choose
    have ha : 64*(Nat.log 2 n+1) ≤ a := H.property.choose_spec.1
    let b := H.property.choose_spec.2.choose
    have he : b+4*a = n := H.property.choose_spec.2.choose_spec.choose
    have hb : b < n := by omega
    exact ⟨⟨b,hb⟩,H.val,a,ha,H.property.choose_spec.2.choose_spec⟩
  have hi : Function.Injective mark :=
    fun _ _ h => Subtype.ext (congrArg (fun z : Σ b : Fin n, A b => z.2.val) h)
  have hcard : (Nat.card X:ℝ) ≤ ∑ b : Fin n, (Nat.card (A b):ℝ) := by
    have h := Nat.card_le_card_of_injective mark hi
    rw [Nat.card_sigma] at h
    exact_mod_cast h
  let C := 64/((n+1:ℕ):ℝ)^k
  have hrow (b : Fin n) : (Nat.card (A b):ℝ)/subgroupCountBenchmark n ≤ C*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b := by
    by_cases h : ∃ a, 64*(Nat.log 2 n+1) ≤ a ∧ b.val+4*a = n
    · obtain ⟨a,ha,he⟩ := h
      let e := subgroupDegreeEquiv he
      have hp (H : A b) : HasCyclicFourPacket b.val a (e.symm H.val) := by
        obtain ⟨a',_,he',hp⟩ := H.property
        have hr : a' = a := by omega
        subst a'
        exact hp
      have h := Nat.card_le_card_of_injective
        (fun H : A b => (⟨e.symm H.val,hp H⟩ : {U // HasCyclicFourPacket b.val a U}))
        (fun _ _ h => Subtype.ext (e.symm.injective (congrArg (fun z : {U // HasCyclicFourPacket b.val a U} => z.val) h)))
      apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) ?_).trans
      · have hr := cyclic_four_packet_ratio_polynomial k b.val a (by rwa [he]) (by rwa [he])
        simpa only [subgroupFamilyRatio,C,he] using hr
      · exact (subgroupCountBenchmark_pos _).le
    · have : IsEmpty (A b) := ⟨fun H => h ⟨H.property.choose,H.property.choose_spec.1,
        H.property.choose_spec.2.choose⟩⟩
      rw [Nat.card_of_isEmpty,Nat.cast_zero,zero_div]
      exact mul_nonneg (by dsimp [C]; positivity) (familyRatio_nonneg _ _)
  have hpos : 0 ≤ subgroupCountBenchmark n := (subgroupCountBenchmark_pos _).le
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hcard hpos).trans
  rw [Finset.sum_div]
  apply (Finset.sum_le_sum (fun b _ => hrow b)).trans_eq
  rw [← Finset.mul_sum]
  exact congrArg (fun r => C*r) (Fin.sum_univ_eq_sum_range (fun m => (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m) n)

theorem large_cyclic_four_packet_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasLargeCyclicFourPacket H) := by
  intro k
  refine ⟨64,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (2^k : ℕ)] with n hn
  intro _
  have hsum : (∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m) ≤ evenForwardSum n := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
      (fun m _ _ => familyRatio_nonneg m _)).trans
    exact le_add_of_nonneg_left zero_le_one
  exact (cyclic_four_packet_recurrence k n hn).trans
    (mul_le_mul_of_nonneg_left hsum (by positivity))

end Erdos1162
end M746

section M756
open Equiv Filter
open scoped BigOperators Classical

namespace Erdos1162

def HasSmallRealizedMixedEvenCriticalProfile {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ a : ℕ, 0 < a ∧ a < 64*(Nat.log 2 n+1) ∧
    ∃ (r : ℕ) (e : 2*r+4*a = n),
      HasRealizedMixedEvenCriticalProfile r a ((subgroupDegreeEquiv e).symm H)

private def smallMixedProfileAt (n a : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  0 < a ∧ a < 64*(Nat.log 2 n+1) ∧ ∃ (r : ℕ) (e : 2*r+4*a = n),
    HasRealizedMixedEvenCriticalProfile r a ((subgroupDegreeEquiv e).symm H)

private theorem smallMixedProfileAt_ratio_le {n a : ℕ} :
    subgroupFamilyRatio n (smallMixedProfileAt n a) ≤
      128*((n : ℝ)+1)^2*(2*((n : ℝ)+1))^(2*a+1)*
        (Nat.card (Submodule (ZMod 2) (Fin a → ZMod 2)) : ℝ)*
        (2 : ℝ)^(92-(n : ℝ)/4) := by
  classical
  by_cases h : 0 < a ∧ a < 64*(Nat.log 2 n+1) ∧ ∃ r, 2*r+4*a = n
  · obtain ⟨ha,_,r,he⟩ := h
    let e := subgroupDegreeEquiv he
    let P := {H // smallMixedProfileAt n a H}
    let Q := {H // HasRealizedMixedEvenCriticalProfile r a H}
    have hQ (H : P) : HasRealizedMixedEvenCriticalProfile r a (e.symm H.val) := by
      obtain ⟨_,_,b,hb,Hq⟩ := H.property
      have hr : b = r := by omega
      subst b
      exact Hq
    let code (H : P) : Q := ⟨e.symm H.val,hQ H⟩
    have hi : Function.Injective code := fun _ _ h => Subtype.ext
      (e.symm.injective (congrArg (fun z : Q => z.val) h))
    have hh := realized_mixedEvenCriticalProfile_ratio_le (r := r) ha
    rw [subgroupFamilyRatio] at hh ⊢
    have hcount : (Nat.card P : ℝ) ≤ Nat.card Q := by
      exact_mod_cast Nat.card_le_card_of_injective code hi
    apply (div_le_div_of_nonneg_right hcount (subgroupCountBenchmark_pos n).le).trans
    change (Nat.card Q : ℝ)/subgroupCountBenchmark (2*r+4*a) ≤ _ at hh
    rwa [he] at hh
  · have : IsEmpty {H // smallMixedProfileAt n a H} := ⟨fun H => h
      ⟨H.property.1,H.property.2.1,H.property.2.2.choose,H.property.2.2.choose_spec.choose⟩⟩
    rw [subgroupFamilyRatio,Nat.card_of_isEmpty,Nat.cast_zero,zero_div]
    positivity

theorem small_mixed_evenCriticalProfile_polynomial (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasSmallRealizedMixedEvenCriticalProfile ≤ 128/((n+1 : ℕ) : ℝ)^k := by
  classical
  filter_upwards [eventually_cyclicFour_small_profile_overhead_le k] with n hn
  let P := {H : Subgroup (Perm (Fin n)) // HasSmallRealizedMixedEvenCriticalProfile H}
  let Q (a : Fin (n+1)) := {H : Subgroup (Perm (Fin n)) // smallMixedProfileAt n a.val H}
  let code (H : P) : Σ a : Fin (n+1), Q a := by
    let a := H.property.choose
    have ha : a < n+1 := by
      obtain ⟨r,hr,_⟩ := H.property.choose_spec.2.2
      omega
    exact ⟨⟨a,ha⟩,H.val,H.property.choose_spec⟩
  have hi : Function.Injective code := fun _ _ h => Subtype.ext
    (congrArg (fun q : Σ a : Fin (n+1), Q a => q.2.val) h)
  have hraw := Nat.card_le_card_of_injective code hi
  rw [Nat.card_sigma] at hraw
  have hcount : (Nat.card P : ℝ) ≤ ∑ a : Fin (n+1), (Nat.card (Q a) : ℝ) := by
    exact_mod_cast hraw
  let z : ℝ := ((n+1 : ℕ) : ℝ)
  have hrow (a : Fin (n+1)) : subgroupFamilyRatio n (smallMixedProfileAt n a.val) ≤
      (128/z^k)/z := by
    by_cases ha : a.val < 64*(Nat.log 2 n+1)
    · apply smallMixedProfileAt_ratio_le.trans
      apply (le_div_iff₀ (by dsimp [z]; positivity)).mpr
      have hh := mul_le_mul_of_nonneg_left (hn a.val ha) (show (0 : ℝ) ≤ 128 by norm_num)
      simp only [Nat.cast_add,Nat.cast_one] at hh ⊢
      convert hh using 1 <;> dsimp only [z] <;> push_cast <;> ring
    · have : IsEmpty (Q a) := ⟨fun H => ha H.property.2.1⟩
      rw [subgroupFamilyRatio]
      change (Nat.card (Q a) : ℝ)/_ ≤ _
      rw [Nat.card_of_isEmpty,Nat.cast_zero,zero_div]
      dsimp only [z]
      positivity
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hcount (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  apply (Finset.sum_le_sum (fun a _ => hrow a)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change z*((128/z^k)/z) = 128/z^k
  field_simp [show z ≠ 0 by dsimp only [z]; positivity]

theorem small_mixed_evenCriticalProfile_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasSmallRealizedMixedEvenCriticalProfile H) := by
  intro k
  refine ⟨128,by norm_num,?_⟩
  filter_upwards [small_mixed_evenCriticalProfile_polynomial k] with n hn
  intro _
  exact hn.trans (le_mul_of_one_le_right (by positivity) (one_le_evenForwardSum n))

theorem small_cyclicFour_or_evenCritical_cover_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasCyclicFourOrEvenCriticalOrbitCover H ∧
      ¬ HasEvenCriticalOrbitCover H ∧ ¬ HasLargeCyclicFourPacket H) := by
  apply small_mixed_evenCriticalProfile_even_polynomial.mono
  rintro n hn H ⟨h,hcrit,hsmall⟩
  let a := Nat.card (regularCyclicFourSupports H)
  let r := n/2-2*a
  exact ⟨a,h.regularSupportCount_pos hcrit,regularCyclicFourSupports_card_lt_of_not_large H hsmall,
    r,h.hasRealizedProfile hn⟩

end Erdos1162
end M756

section M832
namespace Erdos1162

theorem even_noncanonical_polynomial_of_outside_frontier
    (hbinary : EvenFamilyPolynomialForwardBound (fun _ H => IsDirectNoncriticalBinary H))
    (hmarker : EvenFamilyPolynomialForwardBound (fun _ H => HasDirectPositiveMarkerDefect H))
    (houtside : EvenFamilyPolynomialForwardBound (OutsideDirectEvenFrontier 5)) :
    EvenRemainderHasPolynomialForwardBounds := by
  obtain ⟨W,_,hW⟩ := exists_even_direct_frontier_cutoff
  have hsmall : EvenFamilyPolynomialForwardBound (fun _ H =>
      ∃ w, 5 ≤ w ∧ w < W ∧ HasNaturalAlternatingAction w H) :=
    bounded_natural_alternating_even_polynomial W
  apply hW hbinary hmarker
  apply (hsmall.union houtside).mono
  rintro n _ H ⟨hcanon,hcritical,hfit,hfixed,hpacket,hlarge⟩
  by_cases ha : HasDirectNaturalAlternatingOrbit 5 n H
  · refine Or.inl ?_
    obtain ⟨w,hw,h⟩ := ha
    obtain ⟨hfive,hn⟩ := Finset.mem_Icc.mp hw
    refine ⟨w,hfive,lt_of_not_ge ?_,h⟩
    exact fun hW => hlarge ⟨w,Finset.mem_Icc.mpr ⟨hW,hn⟩,h⟩
  · exact Or.inr ⟨hcanon,hcritical,hfit,hfixed,hpacket,ha⟩

end Erdos1162
end M832

section M833
open Equiv Filter

namespace Erdos1162

def HasBinarySignTriplePacketInDegree (t : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (b : ℕ) (e : b+3*t=n), (e ▸ HasBinarySignTriplePacket b t) H

private theorem hasBinarySignTriplePacketInDegree_iff (b t : ℕ)
    (H : Subgroup (Perm (Fin (b+3*t)))) :
    HasBinarySignTriplePacketInDegree t H ↔ HasBinarySignTriplePacket b t H := by
  constructor
  · rintro ⟨b', e, h⟩
    obtain rfl : b'=b := by omega
    exact h
  · intro h
    exact ⟨b,rfl,h⟩

noncomputable def repeatedTriplePointingConstant (t : ℕ) : ℝ :=
  (repeatedTripleLiftBound t:ℝ) * (4*(2:ℝ)^((((t/2:ℕ):ℝ)+1)/4))*2^(t+2)

theorem binary_sign_triple_packet_normalized_row (b t : ℕ) (ht : 2 ≤ t) :
    subgroupFamilyRatio (b+3*t) (HasBinarySignTriplePacket b t) ≤
      repeatedTriplePointingConstant t * ((b+3*t+1:ℕ):ℝ)^(4*t+2) * (2:ℝ)^(-(1/8:ℝ)*(b+3*t)) *
        subgroupFamilyRatio (b+2*t) (fun _ => True) := by
  let n := b+3*t
  let d := b+2*t
  have hnd : d+t=n := by dsimp [n,d]; omega
  let E : ℝ := (2:ℝ)^(-(1/8:ℝ)*n)
  have hfac : (n.descFactorial (3*t):ℝ) ≤ ((n+1:ℕ):ℝ)^(3*t) := by
    exact_mod_cast (Nat.descFactorial_le_pow n (3*t)).trans (Nat.pow_le_pow_left (by omega) _)
  have hmark : (1:ℝ) ≤ n.descFactorial t := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by dsimp [n]; omega : t ≤ n)
  have hrate : (2:ℝ)^(-(((t/2:ℕ):ℝ)/4)*d) ≤ E := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have ht' : (1:ℝ) ≤ (t/2:ℕ) := by exact_mod_cast (show 1 ≤ t/2 by omega)
    have hd : (n:ℝ) ≤ 2*d := by exact_mod_cast (show n ≤ 2*d by dsimp [n,d]; omega)
    have hmul := mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) d)
    linarith only [hd,hmul]
  have hbench : subgroupCountBenchmark d/subgroupCountBenchmark n ≤
      (4*(2:ℝ)^((((t/2:ℕ):ℝ)+1)/4))*(2*((n:ℝ)+1))^(t+2)*E := by
    calc
      _ ≤ (n.descFactorial t:ℝ)*subgroupCountBenchmark d/subgroupCountBenchmark n :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_left (subgroupCountBenchmark_pos d).le hmark)
          (subgroupCountBenchmark_pos n).le
      _ ≤ _ := by
        have h := benchmark_pointing_le d t
        rw [hnd] at h
        exact h.trans (mul_le_mul_of_nonneg_left hrate (by positivity))
  have hcount := card_hasBinarySignTriplePacket_le b t
  have htotal : subgroupFamilyRatio d (fun _ => True) =
      (Nat.card (Subgroup (Perm (Fin d))):ℝ)/subgroupCountBenchmark d := by
    simp only [subgroupFamilyRatio,Nat.card_subtype_true]
  let L : ℝ := repeatedTripleLiftBound t
  have hL : 0 ≤ L := by dsimp [L]; positivity
  calc
    _ ≤ ((n.descFactorial (3*t):ℝ)*(Nat.card (Subgroup (Perm (Fin d)))*L))/subgroupCountBenchmark n := by
      rw [subgroupFamilyRatio]
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos n).le
      dsimp only [n,d,L]
      exact_mod_cast hcount
    _ = (n.descFactorial (3*t):ℝ)*L*(subgroupCountBenchmark d/subgroupCountBenchmark n)*
          subgroupFamilyRatio d (fun _ => True) := by
      rw [htotal]
      field_simp [(subgroupCountBenchmark_pos d).ne',(subgroupCountBenchmark_pos n).ne']
    _ ≤ ((n+1:ℕ):ℝ)^(3*t)*L*
          ((4*(2:ℝ)^((((t/2:ℕ):ℝ)+1)/4))*(2*((n:ℝ)+1))^(t+2)*E)*
            subgroupFamilyRatio d (fun _ => True) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right hfac hL) hbench
          (div_nonneg (subgroupCountBenchmark_pos d).le (subgroupCountBenchmark_pos n).le)
          (mul_nonneg (by positivity) hL))
        (familyRatio_nonneg ..)
    _ = _ := by
      have hexp : 4*t+2 = 3*t+(t+2) := by omega
      simp only [n,E,L,repeatedTriplePointingConstant,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
        Nat.cast_one,mul_pow,hexp,pow_add]
      ring

set_option maxHeartbeats 800000 in

theorem binary_sign_triple_packet_polynomial (t : ℕ) (ht : 2 ≤ t) :
    EvenFamilyPolynomialForwardBound (fun _ H => HasBinarySignTriplePacketInDegree t H) := by
  intro k
  let p := 4*t+2
  let D := repeatedTriplePointingConstant t
  have hD : 0 ≤ D := by dsimp [D,repeatedTriplePointingConstant]; positivity
  refine ⟨D*(2:ℝ)^(p+k),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (3*t),
    eventually_shifted_pow_le_mul_two_rpow 1 (p+k) (show (0:ℝ)<1/8 by norm_num)]
    with n hn hpoly
  replace hpoly : ((n+1:ℕ):ℝ)^(p+k)*(2:ℝ)^(-(1/8:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^(p+k)*(2:ℝ)^(-((1/8:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/8:ℝ)*n/2+-(1/8)*n = -((1/8)/2)*n by ring] at h
  intro _
  let b := n-3*t
  let B : ℝ := ((n+1:ℕ):ℝ)
  let E : ℝ := (2:ℝ)^(-(1/8:ℝ)*n)
  have hb : b+3*t=n := Nat.sub_add_cancel hn
  have hrow (a : ℕ) : subgroupFamilyRatio (a+3*t) (HasBinarySignTriplePacketInDegree t) ≤
      D*((a+3*t+1:ℕ):ℝ)^p*(2:ℝ)^(-(1/8:ℝ)*(a+3*t))*
        subgroupFamilyRatio (a+2*t) (fun _ => True) := by
    apply (familyRatio_mono (a+3*t) (fun H => (hasBinarySignTriplePacketInDegree_iff a t H).mp)).trans
      (binary_sign_triple_packet_normalized_row a t ht)
  have hrow := hrow b
  rw [hb] at hrow
  have hbR : (b:ℝ)+3*(t:ℝ)=n := by exact_mod_cast hb
  rw [hbR] at hrow
  have hhalf : (2:ℝ)^(-((1/8:ℝ)/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hp : B^(p+k)*E ≤ (2:ℝ)^(p+k) := by
    apply le_trans _ (mul_le_of_le_one_right (by positivity) hhalf)
    simpa only [B,E,Nat.reduceAdd,Nat.cast_ofNat] using hpoly
  have hcoeff : D*B^p*E ≤ (D*2^(p+k))/B^k := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = D*(B^(p+k)*E) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp hD
  have hsum : subgroupFamilyRatio (b+2*t) (fun _ => True) ≤ evenForwardSum n := by
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    exact Finset.single_le_sum (f := fun m => subgroupFamilyRatio m (fun _ => True))
      (fun m _ => familyRatio_nonneg m _) (Finset.mem_range.mpr (by omega : b+2*t<n+1))
  exact hrow.trans (mul_le_mul hcoeff hsum (familyRatio_nonneg ..) (by positivity))

end Erdos1162
end M833

section M872
open Equiv Filter
namespace Erdos1162

theorem odd_noncanonical_realized_profile_polynomial (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Odd n →
      subgroupFamilyRatio n (fun H => HasRealizedCriticalProfile n H ∧
        H ∉ Set.range (configurationEmbedding n)) ≤ K/((n+1:ℕ):ℝ)^k := by
  obtain ⟨C,hC,hTail⟩ := odd_noncanonical_realized_profile_tail
  refine ⟨C*(2:ℝ)^(2*k), by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    change b ≤ n/2
    omega
  filter_upwards [ht.eventually hTail, ht.eventually
    (eventually_shifted_pow_le_mul_two_rpow 1 k (show (0:ℝ) < 1/64 by norm_num))]
    with n hcount hpoly
  intro hn
  let a := n/2
  have hn' : 2*a+1 = n := by obtain ⟨d,hd⟩ := hn; dsimp [a]; omega
  have hratio : subgroupFamilyRatio n (fun H => HasRealizedCriticalProfile n H ∧
      H ∉ Set.range (configurationEmbedding n)) ≤ C*(2:ℝ)^(-(1/64:ℝ)*a) := by
    change subgroupFamilyRatio (2*a+1) (fun H => HasRealizedCriticalProfile (2*a+1) H ∧
      H ∉ Set.range (configurationEmbedding (2*a+1))) ≤ C*(2:ℝ)^(-(1/64:ℝ)*a) at hcount
    let Q (m : ℕ) := subgroupFamilyRatio m (fun H => HasRealizedCriticalProfile m H ∧
      H ∉ Set.range (configurationEmbedding m))
    change Q n ≤ _
    exact (congrArg Q hn').symm.trans_le hcount
  have hpower : ((n+1:ℕ):ℝ)^k ≤ (2:ℝ)^k*((a+1:ℕ):ℝ)^k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast
      (show n+1 ≤ 2*(a+1) by omega)) k
  have hhalf : (2:ℝ)^(-((1/64:ℝ)/2)*a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hpoly' : ((a+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/64:ℝ)*a) ≤
      ((1+1:ℕ):ℝ)^k*(2:ℝ)^(-((1/64:ℝ)/2)*a) := by
    have h := mul_le_mul_of_nonneg_right
      (show ((a+1:ℕ):ℝ)^k ≤ ((1+1:ℕ):ℝ)^k*(2:ℝ)^((1/64:ℝ)*a/2) from hpoly)
      (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/64:ℝ)*a))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/64:ℝ)*a/2+-(1/64:ℝ)*a = -((1/64:ℝ)/2)*a by ring] at h
  have hp : ((a+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/64:ℝ)*a) ≤ (2:ℝ)^k :=
    hpoly'.trans (mul_le_of_le_one_right (by positivity) hhalf)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (C*(2:ℝ)^(-(1/64:ℝ)*a))*((2:ℝ)^k*((a+1:ℕ):ℝ)^k) :=
      mul_le_mul hratio hpower (by positivity) (by positivity)
    _ = C*(2:ℝ)^k*(((a+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/64:ℝ)*a)) := by ring
    _ ≤ C*(2:ℝ)^k*(2:ℝ)^k := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by rw [two_mul, pow_add, mul_assoc]

theorem odd_noncanonical_orbit_profile_polynomial (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Odd n →
      subgroupFamilyRatio n (fun H => HasOddCriticalOrbitCharts H ∧
        H ∉ Set.range (configurationEmbedding n)) ≤ K/((n+1:ℕ):ℝ)^k := by
  obtain ⟨K,hK,h⟩ := odd_noncanonical_realized_profile_polynomial k
  refine ⟨K,hK, ?_⟩
  filter_upwards [h] with n h
  intro hn
  apply le_trans ?_ (h hn)
  rw [subgroupFamilyRatio, subgroupFamilyRatio]
  apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos n).le
  let f (H : {H : Subgroup (Perm (Fin n)) // HasOddCriticalOrbitCharts H ∧
      H ∉ Set.range (configurationEmbedding n)}) :
      {H : Subgroup (Perm (Fin n)) // HasRealizedCriticalProfile n H ∧
        H ∉ Set.range (configurationEmbedding n)} :=
    ⟨H.val, hasRealizedCriticalProfile_of_oddOrbitCharts H.val hn H.property.1, H.property.2⟩
  exact_mod_cast Nat.card_le_card_of_injective f
    (fun _ _ he => Subtype.ext (congrArg (fun v => v.val) he))

end Erdos1162
end M872

section M900
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

theorem natural_symmetric_four_even_polynomial_of_quotient_maps
    (D : ℝ) (hD : 0 ≤ D)
    (hcomp : ∀ᶠ b : ℕ in atTop, ∀ J : Subgroup (Perm (Fin b)),
      (Nat.card (OrbitQuotientMap J (⊤ : Subgroup (Perm (Fin 4)))) : ℝ) ≤
        Nat.card (OrbitQuotientMap J (⊤ : Subgroup (Perm (Fin 3)))) +
          D*(2:ℝ)^((3/8:ℝ)*b)) :
    EvenFamilyPolynomialForwardBound (fun _ H => HasNaturalSymmetricFourAction H) := by
  classical
  obtain ⟨K,hK,hcold⟩ := strict_width_cold_budget 4 D (3/8) hD (by norm_num)
  intro k
  refine ⟨(64+K)*(2:ℝ)^(7+k),by positivity,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 4).eventually hcomp,
    (tendsto_sub_atTop_nat 4).eventually hcold, eventually_ge_atTop 8,
    eventually_shifted_pow_le_mul_two_rpow 1 (7+k) (show (0:ℝ) < 1/32 by norm_num)]
    with n hcomp hcold hn hpoly
  intro heven
  replace hpoly : ((n+1:ℕ):ℝ)^(7+k)*(2:ℝ)^(-(1/32:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^(7+k)*(2:ℝ)^(-((1/32:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/32:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/32:ℝ)*n/2+-(1/32)*n = -((1/32)/2)*n by ring] at h
  let b := n-4
  let m := b+3
  let U : Subgroup (Perm (Fin 4)) := ⊤
  let L : Subgroup (Perm (Fin 3)) := ⊤
  have hnb : b+4 = n := by dsimp [b]; omega
  have hm : m+1 = n := by dsimp [m]; omega
  have hparity : m %2 = 1 := by
    obtain ⟨k,hk⟩ := heven
    omega
  have hb : n ≤ 2*b := by dsimp [b]; omega
  have hdesc : ((b+4).descFactorial 4:ℝ) ≤ ((n+1:ℕ):ℝ)^4 := by
    exact_mod_cast (Nat.descFactorial_le_pow (b+4) 4).trans
      (Nat.pow_le_pow_left (by omega : b+4 ≤ n+1) 4)
  have hcoefficient :
      subgroupCountBenchmark m / subgroupCountBenchmark (b+4) ≤
        64*((n+1:ℕ):ℝ)^3*(2:ℝ)^(-(1/32:ℝ)*n) := by
    have hbench := benchmark_predecessor_div_le_parity m
    rw [hm,hparity,Nat.cast_one, ← hnb] at hbench
    rw [hnb] at hbench ⊢
    have hmR : (m:ℝ)+2 = ((n+1:ℕ):ℝ) := by exact_mod_cast (show m+2=n+1 by omega)
    rw [hmR] at hbench
    apply hbench.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hmn : (n:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show n ≤ m+1 by omega)
    linarith [show (8:ℝ) ≤ n by exact_mod_cast hn]
  have htotal (i : ℕ) : (Nat.card (Subgroup (Perm (Fin i))):ℝ) /
      subgroupCountBenchmark i = (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) i := by simp [subgroupFamilyRatio]
  let count (i : ℕ) : ℝ := Nat.card (Subgroup (Perm (Fin i)))
  let B := (2:ℝ)^(-(1/32:ℝ)*n)
  let p := ((n+1:ℕ):ℝ)
  have hsum (i : ℕ) (hi : i < n+1) : (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) i ≤ evenForwardSum n :=
    (Finset.single_le_sum (f := (fun n : ℕ => subgroupFamilyRatio n (fun _ => True))) (fun j _ => familyRatio_nonneg j _)
      (Finset.mem_range.mpr hi)).trans (le_add_of_nonneg_left zero_le_one)
  have hcount : (Nat.card {H : Subgroup (Perm (Fin (b+4))) //
      HasNaturalSymmetricFourAction H}:ℝ) ≤
        ((b+4).descFactorial 4:ℝ)*(count m + D*(2:ℝ)^((3/8:ℝ)*b)*count b) := by
    let u : Fin 3 ↪ Fin m := Fin.castLEEmb (Nat.le_add_left _ _)
    have hL : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J L):ℝ)) ≤ count m := by
      rw [← Nat.cast_sum, ← card_inducesLocalAction u L]
      dsimp only [count]
      exact_mod_cast (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective :
        Nat.card {H // InducesLocalAction H u L} ≤ Nat.card (Subgroup (Perm (Fin m))))
    apply (show (Nat.card {H : Subgroup (Perm (Fin (b+4))) //
      HasNaturalSymmetricFourAction H}:ℝ) ≤
      ((b+4).descFactorial 4:ℝ)*∑ J : Subgroup (Perm (Fin b)),
        (Nat.card (OrbitQuotientMap J U):ℝ) by
      exact_mod_cast card_subgroups_with_local_action_le_sum b 4 U).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∑ J : Subgroup (Perm (Fin b)),
          ((Nat.card (OrbitQuotientMap J L):ℝ) + D*(2:ℝ)^((3/8:ℝ)*b)) :=
        Finset.sum_le_sum (fun J _ => hcomp J)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Nat.card_eq_fintype_card, mul_comm (count b)]
        exact add_le_add hL le_rfl
  have hcmp : ((b+4).descFactorial 4:ℝ)*count m / subgroupCountBenchmark (b+4) ≤
      64*p^7*B*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
    have hfactor : ((b+4).descFactorial 4:ℝ)*count m / subgroupCountBenchmark (b+4) =
        (((b+4).descFactorial 4:ℝ)*(subgroupCountBenchmark m / subgroupCountBenchmark (b+4))) *
          (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
      rw [← htotal m]
      dsimp only [count]
      field_simp [(subgroupCountBenchmark_pos m).ne',(subgroupCountBenchmark_pos (b+4)).ne']
    rw [hfactor]
    apply mul_le_mul_of_nonneg_right _ (familyRatio_nonneg m _)
    apply (mul_le_mul hdesc hcoefficient
      (div_nonneg (subgroupCountBenchmark_pos _).le (subgroupCountBenchmark_pos _).le) (by positivity)).trans_eq
    dsimp only [p,B]
    ring
  have herror : ((b+4).descFactorial 4:ℝ)*(D*(2:ℝ)^((3/8:ℝ)*b))*count b /
      subgroupCountBenchmark (b+4) ≤ K*B*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b := by
    have he : (2:ℝ)^(-(1/16:ℝ)*b) ≤ B := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast hb]
    apply (show ((b+4).descFactorial 4:ℝ)*(D*(2:ℝ)^((3/8:ℝ)*b))*count b /
        subgroupCountBenchmark (b+4) ≤ K*(2:ℝ)^(-(1/16:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b by
      rw [← htotal b]
      simpa only [count,show -((((4/2:ℕ):ℝ)/4-3/8)/2) = -(1/16:ℝ) by norm_num]
        using hcold).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hK) (familyRatio_nonneg b _)
  have hratio : subgroupFamilyRatio n HasNaturalSymmetricFourAction ≤
      (64+K)*(p^7*B)*evenForwardSum n := by
    conv_lhs => rw [← hnb, subgroupFamilyRatio]
    apply (div_le_div_of_nonneg_right hcount (subgroupCountBenchmark_pos _).le).trans
    rw [mul_add,add_div,← mul_assoc ((b+4).descFactorial 4:ℝ)]
    apply (add_le_add
      (hcmp.trans (mul_le_mul_of_nonneg_left (hsum m (by omega)) (by positivity)))
      (herror.trans (mul_le_mul_of_nonneg_left (hsum b (by omega)) (by positivity)))).trans
    have hp : 1 ≤ p^7 := one_le_pow₀ (by dsimp [p]; exact_mod_cast (show 1 ≤ n+1 by omega))
    calc
      _ ≤ 64*p^7*B*evenForwardSum n + K*p^7*B*evenForwardSum n := by
        apply add_le_add le_rfl
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK hp) (by dsimp [B]; positivity))
          (zero_le_one.trans (one_le_evenForwardSum n))
      _ = _ := by ring
  have hdecay : p^7*B ≤ (2:ℝ)^(7+k)/p^k := by
    apply (le_div_iff₀ (show 0 < p^k by dsimp [p]; positivity)).mpr
    rw [show p^7*B*p^k = p^(7+k)*B by rw [pow_add]; ring]
    have hhalf : (2:ℝ)^(-((1/32:ℝ)/2)*n) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _))
    exact hpoly.trans (mul_le_of_le_one_right (by positivity) hhalf)
  apply hratio.trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdecay (by positivity))
    ((one_le_evenForwardSum n).trans' zero_le_one)

end Erdos1162
end M900

section M944
open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative

namespace Erdos1162

def HasPrimitiveSixAction {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin 6)), IsPreprimitive U (Fin 6) ∧ ∃ u, InducesLocalAction H u U

theorem primitive_six_minimal_normal_not_commutative
    (U : Subgroup (Perm (Fin 6))) (hU : IsPreprimitive U (Fin 6))
    (M : Subgroup U) [M.Normal] (hM : M ≠ ⊥)
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M) :
    ¬ IsMulCommutative M := by
  intro hcomm
  let : IsMulCommutative M := hcomm
  let : IsPreprimitive U (Fin 6) := hU
  have hfixed : fixedPoints M (Fin 6) ≠ Set.univ := by
    intro hf
    apply hM
    refine eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr ?_
    apply eq_of_smul_eq_smul (α := Fin 6)
    intro x
    have hx : x ∈ fixedPoints M (Fin 6) := by rw [hf]; exact Set.mem_univ x
    simpa only [subgroup_smul_def,one_smul] using (mem_fixedPoints.mp hx) (⟨g,hg⟩ : M)
  let : IsPretransitive M (Fin 6) := IsQuasiPreprimitive.isPretransitive_of_normal hfixed
  let f (g : M) := g • (0 : Fin 6)
  have hf : Function.Injective f := by
    intro a b h
    apply eq_of_smul_eq_smul (α := Fin 6)
    intro x
    obtain ⟨g,rfl⟩ := exists_smul_eq M (0 : Fin 6) x
    calc
      a • g • (0 : Fin 6) = g • f a := by
        rw [← mul_smul, mul_comm' a g, mul_smul]
      _ = g • f b := congrArg (g • ·) h
      _ = b • g • (0 : Fin 6) := by
        symm
        rw [← mul_smul, mul_comm' b g, mul_smul]
  have hcard : Nat.card M = 6 :=
    (Nat.card_eq_of_bijective f ⟨hf,exists_smul_eq M (0 : Fin 6)⟩).trans (Nat.card_fin 6)
  obtain ⟨p,hp,_,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal M hM hmin
  replace hpow : ∀ a : M, a^p = 1 := fun a => Subtype.ext (by simpa using hpow a a.2)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := M) 2 (by rw [hcard]; decide)
  obtain ⟨b,hb⟩ := exists_prime_orderOf_dvd_card' (G := M) 3 (by rw [hcard]; decide)
  have ha' : 2 ∣ p := ha ▸ orderOf_dvd_iff_pow_eq_one.mpr (hpow a)
  have hb' : 3 ∣ p := hb ▸ orderOf_dvd_iff_pow_eq_one.mpr (hpow b)
  rcases (Nat.dvd_prime hp).mp ha' with h | h <;>
    rcases (Nat.dvd_prime hp).mp hb' with h' | h' <;> omega

theorem fixed_primitive_six_even_row (U : Subgroup (Perm (Fin 6)))
    (hU : IsPreprimitive U (Fin 6)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        C*(2:ℝ)^(-(1/16:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  classical
  let : IsPreprimitive U (Fin 6) := hU
  let : Nontrivial U := by
    obtain ⟨g,hg⟩ := exists_smul_eq U (0 : Fin 6) 1
    exact ⟨⟨g,1,fun h => (by decide : (0 : Fin 6) ≠ 1) (by simpa only [h,one_smul] using hg)⟩⟩
  let S : Set (Subgroup U) := {N | N.Normal ∧ N ≠ ⊥}
  obtain ⟨M,hM,hminimal⟩ := S.toFinite.exists_minimal
    (show S.Nonempty from ⟨⊤,inferInstance,top_ne_bot⟩)
  let : M.Normal := hM.1
  have hmin (K : Subgroup U) (hK : K.Normal) (hKM : K ≤ M) : K = ⊥ ∨ K = M := by
    by_cases h : K = ⊥
    · exact Or.inl h
    · exact Or.inr (le_antisymm hKM (hminimal ⟨hK,h⟩ hKM))
  exact primitive_nonabelian_minimal_normal_even_ambient_row U hU 0 M hmin
    (primitive_six_minimal_normal_not_commutative U hU M hM.2 hmin)

theorem primitive_six_even_forward :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n HasPrimitiveSixAction ≤
        C*(2:ℝ)^(-(1/16:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  classical
  let T := {U : Subgroup (Perm (Fin 6)) // IsPreprimitive U (Fin 6)}
  let : Fintype T := Fintype.ofFinite _
  let Marked (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  choose C hC hrow using fun t : T => fixed_primitive_six_even_row t.val t.property
  refine ⟨∑ t, C t,Finset.sum_nonneg (fun t _ => hC t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn he
  let Src := {H : Subgroup (Perm (Fin n)) // HasPrimitiveSixAction H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // Marked t H}
  have hmark (H : Src) : ∃ t : T, Marked t H.val := by
    obtain ⟨U,hU,u,hu⟩ := H.property
    exact ⟨⟨U,hU⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hinj : Function.Injective mark := fun H J h =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hinj
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t he)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

theorem primitive_six_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasPrimitiveSixAction H) := by
  obtain ⟨C,hC,hrow⟩ := primitive_six_even_forward
  exact EvenFamilyPolynomialForwardBound.of_exponential_average hC
    (by norm_num : (0:ℝ) < 1/16) hrow

end Erdos1162
end M944

section M946
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

theorem even_polynomial_of_additive_predecessor_quotient_comparison
    {w : ℕ} (hw : 2 ≤ w) (U : Subgroup (Perm (Fin w))) (v : ℕ) (hv : v ≤ w)
    {A D a : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (ha : 0 ≤ a)
    (hmargin : 1/8 ≤ (((w-v)/2:ℕ):ℝ)/4-a)
    (hcomp : ∀ᶠ b : ℕ in atTop,
      (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J U) : ℝ)) ≤
        A * Nat.card (Subgroup (Perm (Fin (b+(w-1))))) +
          D*(2:ℝ)^(a*b)*Nat.card (Subgroup (Perm (Fin (b+v))))) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  classical
  obtain ⟨K,hK,hcold⟩ := strict_width_cold_budget (w-v) D a hD (by linarith)
  intro k
  refine ⟨(64*A+K)*(2:ℝ)^(w+3+k),by positivity,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat w).eventually hcomp,
    (tendsto_sub_atTop_nat (w-v)).eventually hcold, eventually_ge_atTop (2*w),
    eventually_shifted_pow_le_mul_two_rpow 1 (w+3+k) (show (0:ℝ) < 1/32 by norm_num)]
    with n hcomp hcold hn hpoly
  replace hpoly : ((n+1:ℕ):ℝ)^(w+3+k)*(2:ℝ)^(-(1/32:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^(w+3+k)*(2:ℝ)^(-((1/32:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/32:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/32:ℝ)*n/2+-(1/32)*n = -((1/32)/2)*n by ring] at h
  intro heven
  let b := n-w
  let m := b+(w-1)
  let t := b+v
  have ht : n-(w-v) = t := by dsimp [t,b]; omega
  have hnt : t+(w-v) = n := by dsimp [t,b]; omega
  rw [ht,hnt] at hcold
  have hnb : b+w = n := by dsimp [b]; omega
  have hm : m+1 = n := by dsimp [m]; omega
  have hparity : m %2 = 1 := by
    obtain ⟨k,hk⟩ := heven
    omega
  have hb : n ≤ 2*b := by dsimp [b]; omega
  have hdesc : ((b+w).descFactorial w:ℝ) ≤ ((n+1:ℕ):ℝ)^w := by
    exact_mod_cast (Nat.descFactorial_le_pow (b+w) w).trans
      (Nat.pow_le_pow_left (by omega : b+w ≤ n+1) w)
  have hcoefficient :
      subgroupCountBenchmark m / subgroupCountBenchmark (b+w) ≤
        64*((n+1:ℕ):ℝ)^3*(2:ℝ)^(-(1/32:ℝ)*n) := by
    have hbench := benchmark_predecessor_div_le_parity m
    rw [hm,hparity,Nat.cast_one, ← hnb] at hbench
    rw [hnb] at hbench ⊢
    have hmR : (m:ℝ)+2 = ((n+1:ℕ):ℝ) := by exact_mod_cast (show m+2=n+1 by omega)
    rw [hmR] at hbench
    apply hbench.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hmn : (n:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show n ≤ m+1 by omega)
    linarith [show (2:ℝ) ≤ n by exact_mod_cast (show 2 ≤ n by omega)]
  have htotal (i : ℕ) : (Nat.card (Subgroup (Perm (Fin i))):ℝ) /
      subgroupCountBenchmark i = (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) i := by simp [subgroupFamilyRatio]
  let count (i : ℕ) : ℝ := Nat.card (Subgroup (Perm (Fin i)))
  let B := (2:ℝ)^(-(1/32:ℝ)*n)
  let p := ((n+1:ℕ):ℝ)
  have hsum (i : ℕ) (hi : i < n+1) : (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) i ≤ evenForwardSum n :=
    (Finset.single_le_sum (f := (fun n : ℕ => subgroupFamilyRatio n (fun _ => True))) (fun j _ => familyRatio_nonneg j _)
      (Finset.mem_range.mpr hi)).trans (le_add_of_nonneg_left zero_le_one)
  have hcount : (Nat.card {H : Subgroup (Perm (Fin (b+w))) //
      ∃ u, InducesLocalAction H u U}:ℝ) ≤
        ((b+w).descFactorial w:ℝ)*(A*count m + D*(2:ℝ)^(a*b)*count t) := by
    apply (show (Nat.card {H : Subgroup (Perm (Fin (b+w))) //
      ∃ u, InducesLocalAction H u U}:ℝ) ≤
      ((b+w).descFactorial w:ℝ)*∑ J : Subgroup (Perm (Fin b)),
        (Nat.card (OrbitQuotientMap J U):ℝ) by
      exact_mod_cast card_subgroups_with_local_action_le_sum b w U).trans
    exact mul_le_mul_of_nonneg_left hcomp (Nat.cast_nonneg _)
  have hcmp : ((b+w).descFactorial w:ℝ)*(A*count m) / subgroupCountBenchmark (b+w) ≤
      64*A*p^(w+3)*B*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
    have hfactor : ((b+w).descFactorial w:ℝ)*(A*count m) / subgroupCountBenchmark (b+w) =
        (((b+w).descFactorial w:ℝ)*(subgroupCountBenchmark m / subgroupCountBenchmark (b+w))*A) *
          (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
      rw [← htotal m]
      dsimp only [count]
      field_simp [(subgroupCountBenchmark_pos m).ne',(subgroupCountBenchmark_pos (b+w)).ne']
    rw [hfactor]
    apply mul_le_mul_of_nonneg_right _ (familyRatio_nonneg m _)
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul hdesc hcoefficient
        (div_nonneg (subgroupCountBenchmark_pos _).le (subgroupCountBenchmark_pos _).le)
        (by positivity)) hA).trans_eq
    dsimp only [p,B]
    rw [pow_add]
    ring
  have herror : ((b+w).descFactorial w:ℝ)*(D*(2:ℝ)^(a*b))*count t /
      subgroupCountBenchmark (b+w) ≤ K*p^v*B*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) t := by
    have he : (2:ℝ)^(-(((((w-v)/2:ℕ):ℝ)/4-a)/2)*t) ≤ B := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have htHalf : (n:ℝ) ≤ 2*(t:ℝ) := by exact_mod_cast (show n ≤ 2*t by dsimp [t]; omega)
      nlinarith only [htHalf,mul_le_mul_of_nonneg_right hmargin (Nat.cast_nonneg (α := ℝ) t)]
    have hpolyT : (t.descFactorial v:ℝ) ≤ p^v := by
      dsimp only [p]
      exact_mod_cast (Nat.descFactorial_le_pow t v).trans
        (Nat.pow_le_pow_left (by omega : t ≤ n+1) v)
    have hfactor := Nat.descFactorial_mul_descFactorial (n := n) (Nat.sub_le w v)
    rw [ht,show w-(w-v)=v by omega] at hfactor
    have hPow : (2:ℝ)^(a*b) ≤ (2:ℝ)^(a*t) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (show b ≤ t by dsimp [t]; omega)) ha)
    have hc' : ((n.descFactorial (w-v):ℝ)*(D*(2:ℝ)^(a*t))*count t) /
        subgroupCountBenchmark n ≤ K*B*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) t := by
      rw [← htotal t]
      exact hcold.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hK)
        (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le))
    rw [hnb,← hfactor,Nat.cast_mul]
    calc
      _ ≤ (t.descFactorial v:ℝ)*(((n.descFactorial (w-v):ℝ)*(D*(2:ℝ)^(a*t))*count t) /
          subgroupCountBenchmark n) := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos n).le
        calc
          _ ≤ ((n.descFactorial (w-v):ℝ)*(t.descFactorial v:ℝ))*
              (D*(2:ℝ)^(a*t))*count t := by
            rw [mul_comm (t.descFactorial v:ℝ) (n.descFactorial (w-v):ℝ)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hPow hD) (by positivity)) (by dsimp [count]; positivity)
          _ = _ := by ring
      _ ≤ p^v*(K*B*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) t) := mul_le_mul hpolyT hc'
        (div_nonneg (by dsimp [count]; positivity) (subgroupCountBenchmark_pos n).le)
        (by dsimp [p]; positivity)
      _ = _ := by ring
  have hratio : subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
      (64*A+K)*(p^(w+3)*B)*evenForwardSum n := by
    conv_lhs => rw [← hnb, subgroupFamilyRatio]
    apply (div_le_div_of_nonneg_right hcount (subgroupCountBenchmark_pos _).le).trans
    rw [mul_add,add_div]
    have herror' : ((b+w).descFactorial w:ℝ)*(D*(2:ℝ)^(a*b)*count t) /
        subgroupCountBenchmark (b+w) ≤ K*p^v*B*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) t := by
      simpa only [mul_assoc] using herror
    apply (add_le_add
      (hcmp.trans (mul_le_mul_of_nonneg_left (hsum m (by omega)) (by positivity)))
      (herror'.trans (mul_le_mul_of_nonneg_left (hsum t (by omega)) (by positivity)))).trans
    have hp : p^v ≤ p^(w+3) :=
      pow_le_pow_right₀ (by dsimp [p]; exact_mod_cast (show 1 ≤ n+1 by omega)) (by omega)
    calc
      _ ≤ 64*A*p^(w+3)*B*evenForwardSum n + K*p^(w+3)*B*evenForwardSum n := by
        apply add_le_add le_rfl
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hK) (by dsimp [B]; positivity))
          (zero_le_one.trans (one_le_evenForwardSum n))
      _ = _ := by ring
  have hdecay : p^(w+3)*B ≤ (2:ℝ)^(w+3+k)/p^k := by
    apply (le_div_iff₀ (show 0 < p^k by dsimp [p]; positivity)).mpr
    rw [show p^(w+3)*B*p^k = p^(w+3+k)*B by rw [pow_add]; ring]
    have hhalf : (2:ℝ)^(-((1/32:ℝ)/2)*n) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _))
    exact hpoly.trans (mul_le_of_le_one_right (by positivity) hhalf)
  apply hratio.trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdecay (by positivity))
    ((one_le_evenForwardSum n).trans' zero_le_one)

end Erdos1162
end M946

section M1023
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

def NineMixedLocalAction (U : Subgroup (Perm (Fin 9))) : Prop :=
  ∃ htrans : IsPretransitive U (Fin 9),
    letI := htrans
    ∃ (x : Fin 9) (B : Set (Fin 9)) (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3),
      HasMixedTernarySigns (tripleBlockSignWreath U hB hsize)

def HasNineMixedOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, NineMixedLocalAction U ∧ ∃ u, InducesLocalAction H u U

theorem nine_mixed_orbit_forward_row :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => HasNineMixedOrbit H) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  apply nine_additive_quotient_comparison_family_forward_row NineMixedLocalAction
  intro U hU
  obtain ⟨htrans,x,B,hB,hsize,hmix⟩ := hU
  let := htrans
  obtain ⟨V,hV⟩ := nine_mixed_quotient_maps_le U hB hsize hmix
  exact ⟨V,Nat.card (U ≃* U),hV⟩

theorem nine_mixed_orbit_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasNineMixedOrbit H) := by
  obtain ⟨K,hK,h⟩ := nine_mixed_orbit_forward_row
  exact EvenFamilyPolynomialForwardBound.of_exponential_average hK
    (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h)

end Erdos1162
end M1023

section M1026
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

open WreathProduct

def NineSignlessLocalAction (U : Subgroup (Perm (Fin 9))) : Prop :=
  ∃ htrans : IsPretransitive U (Fin 9),
    letI := htrans
    ∃ (x : Fin 9) (B : Set (Fin 9)) (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3),
      (wreathTopHom (tripleBlockSignWreath U hB hsize)).ker = ⊥

def HasNineSignlessOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, NineSignlessLocalAction U ∧ ∃ u, InducesLocalAction H u U

theorem nine_signless_orbit_forward_row :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => HasNineSignlessOrbit H) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  apply nine_signless_quotient_comparison_family_forward_row NineSignlessLocalAction
  intro U hU
  obtain ⟨htrans,x,B,hB,hsize,hsign⟩ := hU
  let := htrans
  exact nine_signless_quotient_maps_le U hB hsize hsign

theorem nine_signless_orbit_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasNineSignlessOrbit H) := by
  obtain ⟨K,hK,h⟩ := nine_signless_orbit_forward_row
  exact EvenFamilyPolynomialForwardBound.of_exponential_average hK
    (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h)

end Erdos1162
end M1026

section M1077
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

def WideOriginalBlockCases {w : ℕ} {U : Subgroup (Perm (Fin w))}
    [IsPretransitive U (Fin w)] {x : Fin w} {B : Set (Fin w)} (_hB : IsMinimalBlock U x B) : Prop :=
  Nat.card B = 2 ∨ Nat.card B = 3 ∨
  (∃ (M : Subgroup (inducedGroup (stabilizer U B) B)) (p d : ℕ), M.Normal ∧ M ≠ ⊥ ∧
    (∀ K : Subgroup (inducedGroup (stabilizer U B) B), K.Normal → K ≤ M → K = ⊥ ∨ K = M) ∧
    IsMulCommutative M ∧ p.Prime ∧ Nat.card B = p^d ∧ 5 ≤ Nat.card B) ∨
  (Nat.card B = 4 ∧
    ((∃ p d : ℕ, p.Prime ∧ p ≠ 2 ∧ 5 ≤ p^d ∧ p^d ∣ Nat.card (blockSystem U B)) ∨
     (∃ d : ℕ, 3 ≤ d ∧ Nat.card (blockSystem U B) = 2^d) ∨ 12 ∣ Nat.card (blockSystem U B)))

theorem wide_original_block_cases_of_mark {n w c : ℕ} {H : Subgroup (Perm (Fin n))}
    {U : Subgroup (Perm (Fin w))} [ht : IsPretransitive U (Fin w)]
    (u : Fin w ↪ Fin n) (hu : InducesLocalAction H u U) (hw : 12 ≤ w)
    (hcut : HasOrbitCutoff c H) (hblock : ¬ HasBoundedNonabelianMinimalBlockAction c H)
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) :
    WideOriginalBlockCases hB ∨ HasThreeQuartetOrbit H ∨ HasFourQuartetOrbit H ∨ HasSixQuartetOrbit H := by
  classical
  have hwc := induced_transitive_width_lt_cutoff u x hu ht hcut
  let hP := hB.isPreprimitive_inducedGroup
  let := hP
  let : Nontrivial B := Finite.one_lt_card_iff_nontrivial.mp
    (lt_of_lt_of_le (by decide : 1 < 2) hB.two_le_card)
  let : Nontrivial (inducedGroup (stabilizer U B) B) := by
    obtain ⟨a,b,hab⟩ := exists_pair_ne B
    obtain ⟨g,hg⟩ := exists_smul_eq (inducedGroup (stabilizer U B) B) a b
    exact ⟨⟨g,1,fun he => hab (by simpa only [he,one_smul] using hg)⟩⟩
  obtain ⟨M,hM,hm,hmin⟩ := exists_nontrivial_minimal_normal_subgroup (inducedGroup (stabilizer U B) B)
  let := hM
  have hc : IsMulCommutative M := by
    by_contra h
    exact hblock ⟨w,hwc,U,⟨ht,x,B,hB,M,hM,hmin,h⟩,u,hu⟩
  let := hc
  obtain ⟨p,d,hp,hpd⟩ := primitive_commutative_minimal_normal_degree_prime_power hP
    (⟨x,hB.mem⟩ : B) M hm hmin
  by_cases h2 : Nat.card B = 2
  · exact Or.inl (Or.inl h2)
  by_cases h3 : Nat.card B = 3
  · exact Or.inl (Or.inr (Or.inl h3))
  by_cases h4 : Nat.card B = 4
  · by_cases hr : WideOriginalBlockCases hB
    · exact Or.inl hr
    have hn := fun h => hr (Or.inr (Or.inr (Or.inr ⟨h4,h⟩)))
    have hprod := hB.card_mul_card_blockSystem
    rw [h4,Nat.card_fin] at hprod
    apply Or.inr
    apply has_quartet_orbit_of_induced_minimal_block u hu hB h4
    exact quartet_residual_counts_of_not_dvd_twelve (by omega)
      (fun p d hp hodd hlarge hd => hn (Or.inl ⟨p,d,hp,hodd,hlarge,hd⟩))
      (fun d hd he => hn (Or.inr (Or.inl ⟨d,hd,he⟩)))
      (fun hd => hn (Or.inr (Or.inr hd)))
  · have hge := hB.two_le_card
    exact Or.inl (Or.inr (Or.inr (Or.inl ⟨M,p,d,hM,hm,hmin,hc,hp,hpd,by omega⟩)))

theorem wide_marked_action_reduction {n w c : ℕ} {H : Subgroup (Perm (Fin n))}
    {U : Subgroup (Perm (Fin w))} [IsPretransitive U (Fin w)]
    (u : Fin w ↪ Fin n) (hu : InducesLocalAction H u U) (hw : 12 ≤ w)
    (hcut : HasOrbitCutoff c H) :
    IsPreprimitive U (Fin w) ∨ HasBoundedNonabelianMinimalBlockAction c H ∨
    HasThreeQuartetOrbit H ∨ HasFourQuartetOrbit H ∨ HasSixQuartetOrbit H ∨
    ∃ (B : Set (Fin w)) (hB : IsMinimalBlock U (⟨0,by omega⟩ : Fin w) B), WideOriginalBlockCases hB := by
  classical
  by_cases hp : IsPreprimitive U (Fin w)
  · exact Or.inl hp
  by_cases hb : HasBoundedNonabelianMinimalBlockAction c H
  · exact Or.inr (Or.inl hb)
  let : Nontrivial (Fin w) := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_fin]; omega)
  obtain ⟨B,hB⟩ := exists_isMinimalBlock hp (⟨0,by omega⟩ : Fin w)
  rcases wide_original_block_cases_of_mark u hu hw hcut hb hB with h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨B,hB,h⟩))))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

end Erdos1162
end M1077
