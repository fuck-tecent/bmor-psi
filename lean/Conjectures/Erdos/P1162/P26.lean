import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P03
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P07
import Conjectures.Erdos.P1162.P08
import Conjectures.Erdos.P1162.P10
import Conjectures.Erdos.P1162.P11
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P13
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P15
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P17
import Conjectures.Erdos.P1162.P21
import Conjectures.Erdos.P1162.P22
import Conjectures.Erdos.P1162.P23
import Mathlib.Algebra.Group.ConjFinite
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M263
namespace Erdos1162.ElementaryEightModule

open scoped BigOperators
open ElementaryEightCarry

local instance (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2 ^ n)) BitVec.equivFin.toEquiv.symm

private def jMask : Mask :=
  68033174967769840440887906939858451149105560803546820641877549596291376780905

private def j2Mask : Mask :=
  57897811465722901857340599372141125877898447968637535478756498579041934147585

private def j3Mask : Mask := singletonMask 0 ||| singletonMask 255

private theorem row45_mask : (regularRows 45).mask = jMask := by decide +kernel

private theorem row27_mask : (regularRows 27).mask = j2Mask := by decide +kernel

set_option maxRecDepth 10000 in
private theorem jMask_characterization : ∀ w : Word, maskHas jMask w ↔ inJ (decode w) := by
  unfold inJ
  decide +kernel

set_option maxRecDepth 10000 in
private theorem j2Mask_characterization : ∀ w : Word, maskHas j2Mask w ↔ inJ2 (decode w) := by
  unfold inJ2 inJ
  decide +kernel

set_option maxRecDepth 10000 in
private theorem j3Mask_characterization : ∀ w : Word, maskHas j3Mask w ↔ inJ3 (decode w) := by
  unfold inJ3 inJ2 inJ
  decide +kernel

private theorem jMask_card : (maskFinset jMask).card = 128 := by decide +kernel

private theorem j2Mask_card : (maskFinset j2Mask).card = 16 := by decide +kernel

private theorem j3Mask_card : (maskFinset j3Mask).card = 2 := by decide +kernel

private def p263_weighted (w : V) : V →ₗ[K] K where
  toFun v := ∑ x : BitVec 3, w x * v x
  map_add' v u := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring

private def moments2 : Submodule K V :=
  (p263_weighted 1).ker ⊓ ⨅ i : Fin 3, (p263_weighted fun x => coord x i).ker

private def moments3 : Submodule K V :=
  moments2 ⊓ ⨅ i : Fin 3, ⨅ j : Fin 3, (p263_weighted fun x => coord x i * coord x j).ker

private theorem mem_moments2 (v : V) : v ∈ moments2 ↔ inJ2 v := by
  simp only [moments2, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, inJ2, inJ,
    parity, first, p263_weighted, LinearMap.coe_mk, AddHom.coe_mk, Pi.one_apply, one_mul]

private theorem mem_moments3 (v : V) : v ∈ moments3 ↔ inJ3 v := by
  simp only [moments3, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, mem_moments2,
    inJ3, second, p263_weighted, LinearMap.coe_mk, AddHom.coe_mk]

private theorem augmentation_eq_of_le_card (B D : Submodule K V) (h : augmentation B ≤ D)
    (hc : Nat.card D ≤ Nat.card (augmentation B)) : augmentation B = D := by
  let : Finite V := Finite.of_injective encode (Function.LeftInverse.injective decode_encode)
  exact SetLike.coe_injective (Set.Finite.eq_of_subset_of_card_le (Set.toFinite (↑D : Set V)) h hc)

private theorem mem_iff_of_mask_characterization (B : Submodule K V) {m : Mask} {P : V → Prop}
    (hB : ∀ w, maskHas m w ↔ decode w ∈ B) (hP : ∀ w, maskHas m w ↔ P (decode w))
    (v : V) : v ∈ B ↔ P v := by
  simpa only [decode_encode] using ((hB (encode v)).symm.trans (hP (encode v)))

private theorem row45_augmentation (B : Submodule K V)
    (hB : ∀ w, maskHas (regularRows 45).mask w ↔ decode w ∈ B)
    (hhead : Nat.card B = 8 * Nat.card (augmentation B)) (v : V) :
    v ∈ augmentation B ↔ inJ2 v := by
  rw [row45_mask] at hB
  have hj : ∀ v, v ∈ B ↔ inJ v := mem_iff_of_mask_characterization B hB jMask_characterization
  have hle : augmentation B ≤ moments2 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,u⟩,rfl⟩
    change delta a u.val ∈ moments2
    apply (mem_moments2 _).mpr
    have hp := (hj _).mp u.property
    exact ⟨parity_delta _ _, fun i => by rw [first_delta, hp, mul_zero]⟩
  have hcB := card_mask_matches hB
  rw [jMask_card] at hcB
  have hcD := card_mask_matches (fun w => (j2Mask_characterization w).trans (mem_moments2 _).symm)
  rw [j2Mask_card] at hcD
  have he := augmentation_eq_of_le_card B moments2 hle (by omega)
  rw [he, mem_moments2]

theorem row27_mem_iff_inJ2 (B : Submodule K V)
    (hB : ∀ w, maskHas (regularRows 27).mask w ↔ decode w ∈ B) (v : V) :
    v ∈ B ↔ inJ2 v :=
  mem_iff_of_mask_characterization B (by rwa [row27_mask] at hB) j2Mask_characterization v

theorem row27_augmentation (B : Submodule K V)
    (hB : ∀ w, maskHas (regularRows 27).mask w ↔ decode w ∈ B)
    (hhead : Nat.card B = 8 * Nat.card (augmentation B)) (v : V) :
    v ∈ augmentation B ↔ inJ3 v := by
  have hj := row27_mem_iff_inJ2 B hB
  have hle : augmentation B ≤ moments3 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,u⟩,rfl⟩
    change delta a u.val ∈ moments3
    apply (mem_moments3 _).mpr
    obtain ⟨hp,hf⟩ := (hj _).mp u.property
    exact ⟨⟨parity_delta _ _, fun i => by rw [first_delta, hp, mul_zero]⟩, fun i j => by
      rw [second_delta, hf i, hf j, hp]
      simp⟩
  have hcB := card_mask_matches hB
  rw [row27_mask,j2Mask_card] at hcB
  have hcD := card_mask_matches (fun w => (j3Mask_characterization w).trans (mem_moments3 _).symm)
  rw [j3Mask_card] at hcD
  have he := augmentation_eq_of_le_card B moments3 hle (by omega)
  rw [he, mem_moments3]

theorem square_mem_augmentation_of_head_three_row (B : Submodule K V)
    (hrow : ∃ i : Fin 47, (i = 27 ∨ i = 45) ∧
      ∀ w, maskHas (regularRows i).mask w ↔ decode w ∈ B)
    (hhead : Nat.card B = 8 * Nat.card (augmentation B))
    (a b c : BitVec 3) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (habc : a ^^^ b ≠ c)
    (u v w : V) (hu : delta a u ∈ B) (hv : delta b v ∈ B) (hw : delta c w ∈ B)
    (h₁ : delta b u + delta a v ∈ augmentation B)
    (h₂ : delta c u + delta a w ∈ augmentation B) :
    delta a u ∈ augmentation B := by
  obtain ⟨i, hi, hB⟩ := hrow
  rcases hi with rfl | rfl
  · have hAug := row27_augmentation B hB hhead
    have hJ2 := row27_mem_iff_inJ2 B hB
    exact (hAug _).mpr (square_inJ3_of_mixed_inJ3 a b c ha hb hc hab hac hbc habc
      u v w ((hJ2 _).mp hu) ((hJ2 _).mp hv) ((hJ2 _).mp hw) ((hAug _).mp h₁) ((hAug _).mp h₂))
  · have hAug := row45_augmentation B hB hhead
    exact (hAug _).mpr (square_inJ2_of_mixed_inJ2 a b ha hb hab u v ((hAug _).mp h₁))

end Erdos1162.ElementaryEightModule
end M263

section M278
namespace Erdos1162.CyclicBlockCoordinates

theorem normalGen_le_choose_half_of_le_ker {X I : Type} [Finite X] [Finite I]
    {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)
    [MulAction.IsPretransitive F.blockPerm.range I] (hU2 : IsPGroup 2 U)
    (k : ℕ) (hI : Nat.card I = 2 ^ k) (N : Subgroup U) [N.Normal] (hNker : N ≤ F.blockKernel) :
    normalGenerationNumber N ≤ k.choose (k / 2) := by
  let topAction : MulAction U I := .compHom I F.blockPerm
  have : MulAction.IsPretransitive U I := F.top_isPretransitive_of_range
  exact F.normalGen_le_of_binary_generated N hNker _
    (BinaryPermutationGeneration.generated_choose_half_of_isPGroup hU2 k hI
      (F.binary_normalSpace_stable N hNker))

end Erdos1162.CyclicBlockCoordinates
end M278

noncomputable section M380
namespace Erdos1162

open Equiv AlgebraicNormalForm BinaryPermutationGeneration
open AlgebraicNormalForm

def sixteenPointLabels : Perm (Fin 16) :=
  ((Equiv.prodComm (Fin 8) (ZMod 2)).trans
      (((Equiv.refl (ZMod 2)).prodCongr pairLabelEquiv).trans
        ((Fin.consEquiv fun _ => ZMod 2).trans pointEquiv))).symm.trans
    eightPairPointIndex

def pairBasisTranslation (s : Fin 3) : Fin 8 → Fin 8 :=
  pairTranslation (Pi.single s 1)

def binaryCommonCoordinate : (Fin 8 × ZMod 2) ≃ Fin 16 :=
  eightPairPointIndex.trans sixteenPointLabels.symm

theorem binaryCommonTranslationInvolutive : ∀ i j,
    pairBasisTranslation i (pairBasisTranslation i j) = j := by decide

def binaryCommonRegularTranslation (i : Fin 3) : Perm (Fin 8) where
  toFun := pairBasisTranslation i
  invFun := pairBasisTranslation i
  left_inv := binaryCommonTranslationInvolutive i
  right_inv := binaryCommonTranslationInvolutive i

def binaryCommonTranslationTop (i : Fin 4) : Perm (Fin 8) :=
  Fin.cases 1 binaryCommonRegularTranslation i

def binaryCommonTranslationOffset (i : Fin 4) : BinaryEightRows :=
  Fin.cases (fun _ => 1) (fun _ _ => 0) i

private theorem binaryCommonCoordinate_translation : ∀ (i : Fin 4) (j : Fin 8) (b : ZMod 2),
    binaryCommonCoordinate (binaryCommonTranslationTop i j, b + binaryCommonTranslationOffset i j) =
      translate (binaryCommonCoordinate (j,b)) i := by
  decide +kernel

def CyclicBlockCoordinates.HasCommonInnerRows {I : Type} {T : Subgroup (Perm I)}
    (E : CyclicBlockCoordinates T 2 (Fin 8)) : Prop :=
  ∀ i : Fin 4, ∃ t : T, E.blockPerm t = binaryCommonTranslationTop i ∧
    E.displacement t = binaryCommonTranslationOffset i

namespace CyclicBlockCoordinates

section

variable {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

def commonInnerLabels : I ≃ Fin 16 := E.coordinateEquiv.symm.trans binaryCommonCoordinate

def commonInnerMonomial (b : Fin 16) : I → ZMod 2 :=
  fun i => monomialFunction (digitSet b) (commonInnerLabels E i)

theorem commonInnerMonomial_pairSum (b : Fin 16)
    (hb : digitSet b ∈ commonShearFamily) :
    E.pairSum (commonInnerMonomial E b) = 0 ∨ E.pairSum (commonInnerMonomial E b) = 1 := by
  have hc : ∀ b : Fin 16, digitSet b ∈ commonShearFamily →
      (fun j : Fin 8 => monomialFunction (digitSet b) (binaryCommonCoordinate (j,0)) +
        monomialFunction (digitSet b) (binaryCommonCoordinate (j,1))) = 0 ∨
      (fun j : Fin 8 => monomialFunction (digitSet b) (binaryCommonCoordinate (j,0)) +
        monomialFunction (digitSet b) (binaryCommonCoordinate (j,1))) = 1 := by
    decide +kernel
  have h : E.pairSum (commonInnerMonomial E b) = fun j =>
      monomialFunction (digitSet b) (binaryCommonCoordinate (j,0)) +
        monomialFunction (digitSet b) (binaryCommonCoordinate (j,1)) := by
    funext j
    change monomialFunction (digitSet b) (binaryCommonCoordinate (E.coordinateEquiv.symm (E.coordinateEquiv (j,0)))) +
        monomialFunction (digitSet b) (binaryCommonCoordinate (E.coordinateEquiv.symm (E.coordinateEquiv (j,1)))) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [h]
  exact hc b hb

end

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)
  (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem generated_six_of_common_inner_rows (hrows : E.HasCommonInnerRows)
    (hshears : ∀ b : Fin 16, digitSet b ∈ commonShearFamily →
      commonInnerMonomial E b ∈ F.normalSpace F.blockKernel le_rfl)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  let e := commonInnerLabels E
  apply F.generated_six_of_translations_and_shears e _ _ M hM
  · intro i
    obtain ⟨t,ht,ha⟩ := hrows i
    obtain ⟨u,hu⟩ := F.blockPerm.rangeRestrict_surjective t
    have hFn : F.blockPerm u = t.val := congrArg Subtype.val hu
    refine ⟨u⁻¹,?_⟩
    intro j
    rw [inv_inv,hFn]
    apply e.injective
    rw [e.apply_symm_apply]
    generalize he : e.symm j = x
    obtain ⟨⟨b,c⟩, rfl⟩ := E.coordinateEquiv.surjective x
    have hj : e (E.coordinateEquiv (b,c)) = j := by rw [← he, e.apply_symm_apply]
    rw [E.apply_coordinateEquiv, ht, ha, ← hj]
    change binaryCommonCoordinate (E.coordinateEquiv.symm
        (E.coordinateEquiv (binaryCommonTranslationTop i b, c + binaryCommonTranslationOffset i b))) =
      translate (binaryCommonCoordinate (E.coordinateEquiv.symm (E.coordinateEquiv (b,c)))) i
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact binaryCommonCoordinate_translation i b c
  · intro b hb
    have hs := hshears b hb
    change ∃ k : F.blockKernel, F.displacement k = commonInnerMonomial E b at hs
    obtain ⟨k,hk⟩ := hs
    refine ⟨k,?_⟩
    intro j
    rw [hk]
    exact congrArg (monomialFunction (digitSet b)) (e.apply_symm_apply j)

theorem generated_six_of_common_inner_full_constant (hrows : E.HasCommonInnerRows)
    (hL : E.pairConstantLayer (F.normalSpace F.blockKernel le_rfl) = ⊤)
    (hS : (1 : BinaryEightRows) ∈ E.pairSumLayer (F.normalSpace F.blockKernel le_rfl))
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  apply F.generated_six_of_common_inner_rows E hrows _ M hM
  intro b hb
  let W := F.normalSpace F.blockKernel le_rfl
  let v := commonInnerMonomial E b
  have hv : E.pairSum v ∈ E.pairSumLayer W := by
    rcases E.commonInnerMonomial_pairSum b hb with hz | ho
    · change E.pairSum (commonInnerMonomial E b) ∈ E.pairSumLayer W
      rw [hz]
      exact (E.pairSumLayer W).zero_mem
    · change E.pairSum (commonInnerMonomial E b) ∈ E.pairSumLayer W
      rwa [ho]
  obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp hv
  have hs : v-w ∈ E.pairSum.ker := LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self])
  rw [E.pairSum_ker_eq_range_pairConstant] at hs
  obtain ⟨a,ha⟩ := hs
  have hA : a ∈ E.pairConstantLayer W := by
    rw [hL]
    exact Submodule.mem_top
  have hA' : v-w ∈ W := ha ▸ hA
  simpa only [sub_add_cancel] using W.add_mem hA' hw

end CyclicBlockCoordinates
end Erdos1162
end M380

section M386
namespace Erdos1162.BinaryRegularParityZeroOrbitWitness

open scoped BigOperators

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def maskProjection {p q : ℕ} (m : Fin q → BitVec p) :
    (Fin p → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2) where
  toFun v i := ∑ j, (if (m i).getLsbD j.val then (1 : ZMod 2) else 0) * v j
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm]

private theorem maskProjection_ker {q : ℕ} (m : Fin q → BitVec 16) :
    (maskProjection m).ker = RegularOuterCarry.annihilatorSpace m := by
  ext v
  simp only [LinearMap.mem_ker, RegularOuterCarry.annihilatorSpace, Submodule.mem_iInf]
  exact funext_iff

private theorem ker_eq_of_comp_eq {p q r : ℕ}
    {f : (Fin p → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2)} {g : (Fin p → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)}
    (A : (Fin q → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) (B : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2))
    (hA : A.comp f = g) (hB : B.comp g = f) : f.ker = g.ker :=
  le_antisymm (hA ▸ LinearMap.ker_le_ker_comp f A) (hB ▸ LinearMap.ker_le_ker_comp g B)

def carryPointLabel : Fin 16 → Fin 16 := ![0,7,2,1,4,3,6,5,8,15,10,9,12,11,14,13]

def carryRelabel : BinaryPairRows →ₗ[ZMod 2] BinaryPairRows :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) carryPointLabel

@[simp] theorem carryRelabel_apply (v : BinaryPairRows) (j : Fin 16) :
    carryRelabel v j = v (carryPointLabel j) := rfl

private def carryStateRows : Fin 8 → BitVec 8 := ![1,6,10,18,34,66,130,2]

private def p386_stateRows : Fin 8 → BitVec 8 := ![1,128,130,132,136,144,160,192]

private def carryRadicalRows : Fin 12 → BitVec 12 := ![15,10,6,8,16,2048,64,32,256,128,1024,512]

private def p386_radicalRows : Fin 12 → BitVec 12 := ![13,10,14,8,16,128,64,512,256,2048,1024,32]

private def relabelledStateRows : Fin 8 → BitVec 8 := ![1,66,64,72,68,96,80,192]

private def stateRelabelRows : Fin 8 → BitVec 8 := ![1,6,20,12,68,36,4,132]

private theorem carry_state_on_basis : ∀ j : Fin 16,
    ((maskProjection carryStateRows).comp projection) (Pi.single j 1) =
      maskProjection RegularOuterCarry.constantPairSumRows (Pi.single j 1) := by
  decide +kernel

private theorem state_on_basis : ∀ j : Fin 16,
    ((maskProjection p386_stateRows).comp (maskProjection RegularOuterCarry.constantPairSumRows))
      (Pi.single j 1) = projection (Pi.single j 1) := by
  decide +kernel

private theorem carry_radical_on_basis : ∀ j : Fin 16,
    ((maskProjection carryRadicalRows).comp radicalProjection) (Pi.single j 1) =
      ((maskProjection RegularOuterCarry.parityZeroRadicalRows).comp carryRelabel)
        (Pi.single j 1) := by
  decide +kernel

private theorem radical_on_basis : ∀ j : Fin 16,
    ((maskProjection p386_radicalRows).comp
      ((maskProjection RegularOuterCarry.parityZeroRadicalRows).comp carryRelabel))
        (Pi.single j 1) = radicalProjection (Pi.single j 1) := by
  decide +kernel

private theorem relabelled_state_on_basis : ∀ j : Fin 16,
    ((maskProjection relabelledStateRows).comp projection) (Pi.single j 1) =
      (projection.comp carryRelabel) (Pi.single j 1) := by
  decide +kernel

private theorem state_relabel_on_basis : ∀ j : Fin 16,
    ((maskProjection stateRelabelRows).comp (projection.comp carryRelabel)) (Pi.single j 1) =
      projection (Pi.single j 1) := by
  decide +kernel

private theorem carryRelabel_layer_on_basis : ∀ j : Fin 16,
    (carryRelabel.comp RegularOuterCarry.layerCoordinateMap) (Pi.single j 1) =
      (RegularOuterCarry.layerCoordinateMap.comp carryRelabel) (Pi.single j 1) := by
  decide +kernel

private theorem ext_on_basis {q : ℕ} {f g : BinaryPairRows →ₗ[ZMod 2] (Fin q → ZMod 2)}
    (h : ∀ i : Fin 16, f (Pi.single i 1) = g (Pi.single i 1)) : f = g := by
  apply LinearMap.pi_ext
  intro i a
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl | rfl
  · simp
  · exact h i

theorem state_eq_carry_state : state = RegularOuterCarry.constantPairSumSpace := by
  unfold state
  rw [ker_eq_of_comp_eq (maskProjection carryStateRows) (maskProjection p386_stateRows)
    (ext_on_basis carry_state_on_basis) (ext_on_basis state_on_basis)]
  exact maskProjection_ker _

theorem state_comap_carryRelabel : state.comap carryRelabel = state := by
  unfold state
  exact ker_eq_of_comp_eq (maskProjection stateRelabelRows) (maskProjection relabelledStateRows)
    (ext_on_basis state_relabel_on_basis) (ext_on_basis relabelled_state_on_basis)

theorem radical_eq_carry_radical :
    radical = RegularOuterCarry.parityZeroRadical.comap carryRelabel := by
  unfold radical
  rw [ker_eq_of_comp_eq (maskProjection carryRadicalRows) (maskProjection p386_radicalRows)
    (ext_on_basis carry_radical_on_basis) (ext_on_basis radical_on_basis), LinearMap.ker_comp,
    maskProjection_ker]

theorem carryRelabel_comp_layerCoordinateMap :
    carryRelabel.comp RegularOuterCarry.layerCoordinateMap =
      RegularOuterCarry.layerCoordinateMap.comp carryRelabel :=
  ext_on_basis carryRelabel_layer_on_basis

end Erdos1162.BinaryRegularParityZeroOrbitWitness

namespace Erdos1162.CyclicBlockCoordinates

open Equiv
open BinaryRegularParityZeroOrbitWitness (state radical carryRelabel state_eq_carry_state
  radical_eq_carry_radical carryRelabel_comp_layerCoordinateMap)

private theorem physical_zero_label : ∀ i : Fin 8,
    eightPairPointIndex (i,0) = Fin.castAdd 8 i := by
  decide +kernel

private theorem physical_one_label : ∀ i : Fin 8,
    eightPairPointIndex (i,1) = Fin.natAdd 8 i := by
  decide +kernel

private theorem lowLabel_natAdd : ∀ i : Fin 8,
    RegularOuterCarry.lowLabel (Fin.natAdd 8 i) = Fin.castAdd 8 i := by
  decide +kernel

variable {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

theorem pairCoordinates_eq_layerCoordinateMap (v : I → ZMod 2) :
    E.pairCoordinates v = RegularOuterCarry.layerCoordinateMap (E.octetPointCoordinates v) := by
  funext j
  refine Fin.addCases (m := 8) (n := 8) (fun i => ?_) (fun i => ?_) j
  · have hi : (Fin.castAdd 8 i).val < 8 := i.isLt
    rw [E.pairCoordinates_left, RegularOuterCarry.layerCoordinateMap_apply,
      RegularOuterCarry.layerCoordinates, ite_eq_left hi]
    change v (E.coordinateEquiv (i,0)) = v (E.octetPointLabels.symm (Fin.castAdd 8 i))
    rw [← physical_zero_label, E.octetPointLabels_symm_eightPairPointIndex]
  · have hi : ¬ (Fin.natAdd 8 i).val < 8 := by
      change ¬ 8 + i.val < 8
      omega
    rw [E.pairCoordinates_right, RegularOuterCarry.layerCoordinateMap_apply,
      RegularOuterCarry.layerCoordinates, ite_eq_right hi, lowLabel_natAdd]
    change v (E.coordinateEquiv (i,0)) + v (E.coordinateEquiv (i,1)) =
      v (E.octetPointLabels.symm (Fin.natAdd 8 i)) +
        v (E.octetPointLabels.symm (Fin.castAdd 8 i))
    rw [← physical_one_label, ← physical_zero_label,
      E.octetPointLabels_symm_eightPairPointIndex, E.octetPointLabels_symm_eightPairPointIndex, add_comm]

theorem pairCoordinates_mem_state_iff_point_state (v : I → ZMod 2) :
    E.pairCoordinates v ∈ state ↔ E.octetPointCoordinates v ∈ RegularOuterCarry.constantPairSumPointSpace := by
  rw [E.pairCoordinates_eq_layerCoordinateMap, state_eq_carry_state]
  rfl

theorem pairCoordinates_mem_radical_iff_point_radical (v : I → ZMod 2) :
    E.pairCoordinates v ∈ radical ↔
      carryRelabel (E.octetPointCoordinates v) ∈ RegularOuterCarry.parityZeroPointRadical := by
  rw [E.pairCoordinates_eq_layerCoordinateMap, radical_eq_carry_radical]
  exact Iff.of_eq (congrArg (· ∈ RegularOuterCarry.parityZeroRadical)
    (LinearMap.congr_fun carryRelabel_comp_layerCoordinateMap (E.octetPointCoordinates v)))

end Erdos1162.CyclicBlockCoordinates
end M386

section M421
namespace Erdos1162.BinaryRegularParityZeroGraphBridge.Regular

open BinaryRegularParityZeroOrbitWitness (projection projection_section sectionMap state)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem graphProjection_single : ∀ j : Fin 8,
    projection (digitVector 16 (RegularPairConfiguration.columnCode 0 j)) = 0 := by
  decide +kernel

private theorem graph_ext_on_basis
    {f g : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2)}
    (h : ∀ j, f (Pi.single j 1) = g (Pi.single j 1)) : f = g := by
  apply LinearMap.pi_ext
  intro j a
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl | rfl
  · simp
  · exact h j

private theorem graphInclude_range_le_state : (RegularPairConfiguration.columnInclusion 0).range ≤ state := by
  have h : projection.comp (RegularPairConfiguration.columnInclusion 0) = 0 := by
    apply graph_ext_on_basis
    intro j
    change projection (linearMapOfCodes 16 (RegularPairConfiguration.columnCode 0) (Pi.single j 1)) = 0
    rw [linearMapOfCodes_single]
    exact graphProjection_single j
  rintro v ⟨c,rfl⟩
  exact DFunLike.congr_fun h c

theorem columnInclusion_zero_range_eq_state : (RegularPairConfiguration.columnInclusion 0).range = state := by
  apply Submodule.eq_of_le_of_finrank_le graphInclude_range_le_state
  have hsurj : Function.Surjective projection :=
    fun c => ⟨sectionMap c,projection_section c⟩
  have hdim := projection.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hdim
  simp only [Module.finrank_pi, Fintype.card_fin] at hdim
  rw [LinearMap.finrank_range_of_inj (RegularPairConfiguration.columnInclusion_injective 0),
    Module.finrank_pi, Fintype.card_fin]
  change Module.finrank (ZMod 2) projection.ker ≤ 8
  omega

end Erdos1162.BinaryRegularParityZeroGraphBridge.Regular
end M421

section M422
namespace Erdos1162.BinaryRegularOuterLayers

open ElementaryEightModule
open scoped BigOperators

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
def basisWords (i : Fin 47) : List Word := (regularRows i).basis.map Prod.fst

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
def productWords (i : Fin 47) : List Word :=
  (basisWords 27).flatMap fun k => (basisWords i).map (k &&& ·)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
def augmentationWords (i : Fin 47) : List Word :=
  ([1, 2, 4] : List (BitVec 3)).flatMap fun g => (basisWords i).map fun b => shift g b ^^^ b

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
def Compatible (i j : Fin 47) : Prop :=
  ((productWords i).all (maskHas (regularRows j).mask)) = true

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
def Critical (i j : Fin 47) : Prop :=
  (i = 1 ∧ j = 45) ∨ (i = 27 ∧ j = 46)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
instance (i j : Fin 47) : Decidable (Compatible i j) := by unfold Compatible; infer_instance
instance (i j : Fin 47) : Decidable (Critical i j) := by unfold Critical; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
def augBasis (i : Fin 47) : List Word :=
  (#[
  [],
  [],
  [255],
  [255],
  [255],
  [255],
  [255],
  [255],
  [255],
  [255],
  [255],
  [255],
  [255],
  [255],
  [255],
  [255],
  [51, 204, 85],
  [51, 204, 90],
  [60, 195, 85],
  [60, 195, 90],
  [60, 195, 90],
  [60, 195, 85],
  [51, 204, 90],
  [51, 204, 85],
  [15, 240, 85],
  [15, 240, 102],
  [255, 15, 51],
  [255],
  [15, 240, 102],
  [15, 240, 85],
  [15, 240, 51],
  [60, 195, 90],
  [60, 195, 85],
  [51, 204, 90],
  [51, 204, 85],
  [15, 240, 102],
  [15, 240, 85],
  [255, 15, 51],
  [15, 51, 204, 90],
  [15, 51, 204, 85],
  [15, 51, 204, 90],
  [15, 51, 204, 85],
  [60, 195, 15, 85],
  [51, 204, 15, 85],
  [15, 240, 51, 85],
  [15, 51, 204, 85],
  [3, 12, 48, 192, 5, 80, 17]
  ] : Array (List Word))[i.val]'(by exact i.isLt)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
structure LayerPlan where
  source : Fin 47
  target : Fin 47
  denominator : List Word

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
def plans (i : Fin 131) : LayerPlan :=
  (#[
  ⟨0, 0, []⟩,
  ⟨0, 1, []⟩,
  ⟨0, 2, []⟩,
  ⟨0, 3, []⟩,
  ⟨0, 4, []⟩,
  ⟨0, 5, []⟩,
  ⟨0, 6, []⟩,
  ⟨0, 7, []⟩,
  ⟨0, 8, []⟩,
  ⟨0, 9, []⟩,
  ⟨0, 10, []⟩,
  ⟨0, 11, []⟩,
  ⟨0, 12, []⟩,
  ⟨0, 13, []⟩,
  ⟨0, 14, []⟩,
  ⟨0, 15, []⟩,
  ⟨0, 16, [51]⟩,
  ⟨0, 17, [51]⟩,
  ⟨0, 18, [60]⟩,
  ⟨0, 19, [60]⟩,
  ⟨0, 20, [60]⟩,
  ⟨0, 21, [60]⟩,
  ⟨0, 22, [51]⟩,
  ⟨0, 23, [51]⟩,
  ⟨0, 24, [15]⟩,
  ⟨0, 25, [15]⟩,
  ⟨0, 26, [255]⟩,
  ⟨0, 27, [255]⟩,
  ⟨0, 28, [15]⟩,
  ⟨0, 29, [15]⟩,
  ⟨0, 30, [15]⟩,
  ⟨0, 31, [60, 195]⟩,
  ⟨0, 32, [60, 195]⟩,
  ⟨0, 33, [51, 204]⟩,
  ⟨0, 34, [51, 204]⟩,
  ⟨0, 35, [15, 240]⟩,
  ⟨0, 36, [15, 240]⟩,
  ⟨0, 37, [255, 15]⟩,
  ⟨0, 38, [15, 51, 204]⟩,
  ⟨0, 39, [15, 51, 204]⟩,
  ⟨0, 40, [15, 51, 204]⟩,
  ⟨0, 41, [15, 51, 204]⟩,
  ⟨0, 42, [60, 195, 15]⟩,
  ⟨0, 43, [51, 204, 15]⟩,
  ⟨0, 44, [15, 240, 51]⟩,
  ⟨0, 45, [15, 51, 204, 85]⟩,
  ⟨0, 46, [3, 12, 48, 192, 5]⟩,
  ⟨1, 27, [255, 15]⟩,
  ⟨1, 31, [60, 195, 90]⟩,
  ⟨1, 32, [60, 195, 85]⟩,
  ⟨1, 33, [51, 204, 90]⟩,
  ⟨1, 34, [51, 204, 85]⟩,
  ⟨1, 35, [15, 240, 102]⟩,
  ⟨1, 36, [15, 240, 85]⟩,
  ⟨1, 37, [255, 15, 51]⟩,
  ⟨1, 38, [15, 51, 204, 90]⟩,
  ⟨1, 39, [15, 51, 204, 85]⟩,
  ⟨1, 40, [15, 51, 204, 90]⟩,
  ⟨1, 41, [15, 51, 204, 85]⟩,
  ⟨1, 42, [60, 195, 15, 85]⟩,
  ⟨1, 43, [51, 204, 15, 85]⟩,
  ⟨1, 44, [15, 240, 51, 85]⟩,
  ⟨1, 45, []⟩,
  ⟨1, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨2, 38, [15, 51, 204, 90]⟩,
  ⟨2, 45, [15, 51, 204, 85, 9]⟩,
  ⟨2, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨3, 39, [15, 51, 204, 85]⟩,
  ⟨3, 45, [15, 51, 204, 85, 6]⟩,
  ⟨3, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨4, 40, [15, 51, 204, 90]⟩,
  ⟨4, 45, [15, 51, 204, 85, 10]⟩,
  ⟨4, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨5, 41, [15, 51, 204, 85]⟩,
  ⟨5, 45, [15, 51, 204, 85, 5]⟩,
  ⟨5, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨6, 42, [60, 195, 15, 85]⟩,
  ⟨6, 45, [15, 51, 204, 85, 12]⟩,
  ⟨6, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨7, 43, [51, 204, 15, 85]⟩,
  ⟨7, 45, [15, 51, 204, 85, 3]⟩,
  ⟨7, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨8, 44, [15, 240, 51, 85]⟩,
  ⟨8, 45, [15, 51, 204, 85, 3]⟩,
  ⟨8, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨9, 45, [15, 51, 204, 85, 12, 10]⟩,
  ⟨9, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨10, 45, [15, 51, 204, 85, 12, 5]⟩,
  ⟨10, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨11, 45, [15, 51, 204, 85, 3, 10]⟩,
  ⟨11, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨12, 45, [15, 51, 204, 85, 3, 5]⟩,
  ⟨12, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨13, 45, [15, 51, 204, 85, 6, 3]⟩,
  ⟨13, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨14, 45, [15, 51, 204, 85, 5, 3]⟩,
  ⟨14, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨15, 45, [15, 51, 204, 85, 3, 5]⟩,
  ⟨15, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨16, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨17, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨18, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨19, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨20, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨21, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨22, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨23, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨24, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨25, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨26, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨27, 45, [15, 51, 204, 85, 3, 5, 17]⟩,
  ⟨27, 46, []⟩,
  ⟨28, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨29, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨30, 46, [3, 12, 48, 192, 5, 80]⟩,
  ⟨31, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨32, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨33, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨34, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨35, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨36, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨37, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨38, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨39, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨40, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨41, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨42, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨43, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨44, 46, [3, 12, 48, 192, 5, 80, 17]⟩,
  ⟨45, 46, [3, 12, 48, 192, 5, 80, 17, 1]⟩,
  ⟨46, 46, [3, 12, 48, 192, 5, 80]⟩
  ] : Array (LayerPlan))[i.val]'(by exact i.isLt)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem augmentation_checked : ∀ i : Fin 47,
    (augBasis i).all (fun w => decide (w ∈ augmentationWords i)) = true ∧ (xorSums (augBasis i)).Nodup := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem denominators_checked : ∀ p : Fin 131,
    let r := plans p
    r.denominator.all (fun w => decide (w ∈ augmentationWords r.target ++ productWords r.source)) = true ∧
      (xorSums r.denominator).Nodup := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
private def planCandidates (i : Fin 47) : List (Fin 131) :=
  (#[
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46],
  [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63],
  [64, 65, 66],
  [67, 68, 69],
  [70, 71, 72],
  [73, 74, 75],
  [76, 77, 78],
  [79, 80, 81],
  [82, 83, 84],
  [85, 86],
  [87, 88],
  [89, 90],
  [91, 92],
  [93, 94],
  [95, 96],
  [97, 98],
  [99],
  [100],
  [101],
  [102],
  [103],
  [104],
  [105],
  [106],
  [107],
  [108],
  [109],
  [110, 111],
  [112],
  [113],
  [114],
  [115],
  [116],
  [117],
  [118],
  [119],
  [120],
  [121],
  [122],
  [123],
  [124],
  [125],
  [126],
  [127],
  [128],
  [129],
  [130]
  ] : Array (List (Fin 131)))[i.val]'(by exact i.isLt)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
private def candidate (i j : Fin 47) : Option (Fin 131) :=
  (planCandidates i).find? fun p => (plans p).target == j

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
private def candidateOK (i j : Fin 47) : Bool :=
  match candidate i j with
  | none => false
  | some p => decide ((plans p).source = i ∧ (plans p).target = j)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
private theorem candidate_checked : ∀ i j : Fin 47, Compatible i j → candidateOK i j = true := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem compatible_covered : ∀ i j : Fin 47, Compatible i j →
    ∃ p : Fin 131, (plans p).source = i ∧ (plans p).target = j := by
  intro i j h
  have h' := candidate_checked i j h
  cases he : candidate i j with
  | none => simp [candidateOK, he] at h'
  | some p => exact ⟨p, by simpa only [candidateOK, he, decide_eq_true_eq] using h'⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem critical_checked : ∀ p : Fin 131,
    let r := plans p
    (augBasis r.source).length + r.denominator.length + 4 ≤
      (basisWords r.source).length + (basisWords r.target).length → Critical r.source r.target := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem basis_in_row : ∀ i : Fin 47, (basisWords i).all (maskHas (regularRows i).mask) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem card_row : ∀ i : Fin 47,
    (maskFinset (regularRows i).mask).card = 2^(basisWords i).length := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem constant_row : ∀ w : Word, maskHas (regularRows 1).mask w ↔ w = 0 ∨ w = 255 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
def naturalXorLabel : Fin 8 ≃ BitVec 3 where
  toFun i := ⟨i⟩
  invFun i := i.toFin
  left_inv _ := rfl
  right_inv := by intro i; cases i; rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem parity_row : ∀ w : Word, maskHas (regularRows 45).mask w ↔
    (∑ i : Fin 8, decode w (naturalXorLabel i)) = 0 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem full_row : ∀ w : Word, maskHas (regularRows 46).mask w := by decide +kernel

end Erdos1162.BinaryRegularOuterLayers
end M422

section M443
namespace Erdos1162.BinaryNormalF

theorem commutator_card_le_of_card_and_abelianization_lower {Q : Type} [Group Q] [Finite Q]
    (a b : ℕ) (ha : a ≤ Nat.card (Group.Abelianization Q)) (hb : Nat.card Q ≤ a*b) (hapos : 0 < a) :
    Nat.card (commutator Q) ≤ b := by
  have h := (commutator Q).card_mul_index
  change Nat.card (commutator Q) * Nat.card (Group.Abelianization Q) = Nat.card Q at h
  have h' := Nat.mul_le_mul_left (Nat.card (commutator Q)) ha
  rw [h] at h'
  exact Nat.le_of_mul_le_mul_right (h'.trans (by simpa only [Nat.mul_comm] using hb)) hapos

private theorem degreeThirtyTwo_packet_of_logs_budget {Q : Type} [Group Q] [Finite Q]
    (d z : ℕ) (hd : Nat.card (commutator Q) ≤ 2^d) (hz : Nat.card (Subgroup.center Q) ≤ 2^z)
    (hz8 : z ≤ 8) {e : ℝ} (he0 : 0 ≤ e) (hBudget : (d : ℝ) + e*z ≤ 16) :
    ∃ V : Subgroup Q, V.Normal ∧ commutatorLog V + e*centralizerLog V ≤ 16 ∧ centralizerLog V ≤ 8 := by
  obtain ⟨hD,hZ⟩ := top_logs_le_of_card_bounds hd hz
  exact ⟨⊤,inferInstance,
    (add_le_add hD (mul_le_mul_of_nonneg_left hZ he0)).trans hBudget,
    hZ.trans (by exact_mod_cast hz8)⟩

theorem degreeThirtyTwo_small_retained_top_packet {G H : Type} [Group G] [Finite G]
    [Group H] [Finite H] (N : Subgroup G) [N.Normal]
    (f : G ⧸ N →* H) (hf : Function.Surjective f) (hH : Nat.card H ≤ 128)
    (hG : Nat.card G ≤ 4194304)
    (hAb : 512 ≤ Nat.card (Group.Abelianization (G ⧸ N)))
    (hCenter : Nat.card (Subgroup.center (G ⧸ N)) ≤ 256)
    (hLarge : 256 < Nat.card f.ker → Nat.card (Subgroup.center (G ⧸ N)) ≤ 16)
    (hTrivial : N = ⊥ → 256 < Nat.card f.ker → Nat.card (Subgroup.center (G ⧸ N)) ≤ 2)
    {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 5/4)
    (hAb10 : 1 < e → 1024 ≤ Nat.card (Group.Abelianization (G ⧸ N))) :
    ∃ V : Subgroup (G ⧸ N), V.Normal ∧ commutatorLog V + e*centralizerLog V ≤ 16 ∧ centralizerLog V ≤ 8 := by
  let Q := G ⧸ N
  by_cases hSmall : Nat.card f.ker ≤ 256
  · have hQ : Nat.card Q ≤ 32768 :=
      (Subgroup.card_ker_mul_card_of_surjective hf).symm.le.trans (Nat.mul_le_mul hSmall hH)
    have hD := commutator_card_le_of_card_and_abelianization_lower 512 64 hAb hQ (by decide)
    exact degreeThirtyTwo_top_packet_of_card_bounds hD hCenter he0 he
  have hLarge' : 256 < Nat.card f.ker := Nat.lt_of_not_ge hSmall
  have hSize := N.card_mul_index
  change Nat.card N * Nat.card Q = Nat.card G at hSize
  by_cases hBot : N = ⊥
  · have hQ : Nat.card Q ≤ 4194304 := by
      rw [hBot,Subgroup.card_bot,one_mul] at hSize
      exact hSize.le.trans hG
    have hD := commutator_card_le_of_card_and_abelianization_lower 512 8192 hAb hQ (by decide)
    exact degreeThirtyTwo_packet_of_logs_budget 13 1 hD (hTrivial hBot hLarge') (by decide) he0 (by norm_num; linarith)
  have hN2 : 2 ≤ Nat.card N := N.one_lt_card_iff_ne_bot.mpr hBot
  have hQ : Nat.card Q ≤ 2097152 := by
    have h := Nat.mul_le_mul_right (Nat.card Q) hN2
    omega
  by_cases he1 : e ≤ 1
  · have hD := commutator_card_le_of_card_and_abelianization_lower 512 4096 hAb hQ (by decide)
    exact degreeThirtyTwo_packet_of_logs_budget 12 4 hD (hLarge hLarge') (by decide) he0 (by norm_num; linarith)
  · have hD := commutator_card_le_of_card_and_abelianization_lower 1024 2048
      (hAb10 (lt_of_not_ge he1)) hQ (by decide)
    exact degreeThirtyTwo_packet_of_logs_budget 11 4 hD (hLarge hLarge') (by decide) he0 (by norm_num; linarith)

end Erdos1162.BinaryNormalF
end M443

section M469
open Equiv MulAction
open scoped BigOperators

namespace Erdos1162

abbrev SubdirectFamily {ι : Type*} (F : ι → Type*) [∀ i, Group (F i)] :=
  {S : Subgroup (∀ i, F i) // ∀ i, Function.Surjective (fun s : S => s.val i)}

def BinaryFixedWordBound (C : ℕ) (A : ℝ) : Prop :=
  ∀ {t : ℕ} (X : Fin t → Type) [∀ i, Finite (X i)]
    (U : ∀ i, Subgroup (Perm (X i))) {b : ℕ},
    1 ≤ b → (∑ i, Nat.card (X i)) = b →
    (∀ i, Nonempty (X i)) → (∀ i, Nat.card (X i) ≤ C) →
    (∀ i, IsPGroup 2 (U i)) → (∀ i, IsPretransitive (U i) (X i)) →
    (Nat.card (SubdirectFamily (fun i => ↥(U i))) : ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16 + A*b*Real.logb 2 ((b:ℝ)+2) + 4)

namespace BoundedBinaryOrbitCount

open BoundedOrbitWords

private abbrev BinaryLetter (Y : Type) (U : Subgroup (Perm Y)) := IsPGroup 2 U

private abbrev p469_Target (C b : ℕ) :=
  Σ q : Word BinaryLetter C b, SubdirectFamily (fun i => ↥(q.2.val i))

private theorem binaryLetter_actual {C b : ℕ} (G : BoundedBinaryFamily C b)
    (i : Fin (Nat.card (orbitRel.Quotient G.val (Fin b)))) :
    BinaryLetter (Fiber (actualMap G.val) i) (restrict G.val i).range :=
  G.property.1.of_surjective (restrict G.val i).rangeRestrict
    (restrict G.val i).rangeRestrict_surjective

private noncomputable def p469_actualTarget {C b : ℕ} (G : BoundedBinaryFamily C b) :
    p469_Target C b :=
  ⟨actualWord G.val G.property.2 (binaryLetter_actual G),
    ⟨(actualProduct G.val).range, actualProduct_range_subdirect G.val⟩⟩

private noncomputable def p469_recover {C b : ℕ} (s : p469_Target C b) : Subgroup (Perm (Fin b)) :=
  s.2.val.map (realize s.1)

private theorem p469_card_le_target (C b : ℕ) :
    Nat.card (BoundedBinaryFamily C b) ≤ Nat.card (p469_Target C b) := by
  apply Nat.card_le_card_of_injective p469_actualTarget
  intro G H he
  have hg : p469_recover (p469_actualTarget G) = G.val :=
    recover_actual G.val G.property.2 (binaryLetter_actual G)
  have hh : p469_recover (p469_actualTarget H) = H.val :=
    recover_actual H.val H.property.2 (binaryLetter_actual H)
  exact Subtype.ext (hg.symm.trans ((congrArg p469_recover he).trans hh))

private theorem card_le_word_menu {C b : ℕ} {A : ℝ} (h : BinaryFixedWordBound C A) (hb : 1 ≤ b) :
    (Nat.card (p469_Target C b) : ℝ) ≤ (Nat.card (Word BinaryLetter C b) : ℝ)*
      (2:ℝ)^((b:ℝ)^2/16 + A*b*Real.logb 2 ((b:ℝ)+2) + 4) := by
  classical
  let : Fintype (Word BinaryLetter C b) := Fintype.ofFinite _
  let R := (2:ℝ)^((b:ℝ)^2/16 + A*b*Real.logb 2 ((b:ℝ)+2) + 4)
  rw [Nat.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Word BinaryLetter C b, R := by
      apply Finset.sum_le_sum
      intro q _
      exact h (Fiber q.1.val) q.2.val hb (sum_card_fibre q.1)
        (fun i => (q.1.property i).1) (fun i => (q.1.property i).2.le)
        (fun i => (q.2.property i).2) (fun i => (q.2.property i).1)
    _ = _ := by simp [Nat.card_eq_fintype_card, R]

theorem card_le {C : ℕ} {A : ℝ} (h : BinaryFixedWordBound C A) (b : ℕ) :
    (Nat.card (BoundedBinaryFamily C b) : ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16 + (A+C.factorial+6)*b*Real.logb 2 ((b:ℝ)+2)) := by
  by_cases hb0 : b = 0
  · subst b
    have hzero : Nat.card (BoundedBinaryFamily C 0) ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr inferInstance
    simpa using (show (Nat.card (BoundedBinaryFamily C 0) : ℝ) ≤ 1 by exact_mod_cast hzero)
  have hb : 1 ≤ b := by omega
  let K := C.factorial
  let L := Real.logb 2 ((b:ℝ)+2)
  have hL : 1 ≤ L := by
    dsimp [L]
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) (by positivity),Real.rpow_one]
    linarith [Nat.cast_nonneg (α := ℝ) b]
  have hnum (m : ℕ) : (((b+1)^m : ℕ) : ℝ) ≤ (2:ℝ)^((m:ℝ)*L) := by
    rw [mul_comm (m:ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [show (2:ℝ)^L = (b:ℝ)+2 from
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    exact_mod_cast Nat.pow_le_pow_left (show b+1 ≤ b+2 by omega) m
  have hletters : (((2^K)^b : ℕ) : ℝ) = (2:ℝ)^((K:ℝ)*b) := by
    rw [← pow_mul, ← Nat.cast_mul, Real.rpow_natCast]
    norm_cast
  have hword : (Nat.card (Word BinaryLetter C b) : ℝ) ≤
      (2:ℝ)^((2+K:ℝ)*b*L) := by
    calc
      _ ≤ (((b+1)^(2*b)*(2^K)^b : ℕ) : ℝ) := by exact_mod_cast word_card_le BinaryLetter C b
      _ ≤ (2:ℝ)^(((2*b:ℕ):ℝ)*L)*(2:ℝ)^((K:ℝ)*b) := by
        rw [Nat.cast_mul,hletters]
        exact mul_le_mul_of_nonneg_right (hnum (2*b)) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_left hL (show 0 ≤ (K:ℝ)*b by positivity)]
  apply (show (Nat.card (BoundedBinaryFamily C b) : ℝ) ≤ Nat.card (p469_Target C b)
    by exact_mod_cast p469_card_le_target C b).trans
  apply (card_le_word_menu h hb).trans
  apply (mul_le_mul_of_nonneg_right hword (by positivity)).trans
  rw [← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hbl : 1 ≤ (b:ℝ)*L := by
    simpa using mul_le_mul hbR hL zero_le_one (by positivity : (0:ℝ) ≤ (b:ℝ))
  change (2+(K:ℝ))*b*L + ((b:ℝ)^2/16+A*b*L+4) ≤
    (b:ℝ)^2/16 + (A+(K:ℝ)+6)*b*L
  nlinarith only [hbl]

end BoundedBinaryOrbitCount

theorem bounded_binary_card_of_fixed_word_count {C : ℕ}
    (h : ∃ A : ℝ, 0 ≤ A ∧ BinaryFixedWordBound C A) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ b : ℕ, (Nat.card (BoundedBinaryFamily C b) : ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16 + A*b*Real.logb 2 ((b:ℝ)+2)) := by
  obtain ⟨A,hA,hbound⟩ := h
  exact ⟨A+C.factorial+6,by positivity,BoundedBinaryOrbitCount.card_le hbound⟩

end Erdos1162
end M469

noncomputable section M542
namespace Erdos1162.CyclicBlockCoordinates

open AlgebraicNormalForm BinaryMaximalLeadingWidth
open BinaryPermutationGeneration

variable {X I : Type} {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)

private def offsetTwist (c : Fin 16 → ZMod 2) (p : Equiv.Perm (Fin 16)) : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) :=
  moebiusTransform ∘ₗ LinearMap.mulLeft (ZMod 2) c ∘ₗ LinearMap.funLeft (ZMod 2) (ZMod 2) p ∘ₗ moebiusTransform

theorem pairPolynomialCoordinates_shift_sub_eq_pullbackDifference
    (e : I ≃ Fin 16) (u : U) (p : Equiv.Perm (Fin 16))
    (hlift : ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (p j)) (g : X → ZMod 2) :
    ∃ E : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2),
      F.pairPolynomialCoordinates e (shift u g - g) =
        (pullbackDifference p (F.pairPolynomialCoordinates e g).1 +
          E (F.pairPolynomialCoordinates e g).2,
          pullbackDifference p (F.pairPolynomialCoordinates e g).2) := by
  set lo := (F.pairValueCoordinates e g).1 with hlo
  set hi := (F.pairValueCoordinates e g).2 with hhi
  let c : Fin 16 → ZMod 2 := fun j => F.displacement u⁻¹ (e.symm j)
  let q := LinearMap.funLeft (ZMod 2) (ZMod 2) p
  have hval : F.pairValueCoordinates e (shift u g) = (q lo + c * q hi, q hi) := by
    rw [F.pairValueCoordinates_shift]
    apply Prod.ext <;> funext j <;> simp only [hlift] <;> rfl
  have hdiff : F.pairValueCoordinates e (shift u g - g) = (q lo + c * q hi - lo, q hi - hi) := by
    rw [map_sub, hval]
    rfl
  have hpoly : ∀ x, F.pairPolynomialCoordinates e x =
      (moebiusTransform (F.pairValueCoordinates e x).1, moebiusTransform (F.pairValueCoordinates e x).2) :=
    fun _ => rfl
  have hpb : ∀ y, pullbackDifference p y = moebiusTransform (q (moebiusTransform y) - moebiusTransform y) := fun _ => rfl
  have htw : ∀ y, offsetTwist c p y = moebiusTransform (c * q (moebiusTransform y)) := fun _ => rfl
  refine ⟨offsetTwist c p, ?_⟩
  rw [hpoly, hpoly, hdiff, hpb, hpb, htw, ← hlo, ← hhi, moebiusTransform_involutive, moebiusTransform_involutive,
    ← map_add]
  refine Prod.ext ?_ rfl
  show moebiusTransform (q lo + c * q hi - lo) = moebiusTransform (q lo - lo + c * q hi)
  rw [add_sub_right_comm]

theorem hasLeading_stackedPairCoordinates_shift_sub_of_triangular
    (e : I ≃ Fin 16) (u : U) (p : Equiv.Perm (Fin 16))
    (hlift : ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (p j))
    (htri : IsTriangular p) (i : Fin 4) (hfix : IsLowerFixingFlip p i)
    (w : X → ZMod 2) (a : Fin 16) (hia : i ∈ digitSet a) (upper : Bool)
    (hlead : IsLeadingCoordinate (F.twoLayerCoordinateVector e).toLinearMap w
      (if upper then Fin.natAdd 16 a else Fin.castAdd 16 a)) :
    IsLeadingCoordinate (F.twoLayerCoordinateVector e).toLinearMap
      (shift u w - w)
      (if upper then Fin.natAdd 16 (digitErase a i) else
        Fin.castAdd 16 (digitErase a i)) := by
  obtain ⟨E, hE⟩ := F.pairPolynomialCoordinates_shift_sub_eq_pullbackDifference e u p hlift w
  set z := (F.pairPolynomialCoordinates e w).1
  set s := (F.pairPolynomialCoordinates e w).2
  have hrow : IsLeadingPosition (Fin.append z s)
      (if upper then Fin.natAdd 16 a else Fin.castAdd 16 a) := hlead
  show IsLeadingPosition
    (stackingEquiv (F.pairPolynomialCoordinates e (shift u w - w))) _
  rw [hE]
  cases upper with
  | false =>
    obtain ⟨hz, hs⟩ := isLeadingPosition_append_castAdd_iff.mp hrow
    refine isLeadingPosition_append_castAdd_iff.mpr ⟨?_, ?_⟩
    · rw [hs, map_zero, add_zero]
      exact isLeadingPosition_pullbackDifference htri hfix hz hia
    · change pullbackDifference p s = 0
      rw [hs, map_zero]
  | true =>
    refine isLeadingPosition_append_natAdd_iff.mpr ?_
    exact isLeadingPosition_pullbackDifference htri hfix
      (isLeadingPosition_append_natAdd_iff.mp hrow) hia

theorem exists_lift_triangularPermutation (T : TriangularCoordinates F.blockPerm.range I 4)
    (i : Fin 4) : ∃ (u : U) (p : Equiv.Perm (Fin 16)),
      (∀ j, F.blockPerm u⁻¹ (T.labelEquiv.symm j) = T.labelEquiv.symm (p j)) ∧
        IsTriangular p ∧ IsLowerFixingFlip p i := by
  obtain ⟨t, ht⟩ := T.exists_isLowerFixingFlip_labelPerm i
  obtain ⟨v, hv⟩ := F.blockPerm.rangeRestrict_surjective t
  refine ⟨v⁻¹, T.labelPerm t, fun j => ?_,
    T.isTriangular_labelPerm t, ht⟩
  have htop : F.blockPerm v⁻¹⁻¹ = (t : Equiv.Perm I) := by
    rw [inv_inv]
    exact congrArg Subtype.val hv
  rw [htop, TriangularCoordinates.labelEquiv_symm_labelPerm]
  rfl

theorem exists_hasLeading_ungraded_shift_sub_removeIndex
    (T : TriangularCoordinates F.blockPerm.range I 4)
    (i : Fin 4) (w : I → ZMod 2) (a : Fin 16)
    (hlead : IsLeadingCoordinate
      (ungradedCoordinates T.labelEquiv) w a)
    (hia : i ∈ digitSet a) :
    let : MulAction U I := MulAction.compHom I F.blockPerm
    ∃ u : U, IsLeadingCoordinate
      (ungradedCoordinates T.labelEquiv) (shift u w - w) (digitErase a i) := by
  intro act
  obtain ⟨u, p, hlift, htri, hfix⟩ := F.exists_lift_triangularPermutation T i
  refine ⟨u, ?_⟩
  have hrow : ungradedCoordinates T.labelEquiv (shift u w - w) =
      pullbackDifference p (ungradedCoordinates T.labelEquiv w) := by
    have hw : moebiusTransform (ungradedCoordinates T.labelEquiv w) =
        fun y => w (T.labelEquiv.symm y) :=
      moebiusTransform_involutive _
    rw [pullbackDifference_apply, hw]
    change moebiusTransform (fun x => (shift u w - w) (T.labelEquiv.symm x)) = _
    refine congrArg moebiusTransform (funext fun x => ?_)
    change w (F.blockPerm u⁻¹ (T.labelEquiv.symm x)) - w (T.labelEquiv.symm x) = _
    rw [hlift]
  show IsLeadingPosition
    (ungradedCoordinates T.labelEquiv (shift u w - w)) _
  rw [hrow]
  exact isLeadingPosition_pullbackDifference htri hfix hlead hia

theorem exists_translate_hasLeading_of_support_subset
    (T : TriangularCoordinates F.blockPerm.range I 4)
    (v w : X → ZMod 2) (hw : w ∈ translateSpan U v) (ℓ : Layer) (a b : Fin 16)
    (hba : digitSet b ⊆ digitSet a)
    (hlead : IsLeadingCoordinate
      (F.twoLayerCoordinateVector T.labelEquiv).toLinearMap w (TwoLayerMonomial.positionEquiv (ℓ, a))) :
    ∃ w' ∈ translateSpan U v, IsLeadingCoordinate
      (F.twoLayerCoordinateVector T.labelEquiv).toLinearMap w' (TwoLayerMonomial.positionEquiv (ℓ, b)) := by
  induction a using WellFoundedLT.induction generalizing w with
  | ind a ih =>
    by_cases hab : b = a
    · exact ⟨w, hw, hab ▸ hlead⟩
    · obtain ⟨i, hia, hlt, hsub⟩ := exists_removal_between a b hba hab
      obtain ⟨u, p, hlift, htri, hfix⟩ := F.exists_lift_triangularPermutation T i
      have hstep : IsLeadingCoordinate (F.twoLayerCoordinateVector T.labelEquiv).toLinearMap
          (shift u w - w) (TwoLayerMonomial.positionEquiv (ℓ, digitErase a i)) := by
        cases ℓ with
        | lower =>
          exact F.hasLeading_stackedPairCoordinates_shift_sub_of_triangular _ u p hlift htri i hfix
            w a hia false hlead
        | upper =>
          exact F.hasLeading_stackedPairCoordinates_shift_sub_of_triangular _ u p hlift htri i hfix
            w a hia true hlead
      exact ih (digitErase a i) hlt (shift u w - w) (shift_sub_mem_translateSpan U v u hw) hsub hstep

end Erdos1162.CyclicBlockCoordinates
end M542

section M554
namespace Erdos1162.BinaryHeadFourChainCertificate

open AlgebraicNormalForm
open AlgebraicNormalForm
open BinaryHeadThreeTopPaths (HeadRaises)

inductive Op (n : ℕ) where
  | derivative (i : Fin 4)
  | extra
  | shear (k : Fin n)
  deriving DecidableEq

def runSteps {O A : Type*} (s : O → A → Option A) : List O → A → Option A
  | [], x => some x
  | o :: w, x => (s o x).bind (runSteps s w)

@[simp] theorem runSteps_nil {O A : Type*} (s : O → A → Option A) (x : A) :
    runSteps s [] x = some x := rfl

@[simp] theorem runSteps_cons {O A : Type*} (s : O → A → Option A) (o : O) (w : List O)
    (x : A) : runSteps s (o :: w) x = (s o x).bind (runSteps s w) := rfl

variable {n : ℕ}

def shearLabelStep (shears : Fin n → Fin 16) :
    Op n → TwoLayerMonomial → Option TwoLayerMonomial
  | .derivative i, (ℓ, a) => if i ∈ digitSet a then some (ℓ, digitErase a i) else none
  | .extra, (ℓ, a) => if 0 ∈ digitSet a ∧ 3 ∉ digitSet a then some (ℓ, shearTarget a) else none
  | .shear k, (ℓ, a) =>
    if ℓ = .upper ∧ Disjoint (digitSet (shears k)) (digitSet a) then
      some (.lower, digitUnion (shears k) a)
    else none

theorem shearLabelStep_derivative (shears : Fin n → Fin 16) (i : Fin 4) (ℓ : Layer) (a : Fin 16) :
    shearLabelStep shears (.derivative i) (ℓ, a) =
      if i ∈ digitSet a then some (ℓ, digitErase a i) else none :=
  rfl

theorem shearLabelStep_extra (shears : Fin n → Fin 16) (ℓ : Layer) (a : Fin 16) :
    shearLabelStep shears .extra (ℓ, a) =
      if 0 ∈ digitSet a ∧ 3 ∉ digitSet a then some (ℓ, shearTarget a) else none :=
  rfl

theorem shearLabelStep_shear (shears : Fin n → Fin 16) (k : Fin n) (ℓ : Layer) (a : Fin 16) :
    shearLabelStep shears (.shear k) (ℓ, a) =
      if ℓ = .upper ∧ Disjoint (digitSet (shears k)) (digitSet a) then
        some (.lower, digitUnion (shears k) a)
      else none :=
  rfl

def step (shears : Fin n → Fin 16) (op : Op n) (a : Fin 32) : Option (Fin 32) :=
  (shearLabelStep shears op (TwoLayerMonomial.positionEquiv.symm a)).map TwoLayerMonomial.positionEquiv

theorem step_index (shears : Fin n → Fin 16) (op : Op n) (a : TwoLayerMonomial) :
    step shears op (TwoLayerMonomial.positionEquiv a) = (shearLabelStep shears op a).map TwoLayerMonomial.positionEquiv := by
  rw [step,Equiv.symm_apply_apply]

theorem runSteps_append {A : Type} (step : Op n → A → Option A) (p q : List (Op n)) (a : A) :
    runSteps step (p ++ q) a = (runSteps step p a).bind (runSteps step q) := by
  induction p generalizing a with
  | nil => rfl
  | cons op p ih => cases h : step op a <;> simp [runSteps,h,ih]

def labels : Fin 6 → Fin 4 → Fin 16 :=
  ![![1, 6, 10, 12], ![3, 5, 6, 9], ![3, 5, 9, 14], ![3, 6, 9, 12], ![5, 6, 9, 10], ![6, 9, 10, 12]]

private def chainRows : Fin 6 → Fin 6 → List (Fin 32 × List (Op 4)) :=
  ![![[(22, [.derivative 1]), (20, [.shear 0]), (5, [.extra]), (12, [])],
      [(23, [.derivative 2]), (19, [.extra]), (26, [.derivative 3]), (18, [.derivative 1]), (16, [])],
      [(27, [.derivative 1]), (25, [.derivative 3]), (17, [.extra]), (24, [])],
      [(29, [.derivative 3]), (21, [.extra]), (28, [.shear 0]), (13, [.derivative 2]), (9, [.derivative 3]), (1, [.extra]), (8, [])],
      [(30, [.shear 0]), (15, [.derivative 2]), (11, [.derivative 3]), (3, [.extra]), (10, [.derivative 3]), (2, [.derivative 1]), (0, [])],
      [(31, [.derivative 0, .derivative 3, .shear 0]), (7, [.extra]), (14, [.derivative 3]), (6, [.derivative 1]), (4, [])]],
    ![[(23, [.extra]), (30, [.derivative 3]), (22, [.derivative 1]), (20, [.shear 3]), (13, [.derivative 3]), (5, [.extra]), (12, [])],
      [(27, [.derivative 1]), (25, [.derivative 3]), (17, [.extra]), (24, [.shear 0]), (11, [.derivative 1]), (9, [.derivative 3]), (1, [.extra]), (8, [])],
      [(29, [.derivative 3]), (21, [.extra]), (28, [.shear 0]), (15, [.derivative 3]), (7, [.extra]), (14, [.derivative 3]), (6, [.derivative 1]), (4, [])],
      [(31, [.derivative 2, .derivative 3]), (19, [.extra]), (26, [.derivative 3]), (18, [.derivative 1]), (16, [.shear 0]), (3, [.extra]), (10, [.derivative 3]), (2, [.derivative 1]), (0, [])],
      [],
      []],
    ![[(23, [.extra]), (30, [.derivative 3]), (22, [.derivative 1]), (20, [.shear 2]), (13, [.derivative 3]), (5, [.extra]), (12, [])],
      [(27, [.derivative 1]), (25, [.derivative 3]), (17, [.extra]), (24, [.shear 0]), (11, [.derivative 1]), (9, [.derivative 3]), (1, [.extra]), (8, [])],
      [(29, [.derivative 3]), (21, [.extra]), (28, [.shear 0]), (15, [.derivative 3]), (7, [.extra]), (14, [.derivative 3]), (6, [.derivative 1]), (4, [])],
      [(31, [.derivative 2, .derivative 3]), (19, [.extra]), (26, [.derivative 3]), (18, [.derivative 1]), (16, [.shear 0]), (3, [.extra]), (10, [.derivative 3]), (2, [.derivative 1]), (0, [])],
      [],
      []],
    ![[(23, [.extra]), (30, [.derivative 3]), (22, [.derivative 1]), (20, [.shear 2]), (13, [.derivative 3]), (5, [.extra]), (12, [])],
      [(27, [.derivative 1]), (25, [.derivative 3]), (17, [.extra]), (24, [.shear 0]), (11, [.derivative 1]), (9, [.derivative 3]), (1, [.extra]), (8, [])],
      [(29, [.derivative 3]), (21, [.extra]), (28, [.shear 0]), (15, [.derivative 3]), (7, [.extra]), (14, [.derivative 3]), (6, [.derivative 1]), (4, [])],
      [(31, [.derivative 2, .derivative 3]), (19, [.extra]), (26, [.derivative 3]), (18, [.derivative 1]), (16, [.shear 0]), (3, [.extra]), (10, [.derivative 3]), (2, [.derivative 1]), (0, [])],
      [],
      []],
    ![[(23, [.extra]), (30, [.derivative 3]), (22, [.shear 2]), (15, [.derivative 2]), (11, [.derivative 3]), (3, [.extra]), (10, [.derivative 3]), (2, [.derivative 1]), (0, [])],
      [(27, [.derivative 1]), (25, [.derivative 3]), (17, [.extra]), (24, [.shear 0]), (13, [.derivative 2]), (9, [.derivative 3]), (1, [.extra]), (8, [])],
      [(29, [.derivative 3]), (21, [.extra]), (28, [.derivative 3]), (20, [.derivative 2]), (16, [.shear 0]), (5, [.extra]), (12, [])],
      [(31, [.derivative 2, .derivative 3]), (19, [.extra]), (26, [.derivative 3]), (18, [.shear 0]), (7, [.extra]), (14, [.derivative 3]), (6, [.derivative 1]), (4, [])],
      [],
      []],
    ![[(23, [.extra]), (30, [.derivative 3]), (22, [.shear 1]), (15, [.derivative 3]), (7, [.extra]), (14, [.derivative 3]), (6, [.derivative 1]), (4, [])],
      [(27, [.derivative 1]), (25, [.derivative 3]), (17, [.extra]), (24, [.derivative 3]), (16, [.shear 1]), (9, [.derivative 3]), (1, [.extra]), (8, [])],
      [(29, [.derivative 3]), (21, [.extra]), (28, [.derivative 3]), (20, [.shear 1]), (13, [.derivative 3]), (5, [.extra]), (12, [])],
      [(31, [.derivative 2, .derivative 3]), (19, [.extra]), (26, [.derivative 3]), (18, [.shear 1]), (11, [.derivative 3]), (3, [.extra]), (10, [.derivative 3]), (2, [.derivative 1]), (0, [])],
      [],
      []]]

private def chainLabels (c : Fin 6) (j : Fin 6) : List (Fin 32) :=
  (chainRows c j).map Prod.fst

private def checked (c : Fin 6) : List (Fin 32 × List (Op 4)) → Bool
  | [] | [_] => true
  | a :: b :: rest => decide (runSteps (step (labels c)) a.2 a.1 = some b.1) && checked c (b :: rest)

set_option maxRecDepth 10000 in
private theorem p554_certificate_checked : ∀ c : Fin 6,
    (∀ j : Fin 6, checked c (chainRows c j) = true) ∧
    (∀ a : Fin 32, ∃ j : Fin 6, a ∈ chainLabels c j) := by
  decide +kernel

private theorem extended_triple_coverage : ∀ (p : Fin 36) (d : Fin 16),
    (∀ k : Fin 3, d ≠ AlgebraicNormalForm.unrelatedTriple p k ∧
      ¬HeadRaises d (AlgebraicNormalForm.unrelatedTriple p k) ∧
      ¬HeadRaises (AlgebraicNormalForm.unrelatedTriple p k) d) →
    ∃ c : Fin 6, ∀ k : Fin 4, labels c k = d ∨
      ∃ j : Fin 3, labels c k = AlgebraicNormalForm.unrelatedTriple p j := by
  decide +kernel

theorem antichain_contains_labels (s : Finset (Fin 16))
    (hs : IsAntichain HeadRaises (s : Set (Fin 16))) (hcard : 4 ≤ s.card) :
    ∃ c : Fin 6, ∀ k : Fin 4, labels c k ∈ s := by
  obtain ⟨p,hp⟩ := exists_unrelatedTriple_mem (Y := s) (by omega) hs
  let chosen := AlgebraicNormalForm.unrelatedTriple p
  let t := Finset.univ.image chosen
  have ht : t.card ≤ 3 := by
    have h : t.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
    simpa only [Finset.card_univ,Fintype.card_fin] using h
  have hsub : ¬s ⊆ t := by
    intro h
    have hc := Finset.card_le_card h
    omega
  obtain ⟨d,hd,hdt⟩ := Finset.not_subset.mp hsub
  have hne (j : Fin 3) : d ≠ chosen j := fun he =>
    hdt (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he.symm⟩)
  obtain ⟨c,hc⟩ := extended_triple_coverage p d (fun j =>
    ⟨hne j,hs hd (hp j) (hne j),hs (hp j) hd (hne j).symm⟩)
  refine ⟨c,fun k => ?_⟩
  rcases hc k with he | ⟨j,he⟩
  · exact he.symm ▸ hd
  · exact he.symm ▸ hp j

private def Reach (c : Fin 6) (a b : Fin 32) : Prop :=
  ∃ ops : List (Op 4), runSteps (step (labels c)) ops a = some b

private theorem reach_trans (c : Fin 6) {a b d : Fin 32} (hab : Reach c a b) (hbd : Reach c b d) :
    Reach c a d := by
  obtain ⟨p,hp⟩ := hab
  obtain ⟨q,hq⟩ := hbd
  exact ⟨p ++ q,by rw [runSteps_append,hp,Option.bind_some,hq]⟩

private theorem pairwise_of_checked (c : Fin 6) (l : List (Fin 32 × List (Op 4)))
    (h : checked c l = true) : (l.map Prod.fst).Pairwise (Reach c) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest =>
      have hc : (decide (runSteps (step (labels c)) a.2 a.1 = some b.1) && checked c (b :: rest)) = true := h
      obtain ⟨hstep,hrest⟩ := Bool.and_eq_true_iff.mp hc
      have hab : Reach c a.1 b.1 := ⟨a.2,of_decide_eq_true hstep⟩
      have htail := ih hrest
      change (a.1 :: (b :: rest).map Prod.fst).Pairwise (Reach c)
      apply List.pairwise_cons.mpr
      refine ⟨?_,htail⟩
      intro d hd
      change d ∈ b.1 :: rest.map Prod.fst at hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hab
      · exact reach_trans c hab ((List.pairwise_cons.mp htail).1 _ hd)

noncomputable def colour (c : Fin 6) (a : Fin 32) : Fin 6 :=
  ((p554_certificate_checked c).2 a).choose

noncomputable def rank (c : Fin 6) (a : Fin 32) : ℕ :=
  (chainLabels c (colour c a)).idxOf a

private theorem colour_mem (c : Fin 6) (a : Fin 32) : a ∈ chainLabels c (colour c a) :=
  ((p554_certificate_checked c).2 a).choose_spec

theorem exists_pair_path_of_same_colour_rank_le (c : Fin 6) (a b : Fin 32)
    (hcolour : colour c a = colour c b) (hrank : rank c a ≤ rank c b) :
    ∃ ops : List (Op 4), runSteps (step (labels c)) ops a = some b := by
  let l := chainLabels c (colour c a)
  have ha : a ∈ l := colour_mem c a
  have hb : b ∈ l := by
    change b ∈ chainLabels c (colour c a)
    rw [hcolour]
    exact colour_mem c b
  have hia : l.idxOf a < l.length := List.idxOf_lt_length_of_mem ha
  have hib : l.idxOf b < l.length := List.idxOf_lt_length_of_mem hb
  have hgetA : l[l.idxOf a] = a := List.getElem_idxOf hia
  have hgetB : l[l.idxOf b] = b := List.getElem_idxOf hib
  have hle : l.idxOf a ≤ l.idxOf b := by
    simpa only [rank,l,hcolour] using hrank
  rcases lt_or_eq_of_le hle with hlt | he
  · have hp : l.Pairwise (Reach c) :=
      pairwise_of_checked c _ ((p554_certificate_checked c).1 (colour c a))
    have h := (List.pairwise_iff_getElem.mp hp) _ _ hia hib hlt
    rwa [hgetA,hgetB] at h
  · have hab : a = b := hgetA.symm.trans (by simpa only [he] using hgetB)
    subst b
    exact ⟨[],rfl⟩

end Erdos1162.BinaryHeadFourChainCertificate
end M554

noncomputable section M559
namespace Erdos1162.BinaryPermutationGeneration

open BinaryQuadraticRigidity (attainableLabels mem_attainableLabels)

def maximalRelLabels (rel : Fin 16 → Fin 16 → Prop) [DecidableRel rel]
    (s : Finset (Fin 16)) : Finset (Fin 16) :=
  s.filter fun a => ∀ b ∈ s, rel b a → b = a

theorem maximalRelLabels_antichain (rel : Fin 16 → Fin 16 → Prop) [DecidableRel rel]
    (s : Finset (Fin 16)) : IsAntichain rel (maximalRelLabels rel s : Set (Fin 16)) := by
  intro a ha b hb hne hab
  exact hne ((Finset.mem_filter.mp hb).2 a (Finset.mem_filter.mp ha).1 hab)

theorem exists_maximalRelLabel (rel : Fin 16 → Fin 16 → Prop) [DecidableRel rel]
    (weight : Fin 16 → ℕ)
    (hrefl : ∀ a, rel a a)
    (htrans : ∀ ⦃a b c⦄, rel a b → rel b c → rel a c)
    (hstrict : ∀ a b, rel a b → b ≠ a → weight b < weight a)
    (s : Finset (Fin 16)) {a : Fin 16} (ha : a ∈ s) :
    ∃ b ∈ maximalRelLabels rel s, rel b a := by
  let t := s.filter fun b => rel b a
  have ht : t.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hrefl a⟩⟩
  obtain ⟨b, hb⟩ := t.exists_maximalFor weight ht
  obtain ⟨hbs, hba⟩ := Finset.mem_filter.mp hb.1
  refine ⟨b, Finset.mem_filter.mpr ⟨hbs, ?_⟩, hba⟩
  intro c hc hcb
  by_contra hne
  have hct : c ∈ t := Finset.mem_filter.mpr ⟨hc, htrans hcb hba⟩
  have hlt := hstrict c b hcb (Ne.symm hne)
  exact (not_lt_of_ge (hb.2 hct hlt.le)) hlt

theorem generated_of_maximal_leading_relation {G I : Type*} [Group G] [MulAction G I]
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M)
    (C : (I → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2)) (hC : Function.Injective C)
    (rel : Fin 16 → Fin 16 → Prop) [DecidableRel rel] (weight : Fin 16 → ℕ)
    (hrefl : ∀ a, rel a a)
    (htrans : ∀ ⦃a b c⦄, rel a b → rel b c → rel a c)
    (hstrict : ∀ a b, rel a b → b ≠ a → weight b < weight a)
    (hstep : ∀ v ∈ M, ∀ a b : Fin 16, rel a b → IsLeadingCoordinate C v a →
      ∃ w ∈ translateSpan G v, IsLeadingCoordinate C w b) :
    Generated G M (maximalRelLabels rel (attainableLabels C M)).card := by
  classical
  let s := attainableLabels C M
  let maxima := maximalRelLabels rel s
  let e : Fin maxima.card ≃ ↥maxima := maxima.equivFin.symm
  have hseed (j : Fin maxima.card) : ∃ v : M, IsLeadingCoordinate C v.val (e j).val :=
    (mem_attainableLabels C M (e j).val).mp (Finset.mem_filter.mp (e j).property).1
  let seed (j : Fin maxima.card) := (hseed j).choose
  apply generated_of_leading_seeds G M hM C hC seed
  intro v hv a ha
  have has : a ∈ s := (mem_attainableLabels C M a).mpr ⟨⟨v, hv⟩, ha⟩
  obtain ⟨b, hb, hba⟩ := exists_maximalRelLabel rel weight hrefl htrans hstrict s has
  obtain ⟨j, hj⟩ := e.surjective ⟨b, hb⟩
  have hjlead : IsLeadingCoordinate C (seed j).val (e j).val := (hseed j).choose_spec
  rw [hj] at hjlead
  exact ⟨j, hstep (seed j).val (seed j).property b a hba hjlead⟩

end Erdos1162.BinaryPermutationGeneration

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration
open BinaryQuadraticRigidity (attainableLabels)

theorem normalGen_le_card_maximal_leading_relation {X I : Type} [Fact (Nat.Prime 2)]
    {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)
    (K : Subgroup U) [K.Normal] (hK : K ≤ F.blockKernel)
    (C : (I → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2)) (hC : Function.Injective C)
    (rel : Fin 16 → Fin 16 → Prop) [DecidableRel rel] (weight : Fin 16 → ℕ)
    (hrefl : ∀ a, rel a a)
    (htrans : ∀ ⦃a b c⦄, rel a b → rel b c → rel a c)
    (hstrict : ∀ a b, rel a b → b ≠ a → weight b < weight a)
    (hstep : let : MulAction U I := MulAction.compHom I F.blockPerm
      ∀ v ∈ F.normalSpace K hK, ∀ a b : Fin 16, rel a b → IsLeadingCoordinate C v a →
        ∃ w ∈ translateSpan U v, IsLeadingCoordinate C w b) :
    normalGenerationNumber K ≤ (maximalRelLabels rel (attainableLabels C (F.normalSpace K hK))).card := by
  let : MulAction U I := MulAction.compHom I F.blockPerm
  apply F.normalGen_le_of_binary_generated K hK
  exact generated_of_maximal_leading_relation _ (F.binary_normalSpace_stable K hK)
    C hC rel weight hrefl htrans hstrict hstep

end Erdos1162.CyclicBlockCoordinates
end M559

section M572
open Equiv MulAction
open scoped BigOperators

namespace Erdos1162

def OddSubdirectCountBound : Prop :=
  ∀ {t : ℕ} (X : Fin t → Type) [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (U : ∀ i, Subgroup (Perm (X i))) [∀ i, IsPretransitive (U i) (X i)]
    [∀ i, Group.IsNilpotent (U i)],
    (∀ i, ¬ 2 ∣ Nat.card (U i)) →
    ∀ (B : ℝ) (K : ℕ), (∀ i, Real.logb 2 (Nat.card (U i)) ≤ B) →
    (∀ i, Nat.card (U i) ≤ K) →
      (Nat.card (OddSubdirectFamily (fun i => U i)) : ℝ) ≤
        (t.factorial * (t+1)^((2^K)*t) : ℕ) *
          (2:ℝ)^((Real.logb 2 3/27)*(∑ i : Fin t, (Nat.card (X i) : ℝ))^2+(t:ℝ)*B^2)

namespace BoundedOddNilpotentCount

open BoundedOrbitWords

private abbrev OddLetter (Y : Type) (U : Subgroup (Perm Y)) :=
  Group.IsNilpotent U ∧ ¬ 2 ∣ Nat.card U

private abbrev Skeleton (C b : ℕ) := Word OddLetter C b

private abbrev p572_Target (C b : ℕ) :=
  Σ q : Skeleton C b, OddSubdirectFamily (fun i => ↥(q.2.val i))

private theorem oddLetter_actual {C b : ℕ} (G : BoundedOddNilpotentFamily C b)
    (i : Fin (Nat.card (orbitRel.Quotient G.val (Fin b)))) :
    OddLetter (Fiber (actualMap G.val) i) (restrict G.val i).range := by
  let : Group.IsNilpotent G.val := G.property.1
  let p := restrict G.val i
  exact ⟨Group.nilpotent_of_surjective p.rangeRestrict p.rangeRestrict_surjective,
    fun hd => G.property.2.1 (hd.trans (Subgroup.card_range_dvd p))⟩

private noncomputable def actualSkeleton {C b : ℕ} (G : BoundedOddNilpotentFamily C b) :
    Skeleton C b := actualWord G.val G.property.2.2 (oddLetter_actual G)

private noncomputable def p572_actualTarget {C b : ℕ} (G : BoundedOddNilpotentFamily C b) :
    p572_Target C b := by
  let : Group.IsNilpotent G.val := G.property.1
  let e := MonoidHom.ofInjective (actualProduct_injective G.val)
  have hnil : Group.IsNilpotent (actualProduct G.val).range := Group.nilpotent_of_mulEquiv e
  exact ⟨actualSkeleton G, ⟨(actualProduct G.val).range, actualProduct_range_subdirect G.val, hnil⟩⟩

private noncomputable def p572_recover {C b : ℕ} (s : p572_Target C b) : Subgroup (Perm (Fin b)) :=
  s.2.val.map (realize s.1)

private theorem p572_card_le_target (C b : ℕ) : Nat.card (BoundedOddNilpotentFamily C b) ≤
    Nat.card (p572_Target C b) := by
  apply Nat.card_le_card_of_injective p572_actualTarget
  intro G H he
  have hg : p572_recover (p572_actualTarget G) = G.val :=
    recover_actual G.val G.property.2.2 (oddLetter_actual G)
  have hh : p572_recover (p572_actualTarget H) = H.val :=
    recover_actual H.val H.property.2.2 (oddLetter_actual H)
  exact Subtype.ext (hg.symm.trans ((congrArg p572_recover he).trans hh))

private theorem oddCoefficient_le : Real.logb 2 3/27 ≤ (1/16 : ℝ) := by
  have h := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2)
    (by positivity : (0:ℝ) < 3^16) (by norm_num : (3:ℝ)^16 < 2^27)
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith

private theorem fixedSkeleton_card_le (h : OddSubdirectCountBound) {C b : ℕ} (q : Skeleton C b) :
    (Nat.card (OddSubdirectFamily (fun i => ↥(q.2.val i))) : ℝ) ≤
      ((b+1)^((2^C.factorial+1)*b) : ℕ)*
        (2:ℝ)^((b:ℝ)^2/16+(b:ℝ)*(C.factorial:ℝ)^2) := by
  let t := q.1.val.1.val
  let Y : Fin t → Type := Fiber q.1.val
  let U : ∀ i, Subgroup (Perm (Y i)) := q.2.val
  let K := C.factorial
  let (i : Fin t) : Nonempty (Y i) := (q.1.property i).1
  let (i : Fin t) : IsPretransitive (U i) (Y i) := (q.2.property i).1
  let (i : Fin t) : Group.IsNilpotent (U i) := (q.2.property i).2.1
  have hodd (i : Fin t) : ¬ 2 ∣ Nat.card (U i) := (q.2.property i).2.2
  have hK (i : Fin t) : Nat.card (U i) ≤ K := by
    calc
      _ ≤ Nat.card (Perm (Y i)) := (U i).card_le_card_group
      _ = (Nat.card (Y i)).factorial := Nat.card_perm
      _ ≤ K := Nat.factorial_le (q.1.property i).2.le
  have hB (i : Fin t) : Real.logb 2 (Nat.card (U i)) ≤ (K:ℝ) := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
      (by exact_mod_cast (Nat.card_pos (α := ↥(U i))))).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast (hK i).trans (Nat.lt_two_pow_self (n := K)).le
  have hsum : (∑ i : Fin t, (Nat.card (Y i) : ℝ)) = b := by
    have hn : (∑ i : Fin t, Nat.card (Y i)) = b := sum_card_fibre q.1
    exact_mod_cast hn
  have htb : t ≤ b := Nat.le_of_lt_succ q.1.val.1.isLt
  have hh := h Y U hodd (K:ℝ) K hB hK
  rw [hsum] at hh
  have hpoly : t.factorial*(t+1)^((2^K)*t) ≤ (b+1)^((2^K+1)*b) := by
    have hf : t.factorial ≤ (b+1)^b :=
      (Nat.factorial_le htb).trans ((Nat.factorial_le_pow b).trans (Nat.pow_le_pow_left (by omega) _))
    have hp : (t+1)^((2^K)*t) ≤ (b+1)^((2^K)*b) :=
      (Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ htb))
    exact (Nat.mul_le_mul hf hp).trans_eq (by rw [← pow_add,Nat.add_mul,one_mul,Nat.add_comm b (2^K*b)])
  apply hh.trans
  apply mul_le_mul (by exact_mod_cast hpoly) _ (by positivity) (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_right oddCoefficient_le (sq_nonneg (b:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right (show (t:ℝ) ≤ b by exact_mod_cast htb) (sq_nonneg (K:ℝ))
  change Real.logb 2 3/27*(b:ℝ)^2+(t:ℝ)*(K:ℝ)^2 ≤ (b:ℝ)^2/16+(b:ℝ)*(K:ℝ)^2
  linarith only [h₁,h₂]

private theorem target_card_le (h : OddSubdirectCountBound) (C b : ℕ) :
    (Nat.card (p572_Target C b) : ℝ) ≤
      ((b+1)^((2^C.factorial+3)*b) : ℕ)*((2^C.factorial)^b : ℕ)*
        (2:ℝ)^((b:ℝ)^2/16+(b:ℝ)*(C.factorial:ℝ)^2) := by
  classical
  let : Fintype (Skeleton C b) := Fintype.ofFinite _
  let P := ((b+1)^((2^C.factorial+1)*b) : ℕ) *
    (2:ℝ)^((b:ℝ)^2/16+(b:ℝ)*(C.factorial:ℝ)^2)
  rw [Nat.card_sigma,Nat.cast_sum]
  calc
    _ ≤ ∑ _q : Skeleton C b, P := Finset.sum_le_sum (fun q _ => fixedSkeleton_card_le h q)
    _ = (Nat.card (Skeleton C b):ℝ)*P := by simp [Nat.card_eq_fintype_card]
    _ ≤ (((b+1)^(2*b)*(2^C.factorial)^b : ℕ):ℝ)*P :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast word_card_le OddLetter C b) (by positivity)
    _ = (((b+1)^(2*b)*(b+1)^((2^C.factorial+1)*b) : ℕ):ℝ)*
        ((2^C.factorial)^b : ℕ)*(2:ℝ)^((b:ℝ)^2/16+(b:ℝ)*(C.factorial:ℝ)^2) := by
      dsimp only [P]
      push_cast
      ring
    _ = _ := by
      have he : 2*b+(2^C.factorial+1)*b = (2^C.factorial+3)*b := by ring
      rw [← pow_add,he]

theorem card_le (h : OddSubdirectCountBound) (C b : ℕ) :
    (Nat.card (BoundedOddNilpotentFamily C b):ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16+((2^C.factorial+3+C.factorial+C.factorial^2 : ℕ):ℝ)*
        b*Real.logb 2 ((b:ℝ)+2)) := by
  let K := C.factorial
  let L := Real.logb 2 ((b:ℝ)+2)
  let m := (2^K+3)*b
  have hL : 1 ≤ L := by
    dsimp [L]
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) (by positivity),Real.rpow_one]
    linarith [Nat.cast_nonneg (α := ℝ) b]
  have hm : (((b+1)^m : ℕ):ℝ) ≤ (2:ℝ)^((m:ℝ)*L) := by
    rw [mul_comm (m:ℝ),Real.rpow_mul (by norm_num),Real.rpow_natCast]
    rw [show (2:ℝ)^L = (b:ℝ)+2 from
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    exact_mod_cast Nat.pow_le_pow_left (show b+1 ≤ b+2 by omega) m
  have hbase : (((2^K)^b : ℕ):ℝ) = (2:ℝ)^((K:ℝ)*b) := by
    rw [← pow_mul,← Nat.cast_mul,Real.rpow_natCast]
    norm_cast
  apply (show (Nat.card (BoundedOddNilpotentFamily C b):ℝ) ≤ Nat.card (p572_Target C b)
    by exact_mod_cast p572_card_le_target C b).trans
  apply (target_card_le h C b).trans
  rw [hbase]
  have hcost : (m:ℝ)*L+(K:ℝ)*b+((b:ℝ)^2/16+(b:ℝ)*(K:ℝ)^2) ≤
      (b:ℝ)^2/16+((2^K+3+K+K^2 : ℕ):ℝ)*b*L := by
    have hscale := mul_le_mul_of_nonneg_left hL
      (show 0 ≤ ((K:ℝ)+(K:ℝ)^2)*(b:ℝ) by positivity)
    dsimp [m]
    push_cast
    nlinarith only [hscale]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity))
      (by positivity)).trans
  rw [← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hcost

end BoundedOddNilpotentCount
end Erdos1162
end M572

section M582
namespace Erdos1162.BoundedOrbitCount

theorem nilpotentGeneration_of_section_generation (C D : ℕ)
    (h : ∀ (b : ℕ) (G : Subgroup (Equiv.Perm (Fin b))), Group.IsSolvable G →
      HasOrbitCutoff C G → HasChiefSectionsBoundedBy G C.factorial →
      ∀ M : ℕ, HasAbelianSectionsWithAtMostPrimeFactors G M →
      ∃ (K : Subgroup G) (S : Finset G), Group.IsNilpotent K ∧
        S.card ≤ D * M.sqrt ∧ Subgroup.closure ((S : Set G) ∪ K) = ⊤) :
    NilpotentGeneration C (D * (2*C.factorial)) := by
  intro b G hs hC
  obtain ⟨K,S,hK,hS,hgen⟩ := h b G hs hC (hasChiefSectionsBoundedBy_of_hasOrbitCutoff hC) _
    (hasAbelianSectionsWithAtMostPrimeFactors_of_hasOrbitCutoff hC)
  refine ⟨K,S,hK,hS.trans ?_,hgen⟩
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left D (sqrt_factorial_mul_le C b)

end Erdos1162.BoundedOrbitCount
end M582

section M595
open scoped ArithmeticFunction.Omega

namespace Erdos1162

variable {G : Type*} [Group G] [Finite G]

theorem exists_generators_over_normal_of_index_le_pow (C : Subgroup G) [C.Normal] {d a : ℕ}
    (hC : C.index ≤ d ^ a) :
    ∃ T : Finset G, T.card ≤ d * a ∧ Subgroup.closure ((T : Set G) ∪ C) = ⊤ := by
  classical
  have horder : Nat.card (G ⧸ C) ≤ 2 ^ (d * a) := by
    rw [← Subgroup.index_eq_card, pow_mul]
    exact hC.trans (Nat.pow_le_pow_left d.lt_two_pow_self.le _)
  have hrank : Group.rank (G ⧸ C) ≤ d * a :=
    (rank_le_natLog_card _).trans ((Nat.log_mono_right horder).trans_eq
      (Nat.log_pow (by decide : 1 < 2) _))
  obtain ⟨S, hS, hgen⟩ := Group.rank_spec (G ⧸ C)
  choose lift hlift using QuotientGroup.mk'_surjective C
  let T := S.image lift
  refine ⟨T, Finset.card_image_le.trans (hS.trans_le hrank), ?_⟩
  have himage : QuotientGroup.mk' C '' (T : Set G) = S := by
    rw [Finset.coe_image, Set.image_image]
    exact (Set.image_congr (fun x _ => hlift x)).trans (Set.image_id _)
  have hmap : (Subgroup.closure (T : Set G)).map (QuotientGroup.mk' C) = ⊤ := by
    rw [MonoidHom.map_closure, himage, hgen]
  rw [Subgroup.closure_union, Subgroup.closure_eq, sup_comm, ← QuotientGroup.comap_map_mk',
    hmap, Subgroup.comap_top]

theorem exists_normal_sup_normalClosure_of_isSemisimpleModule (N : Subgroup G) [N.Normal]
    [IsMulCommutative N] [IsSemisimpleModule (MonoidAlgebra ℤ G) (ConjugationModule N)]
    {b m : ℕ} (hb : HasChiefSectionsBoundedBy G b)
    (hm : HasAbelianSectionsWithAtMostPrimeFactors G m) :
    ∃ (A D : Subgroup G) (T : Finset G), A.Normal ∧ D.Normal ∧ A ⊔ D = N ∧
      (∃ w : Fin m.sqrt → G, Subgroup.normalClosure (Set.range w) = A) ∧
      (Subgroup.centralizer (D : Set G)).Normal ∧ N ≤ Subgroup.centralizer (D : Set G) ∧
      T.card ≤ b.factorial * m.sqrt ∧
      Subgroup.closure ((T : Set G) ∪ Subgroup.centralizer (D : Set G)) = ⊤ := by
  let R := MonoidAlgebra ℤ G
  let M := ConjugationModule N
  let A := ConjugationModule.toSubgroup (smallMultiplicityPart R M m.sqrt)
  let D := ConjugationModule.toSubgroup (largeMultiplicityPart R M m.sqrt)
  obtain ⟨κ⟩ := nonempty_isotypicConstituents R M

  obtain ⟨v, hv⟩ := exists_span_range_eq_smallMultiplicityPart R M m.sqrt
  let w : Fin m.sqrt → G := fun i => (ConjugationModule.of.symm (v i) : N)
  have hw : Subgroup.normalClosure (Set.range w) = A := by
    apply le_antisymm
    · apply Subgroup.normalClosure_le_normal
      rintro _ ⟨i, rfl⟩
      refine (ConjugationModule.coe_mem_toSubgroup _).mpr ?_
      rw [Equiv.apply_symm_apply, ← hv]
      exact Submodule.subset_span ⟨i, rfl⟩
    · apply ConjugationModule.toSubgroup_le_iff.mpr
      rw [← hv, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ConjugationModule.mem_toSubmodule.mpr (Subgroup.subset_normalClosure ⟨i, rfl⟩)

  have hC : (κ.largeMultiplicityAction m.sqrt).ker = Subgroup.centralizer (D : Set G) := by
    ext g
    rw [κ.mem_ker_largeMultiplicityAction_iff, Subgroup.mem_centralizer_iff]
    constructor
    · intro hg d hd
      obtain ⟨hdN, hdD⟩ := (ConjugationModule.mem_toSubgroup _).mp hd
      have h := congrArg (fun x : M => (ConjugationModule.of.symm x : N).val)
        (hg (ConjugationModule.of ⟨d, hdN⟩) hdD)
      rw [ConjugationModule.coe_of_symm_smul, Equiv.symm_apply_apply] at h
      exact eq_mul_inv_iff_mul_eq.mp h.symm
    · intro hg x hx
      let d : N := ConjugationModule.of.symm x
      have hd : (d : G) ∈ D := (ConjugationModule.coe_mem_toSubgroup _).mpr (by simpa [d] using hx)
      apply ConjugationModule.of.symm.injective
      apply Subtype.ext
      rw [ConjugationModule.coe_of_symm_smul]
      change g * (d : G) * g⁻¹ = d
      rw [← hg d hd, mul_inv_cancel_right]
  have hcard : Ω (Nat.card M) ≤ m := by
    rw [ConjugationModule.card]
    exact hm.cardFactors_card_le (ι := N.subtype) N.subtype_injective
      (π := MonoidHom.id N) Function.surjective_id
  have hindex : (κ.largeMultiplicityAction m.sqrt).ker.index ≤ b.factorial ^ m.sqrt := by
    refine (κ.index_ker_largeMultiplicityAction_le _ fun c _ => ?_).trans
      (Nat.pow_le_pow_right (Nat.factorial_pos _)
        (ncard_largeMultiplicityComponents_le_sqrt R M hcard))
    rw [← ConjugationModule.card_toSubgroup]
    exact hb.card_le_of_finite
      ((ConjugationModule.isSimpleModule_iff_isMinimalNormal _).mp (κ.isSimpleModule_constituent c))
  obtain ⟨T, hTcard, hT⟩ := exists_generators_over_normal_of_index_le_pow _ hindex
  refine ⟨A, D, T, inferInstance, inferInstance, ?_, ⟨w, hw⟩, ?_, ?_, hTcard, ?_⟩
  · change ConjugationModule.toSubgroup (smallMultiplicityPart R M m.sqrt) ⊔
      ConjugationModule.toSubgroup (largeMultiplicityPart R M m.sqrt) = N
    rw [← ConjugationModule.toSubgroup_sup, smallMultiplicityPart_sup_largeMultiplicityPart,
      ConjugationModule.toSubgroup_top]
  · rw [← hC]
    infer_instance
  · intro g hg
    refine Subgroup.mem_centralizer_iff.mpr fun d hd => ?_
    exact congrArg Subtype.val ((isMulCommutative_iff (M := N)).mp inferInstance
      ⟨d, ConjugationModule.toSubgroup_le _ hd⟩ ⟨g, hg⟩)
  · rwa [← hC]

theorem isGeneratedOverNilpotent_of_hasSocleLengthAtMost (L B M : ℕ) (G : Type*) [Group G]
    [Finite G] [Group.IsSolvable G] (hL : HasSocleLengthAtMost G L)
    (hB : HasChiefSectionsBoundedBy G B) (hM : HasAbelianSectionsWithAtMostPrimeFactors G M) :
    IsGeneratedOverNilpotent G (L * (B.factorial + 1) * M.sqrt) := by
  induction L generalizing G with
  | zero =>
    have : Subsingleton G := hasSocleLengthAtMost_zero_iff.mp hL
    refine ⟨⊤, ∅, inferInstance, by simp, ?_⟩
    rw [Finset.coe_empty, Set.empty_union, Subgroup.closure_eq]
  | succ L ih =>
    obtain ⟨A, D, T, hA, _, hAD, ⟨w, hw⟩, hC, _, hTcard, hT⟩ :=
      exists_normal_sup_normalClosure_of_isSemisimpleModule (socle G) hB hM
    let C := Subgroup.centralizer (D : Set G)
    let q := QuotientGroup.mk' (socle G)
    let f := q.comp C.subtype
    have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
    have : f.range.Normal := by
      rw [MonoidHom.range_comp, Subgroup.range_subtype]
      exact Subgroup.Normal.map hC _ hq
    have hLQ := (hasSocleLengthAtMost_succ_iff.mp hL).subgroup f.range
    have hBQ := (hB.of_surjective q hq).of_injective f.range.subtype f.range.subtype_injective
    have hMQ := (hM.of_surjective hq).of_injective f.range.subtype_injective
    have hker : f.rangeRestrict.ker = (socle G).subgroupOf C := by
      rw [MonoidHom.ker_rangeRestrict]
      ext x
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      exact QuotientGroup.eq_one_iff (x : G)
    obtain ⟨K, S, hK, hS, hgen⟩ := isGeneratedOverNilpotent_of_centralizer hAD.symm le_rfl
      f.rangeRestrict f.rangeRestrict_surjective hker (ih f.range hLQ hBQ hMQ) T hT w hw
    refine ⟨K, S, hK, hS.trans ?_, hgen⟩
    calc
      L * (B.factorial + 1) * M.sqrt + T.card + M.sqrt
          ≤ L * (B.factorial + 1) * M.sqrt + B.factorial * M.sqrt + M.sqrt :=
        Nat.add_le_add_right (Nat.add_le_add_left hTcard _) _
      _ = (L + 1) * (B.factorial + 1) * M.sqrt := by
        rw [Nat.succ_mul, Nat.add_mul, Nat.add_mul, one_mul, ← Nat.add_assoc]

end Erdos1162
end M595

noncomputable section M604
namespace Erdos1162.ParallelChiefTower
open ParallelCoreQuotient ChiefSeries
open scoped BigOperators

section Transition

variable {A I : Type} [Group A] {F : I → Type} [∀ i, Group (F i)]
  (f : ∀ i, A →* F i) (L U : ∀ i, Subgroup (F i))
  [∀ i, (L i).Normal] [∀ i, (U i).Normal] (hLU : ∀ i, L i ≤ U i)

def localTransition (i : I) : (F i ⧸ L i) →* (F i ⧸ U i) :=
  QuotientGroup.map (L i) (U i) (MonoidHom.id _) (by simpa only [Subgroup.comap_id] using hLU i)

theorem localTransition_ker (i : I) :
    (localTransition L U hLU i).ker = (U i).map (QuotientGroup.mk' (L i)) := by
  unfold localTransition
  rw [QuotientGroup.ker_map,Subgroup.comap_id]

def transition : QuotientImage f L →* QuotientImage f U :=
  (MonoidHom.pi fun i => (localTransition L U hLU i).comp (quotientCoordinate f L i)).codRestrict
    (QuotientImage f U) (fun x => by
      obtain ⟨a,ha⟩ := x.property
      refine ⟨a,?_⟩
      funext i
      change QuotientGroup.mk' (U i) (f i a) = localTransition L U hLU i (x.val i)
      rw [← congrFun ha i]
      rfl)

theorem transition_surjective : Function.Surjective (transition f L U hLU) := by
  intro y
  obtain ⟨a,ha⟩ := y.property
  exact ⟨quotientProjection f L a,Subtype.ext ha⟩

theorem mem_transition_ker (x : QuotientImage f L) :
    x ∈ (transition f L U hLU).ker ↔
      ∀ i, quotientCoordinate f L i x ∈ (U i).map (QuotientGroup.mk' (L i)) := by
  constructor
  · intro hx i
    rw [← localTransition_ker L U hLU i]
    apply MonoidHom.mem_ker.mpr
    exact congrFun (congrArg Subtype.val (MonoidHom.mem_ker.mp hx)) i
  · intro hx
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    funext i
    have hi := hx i
    rw [← localTransition_ker L U hLU i] at hi
    exact MonoidHom.mem_ker.mp hi

theorem transition_ker_eq :
    (transition f L U hLU).ker =
      (quotientProjection (quotientCoordinate f L) (fun i => (U i).map (QuotientGroup.mk' (L i)))).ker := by
  ext x
  rw [mem_transition_ker,mem_quotientProjection_ker]

end Transition

section Tower

variable {A I : Type} [Group A] {F : I → Type} [∀ i, Group (F i)]
  (f : ∀ i, A →* F i) (D : ∀ i, ChiefSeries (F i))

abbrev FullImage (d : ℕ) := QuotientImage f (fun i => level (D i) d)

abbrev MiddleImage (d : ℕ) := QuotientImage f (fun i => splitLevel (D i) d)

def abelianTransition (d : ℕ) : FullImage f D d →* MiddleImage f D d :=
  transition f _ _ (fun i => level_le_splitLevel (D i) d)

def semisimpleTransition (d : ℕ) : MiddleImage f D d →* FullImage f D (d+1) :=
  transition f _ _ (fun i => splitLevel_le_level_succ (D i) d)

theorem abelianTransition_surjective (d : ℕ) : Function.Surjective (abelianTransition f D d) :=
  transition_surjective f _ _ _

theorem semisimpleTransition_surjective (d : ℕ) :
    Function.Surjective (semisimpleTransition f D d) :=
  transition_surjective f _ _ _

noncomputable def initialEquiv (hf : Function.Injective (fun a i => f i a)) :
    A ≃* FullImage f D 0 := by
  let N (i : I) := level (D i) 0
  let q := quotientProjection f N
  refine MulEquiv.ofBijective q ⟨?_,quotientProjection_surjective f N⟩
  apply (MonoidHom.ker_eq_bot_iff q).mp
  apply bot_unique
  intro a ha
  apply Subgroup.mem_bot.mpr
  apply hf
  funext i
  have hi := (mem_quotientProjection_ker f N a).mp ha i
  change f i a ∈ level (D i) 0 at hi
  rw [level_zero,Subgroup.mem_bot] at hi
  simpa only [map_one] using hi

theorem abelianTransition_kernel (d : ℕ) : IsMulCommutative (abelianTransition f D d).ker := by
  unfold abelianTransition
  rw [transition_ker_eq]
  exact kernel_commutative _ _ (quotientCoordinate_joint_injective f _) (fun i => isMulCommutative_map_splitLevel (D i) d)

private structure LocalCoordinates (G : Type) [Group G] where
  count : ℕ
  count_le : count ≤ Nat.card G
  factor : Fin count → Type
  [groupFactor : ∀ i, Group (factor i)]
  [finiteFactor : ∀ i, Finite (factor i)]
  [simpleFactor : ∀ i, IsSimpleGroup (factor i)]
  centerless : ∀ i, IsCenterless (factor i)
  proj : ∀ i, G →* factor i
  onto : ∀ i, Function.Surjective (proj i)
  separate : Function.Injective (fun g i => proj i g)

local instance {G : Type} [Group G] (c : LocalCoordinates G) (i : Fin c.count) : Group (c.factor i) := c.groupFactor i
local instance {G : Type} [Group G] (c : LocalCoordinates G) (i : Fin c.count) : Finite (c.factor i) := c.finiteFactor i
local instance {G : Type} [Group G] (c : LocalCoordinates G) (i : Fin c.count) : IsSimpleGroup (c.factor i) := c.simpleFactor i

private theorem coordinates_of_slot {Q : Type} [Group Q] [Finite Q] (N : Subgroup Q)
    (h : IsTrivialOrPowerOfSimple N) : Nonempty (LocalCoordinates N) := by
  classical
  rcases h with h | ⟨D⟩
  · subst N
    exact ⟨{
      count := 0, count_le := Nat.zero_le _, factor := fun _ => PUnit,
      simpleFactor := fun i => i.elim0, centerless := fun i => i.elim0,
      proj := fun i => i.elim0, onto := fun i => i.elim0,
      separate := fun _ _ _ => Subsingleton.elim _ _ }⟩
  · obtain ⟨D⟩ := D
    have hcount : D.n ≤ Nat.card N := by
      rw [Nat.card_congr D.equiv.toEquiv,Nat.card_fun,Nat.card_fin]
      exact (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left Finite.one_lt_card D.n)
    refine ⟨{
      count := D.n, count_le := hcount, factor := fun _ => D.T,
      centerless := fun _ => D.isCenterless,
      proj := fun i => (Pi.evalMonoidHom _ i).comp D.equiv.toMonoidHom,
      onto := fun i x => ⟨D.equiv.symm (fun _ => x),by simp⟩,
      separate := fun _ _ he => D.equiv.injective he }⟩

theorem semisimpleTransition_rank [Finite A] [Fintype I] [∀ i, Finite (F i)]
    (hf : ∀ i, Function.Surjective (f i)) (B : ℕ) (hB : ∀ i, Nat.card (F i) ≤ B) (d : ℕ) :
    Group.rank (semisimpleTransition f D d).ker ≤
      2*B*(Nat.log 2 (B+1)+2)*(Nat.log 2 (Nat.card I+2)+1) := by
  classical
  let L (i : I) := splitLevel (D i) d
  let U (i : I) := level (D i) (d+1)
  let N (i : I) := (U i).map (QuotientGroup.mk' (L i))
  let C (i : I) := (coordinates_of_slot (N i) (isTrivialOrPowerOfSimple_map_splitLevel (D i) d)).some
  have hN (i : I) : Nat.card (N i) ≤ B := (N i).card_le_card_group.trans
    ((Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (L i))).trans (hB i))
  unfold semisimpleTransition
  rw [congrArg (fun K : Subgroup _ => Group.rank K) (transition_ker_eq f _ _ _)]
  apply kernel_rank_of_simple_coordinates (quotientCoordinate f L) N
    (quotientCoordinate_surjective f L hf) (quotientCoordinate_joint_injective f L)
    (fun i => Fin (C i).count) (fun i => (C i).factor) (fun i => (C i).centerless)
    (fun i => (C i).proj) (fun i => (C i).onto) (fun i => (C i).separate)
  · intro i
    rw [Nat.card_fin]
    exact (C i).count_le.trans (hN i)
  · intro i j
    exact (Nat.card_le_card_of_surjective _ ((C i).onto j)).trans (hN i)

theorem final_subsingleton [∀ i, Finite (F i)] (B : ℕ) (hB : ∀ i, Nat.card (F i) ≤ B) :
    Subsingleton (FullImage f D B) := by
  constructor
  intro a b
  apply Subtype.ext
  funext i
  have hi (y : F i ⧸ level (D i) B) : y = 1 := by
    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective _ y
    apply (QuotientGroup.eq_one_iff z).mpr
    rw [level_eq_top_of_card_le (D i) (hB i)]
    exact Subgroup.mem_top _
  exact (hi (a.val i)).trans (hi (b.val i)).symm

end Tower

theorem exists_soluble_core_of_subdirect {A I : Type} [Group A] [Finite A] [Fintype I]
    {F : I → Type} [∀ i, Group (F i)] [∀ i, Finite (F i)]
    (f : ∀ i, A →* F i) (hfull : ∀ i, Function.Surjective (f i))
    (hfaithful : Function.Injective (fun a i => f i a))
    (B : ℕ) (hB : ∀ i, Nat.card (F i) ≤ B) :
    ∃ (K : Subgroup A) (S : Finset A), Group.IsSolvable K ∧
      S.card ≤ B*(2*B*(Nat.log 2 (B+1)+2))*(Nat.log 2 (Nat.card I+2)+1) ∧
      Subgroup.closure ((S : Set A) ∪ K) = ⊤ := by
  let D (i : I) := chiefSeries (F i)
  rw [Nat.mul_assoc B]
  exact exists_soluble_core_of_bounded_tower (fun d => ↥(FullImage f D d)) (fun d => ↥(MiddleImage f D d))
    (abelianTransition f D) (semisimpleTransition f D) (initialEquiv f D hfaithful) B _
    (final_subsingleton f D B hB) (fun d _ => abelianTransition_surjective f D d)
    (fun d _ => semisimpleTransition_surjective f D d) (fun d _ => abelianTransition_kernel f D d)
    (fun d _ => semisimpleTransition_rank f D hfull B hB d)

end Erdos1162.ParallelChiefTower

namespace Erdos1162.BoundedOrbitCount

theorem orbit_cutoff_soluble_generation (C : ℕ) :
    SolubleGeneration C (C.factorial*(2*C.factorial*(Nat.log 2 (C.factorial+1)+2))) :=
  solubleGeneration_of_subdirect C _ fun f hs hf hB =>
    ParallelChiefTower.exists_soluble_core_of_subdirect f hs hf C.factorial hB

theorem coarse_of_nilpotent_core (C K : ℕ) (hn : NilpotentGeneration C K) (A : ℝ) (hA : 0 ≤ A)
    (hNil : ∀ b : ℕ, (Nat.card (NilpotentOrbitFamily C b):ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16 + A*b*Real.logb 2 (b+2))) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ b : ℕ in Filter.atTop, (Nat.card (Family C b):ℝ) ≤ (2:ℝ)^((1/16+δ)*(b:ℝ)^2) :=
  coarse_of_nilpotent C _ K (orbit_cutoff_soluble_generation C) hn A hA hNil δ hδ

end Erdos1162.BoundedOrbitCount
end M604

section M609
open Equiv Filter MulAction
open scoped IsMulCommutative

namespace Erdos1162

open WreathProduct

def BoundedInducedUniformGeneration : Prop :=
  ∀ B : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℕ in atTop,
      ∀ (p : ℕ) [Fact p.Prime], p ≤ B →
        ∀ {A V : Type} [Group A] [Finite A] [AddCommGroup V] [Module (ZMod p) V]
          [FiniteDimensional (ZMod p) V] (H : Subgroup A) (σ : Representation (ZMod p) H V),
          H.index = s → Module.finrank (ZMod p) V ≤ B →
          ∃ n : ℕ, SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype σ) n ∧
            (n : ℝ) ≤ ε*s

theorem bounded_elementary_compression_capacities_of_induced
    (hInd : BoundedInducedUniformGeneration)
    (B : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ s : ℕ in atTop,
      ∀ {A D D' : Type} [Group A] [Group D] [Group D'] [Finite A] [Finite D]
        (Q : Subgroup (Perm (Fin s))), IsPretransitive Q (Fin s) → Nat.card D ≤ B →
        ∀ (ρ : A →* WreathProduct D Q (Fin s))
          (φ : D →* D'), Function.Injective ρ → Function.Surjective (rightHom.comp ρ) →
          ∀ [IsMulCommutative φ.ker] [IsMulCommutative ((WreathProduct.map φ).comp ρ).ker]
            (p : ℕ) [Fact p.Prime], p ≤ B →
            ∀ (_hLocal : ∀ x : φ.ker, x^p = 1) (hKernel : ∀ x : ((WreathProduct.map φ).comp ρ).ker, x^p = 1),
              Nat.card ((WreathProduct.map φ).comp ρ).ker ≤ p^(B*s) ∧
                (normalGenerationNumber ((WreathProduct.map φ).comp ρ).ker : ℝ) ≤ ε*s ∧
                (letI := zmodModule hKernel
                 ∃ n : ℕ, (n : ℝ) ≤ ε*s ∧ SubrepresentationsGeneratedByAtMost
                   (conjRepresentation ((WreathProduct.map φ).comp ρ).ker p).dual n) := by
  filter_upwards [hInd B ε hε, eventually_ge_atTop (1 : ℕ)] with s hs hsPos
  intro A D D' _ _ _ _ _ Q ht hD ρ φ hρ hTop _ _ p _ hpB hLocal hKernel
  let := zmodModule hLocal
  let i : Fin s := ⟨0,by omega⟩
  let H := compressionCoordinateStabilizer ρ i
  let σ : Representation (ZMod p) H (Additive φ.ker) := elementaryCompressionStabilizerRep ρ φ hLocal i
  have hright : Function.Surjective fun a => (ρ a).right := hTop
  have hIndex : H.index = s := by
    rw [compressionCoordinateStabilizer_index ρ hright i, Nat.card_fin]
  have hLocalCard : Nat.card φ.ker ≤ B :=
    (Nat.card_le_card_of_injective φ.ker.subtype φ.ker.subtype_injective).trans hD
  have hKernelCard : Nat.card ((WreathProduct.map φ).comp ρ).ker ≤ p^(B*s) := by
    calc
      _ ≤ (Nat.card φ.ker)^s := by
        simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective
          (fun x j => WreathProduct.kernelCoordinate ρ φ j x)
          (WreathProduct.pi_kernelCoordinate_injective hρ φ)
      _ ≤ (p^B)^s := by
        apply Nat.pow_le_pow_left _ s
        exact hLocalCard.trans (Nat.lt_two_pow_self.le.trans
          (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le B))
      _ = _ := (pow_mul p B s).symm
  have hDim : Module.finrank (ZMod p) (Additive φ.ker) ≤ B := by
    let b := Module.finBasis (ZMod p) (Additive φ.ker)
    have hCard := Nat.card_le_card_of_injective b b.injective
    rw [Nat.card_fin] at hCard
    exact hCard.trans hLocalCard
  obtain ⟨n,hn,hnε⟩ := hs p hpB H σ hIndex hDim
  have hk := elementary_compression_normalGen_le_of_induced_generators
    ρ φ hρ hright hLocal hKernel i n hn
  refine ⟨hKernelCard,(Nat.cast_le.mpr hk).trans hnε,?_⟩
  let := zmodModule hKernel
  have hDualDim : Module.finrank (ZMod p) (Module.Dual (ZMod p) (Additive φ.ker)) ≤ B := by
    rwa [Subspace.dual_finrank_eq]
  obtain ⟨m,hm,hmε⟩ := hs p hpB H σ.dual hIndex hDualDim
  exact ⟨m,hmε,elementary_compression_dual_uniform_of_induced_dual
    ρ φ hρ hright hLocal hKernel i m hm⟩

theorem bounded_commutative_compression_capacities_of_induced
    (hInd : BoundedInducedUniformGeneration) (B : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ {A D : Type} [Group A] [Group D] [Finite A] [Finite D]
      (Q : Subgroup (Perm (Fin s))), IsPretransitive Q (Fin s) → Nat.card D ≤ B →
      ∀ (ρ : A →* WreathProduct D Q (Fin s)),
        Function.Injective ρ → Function.Surjective (rightHom.comp ρ) →
        ∀ (N : Subgroup D) [N.Normal], N ≠ ⊥ →
          (∀ M : Subgroup D, M.Normal → M ≤ N → M = ⊥ ∨ M = N) → IsMulCommutative N →
          let φ := QuotientGroup.mk' N
          let K := ((WreathProduct.map φ).comp ρ).ker
          ∃ (p : ℕ) (hp : p.Prime), p ≤ B ∧
            ∃ (hComm : IsMulCommutative K) (hPow : ∀ x : K, x^p = 1),
              Nat.card K ≤ p^(B*s) ∧ (normalGenerationNumber K : ℝ) ≤ ε*s ∧
                (letI : Fact p.Prime := ⟨hp⟩
                 letI : IsMulCommutative K := hComm
                 letI := zmodModule hPow
                 ∃ n : ℕ, (n : ℝ) ≤ ε*s ∧ SubrepresentationsGeneratedByAtMost
                   (conjRepresentation K p).dual n) := by
  filter_upwards [bounded_elementary_compression_capacities_of_induced hInd B ε hε] with s hs
  intro A D _ _ _ _ Q ht hD ρ hρ hTop N _ hN hMin hComm
  let : IsMulCommutative N := hComm
  let φ := QuotientGroup.mk' N
  obtain ⟨p,hp,hpN,hPowN,hKA,hKP⟩ := commutative_minimal_local_compression_prime_exponent
    ρ hρ N hN hMin
  let : Fact p.Prime := ⟨hp⟩
  let : IsMulCommutative ((WreathProduct.map φ).comp ρ).ker := hKA
  have hPhi : φ.ker = N := QuotientGroup.ker_mk' N
  let : IsMulCommutative φ.ker := by rw [hPhi]; infer_instance
  have hLP : ∀ x : φ.ker, x^p = 1 := by rw [hPhi]; exact hPowN
  have hpB : p ≤ B := (Nat.le_of_dvd Nat.card_pos hpN).trans
    ((Nat.card_le_card_of_injective N.subtype N.subtype_injective).trans hD)
  exact ⟨p,hp,hpB,hKA,hKP,hs Q ht hD ρ φ hρ hTop p hpB hLP hKP⟩

end Erdos1162
end M609

section M643
open Equiv Filter MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

def BoundedCommutativeWreathRankIncrement : Prop :=
  ∀ B : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℕ in atTop,
    ∀ (A D : Type) [Group A] [Group D] [Finite A] [Finite D]
      (Q : Subgroup (Perm (Fin s))), IsPretransitive Q (Fin s) →
      Nat.card D ≤ B → ∀ ρ : A →* WreathProduct D Q (Fin s),
      Function.Injective ρ → Function.Surjective (rightHom.comp ρ) → WreathProduct.SurjectiveOnBlockStabilizers ρ →
      ∀ (N : Subgroup D) [N.Normal], N ≠ ⊥ →
        (∀ M : Subgroup D, M.Normal → M ≤ N → M = ⊥ ∨ M = N) → IsMulCommutative N →
        (Group.rank A:ℝ) ≤ Group.rank ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).range + ε*s

private theorem exists_local_minimal_normal (D : Type) [Group D] [Finite D] [Nontrivial D] :
    ∃ N : Subgroup D, N.Normal ∧ N ≠ ⊥ ∧
      ∀ M : Subgroup D, M.Normal → M ≤ N → M = ⊥ ∨ M = N := by
  classical
  let V : Set (Subgroup D) := {N | N.Normal ∧ N ≠ ⊥}
  obtain ⟨N,hN,hmin⟩ := V.toFinite.exists_minimal
    (show V.Nonempty from ⟨⊤,inferInstance,top_ne_bot⟩)
  refine ⟨N,hN.1,hN.2,fun M hM hMN => ?_⟩
  by_cases h : M = ⊥
  · exact Or.inl h
  · exact Or.inr (le_antisymm hMN (hmin ⟨hM,h⟩ hMN))

theorem bounded_wreath_nonabelian_layer_rank_le {A D : Type} [Group A] [Finite A]
    [Group D] [Finite D] {s B : ℕ} {Q : Subgroup (Perm (Fin s))}
    (ρ : A →* WreathProduct D Q (Fin s)) (hρ : Function.Injective ρ)
    (hfull : WreathProduct.SurjectiveOnBlockStabilizers ρ) (hB : Nat.card D ≤ B)
    (N : Subgroup D) [N.Normal]
    (hmin : ∀ M : Subgroup D, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hna : ¬ IsMulCommutative N) :
    Group.rank ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).ker ≤
      2*B*(Nat.log 2 (B+1)+2)*(Nat.log 2 (s+2)+1) := by
  let φ := QuotientGroup.mk' N
  let E := ((WreathProduct.map φ).comp ρ).ker
  have hker : φ.ker = N := QuotientGroup.ker_mk' N
  obtain ⟨C₀⟩ := nonempty_directPowerDecomposition_of_minimal N hna hmin
  let C : DirectPowerDecomposition φ.ker :=
    { n := C₀.n
      n_pos := C₀.n_pos
      T := C₀.T
      equiv := (MulEquiv.subgroupCongr hker).trans C₀.equiv }
  obtain ⟨m,⟨e⟩⟩ := compression_kernel_simple_power ρ hρ hfull φ C
  have ecount : Nat.card E = Nat.card C.T^m := by
    simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_congr e.toEquiv
  have ncount : Nat.card φ.ker = Nat.card C.T^C.n := by
    simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_congr C.equiv.toEquiv
  have ebound : Nat.card E ≤ (Nat.card φ.ker)^s := by
    simpa only [Nat.card_fun,Nat.card_fin] using
      Nat.card_le_card_of_injective (fun a : E => fun i => WreathProduct.kernelCoordinate ρ φ i a)
        (WreathProduct.pi_kernelCoordinate_injective hρ φ)
  have hSpos : 1 < Nat.card C.T := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hm : m ≤ C.n*s := by
    rw [ecount,ncount,← pow_mul] at ebound
    exact (Nat.pow_le_pow_iff_right hSpos).mp ebound
  have hN : Nat.card φ.ker ≤ B := φ.ker.card_le_card_group.trans hB
  have hf : C.n ≤ B := by
    rw [ncount] at hN
    exact ((Nat.lt_two_pow_self (n := C.n)).le.trans
      (Nat.pow_le_pow_left (by omega) _)).trans hN
  have hS : Nat.card C.T ≤ B := by
    rw [ncount] at hN
    exact ((Nat.pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) C.n_pos)).trans hN
  let : Group.IsPerfect C.T := by
    rcases Subgroup.Normal.eq_bot_or_eq_top (H := commutator C.T) with h | h
    · exfalso
      obtain ⟨a,ha⟩ := exists_ne (1 : C.T)
      exact ha (isCenterless_iff.mp C.isCenterless a
        fun b => ((commutator_eq_bot_iff _).mp h).is_comm.comm a b)
    · exact ⟨h⟩
  exact bounded_perfect_layer_rank_le (fun _ : Fin m => C.T) e B s
    (by rw [Nat.card_fin]; exact hm.trans (Nat.mul_le_mul_right _ hf)) (fun _ => hS)

private theorem bounded_log_kernel_cost_eventually (B : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop,
      ((2*B*(Nat.log 2 (B+1)+2)*(Nat.log 2 (s+2)+1):ℕ):ℝ) ≤ ε*s := by
  let C : ℝ := ((2*B*(Nat.log 2 (B+1)+2):ℕ):ℝ)
  let δ := ε/(6*(C+1))
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    exact (tendsto_atTop.1 tendsto_natCast_atTop_atTop z).mono (fun n hn => by linarith)
  have hlog := ht.eventually ((Real.isLittleO_logb_id_atTop (b := 2)).def hδ)
  obtain ⟨S,hS⟩ := exists_nat_ge (1/δ)
  filter_upwards [hlog,eventually_ge_atTop (max S 1)] with s hs h
  have hlog' : Real.logb 2 ((s:ℝ)+2) ≤ δ*((s:ℝ)+2) := by
    simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs,
      abs_of_pos (show 0 < (s:ℝ)+2 by positivity)] using (le_abs_self _).trans hs
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast (le_max_right S 1).trans h
  have hsδ : 1 ≤ δ*s := by
    have hr : (1:ℝ)/δ ≤ s := hS.trans (by exact_mod_cast (le_max_left S 1).trans h)
    have hm := (div_le_iff₀ hδ).mp hr
    linarith only [hm]
  have hnat := Real.natLog_le_logb (s+2) 2
  push_cast at hnat
  rw [Nat.cast_mul]
  change C*(Nat.log 2 (s+2)+1:ℕ) ≤ ε*s
  push_cast
  have hh : C*(6*δ) ≤ ε := by
    have he : 6*(C+1)*δ = ε := by dsimp [δ]; field_simp
    calc
      _ ≤ (6*(C+1))*δ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = _ := he
  have hsδshift := mul_le_mul_of_nonneg_left (show (s:ℝ)+2 ≤ 3*s by linarith) hδ.le
  calc
    _ ≤ C*(6*δ*s) := mul_le_mul_of_nonneg_left (by nlinarith only [hnat,hlog',hsδ,hsδshift]) hC
    _ = (C*(6*δ))*s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)

theorem bounded_wreath_rank_increment_of_commutative_layers
    (hComm : BoundedCommutativeWreathRankIncrement) (B : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ (A D : Type) [Group A] [Group D] [Finite A] [Finite D]
      (Q : Subgroup (Perm (Fin s))), IsPretransitive Q (Fin s) →
      Nat.card D ≤ B → ∀ ρ : A →* WreathProduct D Q (Fin s),
      Function.Injective ρ → Function.Surjective (rightHom.comp ρ) → WreathProduct.SurjectiveOnBlockStabilizers ρ →
      (Group.rank A:ℝ) ≤ Group.rank Q + ε*s := by
  let δ := ε/(B+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hComm B δ hδ,bounded_log_kernel_cost_eventually B δ hδ] with s hc hn
  have main (n : ℕ) : ∀ (A D : Type) [Group A] [Group D] [Finite A] [Finite D]
      (Q : Subgroup (Perm (Fin s))), IsPretransitive Q (Fin s) →
      Nat.card D = n → n ≤ B → ∀ ρ : A →* WreathProduct D Q (Fin s),
      Function.Injective ρ → Function.Surjective (rightHom.comp ρ) → WreathProduct.SurjectiveOnBlockStabilizers ρ →
      (Group.rank A:ℝ) ≤ Group.rank Q + δ*s*n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A D _ _ _ _ Q htrans hD hB ρ hρ hTop hfull
      rcases subsingleton_or_nontrivial D with hsub | hnon
      · let := hsub
        let f := rightHom.comp ρ
        have hf : Function.Injective f := by
          intro a b h
          apply hρ
          exact SemidirectProduct.ext (Subsingleton.elim _ _) h
        have he := Group.rank_congr (MulEquiv.ofBijective f ⟨hf,hTop⟩)
        rw [he]
        exact le_add_of_nonneg_right (by positivity)
      · let := hnon
        obtain ⟨N,hN,hNb,hmin⟩ := exists_local_minimal_normal D
        let := hN
        let φ := QuotientGroup.mk' N
        let f := (WreathProduct.map φ).comp ρ
        have hsm : Nat.card (D ⧸ N) < n := by
          rw [← hD,← N.index_eq_card,← N.index_mul_card]
          exact lt_mul_of_one_lt_right (by rw [N.index_eq_card]; exact Nat.card_pos)
            (N.one_lt_card_iff_ne_bot.mpr hNb)
        have hNextTop : Function.Surjective (rightHom.comp f.range.subtype) := by
          intro q
          obtain ⟨a,ha⟩ := hTop q
          exact ⟨f.rangeRestrict a,ha⟩
        have hNextFull : WreathProduct.SurjectiveOnBlockStabilizers f.range.subtype := by
          intro i d
          obtain ⟨d₀,rfl⟩ := QuotientGroup.mk'_surjective N d
          obtain ⟨⟨a,ha⟩,hd⟩ := hfull i d₀
          exact ⟨⟨f.rangeRestrict a,ha⟩,congrArg φ hd⟩
        have hNext := ih (Nat.card (D ⧸ N)) hsm f.range (D ⧸ N) Q htrans rfl
          (hsm.le.trans hB) f.range.subtype Subtype.val_injective hNextTop hNextFull
        have hStep : (Group.rank A:ℝ) ≤ Group.rank f.range + δ*s := by
          by_cases hab : IsMulCommutative N
          · exact hc A D Q htrans (hD.le.trans hB) ρ hρ hTop hfull N hNb hmin hab
          · have hk := bounded_wreath_nonabelian_layer_rank_le ρ hρ hfull (hD.le.trans hB) N hmin hab
            have hk' : (Group.rank f.ker:ℝ) ≤ δ*s :=
              (by exact_mod_cast hk : _ ≤ _).trans hn
            have hf : (Group.rank A:ℝ) ≤ Group.rank f.range + Group.rank f.ker := by
              exact_mod_cast (rank_le_rank_ker_add_rank_range f).trans_eq (Nat.add_comm _ _)
            exact hf.trans (add_le_add le_rfl hk')
        have hsm' : (Nat.card (D ⧸ N):ℝ)+1 ≤ n := by exact_mod_cast hsm
        nlinarith only [hStep,hNext,mul_le_mul_of_nonneg_left hsm' (show 0 ≤ δ*s by positivity)]
  intro A D _ _ _ _ Q htrans hB ρ hρ hTop hfull
  refine (main (Nat.card D) A D Q htrans rfl hB ρ hρ hTop hfull).trans ?_
  have hd : (Nat.card D:ℝ) ≤ B := by exact_mod_cast hB
  have hδ' : δ*((B:ℝ)+1) = ε := by dsimp [δ]; field_simp
  have hm := mul_le_mul_of_nonneg_left (show (Nat.card D:ℝ) ≤ (B:ℝ)+1 by linarith)
    (show 0 ≤ δ*s by positivity)
  refine add_le_add le_rfl (hm.trans_eq ?_)
  calc
    _ = (δ*((B:ℝ)+1))*s := by ring
    _ = _ := by rw [hδ']

theorem bounded_original_block_rank_increment_of_commutative_layers
    (hComm : BoundedCommutativeWreathRankIncrement) (R : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop,
      ∀ (U : Subgroup (Perm (Fin w))) (ht : IsPretransitive U (Fin w)) (x : Fin w),
        letI := ht
        ∀ B : Set (Fin w), IsMinimalBlock U x B → Nat.card B ≤ R →
          (Group.rank U:ℝ) ≤ Group.rank (MulAction.toPermHom U (blockSystem U B)).range + ε*w := by
  obtain ⟨S,hS⟩ := eventually_atTop.mp
    (bounded_wreath_rank_increment_of_commutative_layers hComm R.factorial ε hε)
  filter_upwards [eventually_ge_atTop ((R+1)*S)] with w hw
  intro U ht x
  let := ht
  intro B hB hD
  let s := Nat.card (blockSystem U B)
  have hprod : Nat.card B*s = w := by simpa only [Nat.card_fin] using hB.card_mul_card_blockSystem
  have hwidth : w ≤ (R+1)*s := hprod ▸ Nat.mul_le_mul_right s (hD.trans (Nat.le_succ _))
  have hs : S ≤ s := Nat.le_of_mul_le_mul_left (hw.trans hwidth) (by omega)
  have hOrder : Nat.card hB.finBaseGroup ≤ R.factorial := by
    rw [hB.card_finBaseGroup]
    exact (inducedGroup (stabilizer U B) B).card_le_card_group.trans
      (by rw [Nat.card_perm]; exact Nat.factorial_le hD)
  obtain ⟨L,hTop,hFull,_,_,hRank⟩ := hB.exists_locallyFull_fin_wreath_chart
  have hSurj : Function.Surjective (rightHom.comp L.subtype) := by
    intro q
    have hq : q ∈ L.map rightHom := by rw [hTop]; exact Subgroup.mem_top _
    obtain ⟨g,hg,he⟩ := hq
    exact ⟨⟨g,hg⟩,he⟩
  have hRankL := hS s hs L hB.finBaseGroup hB.finTopGroup hB.finTopGroup_pretransitive
    hOrder L.subtype L.subtype_injective hSurj hFull
  have hRankTop : Group.rank hB.finTopGroup =
      Group.rank (MulAction.toPermHom U (blockSystem U B)).range :=
    (Group.rank_congr (numberedGroupEquiv (inducedGroup U (blockSystem U B))
      (Finite.equivFin (blockSystem U B)))).symm
  rw [hRank,hRankTop] at hRankL
  have hw' : s ≤ w := by simpa only [Nat.card_fin] using hB.card_blockSystem_lt_card.le
  exact hRankL.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hw') hε.le))

end Erdos1162
end M643

section M653
open Filter

namespace Erdos1162

theorem induced_uniform_eventually_small (R : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime], p ≤ R →
      ∀ {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod p) V]
      [FiniteDimensional (ZMod p) V] (H : Subgroup G) (ρ : Representation (ZMod p) H V),
      H.index = s → Module.finrank (ZMod p) V ≤ R →
      ∃ B : ℕ, SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype ρ) B ∧
        (B : ℝ) ≤ ε * s :=
  induced_uniform_eventually_small_of_primary exists_uniformBound_ind_le_of_valuation R ε hε

end Erdos1162
end M653

section M670
open Filter
open scoped BigOperators

namespace Erdos1162

private theorem orbitWeight_le_one {d : ℕ} (hd : 0 < d) (k : ℕ) : orbitWeight d k ≤ 1 := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hfac : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  unfold orbitWeight
  apply (div_le_one (by positivity)).mpr
  exact (pow_le_one₀ (by positivity) (by simpa using one_div_le_one_div_of_le zero_lt_one hd')).trans hfac

private theorem profileWeight_le_one (p : OrbitProfile) : profileWeight p ≤ 1 := by
  have hm : (1/6:ℝ)^p.2.toNat ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold profileWeight
  calc
    _ ≤ (1:ℝ)*1*1*1*1 := by
      gcongr <;> first
        | exact orbitWeight_le_one (by decide) _
        | unfold orbitWeight; positivity
    _ = _ := by norm_num

private theorem evenProfileFiber_card_le (R s : ℕ) :
    (evenProfileFiber R s).card ≤ (R+1)^4 := by
  unfold evenProfileFiber
  dsimp only
  refine (Finset.card_filter_le _ _).trans_eq ?_
  simp only [Finset.card_product, Finset.card_range]
  ring

private theorem profileWeight_sum_le (R : ℕ) (ε : Bool) :
    ∑ p ∈ profileFiber R ε, profileWeight p ≤ 2*((R:ℝ)+1)^4 := by
  have hcard : (profileFiber R ε).card ≤ 2*(R+1)^4 := by
    unfold profileFiber
    calc
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (R+1)^4+(R+1)^4 := by
        apply Nat.add_le_add
        · simpa only [Finset.card_product, Finset.card_singleton, mul_one]
            using evenProfileFiber_card_le R 0
        · cases ε
          · simp
          · simpa only [Bool.true_eq, ite_true, Finset.card_product, Finset.card_singleton, mul_one]
              using evenProfileFiber_card_le R 1
      _ = _ := by ring
  calc
    _ ≤ ∑ _p ∈ profileFiber R ε, (1:ℝ) :=
      Finset.sum_le_sum fun p _ => profileWeight_le_one p
    _ ≤ _ := by simpa using (show ((profileFiber R ε).card:ℝ) ≤ 2*((R:ℝ)+1)^4 by
      exact_mod_cast hcard)

theorem subgroupCountBenchmark_eventually_le_quadratic {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, subgroupCountBenchmark n ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2) := by
  have hshift : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    exact (tendsto_atTop.1 tendsto_natCast_atTop_atTop z).mono fun _ hz => by linarith
  have hlog := hshift.eventually ((Real.isLittleO_logb_id_atTop (b := 2)).def
    (show 0 < δ/4 by positivity))
  filter_upwards [hlog,eventually_ge_atTop 8] with n hl hn
  let R := n/2
  have hRn : R ≤ n := Nat.div_le_self ..
  have hR : (R:ℝ) ≤ (n:ℝ)/2 := by
    have h := Nat.div_mul_le_self n 2
    dsimp only [R]
    have h' : (n/2:ℕ) * 2 ≤ n := h
    have h'' : ((n/2:ℕ):ℝ) * 2 ≤ n := by exact_mod_cast h'
    linarith
  have hG : (Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)):ℝ) ≤
      4*((n:ℝ)+1)*(2:ℝ)^((n:ℝ)^2/16) := by
    apply (card_binarySubspace_le_quadratic R).trans
    apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity) (by positivity)
    · gcongr
    · nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) R) hR 2]
  have hP : ∑ p ∈ profileFiber R (decide (n %2=1)), profileWeight p ≤ 2*((n:ℝ)+1)^4 :=
    (profileWeight_sum_le _ _).trans (by gcongr)
  have hε : (decide (n %2=1)).toNat = n %2 := by
    have h := degree_from_rank_parity n
    omega
  have he : subgroupCountBenchmark n =
      (n.factorial:ℝ)*Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2))*
        ∑ p ∈ profileFiber R (decide (n %2=1)), profileWeight p := by
    unfold subgroupCountBenchmark
    dsimp only [R]
    conv_lhs => rw [← hε,coeff_profile_series]
  have hfac : (n.factorial:ℝ) ≤ ((n:ℝ)+2)^n :=
    (by exact_mod_cast Nat.factorial_le_pow n : (n.factorial:ℝ) ≤ (n:ℝ)^n).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hpoly : 8*((n:ℝ)+1)^5*(n.factorial:ℝ) ≤ ((n:ℝ)+2)^(n+8) := by
    calc
      _ ≤ ((n:ℝ)+2)^3*((n:ℝ)+2)^5*((n:ℝ)+2)^n := by
        have htwo : (2:ℝ) ≤ (n:ℝ)+2 := le_add_of_nonneg_left (Nat.cast_nonneg n)
        have hconst : (8:ℝ) ≤ ((n:ℝ)+2)^3 := by
          simpa only [show (2:ℝ)^3 = 8 by norm_num]
            using pow_le_pow_left₀ (by norm_num) htwo 3
        have hbase : ((n:ℝ)+1)^5 ≤ ((n:ℝ)+2)^5 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 5
        exact mul_le_mul (mul_le_mul hconst hbase (by positivity) (by positivity))
          hfac (by positivity) (by positivity)
      _ = _ := by rw [← pow_add,← pow_add,Nat.add_comm n]
  have hnR : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hlog' : Real.logb 2 ((n:ℝ)+2) ≤ (δ/4)*((n:ℝ)+2) := by
    simpa only [id_eq,Real.norm_eq_abs,abs_of_pos (show 0 < (n:ℝ)+2 by positivity)]
      using (le_abs_self (Real.logb 2 ((n:ℝ)+2))).trans hl
  have hlog₀ : 0 ≤ Real.logb 2 ((n:ℝ)+2) := Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hcost : ((n:ℝ)+8)*Real.logb 2 ((n:ℝ)+2) ≤ δ*(n:ℝ)^2 := by
    calc
      _ ≤ (2*(n:ℝ))*((δ/4)*(2*(n:ℝ))) := by
        apply mul_le_mul (by linarith) (hlog'.trans ?_) hlog₀ (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  rw [he]
  calc
    _ ≤ ((n.factorial:ℝ)*(4*((n:ℝ)+1)*(2:ℝ)^((n:ℝ)^2/16)))*(2*((n:ℝ)+1)^4) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hG (by positivity)) hP
        (profileWeight_sum_pos _ _).le (by positivity)
    _ = (8*((n:ℝ)+1)^5*(n.factorial:ℝ))*(2:ℝ)^((n:ℝ)^2/16) := by ring
    _ ≤ ((n:ℝ)+2)^(n+8)*(2:ℝ)^((n:ℝ)^2/16) := mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = (2:ℝ)^(((n:ℝ)+8)*Real.logb 2 ((n:ℝ)+2)+(n:ℝ)^2/16) := by
      rw [Real.rpow_add (by norm_num : (0:ℝ)<2),mul_comm ((n:ℝ)+8),Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        show (n:ℝ)+8 = ((n+8:ℕ):ℝ) by simp,Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hcost])

end Erdos1162
end M670

section M708
open scoped BigOperators

namespace Erdos1162

theorem benchmark_eq_profileWeight_sum (n : ℕ) :
    subgroupCountBenchmark n =
      (n.factorial : ℝ) * Nat.card (Submodule (ZMod 2) (Fin (n/2) → ZMod 2)) *
        ∑ p ∈ profileFiber (n/2) (decide (n %2=1)), profileWeight p := by
  have hp : (decide (n %2=1)).toNat = n %2 := by
    have h := degree_from_rank_parity n
    omega
  unfold subgroupCountBenchmark
  dsimp only
  conv_lhs => rw [← hp,coeff_profile_series]

theorem quadratic_le_card_binarySubspace (R : ℕ) :
    (2:ℝ)^((R:ℝ)^2/4-1/4) ≤
      Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) := by
  let j := R/2
  have hj : j ≤ R := Nat.div_le_self ..
  have he : (R:ℝ)^2/4-1/4 ≤ (((R-j)*j:ℕ):ℝ) := by
    have h : R = 2*j ∨ R = 2*j+1 := by dsimp [j]; omega
    rw [Nat.cast_mul,Nat.cast_sub hj]
    rcases h with h | h <;> push_cast [h] <;> ring_nf <;> norm_num
  calc
    _ ≤ (2:ℝ)^((((R-j)*j:ℕ):ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    _ ≤ (binaryRankCount R j : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast pow_le_binaryRankCount R j hj
    _ ≤ _ := by exact_mod_cast (Finite.card_subtype_le _)

theorem benchmark_pointing_le_with_half_square (b w k : ℕ) (hk : b/2+k ≤ (b+w)/2) :
    ((b+w).descFactorial w:ℝ)*subgroupCountBenchmark b / subgroupCountBenchmark (b+w) ≤
      (4*(2:ℝ)^(((k:ℝ)+1)/4)) *
        (2*(((b+w:ℕ):ℝ)+1))^(w+2) * (2:ℝ)^(-((k:ℝ)/4)*b-(k:ℝ)^2/4) := by
  let n := b+w
  let r := b/2
  let R := n/2
  let G (s : ℕ) : ℝ := Nat.card (Submodule (ZMod 2) (Fin s → ZMod 2))
  let A (m s : ℕ) : ℝ := ∑ p ∈ profileFiber s (decide (m %2=1)), profileWeight p
  let t : ℝ := 2*((n:ℝ)+1)
  let θ : ℝ := ((k:ℝ)+1)/4-((k:ℝ)/4)*b-(k:ℝ)^2/4
  have hrR : r ≤ R := by dsimp [r,R,n]; omega
  have hd : R-r ≤ w := by dsimp [r,R,n]; omega
  have hRn : R ≤ n := Nat.div_le_self ..
  have ht : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbR : b ≤ 2*r+1 := by dsimp [r]; omega
  have hkR : r+k ≤ R := hk
  have hθ : (r:ℝ)^2/4 ≤ θ + ((R:ℝ)^2/4-1/4) := by
    have hbR' : (b:ℝ) ≤ 2*r+1 := by exact_mod_cast hbR
    have hkR' : (r:ℝ)+(k:ℝ) ≤ R := by exact_mod_cast hkR
    have hs := pow_le_pow_left₀ (by positivity) hkR' 2
    have hb' := mul_le_mul_of_nonneg_left hbR' (Nat.cast_nonneg (α := ℝ) k)
    dsimp only [θ]
    nlinarith only [hs,hb']
  have hG : G r ≤ (4*((n:ℝ)+1))*(2:ℝ)^θ*G R := by
    calc
      _ ≤ (4*((r:ℝ)+1))*(2:ℝ)^((r:ℝ)^2/4) := card_binarySubspace_le_quadratic r
      _ ≤ (4*((n:ℝ)+1))*(2:ℝ)^(θ+((R:ℝ)^2/4-1/4)) := by
        apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ) (by positivity) (by positivity)
        gcongr
        exact hrR.trans hRn
      _ = (4*((n:ℝ)+1))*(2:ℝ)^θ*(2:ℝ)^((R:ℝ)^2/4-1/4) := by
        rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (quadratic_le_card_binarySubspace R) (by positivity)
  have hA : A b r ≤ (2*t^(w+1))*A n R := by
    have h := profileWeight_sum_le_shifted r (R-r) (decide (b %2=1)) (decide (n %2=1))
    rw [Nat.add_sub_of_le hrR] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (profileWeight_sum_pos _ _).le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (pow_le_pow_left₀ (by positivity)
      (by dsimp [t]; linarith [show (R:ℝ) ≤ n by exact_mod_cast hRn]) _).trans
      (pow_le_pow_right₀ ht (Nat.succ_le_succ hd))
  have hdesc : (n.descFactorial w:ℝ) = (n.factorial:ℝ)/b.factorial := by
    apply (eq_div_iff (by positivity)).mpr
    have he := Nat.factorial_mul_descFactorial (n := n) (k := w) (by dsimp [n]; omega)
    have hnb : n-w = b := by dsimp [n]; omega
    rw [hnb,mul_comm] at he
    exact_mod_cast he
  have hApos : 0 < A n R := profileWeight_sum_pos _ _
  have hGpos : 0 < G R := by dsimp [G]; exact_mod_cast Nat.card_pos
  have hB : subgroupCountBenchmark b = (b.factorial:ℝ)*G r*A b r :=
    benchmark_eq_profileWeight_sum b
  have hN : subgroupCountBenchmark n = (n.factorial:ℝ)*G R*A n R :=
    benchmark_eq_profileWeight_sum n
  have hNpos : 0 < subgroupCountBenchmark n := by rw [hN]; positivity
  have hweight := mul_le_mul hG hA (profileWeight_sum_pos _ _).le
    (by positivity : 0 ≤ (4*((n:ℝ)+1))*(2:ℝ)^θ*G R)
  change (n.descFactorial w:ℝ)*subgroupCountBenchmark b/subgroupCountBenchmark n ≤ _
  apply (div_le_iff₀ hNpos).mpr
  rw [hdesc,hB,hN]
  calc
    _ = (n.factorial:ℝ)*(G r*A b r) := by field_simp
    _ ≤ (n.factorial:ℝ)*(((4*((n:ℝ)+1))*(2:ℝ)^θ*G R)*((2*t^(w+1))*A n R)) :=
      mul_le_mul_of_nonneg_left hweight (by positivity)
    _ = _ := by
      rw [show (2:ℝ)^θ = (2:ℝ)^((((k:ℝ)+1)/4))* (2:ℝ)^(-((k:ℝ)/4)*b-(k:ℝ)^2/4) by
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        congr 1
        dsimp [θ]
        ring]
      rw [show t^(w+2) = t^(w+1)*t from pow_succ ..]
      dsimp only [t,n]
      ring

end Erdos1162
end M708

section M717
open Equiv MulAction

namespace Erdos1162

variable (M : (i : Fin 6) → BinaryOrbitBlock (profileOrbitDegree i) (profileOrbitRank i)
  (profileOrbitKernelCard i) (profileOrbitNormalizer i)) {R : ℕ} {ε : Bool}

theorem jointFull_realization_lifts {w : ℕ} (c : LabelledConfiguration R ε)
    (hc : ConfigurationJointFull w c) (t : Finset (ProfileBlock ε c.1.val)) (ht : t.card ≤ w)
    (a : ∀ i : ProfileBlock ε c.1.val, (M i.1).group) :
    ∃ g ∈ realizeProfileConfiguration M c, ∀ i ∈ t, ∀ y : Fin (profileOrbitDegree i.1),
      g (profilePointLabel c.1 c.2.1 ⟨i,y⟩) = profilePointLabel c.1 c.2.1 ⟨i,(a i).val y⟩ := by
  classical
  let q (i : ProfileBlock ε c.1.val) := (M i.1).quotient
  have h := Submodule.eq_top_iff'.mp (hc t ht) (fun i : ↥t => (q i.val (a i.val)).toAdd)
  obtain ⟨z,hz,he⟩ := h
  let v := configurationQuotientEquiv c.1 (Multiplicative.ofAdd z)
  have hv : v ∈ configurationQuotientSubgroup c.1 c.2.2 := ⟨_,hz,rfl⟩
  choose lifts hlifts using fun i : ProfileBlock ε c.1.val => (M i.1).quotient_surjective (v i)
  let f (i : ProfileBlock ε c.1.val) := if i ∈ t then a i else lifts i
  have hf : blockMap q f = v := by
    funext i
    change q i (if i ∈ t then a i else lifts i) = v i
    split_ifs with hi
    · exact (congrFun he ⟨i,hi⟩).symm
    · exact hlifts i
  refine ⟨_,⟨f,show blockMap q f ∈ configurationQuotientSubgroup c.1 c.2.2 from hf ▸ hv,rfl⟩,?_⟩
  intro i hi y
  change labelledPermHom _ _ _ = _
  rw [labelledPermHom_apply_block]
  simp [blockMap,f,hi]

theorem even_marked_pointStabilizer_not_jointFull {w : ℕ} (hw : 13 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w)) (x : Fin w)
    (c : LabelledConfiguration R false) (hc : ConfigurationFull c)
    (u : Fin (w-1) ↪ Fin (2*R+false.toNat))
    (hmark : InducesLocalAction (realizeProfileConfiguration M c) u (pointStabilizerComparator U x)) :
    ¬ ConfigurationJointFull w c := by
  classical
  intro hjoint
  let label := profilePointLabel c.1 c.2.1
  let idx (k : Fin (w-1)) := (label.symm (u k)).1
  let t := Finset.univ.image idx
  have ht : t.card ≤ w := (Finset.card_image_le.trans (by simp))
  let k₀ : Fin (w-1) := ⟨0,by omega⟩
  let i := idx k₀
  let d := profileOrbitDegree i.1
  have hi : 2 ≤ d ∧ d ≤ 8 := by
    have hd (j : Fin 6) (hj : 0 < profileMultiplicity false c.1.val j) :
        2 ≤ profileOrbitDegree j ∧ profileOrbitDegree j ≤ 8 := by
      fin_cases j <;> simp_all [profileMultiplicity,profileOrbitDegree]
    exact hd i.1 (Nat.zero_lt_of_lt i.2.isLt)
  have hinside (y : Fin d) : ∃ k, u k = label ⟨i,y⟩ := by
    have hy : label ⟨i,y⟩ ∈ orbit (realizeProfileConfiguration M c) (u k₀) := by
      apply (mem_orbit_realizeProfileConfiguration_iff M c hc _ _).mpr
      change (label.symm _).1 = (label.symm (label ⟨i,y⟩)).1
      rw [label.symm_apply_apply]
    obtain ⟨g,hg⟩ := hy
    obtain ⟨l,hl⟩ := hmark.1 g.val g.property
    exact ⟨l.val k₀,(hl k₀).symm.trans hg⟩
  choose s hs using hinside
  let e : Fin d ↪ Fin (w-1) := ⟨s,fun a b h => by
    have he := label.injective ((hs a).symm.trans ((congrArg u h).trans (hs b)))
    simpa using he⟩
  have he (y : Fin d) : u (e y) = label ⟨i,y⟩ := hs y
  let V := (M i.1).group
  have hisolate (a : V) : Perm.viaEmbeddingHom e a.val ∈ pointStabilizerComparator U x := by
    let z (j : ProfileBlock false c.1.val) : (M j.1).group :=
      if h : j=i then h.symm ▸ a else 1
    obtain ⟨g,hg,ha⟩ := jointFull_realization_lifts M c hjoint t ht z
    obtain ⟨l,hl⟩ := hmark.1 g hg
    suffices h : l.val = Perm.viaEmbeddingHom e a.val by exact h ▸ l.property
    apply Equiv.ext
    intro k
    apply u.injective
    rw [← hl k]
    by_cases hk : k ∈ Set.range e
    · obtain ⟨y,rfl⟩ := hk
      rw [Perm.viaEmbeddingHom_apply,Perm.viaEmbedding_apply,he,he]
      have hit : i ∈ t := Finset.mem_image.mpr ⟨k₀,Finset.mem_univ _,rfl⟩
      simpa [z] using ha i hit y
    · rw [Perm.viaEmbeddingHom_apply,Perm.viaEmbedding_apply_of_notMem _ _ _ hk]
      let z₀ := label.symm (u k)
      have hz : label ⟨idx k,z₀.2⟩ = u k := label.apply_symm_apply _
      have hne : idx k ≠ i := by
        intro h
        obtain ⟨y,hy⟩ : ∃ y : Fin d, label ⟨i,y⟩ = u k := by
          have changeBlock {j j' : ProfileBlock false c.1.val} (hjj : j = j')
              (z : Fin (profileOrbitDegree j.1)) :
              ∃ y : Fin (profileOrbitDegree j'.1), label ⟨j',y⟩ = label ⟨j,z⟩ := by
            subst j'
            exact ⟨z,rfl⟩
          obtain ⟨y,hy⟩ := changeBlock h z₀.2
          exact ⟨y,hy.trans hz⟩
        exact hk ⟨y,u.injective ((he y).trans hy)⟩
      have ht' : idx k ∈ t := Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
      have hh := ha (idx k) ht' z₀.2
      rw [← hz]
      simpa [z,hne,label] using hh
  have hlocal : InducesLocalAction (pointStabilizerComparator U x) e V := by
    constructor
    · intro l hl
      obtain ⟨g,⟨f,hf,rfl⟩,hg⟩ := hmark.2 ⟨l,hl⟩
      refine ⟨f i,fun y => u.injective ?_⟩
      rw [← hg (e y),he,he]
      exact labelledPermHom_apply_block _ _ _ _
    · intro a
      exact ⟨_,hisolate a,fun y => by rw [Perm.viaEmbeddingHom_apply,Perm.viaEmbedding_apply]⟩
  apply pointStabilizerComparator_no_transitive_proper_localKernel U hU x e V hlocal hi.1 (by omega)
  constructor
  intro a b
  obtain ⟨g,hg⟩ := (M i.1).transitive a b
  exact ⟨⟨g,hisolate g⟩,hg⟩

end Erdos1162
end M717

section M725
open Equiv

namespace Erdos1162

local instance finiteMonoidHomOfFinite {M M' : Type*} [Monoid M] [Monoid M'] [Finite M]
    [Finite M'] : Finite (M →* M') :=
  Finite.of_injective (fun φ : M →* M' => ⇑φ) fun _ _ h => MonoidHom.ext (congrFun h)

abbrev MulZMod4 := Multiplicative (ZMod 4)

abbrev MulZMod4Pow (a : ℕ) := Multiplicative (Fin a → ZMod 4)

theorem natCard_mulZMod4 : Nat.card MulZMod4 = 4 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem card_hom_mulZMod4_le {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    Nat.card (J →* MulZMod4) ≤ 2 ^ (b / 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 J) := inferInstance
  have hfour : IsPGroup 2 MulZMod4 := IsPGroup.of_card (n := 2) (by rw [natCard_mulZMod4]; rfl)
  calc Nat.card (J →* MulZMod4)
      ≤ Nat.card ((P : Subgroup J) →* MulZMod4) :=
        Nat.card_le_card_of_injective (fun f : J →* MulZMod4 => f.comp (P : Subgroup J).subtype)
          fun f f' h => eq_of_eqOn_sylow hfour P fun x hx => DFunLike.congr_fun h ⟨x, hx⟩
    _ = Nat.card (Group.Abelianization (P : Subgroup J) →* MulZMod4) :=
        Nat.card_congr Group.Abelianization.lift
    _ ≤ Nat.card (Group.Abelianization (P : Subgroup J)) := card_hom_to_cyclic_le
    _ ≤ 2 ^ (Nat.card (Fin b) / 2) :=
        card_abelianization_le_pow_of_isPGroup (Y := Fin b) P.isPGroup'
    _ = 2 ^ (b / 2) := by rw [Nat.card_fin]

theorem exists_injective_of_surjective_commGroup {A T : Type*}
    [CommGroup A] [Finite A] [CommGroup T] [Finite T] (q : A →* T)
    (hq : Function.Surjective q) : ∃ j : T →* A, Function.Injective j := by
  obtain ⟨eA⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A Circle
  obtain ⟨eT⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity T Circle
  let pull : (T →* Circleˣ) →* (A →* Circleˣ) :=
    { toFun := fun χ => χ.comp q
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hpull : Function.Injective pull := fun _ _ h => (MonoidHom.cancel_right hq).mp h
  exact ⟨eA.toMonoidHom.comp (pull.comp eT.symm.toMonoidHom),
    eA.injective.comp (hpull.comp eT.symm.injective)⟩

theorem card_hom_mulZMod4Pow_quotient_le {b a : ℕ} (J : Subgroup (Perm (Fin b)))
    (N : Subgroup (MulZMod4Pow a)) :
    Nat.card (J →* MulZMod4Pow a ⧸ N) ≤ (2 ^ (b / 2)) ^ a := by
  obtain ⟨j, hj⟩ := exists_injective_of_surjective_commGroup (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N)
  let coord (i : Fin a) : MulZMod4Pow a →* MulZMod4 :=
    (Pi.evalAddMonoidHom (fun _ : Fin a => ZMod 4) i).toMultiplicative
  let split (f : J →* MulZMod4Pow a ⧸ N) (i : Fin a) : J →* MulZMod4 :=
    (coord i).comp (j.comp f)
  have hsplit : Function.Injective split := by
    intro f f' hff'
    refine MonoidHom.ext fun x => hj (Multiplicative.toAdd.injective (funext fun i => ?_))
    exact Multiplicative.ofAdd.injective (DFunLike.congr_fun (congrFun hff' i) x)
  calc Nat.card (J →* MulZMod4Pow a ⧸ N)
      ≤ Nat.card (Fin a → (J →* MulZMod4)) := Nat.card_le_card_of_injective split hsplit
    _ = Nat.card (J →* MulZMod4) ^ a := by rw [Nat.card_fun, Nat.card_fin]
    _ ≤ (2 ^ (b / 2)) ^ a := Nat.pow_le_pow_left (card_hom_mulZMod4_le J) a

end Erdos1162
end M725

section M751
namespace Erdos1162

open Module

section Fullness

variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod 2) (V i)] {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] {a d : ℕ}

structure IsFullMixedSubspace
    (e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (W × (Fin a → ZMod 2)) × ((i : ι) → V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (L : Submodule (ZMod 2) ((Fin a → ZMod 2) × (ι → ZMod 2)))
    (U : Submodule (ZMod 2) (Fin d → ZMod 2)) : Prop where

  mk ::

  light_surjective : ∀ l : Fin a, Function.Surjective fun u : U => (e u).1.2 l

  heavy_surjective : ∀ i, Function.Surjective fun u : U => (e u).2 i

  vanishes : ∀ r ∈ L, ∀ u ∈ U, ∑ l, r.1 l * (e u).1.2 l + ∑ i, r.2 i * q i ((e u).2 i) = 0

theorem isFullMixedSubspace_iff
    {e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (W × (Fin a → ZMod 2)) × ((i : ι) → V i)}
    {q : ∀ i, QuadraticForm (ZMod 2) (V i)}
    {L : Submodule (ZMod 2) ((Fin a → ZMod 2) × (ι → ZMod 2))}
    {U : Submodule (ZMod 2) (Fin d → ZMod 2)} :
    IsFullMixedSubspace e q L U ↔
      (∀ l : Fin a, Function.Surjective fun u : U => (e u).1.2 l) ∧
        (∀ i, Function.Surjective fun u : U => (e u).2 i) ∧
          ∀ r ∈ L, ∀ u ∈ U, ∑ l, r.1 l * (e u).1.2 l + ∑ i, r.2 i * q i ((e u).2 i) = 0 :=
  ⟨fun h => ⟨h.light_surjective, h.heavy_surjective, h.vanishes⟩,
    fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

private theorem finrank_le_of_isFullMixedSubspace
    {e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (W × (Fin a → ZMod 2)) × ((i : ι) → V i)}
    {q : ∀ i, QuadraticForm (ZMod 2) (V i)}
    {L : Submodule (ZMod 2) ((Fin a → ZMod 2) × (ι → ZMod 2))}
    {U : Submodule (ZMod 2) (Fin d → ZMod 2)} (hU : IsFullMixedSubspace e q L U) (ha : 1 ≤ a) :
    finrank (ZMod 2) L ≤ a - 1 + finrank (ZMod 2) (binaryProductProjectRight L) := by
  have hlight : finrank (ZMod 2) (binaryProductPureLeft L) < a := by
    have h := Submodule.finrank_lt (K := ZMod 2) (s := binaryProductPureLeft L) fun htop => by

      have h0 : (Pi.single ⟨0, ha⟩ 1 : Fin a → ZMod 2) ∈ binaryProductPureLeft L :=
        htop ▸ Submodule.mem_top
      obtain ⟨⟨u, hu⟩, hu1⟩ := hU.light_surjective ⟨0, ha⟩ 1
      have hu1 : (e u).1.2 ⟨0, ha⟩ = 1 := hu1
      have hvan := hU.vanishes (Pi.single ⟨0, ha⟩ 1, 0) h0 u hu
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Pi.zero_apply, Finset.sum_const_zero, add_zero] at hvan
      rw [hvan] at hu1
      exact absurd hu1 (by decide)
    rwa [finrank_fin_fun] at h
  have := finrank_binaryProductRelation_eq L
  omega

end Fullness

variable {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod 2) (V i)] {W : Type} [AddCommGroup W] [Module (ZMod 2) W] {a d : ℕ}

theorem natCard_isFullMixedSubspace_mul_le [FiniteDimensional (ZMod 2) W]
    [∀ i, FiniteDimensional (ZMod 2) (V i)]
    (e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (W × (Fin a → ZMod 2)) × ((i : ι) → V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) (hV : ∀ i, 2 ≤ finrank (ZMod 2) (V i))
    (ha : 1 ≤ a) (L : Submodule (ZMod 2) ((Fin a → ZMod 2) × (ι → ZMod 2))) {k M : ℕ}
    (hk : k ≤ d) (hM : PullbackMultiplicityAtMost q M (Fin k → ZMod 2)) :
    (Nat.card {U : Submodule (ZMod 2) (Fin d → ZMod 2) //
        finrank (ZMod 2) U = k ∧ IsFullMixedSubspace e q L U} : ℝ) *
        2 ^ (k * finrank (ZMod 2) L) ≤
      4 * binaryRankCount d k * (M : ℝ) ^ finrank (ZMod 2) (binaryProductProjectRight L) *
        2 ^ (k * (a - 1)) / 2 ^ (k * finrank (ZMod 2) (binaryProductProjectRight L)) := by
  set j := finrank (ZMod 2) (binaryProductProjectRight L)
  have hd : finrank (ZMod 2) W + a + ∑ i, finrank (ZMod 2) (V i) = d := by
    have h := e.finrank_eq
    rw [finrank_fin_fun, Module.finrank_prod, Module.finrank_prod, finrank_fin_fun,
      Module.finrank_pi_fintype] at h
    exact h.symm
  obtain ⟨m, hm⟩ : ∃ m, d = 2 * j + m := by
    have := two_mul_finrank_relation_le_sum_finrank (binaryProductProjectRight L) hV
    exact ⟨d - 2 * j, by omega⟩

  have hX : (Nat.card {φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) //
      Function.Injective φ ∧ IsFullMixedSubspace e q L (LinearMap.range φ)} : ℝ) ≤
        (M : ℝ) ^ j * 2 ^ (k * m) := by
    let encode (φ : {φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) //
        Function.Injective φ ∧ IsFullMixedSubspace e q L (LinearMap.range φ)}) :
        MixedSquareRelationMaps (E := Fin k → ZMod 2) (W := W) L q :=
      ⟨e.toLinearMap.comp φ.1, fun i y => by
          obtain ⟨⟨u, hu⟩, hu'⟩ := φ.2.2.heavy_surjective i y
          obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hu
          exact ⟨x, hu'⟩,
        fun r x => φ.2.2.vanishes r.1 r.2 (φ.1 x) (LinearMap.mem_range_self φ.1 x)⟩
    have hencode : Function.Injective encode := by
      intro φ ψ h
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      apply e.injective
      exact LinearMap.congr_fun (congrArg Subtype.val h) x
    have : Finite ((Fin k → ZMod 2) →ₗ[ZMod 2] (W × (Fin a → ZMod 2)) × ((i : ι) → V i)) :=
      Module.finite_of_finite (ZMod 2)
    have : Finite W := Module.finite_of_finite (ZMod 2)
    have (i : ι) : Finite (V i) := Module.finite_of_finite (ZMod 2)
    have hcard := natCard_mixedSquareRelationMaps_le (E := Fin k → ZMod 2) (W := W) L q M hM hV
    change Nat.card _ ≤ M ^ j * 2 ^ (finrank (ZMod 2) (Fin k → ZMod 2) *
      (finrank (ZMod 2) W + a + ∑ i, finrank (ZMod 2) (V i) - 2 * j)) at hcard
    rw [finrank_fin_fun, hd, show d - 2 * j = m by omega] at hcard
    exact_mod_cast (Nat.card_le_card_of_injective encode hencode).trans hcard
  have hY := natCard_finrank_le_of_natCard_injective_le hk (IsFullMixedSubspace e q L) _ hX
  by_cases hN : Nat.card {U : Submodule (ZMod 2) (Fin d → ZMod 2) //
      finrank (ZMod 2) U = k ∧ IsFullMixedSubspace e q L U} = 0
  · rw [hN, Nat.cast_zero, zero_mul]
    positivity
  obtain ⟨⟨U, -, hU⟩⟩ := (Nat.card_ne_zero.mp hN).1
  have hL := finrank_le_of_isFullMixedSubspace hU ha
  have hpow : (2 : ℝ) ^ (d * k) = 2 ^ (k * m) * 2 ^ (k * j) * 2 ^ (k * j) := by
    rw [← pow_add, ← pow_add, hm]
    ring_nf
  calc
    _ ≤ (Nat.card {U : Submodule (ZMod 2) (Fin d → ZMod 2) //
          finrank (ZMod 2) U = k ∧ IsFullMixedSubspace e q L U} : ℝ) *
          (2 ^ (k * (a - 1)) * 2 ^ (k * j)) := by
      rw [← pow_add, ← mul_add]
      gcongr
      norm_num
    _ ≤ 4 * binaryRankCount d k * ((M : ℝ) ^ j * 2 ^ (k * m)) / 2 ^ (d * k) *
          (2 ^ (k * (a - 1)) * 2 ^ (k * j)) :=
      mul_le_mul_of_nonneg_right hY (by positivity)
    _ = _ := by
      rw [hpow]
      field_simp

end Erdos1162
end M751

noncomputable section M766
namespace Erdos1162

variable {p : ℕ} [Fact p.Prime]

theorem SubrepresentationsGeneratedByAtMost.coind_of_isPGroup {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) {L : Subgroup P} {t : ℕ} (ht : L.index = p ^ t) {E : Type*}
    [AddCommGroup E] [Module (ZMod p) E] [Module.Finite (ZMod p) E]
    (τ : Representation (ZMod p) L E) :
    SubrepresentationsGeneratedByAtMost (Representation.coind L.subtype τ)
      (Module.finrank (ZMod p) E * Grid.middleLevelNumber p t) := by
  intro W

  have hgen := GeneratedByAtMost.of_isPGroup (V := W.toSubmodule) hP W.toRepresentation
  let incl : W.toRepresentation.IntertwiningMap (Representation.coind L.subtype τ) :=
    ⟨W.toSubmodule.subtype, fun _ => rfl⟩
  have hdim := finrank_coinvariants_le_mul_middleLevelNumber (U := W.toSubmodule) hP ht τ
    W.toRepresentation incl Subtype.val_injective
  exact hgen.mono hdim

variable {G : Type*} [Group G] [Finite G]
variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]

theorem SubrepresentationsGeneratedByAtMost.ind_sum_middleLevelNumber (H : Subgroup G)
    (σ : Representation (ZMod p) H V) (S : Sylow p G)
    [Fintype (DoubleCoset.Quotient (H : Set G) ((S : Subgroup G) : Set G))]
    {j : DoubleCoset.Quotient (H : Set G) ((S : Subgroup G) : Set G) → ℕ}
    (hj : ∀ Δ, (intersectionSubgroup H S Δ.out).index = p ^ j Δ) :
    SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype σ)
      (∑ Δ, Module.finrank (ZMod p) V * Grid.middleLevelNumber p (j Δ)) := by
  classical

  have hb (Δ : DoubleCoset.Quotient (H : Set G) ((S : Subgroup G) : Set G)) :
      SubrepresentationsGeneratedByAtMost
        (Representation.coind (intersectionSubgroup H S Δ.out).subtype
          (twistedFibre H S Δ.out σ))
        (Module.finrank (ZMod p) V * Grid.middleLevelNumber p (j Δ)) :=
    SubrepresentationsGeneratedByAtMost.coind_of_isPGroup S.isPGroup' (hj Δ) _

  let μ : ∀ Δ : DoubleCoset.Quotient (H : Set G) ((S : Subgroup G) : Set G),
      Representation.IntertwiningMap
        ((Representation.coind H.subtype σ).comp (S : Subgroup G).subtype)
        (Representation.coind (intersectionSubgroup H S Δ.out).subtype
          (twistedFibre H S Δ.out σ)) :=
    fun Δ => mackeyCoordinate H S Δ.out σ
  have hcomp := SubrepresentationsGeneratedByAtMost.of_jointEmbedding μ
    (eq_zero_of_forall_mackeyCoordinate_eq_zero H S σ fun Δ => DoubleCoset.out_eq' Δ) hb

  have hcoind := SubrepresentationsGeneratedByAtMost.of_precomp (S : Subgroup G).subtype hcomp
  let iso := Rep.indCoindIso (Rep.of σ)

  have hind := hcoind.of_surjective_intertwining iso.inv.hom
    fun y => ⟨iso.hom.hom y, iso.hom_inv_id_apply y⟩
  exact hind

theorem exists_subrepresentationsGeneratedByAtMost_ind_of_pow_dvd_index (H : Subgroup G)
    (σ : Representation (ZMod p) H V) {e : ℕ} (he : p ^ e ∣ H.index) {δ : ℝ}
    (hδ : ∀ r, e ≤ r → (Grid.middleLevelNumber p r : ℝ) ≤ p ^ r * δ) :
    ∃ N : ℕ, SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype σ) N ∧
      (N : ℝ) ≤ Module.finrank (ZMod p) V * H.index * δ := by
  classical
  obtain ⟨S⟩ : Nonempty (Sylow p G) := inferInstance
  have := finite_doubleCoset_quotient H (S : Subgroup G)
  let := Fintype.ofFinite (DoubleCoset.Quotient (H : Set G) ((S : Subgroup G) : Set G))

  choose j hj hjv using fun Δ : DoubleCoset.Quotient (H : Set G) ((S : Subgroup G) : Set G) =>
    exists_index_intersectionSubgroup_eq_pow S H Δ.out
  have he' : e ≤ H.index.factorization p :=
    ((Fact.out : p.Prime).pow_dvd_iff_le_factorization H.index_ne_zero_of_finite).mp he
  refine ⟨_, SubrepresentationsGeneratedByAtMost.ind_sum_middleLevelNumber H σ S hj, ?_⟩

  have hsum : (H.index : ℝ) = ∑ Δ, (p : ℝ) ^ j Δ := by
    rw [← sum_index_intersectionSubgroup H S (x := fun Δ => Δ.out)
      fun Δ => DoubleCoset.out_eq' Δ]
    push_cast [hj]
    rfl
  calc ((∑ Δ, Module.finrank (ZMod p) V * Grid.middleLevelNumber p (j Δ) : ℕ) : ℝ)
      = ∑ Δ, (Module.finrank (ZMod p) V : ℝ) * Grid.middleLevelNumber p (j Δ) := by
        push_cast
        rfl
    _ ≤ ∑ Δ, (Module.finrank (ZMod p) V : ℝ) * (p ^ j Δ * δ) :=
        Finset.sum_le_sum fun Δ _ => mul_le_mul_of_nonneg_left
          (hδ (j Δ) (he'.trans (hjv Δ))) (Nat.cast_nonneg _)
    _ = Module.finrank (ZMod p) V * H.index * δ := by
        rw [hsum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun Δ _ => by ring

theorem SubrepresentationsGeneratedByAtMost.ind_of_index_eq_pow (H : Subgroup G)
    (σ : Representation (ZMod p) H V) {k : ℕ} (hk : H.index = p ^ k) :
    SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype σ)
      (Module.finrank (ZMod p) V * Grid.middleLevelNumber p k) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hpk : ((p : ℝ) ^ k) ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

  have hδ (r : ℕ) (hr : k ≤ r) : (Grid.middleLevelNumber p r : ℝ) ≤
      p ^ r * ((Grid.middleLevelNumber p k : ℝ) / p ^ k) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    have h : (Grid.middleLevelNumber p (k + d) : ℝ) ≤ p ^ d * Grid.middleLevelNumber p k := by
      exact_mod_cast Grid.middleLevelNumber_add_le hp k d
    rwa [pow_add, mul_comm ((p : ℝ) ^ k), mul_assoc, mul_div_cancel₀ _ hpk]
  obtain ⟨N, hN, hNle⟩ :=
    exists_subrepresentationsGeneratedByAtMost_ind_of_pow_dvd_index H σ (by rw [hk]) hδ

  have hle : N ≤ Module.finrank (ZMod p) V * Grid.middleLevelNumber p k := by
    rw [hk, Nat.cast_pow, mul_assoc, mul_div_cancel₀ _ hpk] at hNle
    exact_mod_cast hNle
  have h := hN.mono hle
  exact h

end Erdos1162
end M766

section M771
open scoped BigOperators Classical

namespace Erdos1162
namespace CyclicCenterEpimorphismCount

variable {J Q : Type*} [Group J] [Group Q]

private theorem involution_mem_of_normal_ne_bot [Finite Q] (hQ : IsPGroup 2 Q)
    (z : Q)
    (hunique : ∀ x : Q, x ∈ Subgroup.center Q → x ^ 2 = 1 → x ≠ 1 → x = z)
    (M : Subgroup Q) [M.Normal] (hM : M ≠ ⊥) : z ∈ M := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent Q := hQ.isNilpotent
  let L := M ⊓ Subgroup.center Q
  have hL : L ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hM
  have : Nontrivial L := Finite.one_lt_card_iff_nontrivial.mp
    (L.one_lt_card_iff_ne_bot.mpr hL)
  have hdvd : 2 ∣ Nat.card L :=
    (hQ.to_subgroup L).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
  have horder : orderOf (x : Q) = 2 := (Subgroup.orderOf_coe x).trans hx
  have hx2 : (x : Q) ^ 2 = 1 := horder ▸ pow_orderOf_eq_one (x : Q)
  have hx1 : (x : Q) ≠ 1 := fun he => (by decide : (2 : ℕ) ≠ 1)
    (horder.symm.trans (orderOf_eq_one_iff.mpr he))
  exact hunique x x.property.2 hx2 hx1 ▸ x.property.1

private theorem epimorphism_kernel_card [Finite J] (f : {f : J →* Q // Function.Surjective f}) :
    Nat.card f.val.ker * Nat.card Q = Nat.card J := by
  have hindex : f.val.ker.index = Nat.card Q := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr f.property, Subgroup.card_top]
  rw [← hindex, Subgroup.card_mul_index]

private theorem exists_kernel_element_of_ne [Finite J] [Finite Q]
    (hQ : IsPGroup 2 Q) (z : Q)
    (hunique : ∀ x : Q, x ∈ Subgroup.center Q → x ^ 2 = 1 → x ≠ 1 → x = z)
    (f g : {f : J →* Q // Function.Surjective f}) (hne : f.val.ker ≠ g.val.ker) :
    ∃ a : J, f.val a = z ∧ g.val a = 1 := by
  let M := g.val.ker.map f.val
  let : M.Normal := (inferInstance : g.val.ker.Normal).map f.val f.property
  have hM : M ≠ ⊥ := by
    intro he
    have hle : g.val.ker ≤ f.val.ker := (Subgroup.map_eq_bot_iff _).mp he
    have hcard : Nat.card f.val.ker = Nat.card g.val.ker :=
      Nat.eq_of_mul_eq_mul_right Nat.card_pos
        ((epimorphism_kernel_card f).trans (epimorphism_kernel_card g).symm)
    exact hne (Subgroup.eq_of_le_of_card_ge hle hcard.le).symm
  obtain ⟨a, ha, hfa⟩ := involution_mem_of_normal_ne_bot hQ z hunique M hM
  exact ⟨a, hfa, ha⟩

private noncomputable def involutionSign (z x : Q) : ℚ :=
  if x = 1 then 1 else if x = z then -1 else 0

private theorem involutionSign_mul (z x : Q) (hz2 : z ^ 2 = 1) (hz1 : z ≠ 1) :
    involutionSign z (z * x) = -involutionSign z x := by
  have hzz : z * z = 1 := by simpa only [pow_two] using hz2
  have hleft : z * x = 1 ↔ x = z := by
    rw [← hzz, mul_left_cancel_iff]
  have hright : z * x = z ↔ x = 1 := by
    conv_lhs => rhs; rw [← mul_one z]
    exact mul_left_cancel_iff
  by_cases hx : x = 1
  · subst x
    simp [involutionSign, hz1]
  by_cases hxz : x = z
  · subst x
    simp [involutionSign, hz1, hzz]
  simp [involutionSign, hleft, hright, hx, hxz]

private theorem involutionSign_conj (z x y : Q) (hz : z ∈ Subgroup.center Q) :
    involutionSign z (y * x * y⁻¹) = involutionSign z x := by
  let e := MulAut.conj y
  change involutionSign z (e x) = involutionSign z x
  have hez : e z = z := by
    change y * z * y⁻¹ = z
    rw [Subgroup.mem_center_iff.mp hz y, mul_assoc, mul_inv_cancel, mul_one]
  have he1 : e x = 1 ↔ x = 1 := e.map_eq_one_iff
  have heq : e x = z ↔ x = z := by
    conv_lhs => rhs; rw [← hez]
    exact e.injective.eq_iff
  simp only [involutionSign, he1, heq]

private noncomputable def classSign (f : J →* Q) (z : Q)
    (hz : z ∈ Subgroup.center Q) : ConjClasses J → ℚ :=
  Quotient.lift (fun x : J => involutionSign z (f x)) (by
    intro x y h
    change IsConj x y at h
    obtain ⟨a, rfl⟩ := isConj_iff.mp h
    rw [map_mul, map_mul, map_inv, involutionSign_conj z (f x) (f a) hz])

private theorem classSign_mk (f : J →* Q) (z : Q)
    (hz : z ∈ Subgroup.center Q) (x : J) :
    classSign f z hz (ConjClasses.mk x) = involutionSign z (f x) := rfl

private noncomputable def classPair [Fintype J] (u : ConjClasses J → ℚ) :
    (ConjClasses J → ℚ) →ₗ[ℚ] ℚ :=
  ∑ x : J, u (ConjClasses.mk x) • LinearMap.proj (ConjClasses.mk x)

private theorem classPair_apply [Fintype J] (u v : ConjClasses J → ℚ) :
    classPair u v = ∑ x : J, u (ConjClasses.mk x) * v (ConjClasses.mk x) := by
  simp [classPair, LinearMap.sum_apply]

private theorem classPair_self_pos [Fintype J] (f : J →* Q) (z : Q)
    (hz : z ∈ Subgroup.center Q) : 0 < classPair (classSign f z hz) (classSign f z hz) := by
  rw [classPair_apply]
  apply Finset.sum_pos' (fun x _ => mul_self_nonneg _)
  exact ⟨1, Finset.mem_univ _, by simp [classSign_mk, involutionSign]⟩

private theorem classPair_eq_zero_of_ne [Fintype J] [Finite Q]
    (hQ : IsPGroup 2 Q) (z : Q) (hz : z ∈ Subgroup.center Q)
    (hz2 : z ^ 2 = 1) (hz1 : z ≠ 1)
    (hunique : ∀ x : Q, x ∈ Subgroup.center Q → x ^ 2 = 1 → x ≠ 1 → x = z)
    (f g : {f : J →* Q // Function.Surjective f}) (hne : f.val.ker ≠ g.val.ker) :
    classPair (classSign f.val z hz) (classSign g.val z hz) = 0 := by
  obtain ⟨a, hfa, hga⟩ := exists_kernel_element_of_ne hQ z hunique f g hne
  rw [classPair_apply]
  simp only [classSign_mk]
  have h := Equiv.sum_comp (Equiv.mulLeft a)
      (fun x : J => involutionSign z (f.val x) * involutionSign z (g.val x))
  simp only [Equiv.coe_mulLeft, map_mul, hfa, hga, one_mul,
    involutionSign_mul z _ hz2 hz1, neg_mul, Finset.sum_neg_distrib] at h
  linarith

theorem card_kernels_le_card_conjClasses_of_unique_central_involution
    [Finite J] [Finite Q] (hQ : IsPGroup 2 Q)
    (z : Q) (hz : z ∈ Subgroup.center Q) (hz2 : z ^ 2 = 1) (hz1 : z ≠ 1)
    (hunique : ∀ x : Q, x ∈ Subgroup.center Q → x ^ 2 = 1 → x ≠ 1 → x = z) :
    Nat.card (Set.range (fun f : {f : J →* Q // Function.Surjective f} => f.val.ker)) ≤
      Nat.card (ConjClasses J) := by
  classical
  let K := Set.range (fun f : {f : J →* Q // Function.Surjective f} => f.val.ker)
  let : Fintype J := Fintype.ofFinite J
  let : Fintype K := Fintype.ofFinite K
  let : Fintype (ConjClasses J) := Fintype.ofFinite (ConjClasses J)
  let ep (k : K) : {f : J →* Q // Function.Surjective f} := k.property.choose
  have hep (k : K) : (ep k).val.ker = k.val := k.property.choose_spec
  let phi (k : K) : ConjClasses J → ℚ := classSign (ep k).val z hz
  have hind : LinearIndependent ℚ phi := by
    apply linearIndependent_iff'.mpr
    intro s a ha i hi
    have hor := congrArg (classPair (phi i)) ha
    rw [map_sum, map_zero] at hor
    simp only [map_smul, smul_eq_mul] at hor
    rw [Finset.sum_eq_single i] at hor
    · exact (mul_eq_zero.mp hor).resolve_right
        (ne_of_gt (classPair_self_pos (ep i).val z hz))
    · intro j _ hji
      have hker : (ep i).val.ker ≠ (ep j).val.ker := by
        rw [hep, hep]
        exact fun h => hji (Subtype.ext h.symm)
      rw [show classPair (phi i) (phi j) = 0 from
        classPair_eq_zero_of_ne hQ z hz hz2 hz1 hunique (ep i) (ep j) hker, mul_zero]
    · exact fun h => (h hi).elim
  have hcard := hind.fintype_card_le_finrank
  rw [Module.finrank_pi] at hcard
  change Nat.card K ≤ Nat.card (ConjClasses J)
  simpa only [Nat.card_eq_fintype_card] using hcard

theorem card_epimorphisms_le_card_conjClasses_mul_card_aut_of_unique_central_involution
    [Finite J] [Finite Q] (hQ : IsPGroup 2 Q)
    (z : Q) (hz : z ∈ Subgroup.center Q) (hz2 : z ^ 2 = 1) (hz1 : z ≠ 1)
    (hunique : ∀ x : Q, x ∈ Subgroup.center Q → x ^ 2 = 1 → x ≠ 1 → x = z) :
    Nat.card {f : J →* Q // Function.Surjective f} ≤
      Nat.card (ConjClasses J) * Nat.card (Q ≃* Q) := by
  let K := Set.range (fun f : {f : J →* Q // Function.Surjective f} => f.val.ker)
  have hlabel := card_surjective_le_card_mul_card_mulAut
    (fun f => (⟨f.val.ker, f, rfl⟩ : K))
    (fun f g h => congrArg (fun k : K => k.val) h)
  exact hlabel.trans (Nat.mul_le_mul_right _
    (card_kernels_le_card_conjClasses_of_unique_central_involution
      (J := J) hQ z hz hz2 hz1 hunique))

end CyclicCenterEpimorphismCount
end Erdos1162
end M771

section M824
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

theorem quartetPairingWreath_fullComponent :
    WreathProduct.SurjectiveOnBlockStabilizers (quartetPairingWreath U hB hsize) := by
  have hfull := (hB.canonicalLabelling.surjectiveOnBlockStabilizers_imprimitiveEmbedding
    (Classical.arbitrary _)).map_comp
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict_surjective
  intro i d
  obtain ⟨⟨a,ha⟩,hd⟩ := hfull i d
  exact ⟨⟨QuotientGroup.mk' _ a,ha⟩,hd⟩

theorem quartetPairingWreath_cubic_core_ne_bot_of_three (hs : Nat.card (blockSystem U B) = 3) :
    quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype ≠ ⊥ := by
  intro hbot
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let η := quartetPairing (inducedGroup (stabilizer U B) B) hsize
  let Q := inducedGroup U (blockSystem U B)
  let R := U ⧸ ((WreathProduct.map η.rangeRestrict).comp
    (hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _))).ker
  let ρ : R →* WreathProduct η.range Q (blockSystem U B) := quartetPairingWreath U hB hsize
  let top : R →* Q := {
    toFun a := (ρ a).right
    map_one' := by simp
    map_mul' a b := by simp }
  let : MulAction R (blockSystem U B) := MulAction.compHom (blockSystem U B) top
  let H := stabilizer R (blockSystem.baseBlock U B)
  let F : H →* η.range := {
    toFun a := (ρ a.val).left (blockSystem.baseBlock U B)
    map_one' := by simp
    map_mul' a b := by
      have hfix : (ρ a.val).right • blockSystem.baseBlock U B = blockSystem.baseBlock U B :=
        a.property
      have hinv : (ρ a.val).right⁻¹ • blockSystem.baseBlock U B = blockSystem.baseBlock U B := by
        calc
          _ = (ρ a.val).right⁻¹ • ((ρ a.val).right • blockSystem.baseBlock U B) :=
            congrArg ((ρ a.val).right⁻¹ • ·) hfix.symm
          _ = blockSystem.baseBlock U B := inv_smul_smul _ _
      change (ρ (a.val*b.val)).left (blockSystem.baseBlock U B) = _
      simp only [map_mul, mul_left_apply, hinv] }
  have hf : Function.Surjective F := by
    intro y
    obtain ⟨⟨a,ha⟩,hy⟩ :=
      quartetPairingWreath_fullComponent U hB hsize (blockSystem.baseBlock U B) y
    exact ⟨⟨a,ha⟩,hy⟩
  have hH3 : 3 ∣ Nat.card H := by
    have he := QuotientGroup.quotientKerEquivOfSurjective F hf
    have hcard := F.ker.card_eq_card_quotient_mul_card_subgroup
    rw [Nat.card_congr he.toEquiv] at hcard
    rw [hcard]
    exact (quartet_pairing_range_three_dvd (inducedGroup (stabilizer U B) B) hsize).trans
      (dvd_mul_right _ _)
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨n,hn⟩ := exists_prime_orderOf_dvd_card' 3 hH3
  have hn3 : n.val ^ 3 = 1 := by
    have h := pow_orderOf_eq_one n
    rw [hn] at h
    exact congrArg Subtype.val h
  let : IsPretransitive Q (blockSystem U B) := ⟨fun i j => by
    obtain ⟨a,ha⟩ := quartetPairingWreath_top_transitive U hB hsize i j
    exact ⟨(ρ a).right,ha⟩⟩
  let K := stabilizer Q (blockSystem.baseBlock U B)
  have hK : Nat.card K ≤ 2 := by
    have hQ := Nat.card_le_card_of_injective Q.subtype Q.subtype_injective
    rw [Nat.card_perm, hs, show (3 : ℕ).factorial = 6 by decide] at hQ
    have hc := K.card_mul_index
    have hi : K.index = 3 := (index_stabilizer_of_transitive Q (blockSystem.baseBlock U B)).trans hs
    rw [hi] at hc
    omega
  let g : K := ⟨(ρ n.val).right,n.property⟩
  have hg3 : g^3 = 1 := by
    apply Subtype.ext
    change (top n.val)^3 = 1
    rw [← map_pow, hn3, map_one]
  have hg : g = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hg3) with h | h
    · exact orderOf_eq_one_iff.mp h
    · have hd := orderOf_dvd_natCard g
      rw [h] at hd
      have hpos : 0 < Nat.card K := Nat.card_pos
      have hle := Nat.le_of_dvd hpos hd
      omega
  have htop : (ρ n.val).right = 1 := congrArg Subtype.val hg
  let σ := Equiv.Perm.sign.comp η.range.subtype
  have hmem : n.val ∈ quartetCubicCore ρ η.range.subtype := by
    apply mem_ker_map_comp.mpr
    refine ⟨htop,fun i => ?_⟩
    have hpow : (ρ n.val)^3 = 1 := by rw [← map_pow, hn3, map_one]
    rw [pow_succ, pow_two] at hpow
    have hlin : ((ρ n.val).left i)^3 = 1 := by
      rw [pow_succ, pow_two]
      simpa only [mul_left_apply, SemidirectProduct.mul_right, htop, one_mul, inv_one, one_smul,
        one_left_apply] using congrArg (fun v => v.left i) hpow
    have hsign : (σ ((ρ n.val).left i))^3 = 1 := by rw [← map_pow, hlin, map_one]
    rw [pow_succ, Int.units_sq, one_mul] at hsign
    exact hsign
  change quartetCubicCore ρ η.range.subtype = ⊥ at hbot
  rw [hbot] at hmem
  exact (orderOf_eq_prime_iff.mp hn).2 (Subtype.ext hmem)

end Erdos1162
end M824
