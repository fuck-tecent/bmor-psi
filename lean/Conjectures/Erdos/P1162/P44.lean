import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P07
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P10
import Conjectures.Erdos.P1162.P11
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P13
import Conjectures.Erdos.P1162.P15
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P21
import Conjectures.Erdos.P1162.P22
import Conjectures.Erdos.P1162.P25
import Conjectures.Erdos.P1162.P26
import Conjectures.Erdos.P1162.P27
import Conjectures.Erdos.P1162.P29
import Conjectures.Erdos.P1162.P30
import Conjectures.Erdos.P1162.P31
import Conjectures.Erdos.P1162.P32
import Conjectures.Erdos.P1162.P34
import Conjectures.Erdos.P1162.P36
import Conjectures.Erdos.P1162.P37
import Conjectures.Erdos.P1162.P40
import Conjectures.Erdos.P1162.P41
import Conjectures.Erdos.P1162.P42
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M360
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

variable {X I : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

theorem normalGen_succ_le_rank_of_index_two_top_lifts
    (hU : IsPGroup 2 U) (N : Subgroup U) [N.Normal] (hKN : F.blockKernel ≤ N) (hIndex : N.index = 2)
    {J : Type*} (u : J → U)
    (hGen : Subgroup.closure (Set.range fun j => F.blockPerm.rangeRestrict (u j)) = ⊤)
    (hSq : ∀ j, (u j)^2 ∈ relativeBurnsideDenominator F.blockKernel) : normalGenerationNumber N + 1 ≤ Group.rank U := by
  have hOut : ∃ j, u j ∉ N := by
    by_contra! hAll
    have hTop : N.map F.blockPerm.rangeRestrict = ⊤ := by
      apply top_unique
      rw [← hGen,Subgroup.closure_le]
      rintro _ ⟨j,rfl⟩
      exact ⟨u j,hAll j,rfl⟩
    have hI : (N.map F.blockPerm.rangeRestrict).index = N.index :=
      N.index_map_eq F.blockPerm.rangeRestrict_surjective (by simpa only [MonoidHom.ker_rangeRestrict] using hKN)
    rw [hTop,Subgroup.index_top,hIndex] at hI
    omega
  obtain ⟨j,hj⟩ := hOut
  exact normalGen_succ_le_rank_of_index_two hU N hIndex hj
    (relativeBurnsideDenominator_mono hKN (hSq j))

end Erdos1162.CyclicBlockCoordinates
end M360

section M361
open Equiv

namespace Erdos1162.CyclicBlockCoordinates

open RegularOuterCarry

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))
  (u : Fin 6 → U) (hu : ∀ j q, F.blockPerm (u j) q = affineFlipGenerator j q)

include hu in
private theorem regularOuterTop_inv_lift (j : Fin 6) : F.blockPerm (u j)⁻¹ = F.blockPerm (u j) := by
  rw [map_inv]
  have h : F.blockPerm (u j) * F.blockPerm (u j) = 1 := by
    apply Equiv.ext
    intro q
    rw [Perm.mul_apply,hu,hu,generator_involution]
    rfl
  exact (eq_inv_of_mul_eq_one_right h).symm

include hu in
private theorem regularOuterTop_letter (a : Letter) (q : Fin 16) :
    F.blockPerm (if a.2 then u a.1 else (u a.1)⁻¹) q = affineFlipGenerator a.1 q := by
  obtain ⟨j,s⟩ := a
  cases s
  · change F.blockPerm (u j)⁻¹ q = _
    rw [F.regularOuterTop_inv_lift u hu j]
    exact hu j q
  · exact hu j q

include hu in
private theorem regularOuterOffset_letter (a : Letter) (q : Fin 16) :
    F.displacement (if a.2 then u a.1 else (u a.1)⁻¹) q =
      F.displacement (u a.1) (if a.2 then q else affineFlipGenerator a.1 q) := by
  obtain ⟨j,s⟩ := a
  cases s
  · change F.displacement (u j)⁻¹ q = F.displacement (u j) (affineFlipGenerator j q)
    have h := F.displacement_mul (u j) (u j)⁻¹ q
    rw [mul_inv_cancel,F.offset_one,F.regularOuterTop_inv_lift u hu j,hu] at h
    exact (show ∀ a b : ZMod 2, 0=a+b → a=b by decide +kernel) _ _ h
  · rfl

include hu in

theorem regularOuterTop_evalSignedWord (l : Word) (q : Fin 16) :
    F.blockPerm (ExtraspecialOuterCarry.evalSignedWord u l) q = wordPoint l q := by
  induction l with
  | nil =>
    change F.blockPerm 1 q = q
    rw [map_one]
    rfl
  | cons a t ih =>
    rw [ExtraspecialOuterCarry.evalSignedWord,map_mul,Perm.mul_apply,F.regularOuterTop_letter u hu,ih]
    rfl

include hu in

theorem regularOuterOffset_evalSignedWord (l : Word) (q : Fin 16) :
    F.displacement (ExtraspecialOuterCarry.evalSignedWord u l) q =
      wordOffset l (packSourceOffsets fun j => F.displacement (u j)) q := by
  induction l with
  | nil => exact congrFun F.offset_one q
  | cons a t ih =>
    rw [ExtraspecialOuterCarry.evalSignedWord,F.displacement_mul,ih,F.regularOuterOffset_letter u hu a,
      F.regularOuterTop_evalSignedWord u hu]
    change _ = wordOffset t (packSourceOffsets fun j => F.displacement (u j)) q +
      packSourceOffsets (fun j => F.displacement (u j)) (letterCoordinate a (wordPoint t q))
    rw [packSourceOffsets_letterCoordinate]

include hu in
theorem regularOuterRelator_mem_ker (r : Fin 22) :
    ExtraspecialOuterCarry.evalSignedWord u (relator r).letters ∈ F.blockKernel := by
  rw [MonoidHom.mem_ker]
  ext q
  rw [F.regularOuterTop_evalSignedWord u hu,wordPoint_relator_letters]
  rfl

include hu in
theorem regularOuterSquare_mem_ker (j : Fin 6) : (u j)^2 ∈ F.blockKernel := by
  rw [MonoidHom.mem_ker,pow_two,map_mul]
  ext q
  rw [Perm.mul_apply,hu,hu,generator_involution]
  rfl

end Erdos1162.CyclicBlockCoordinates
end M361

section M365
open Equiv MulAction
open scoped BigOperators

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration ElementaryEightCarry

private theorem zero_inJ3 : inJ3 (0 : Vector) := by
  simp [inJ3,inJ2,inJ,parity,first,second]

private theorem add_inJ3 {v w : Vector} (hv : inJ3 v) (hw : inJ3 w) : inJ3 (v+w) := by
  have hp : parity (v+w) = parity v + parity w := by simp [parity,Finset.sum_add_distrib]
  obtain ⟨⟨hv₀,hv₁⟩,hv₂⟩ := hv
  obtain ⟨⟨hw₀,hw₁⟩,hw₂⟩ := hw
  change parity v = 0 at hv₀
  change parity w = 0 at hw₀
  refine ⟨⟨?_,fun i => ?_⟩,fun i j => ?_⟩
  · change parity (v+w) = 0
    rw [hp,hv₀,hw₀,add_zero]
  · rw [first_add,hv₁,hw₁,add_zero]
  · rw [second_add,hv₂,hw₂,add_zero]

private theorem smul_inJ3 (a : ZMod 2) {v : Vector} (hv : inJ3 v) : inJ3 (a • v) := by
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide +kernel) a with rfl | rfl
  · simpa only [zero_smul] using zero_inJ3
  · simpa only [one_smul] using hv

variable {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

private theorem labeled_pairSum_shift (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3)
    (he : ∀ g x, e (g • x) = c g ^^^ e x) (t : T) (v : I → ZMod 2) :
    elementaryEightLabelMap e (E.pairSum (shift t v)) =
      fun x => elementaryEightLabelMap e (E.pairSum v) (c (E.blockPerm.rangeRestrict t⁻¹) ^^^ x) := by
  funext x
  let j := e.symm x
  have h := congrFun (E.pairCoordinates_shift t (E.blockPerm t⁻¹) (E.displacement t⁻¹) rfl rfl v)
    (Fin.natAdd 8 j)
  rw [E.pairCoordinates_right] at h
  change _ = Fin.append
    (fun k => E.pairCoordinates v (Fin.castAdd 8 (E.blockPerm t⁻¹ k)) +
      E.displacement t⁻¹ k * E.pairCoordinates v (Fin.natAdd 8 (E.blockPerm t⁻¹ k)))
    (fun k => E.pairCoordinates v (Fin.natAdd 8 (E.blockPerm t⁻¹ k))) (Fin.natAdd 8 j) at h
  rw [Fin.append_right,E.pairCoordinates_right] at h
  change E.pairSum (shift t v) j = E.pairSum v (e.symm (c (E.blockPerm.rangeRestrict t⁻¹) ^^^ x))
  rw [h]
  apply congrArg (E.pairSum v)
  apply e.injective
  change e (E.blockPerm.rangeRestrict t⁻¹ • j) = e (e.symm (c (E.blockPerm.rangeRestrict t⁻¹) ^^^ x))
  simp only [he,j,Equiv.apply_symm_apply]

theorem regular_full_constant_three_orbit_witnesses
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g x, e (g • x) = c g ^^^ e x)
    (W : Submodule (ZMod 2) (I → ZMod 2)) (hconst : E.pairConstantLayer W = ⊤)
    (hsum : ∀ m, m ∈ E.pairSumLayer W ↔ inJ2 (elementaryEightLabelMap e m))
    (v : I → ZMod 2) (hv : v ∉ W) :
    ∃ g : Fin 3 → T, ∀ i j, i ≠ j → shift (g i) v + shift (g j) v ∉ binaryAugmentation T W := by
  let P := (elementaryEightLabelMap e).toLinearMap.comp E.pairSum
  have hW (x : I → ZMod 2) : x ∈ W ↔ inJ2 (P x) := by
    constructor
    · intro hx
      exact (hsum _).mp (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
    · intro hx
      obtain ⟨y,hy,heq⟩ := Submodule.mem_map.mp ((hsum (E.pairSum x)).mpr hx)
      have hd : x-y ∈ E.pairSum.ker := LinearMap.mem_ker.mpr (by rw [map_sub,heq,sub_self])
      rw [E.pairSum_ker_eq_range_pairConstant] at hd
      obtain ⟨b,hb⟩ := hd
      have hbW : E.pairConstant b ∈ W := by
        change b ∈ E.pairConstantLayer W
        rw [hconst]
        trivial
      have hxy : x-y+y ∈ W := W.add_mem (hb ▸ hbW) hy
      rwa [sub_add_cancel] at hxy
  have hShift (t : T) (x : I → ZMod 2) :
      P (shift t x) = fun y => P x (c (E.blockPerm.rangeRestrict t⁻¹) ^^^ y) :=
    E.labeled_pairSum_shift e c he t x
  have hAug {x : I → ZMod 2} (hx : x ∈ binaryAugmentation T W) : inJ3 (P x) := by
    change x ∈ Submodule.span (ZMod 2) (Set.range fun p : T × W => shift p.1 p.2.val + p.2.val) at hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨t,w⟩,rfl⟩ := hz
      change inJ3 (P (shift t w.val + w.val))
      rw [map_add,hShift]
      exact delta_inJ3_of_inJ2 (c (E.blockPerm.rangeRestrict t⁻¹)) ((hW _).mp w.property)
    | zero =>
      rw [map_zero]
      exact zero_inJ3
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_inJ3 hx hy
    | smul a x _ hx =>
      rw [map_smul]
      exact smul_inJ3 a hx
  obtain ⟨s,hs⟩ := exists_three_xor_translates_outside_J3 (P v) (fun h => hv ((hW v).mpr h))
  choose t ht using fun i => hc (s i)
  choose g hg using fun i => E.blockPerm.rangeRestrict_surjective (t i)
  refine ⟨fun i => (g i)⁻¹,fun i j hij h => ?_⟩
  have hh := hAug h
  apply hs i j hij
  simp only [map_add,hShift,inv_inv,hg,ht] at hh
  exact hh

open ElementaryEightModule in

theorem regular_full_constant_three_orbit_witnesses_of_row27
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g x, e (g • x) = c g ^^^ e x)
    (W : Submodule (ZMod 2) (I → ZMod 2)) (hconst : E.pairConstantLayer W = ⊤)
    (hrow : ∀ w, maskHas (regularRows 27).mask w ↔
      decode w ∈ (E.pairSumLayer W).map (elementaryEightLabelMap e).toLinearMap)
    (v : I → ZMod 2) (hv : v ∉ W) :
    ∃ g : Fin 3 → T, ∀ i j, i ≠ j → shift (g i) v + shift (g j) v ∉ binaryAugmentation T W := by
  let L := elementaryEightLabelMap e
  let B := (E.pairSumLayer W).map L.toLinearMap
  refine E.regular_full_constant_three_orbit_witnesses e c hc he W hconst ?_ v hv
  intro m
  have hm := row27_mem_iff_inJ2 B hrow (L m)
  constructor
  · intro h
    exact hm.mp (Submodule.mem_map.mpr ⟨m,h,rfl⟩)
  · intro h
    obtain ⟨x,hx,heq⟩ := Submodule.mem_map.mp (hm.mpr h)
    exact L.injective heq ▸ hx

end Erdos1162.CyclicBlockCoordinates
end M365

section M396
namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock BinaryPermutationGeneration

private theorem p396_codedSpan_length (L : List (BitVec 8)) : (codedSpan L).length = 2^L.length := by
  induction L with
  | nil => decide
  | cons a L ih => simp [codedSpan, ih, pow_succ, Nat.mul_two]

theorem rank_submoduleOfCodes (L : List (BitVec 8)) (hnd : (codedSpan L).Nodup) :
    Module.finrank (ZMod 2) (submoduleOfCodes L) = L.length := by
  have h := card_of_codedSpan (submoduleOfCodes L) L hnd (mem_submoduleOfCodes L)
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, p396_codedSpan_length] at h
  exact (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem catalogue_check : ∀ i : Fin 15,
    (codedSpan (moduleBasis i)).Nodup ∧ (codedSpan (augmentationBasis i)).Nodup ∧
      (moduleBasis i).length ≤ (augmentationBasis i).length + 2 := by decide +kernel

theorem catalogue_eq (M : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (i : Fin 15)
    (hi : ∀ a : BitVec 8, vector a ∈ M ↔ inMask (moduleMask i) a = true) :
    M = submoduleOfCodes (moduleBasis i) := by
  ext v
  obtain ⟨a, rfl⟩ := vector_surjective v
  rw [hi, moduleMask, inMask_span, mem_submoduleOfCodes]

private theorem p396_vector_and (a b : BitVec 8) : vector (a &&& b) = vector a * vector b := by
  funext j
  change (if (a &&& b).getLsbD j.val then (1 : ZMod 2) else 0) =
    (if a.getLsbD j.val then 1 else 0) * (if b.getLsbD j.val then 1 else 0)
  rw [BitVec.getLsbD_and]
  cases a.getLsbD j.val <;> cases b.getLsbD j.val <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem wide_pair_check : ∀ (i j : Fin 15),
    (moduleBasis i).length = (augmentationBasis i).length + 2 →
    (moduleBasis j).length = (augmentationBasis j).length + 2 →
    ((moduleBasis 5).all fun a => (moduleBasis i).all fun b =>
      inMask (augmentationMask j) (a &&& b)) = true → i = 5 ∧ j = 13 := by
  decide +kernel

theorem k14_layers_of_wide
    (S L D : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hS : Stable finBlock S) (hL : Stable finBlock L)
    (hD : binaryAugmentation finBlock L ≤ D)
    (hproducts : ∀ a ∈ submoduleOfCodes (moduleBasis 5), ∀ b ∈ S, a*b ∈ D)
    (hwide : 4 + Module.finrank (ZMod 2) (binaryAugmentation finBlock S) +
      Module.finrank (ZMod 2) D ≤ Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L) :
    S = submoduleOfCodes (moduleBasis 5) ∧ L = submoduleOfCodes (moduleBasis 13) := by
  obtain ⟨i, hi⟩ := exists_moduleMask S hS
  obtain ⟨j, hj⟩ := exists_moduleMask L hL
  have hSi := catalogue_eq S i hi
  have hLj := catalogue_eq L j hj
  have hAS := augmentation_eq_submoduleOfCodes S i hi
  have hAL := augmentation_eq_submoduleOfCodes L j hj
  obtain ⟨hSiNo, hAiNo, hSiBound⟩ := catalogue_check i
  obtain ⟨hLjNo, hAjNo, hLjBound⟩ := catalogue_check j
  have hdimD := Submodule.finrank_mono hD
  rw [hAS, hSi, hLj, rank_submoduleOfCodes _ hSiNo, rank_submoduleOfCodes _ hLjNo,
    rank_submoduleOfCodes _ hAiNo] at hwide
  rw [hAL, rank_submoduleOfCodes _ hAjNo] at hdimD
  have hSwide : (moduleBasis i).length = (augmentationBasis i).length + 2 := by omega
  have hLwide : (moduleBasis j).length = (augmentationBasis j).length + 2 := by omega
  have hDA : binaryAugmentation finBlock L = D := by
    apply Submodule.eq_of_le_of_finrank_le hD
    rw [hAL, rank_submoduleOfCodes _ hAjNo]
    omega
  have hmask : ((moduleBasis 5).all fun a => (moduleBasis i).all fun b =>
      inMask (augmentationMask j) (a &&& b)) = true := by
    apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro b hb
    have hak : vector a ∈ submoduleOfCodes (moduleBasis 5) :=
      (mem_submoduleOfCodes _ _).mpr (basis_mem_codedSpan ha)
    have hbs : vector b ∈ S := hSi.symm ▸ (mem_submoduleOfCodes _ _).mpr (basis_mem_codedSpan hb)
    have hab := hproducts (vector a) hak (vector b) hbs
    rw [← p396_vector_and, ← hDA, hAL, mem_submoduleOfCodes, ← inMask_span] at hab
    exact hab
  obtain ⟨rfl, rfl⟩ := wide_pair_check i j hSwide hLwide hmask
  exact ⟨hSi, hLj⟩

end Erdos1162.ExtraspecialBinaryModule
end M396

section M400
namespace Erdos1162.CyclicBlockCoordinates

open Equiv

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {X I J : Type} {U : Subgroup (Perm X)} (E : CyclicBlockCoordinates U 2 I)

theorem pairSum_reorient (a : I → ZMod 2) : (E.reorient a).pairSum = E.pairSum := by
  apply LinearMap.ext
  intro f
  funext i
  change f (E.coordinateEquiv (i,0+a i)) + f (E.coordinateEquiv (i,1+a i)) =
    f (E.coordinateEquiv (i,0)) + f (E.coordinateEquiv (i,1))
  rcases (show ∀ b : ZMod 2, b=0 ∨ b=1 by decide +kernel) (a i) with h | h
  · rw [h, add_zero, add_zero]
  · rw [h, zero_add, show (1:ZMod 2)+1=0 by decide +kernel, add_comm]

theorem pairConstant_reorient (a : I → ZMod 2) : (E.reorient a).pairConstant = E.pairConstant := rfl

theorem pairSumLayer_reorient (a : I → ZMod 2) (W : Submodule (ZMod 2) (X → ZMod 2)) :
    (E.reorient a).pairSumLayer W = E.pairSumLayer W := by
  simp only [pairSumLayer, E.pairSum_reorient]

theorem pairConstantLayer_reorient (a : I → ZMod 2) (W : Submodule (ZMod 2) (X → ZMod 2)) :
    (E.reorient a).pairConstantLayer W = E.pairConstantLayer W := by
  simp only [pairConstantLayer, E.pairConstant_reorient]

theorem pairSumLayer_reindexBlocks (e : I ≃ J) (W : Submodule (ZMod 2) (X → ZMod 2)) :
    (E.relabelBlocks e).pairSumLayer W =
      (E.pairSumLayer W).map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap := by
  rw [pairSumLayer,pairSumLayer, ← Submodule.map_comp]
  rfl

theorem pairConstantLayer_reindexBlocks (e : I ≃ J) (W : Submodule (ZMod 2) (X → ZMod 2)) :
    (E.relabelBlocks e).pairConstantLayer W =
      (E.pairConstantLayer W).map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap := by
  apply SetLike.ext
  intro v
  constructor
  · intro hv
    let w : I → ZMod 2 := fun i => v (e i)
    refine Submodule.mem_map.mpr ⟨w, ?_, ?_⟩
    · exact hv
    · funext j
      change v (e (e.symm j)) = v j
      rw [Equiv.apply_symm_apply]
  · intro hv
    obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hv
    change (E.relabelBlocks e).pairConstant (fun j => w (e.symm j)) ∈ W
    have this : (E.relabelBlocks e).pairConstant (fun j => w (e.symm j)) = E.pairConstant w := by
      funext x
      change w (e.symm (e (E.coordinateEquiv.symm x).1)) = w (E.coordinateEquiv.symm x).1
      rw [Equiv.symm_apply_apply]
    rw [this]
    exact hw

theorem normalSpace_top_reindexBlocks (e : I ≃ J) :
    (E.relabelBlocks e).normalSpace (E.relabelBlocks e).blockKernel le_rfl =
      (E.normalSpace E.blockKernel le_rfl).map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap := by
  simpa only [E.top_ker_reindexBlocks e] using E.normalSpace_reindexBlocks e E.blockKernel le_rfl

theorem zeroLiftTop_reindexBlocks (e : I ≃ J) (hzero : E.zeroLiftTop = ⊤) :
    (E.relabelBlocks e).zeroLiftTop = ⊤ := by
  apply top_unique
  intro t _
  obtain ⟨u,rfl⟩ := (E.relabelBlocks e).blockPerm.rangeRestrict_surjective t
  have h : E.blockPerm.rangeRestrict u ∈ E.zeroLiftTop := by rw [hzero]; exact Subgroup.mem_top _
  obtain ⟨v,hv,hvzero⟩ := h
  refine ⟨v,?_ ,?_⟩
  · apply Subtype.ext
    change e.permCongrHom (E.blockPerm v) = e.permCongrHom (E.blockPerm u)
    exact congrArg e.permCongrHom (congrArg Subtype.val hv)
  · funext j
    rw [show (E.relabelBlocks e).displacement v = E.displacement v ∘ e.symm from
      E.reindex_displacement e v,hvzero]
    rfl

end Erdos1162.CyclicBlockCoordinates
end M400

section M401
namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryPermutationGeneration

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))

theorem outerKernel_normalGen_le_of_pair_rows (hU : IsPGroup 2 U)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) {d r q m : ℕ}
    (C : (Fin d → ZMod 2) →ₗ[ZMod 2] BinaryPairRows)
    (D : (Fin r → ZMod 2) →ₗ[ZMod 2] BinaryPairRows) (hD : Function.Injective D)
    (hC : (F.normalSpace B hB).map E.pairCoordinates = C.range)
    (tops : Fin q → Perm (Fin 8)) (offsets : Fin q → BinaryEightRows)
    (hActors : ∀ k : Fin q, ∃ t : F.blockPerm.range, E.blockPerm t = tops k ∧ E.displacement t = offsets k)
    (gen : Fin r → Fin q) (basis : Fin r → Fin d)
    (hselected : ∀ j : Fin r,
      binaryPairAffineRow (tops (gen j)) (offsets (gen j)) (C (Pi.single (basis j) 1)) -
        C (Pi.single (basis j) 1) = D (Pi.single j 1))
    (hnum : d ≤ r + m) : normalGenerationNumber B ≤ m := by
  apply F.normalGen_le_of_displacement_rows hU B hB E.pairCoordinates
    E.pairCoordinates_injective D hD _ _ hnum
  · rw [hC]
    simpa only [Module.finrank_pi,Fintype.card_fin] using LinearMap.finrank_range_le C
  · intro j
    have hm : C (Pi.single (basis j) 1) ∈ (F.normalSpace B hB).map E.pairCoordinates := by
      rw [hC]
      exact ⟨_,rfl⟩
    obtain ⟨v,hv,hcoord⟩ := Submodule.mem_map.mp hm
    obtain ⟨t,ht,ha⟩ := hActors (gen j)
    let w : F.normalSpace B hB := ⟨v,hv⟩
    refine ⟨t⁻¹,w,?_⟩
    change E.pairCoordinates (shift (t⁻¹) v - v) = D (Pi.single j 1)
    rw [map_sub, E.pairCoordinates_shift (t⁻¹) (tops (gen j)) (offsets (gen j))
      (by simpa only [inv_inv] using ht) (by simpa only [inv_inv] using ha), hcoord]
    exact hselected j

theorem regular_outer_parity_form_eq_zero (hU : IsPGroup 2 U)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) (hrank : 4 ≤ normalGenerationNumber B)
    (p : Fin 2)
    (hC : (F.normalSpace B hB).map E.pairCoordinates = (RegularPairConfiguration.columnInclusion p).range)
    (hActors : ∀ k : Fin 7, ∃ t : F.blockPerm.range,
      E.blockPerm t = RegularPairConfiguration.generatorPerm k ∧
        E.displacement t = RegularPairConfiguration.generatorDisplacement k) : p = 0 := by
  by_contra h
  have hp : 0 < p.val := by
    by_contra! hn
    apply h
    apply Fin.ext
    change p.val = 0
    omega
  let q : Fin 1 := ⟨p.val-1, by have := p.isLt; omega⟩
  have hq : q.succ = p := by
    apply Fin.ext
    change (p.val-1)+1 = p.val
    omega
  have hb := F.outerKernel_normalGen_le_of_pair_rows E hU B hB
    (RegularPairConfiguration.columnInclusion q.succ) (RegularPairConfiguration.certificateMap q)
    (RegularPairConfiguration.certificateMap_injective q) (by rwa [hq])
    RegularPairConfiguration.generatorPerm RegularPairConfiguration.generatorDisplacement hActors
    (RegularPairConfiguration.certificateGenerator q) (RegularPairConfiguration.certificateColumn q)
    (RegularPairConfiguration.generatorOperator_columnInclusion_sub q) (m := 3) (by decide)
  omega

theorem extraspecial_outer_parity_form_eq_zero (hU : IsPGroup 2 U)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) (hrank : 4 ≤ normalGenerationNumber B)
    (p : Fin 8)
    (hC : (F.normalSpace B hB).map E.pairCoordinates = (ExtraspecialPairConfiguration.columnInclusion p).range)
    (hActors : ∀ k : Fin 7, ∃ t : F.blockPerm.range,
      E.blockPerm t = ExtraspecialPairConfiguration.generatorPerm k ∧
        E.displacement t = ExtraspecialPairConfiguration.generatorDisplacement k) : p = 0 := by
  by_contra h
  have hp : 0 < p.val := by
    by_contra! hn
    apply h
    apply Fin.ext
    change p.val = 0
    omega
  let q : Fin 7 := ⟨p.val-1, by have := p.isLt; omega⟩
  have hq : q.succ = p := by
    apply Fin.ext
    change (p.val-1)+1 = p.val
    omega
  have hb := F.outerKernel_normalGen_le_of_pair_rows E hU B hB
    (ExtraspecialPairConfiguration.columnInclusion q.succ) (ExtraspecialPairConfiguration.certificateMap q)
    (ExtraspecialPairConfiguration.certificateMap_injective q) (by rwa [hq])
    ExtraspecialPairConfiguration.generatorPerm ExtraspecialPairConfiguration.generatorDisplacement hActors
    (ExtraspecialPairConfiguration.certificateGenerator q) (ExtraspecialPairConfiguration.certificateColumn q)
    (ExtraspecialPairConfiguration.generatorOperator_columnInclusion_sub q) (m := 3) (by decide)
  omega

end Erdos1162.CyclicBlockCoordinates
end M401

section M423
open scoped BigOperators

namespace Erdos1162.BinaryRegularOuterLayers

open Equiv ElementaryEightModule
open BinaryPermutationGeneration (Stable)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance (n : ℕ) : Finite (BitVec n) :=
  Finite.of_injective BitVec.toFin (fun _ _ h => BitVec.eq_of_toNat_eq (congrArg Fin.val h))

private theorem finrank_lower_of_words (Q : Submodule K V) (ws : List Word)
    (hn : (xorSums ws).Nodup) (hW : ∀ w ∈ ws, decode w ∈ Q) :
    ws.length ≤ Module.finrank K Q := by
  have hl (xs : List Word) : (xorSums xs).length = 2 ^ xs.length := by
    induction xs with
    | nil => rfl
    | cons w xs ih => simp [xorSums, ih, pow_succ, Nat.mul_two]
  let codes := (xorSums ws).toFinset
  let f : ↥codes → Q := fun w => ⟨decode w.val, xorSums_sound Q hW w.val (List.mem_toFinset.mp w.property)⟩
  have hi : Function.Injective f := fun x y hh =>
    Subtype.ext (decode_injective (congrArg Subtype.val hh))
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card (α := ↥codes), Fintype.card_coe] at h
  change (xorSums ws).toFinset.card ≤ _ at h
  have hk : Nat.card K = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [List.toFinset_card_of_nodup hn, hl, Module.natCard_eq_pow_finrank (K := K), hk] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h

private theorem finrank_row (Q : Submodule K V) (i : Fin 47)
    (hi : ∀ w, maskHas (regularRows i).mask w ↔ decode w ∈ Q) :
    Module.finrank K Q = (basisWords i).length := by
  have h := (card_mask_matches hi).symm.trans (card_row i)
  have hk : Nat.card K = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [Module.natCard_eq_pow_finrank (K := K), hk] at h
  exact (Nat.pow_right_injective (by decide : 1 < (2:ℕ))) h

private theorem augmentation_word_mem (M : Submodule K V) (i : Fin 47)
    (hi : ∀ w, maskHas (regularRows i).mask w ↔ decode w ∈ M)
    {w : Word} (hw : w ∈ augmentationWords i) : decode w ∈ augmentation M := by
  obtain ⟨g, _, h⟩ := List.mem_flatMap.mp hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
  have hvM := (hi _).mp (List.all_eq_true.mp (basis_in_row i) _ hv)
  rw [show shift g v ^^^ v = displacement g v from rfl, decode_displacement]
  exact Submodule.subset_span ⟨(g, ⟨decode v, hvM⟩), rfl⟩

private theorem p423_decode_and (k s : Word) : decode (k &&& s) = decode k * decode s := by
  funext i
  simp only [decode, BitVec.getLsbD_and, Pi.mul_apply]
  cases k.getLsbD i.toNat <;> cases s.getLsbD i.toNat <;> decide

private theorem decode_congr (e : Fin 8 ≃ BitVec 3) (v : Fin 8 → K) :
    (fun i => decode (encode (elementaryEightLabelMap e v)) (e i)) = v := by
  rw [decode_encode]
  funext i
  change v (e.symm (e i)) = v i
  rw [e.symm_apply_apply]

private theorem decode_mem_map_iff (e : Fin 8 ≃ BitVec 3)
    (S : Submodule K (Fin 8 → K)) (w : Word) :
    decode w ∈ S.map (elementaryEightLabelMap e).toLinearMap ↔ (fun i => decode w (e i)) ∈ S := by
  let L := elementaryEightLabelMap e
  have hEq : L (fun i => decode w (e i)) = decode w := by
    funext i
    change decode w (e (e.symm i)) = decode w i
    rw [e.apply_symm_apply]
  constructor
  · intro hw
    obtain ⟨u, hu, hu'⟩ := Submodule.mem_map.mp hw
    exact L.injective (hu'.trans hEq.symm) ▸ hu
  · intro hw
    exact Submodule.mem_map.mpr ⟨_, hw, hEq⟩

private theorem constant_of_row (e : Fin 8 ≃ BitVec 3) (S : Submodule K (Fin 8 → K))
    (hS : ∀ w, maskHas (regularRows 1).mask w ↔ decode w ∈ S.map (elementaryEightLabelMap e).toLinearMap) :
    S = Submodule.span K ({1} : Set (Fin 8 → K)) := by
  have hfull : (fun i => decode (255 : Word) (e i)) = (1 : Fin 8 → K) := by
    funext i
    exact (show ∀ j : BitVec 3, decode 255 j = 1 by decide +kernel) (e i)
  refine le_antisymm ?_ ?_
  · intro v hv
    let w := encode (elementaryEightLabelMap e v)
    have heq : (fun i => decode w (e i)) = v := decode_congr e v
    rw [← heq] at hv ⊢
    have hm := (decode_mem_map_iff e S w).mpr hv
    rcases (constant_row w).mp ((hS w).mpr hm) with hz | ho
    · rw [hz, decode_zero]
      exact Submodule.zero_mem _
    · rw [ho, hfull]
      exact Submodule.subset_span (Set.mem_singleton _)
  · apply Submodule.span_le.mpr
    rintro _ rfl
    rw [← hfull]
    exact (decode_mem_map_iff e S 255).mp ((hS 255).mp ((constant_row 255).mpr (Or.inr rfl)))

private theorem parity_of_row (e : Fin 8 ≃ BitVec 3) (L : Submodule K (Fin 8 → K))
    (hL : ∀ w, maskHas (regularRows 45).mask w ↔ decode w ∈ L.map (elementaryEightLabelMap e).toLinearMap) :
    L = BinaryParityGraph.parity.ker := by
  ext v
  let w := encode (elementaryEightLabelMap e v)
  have heq : (fun i => decode w (e i)) = v := decode_congr e v
  rw [← heq, ← decode_mem_map_iff e L w, ← hL w, parity_row, LinearMap.mem_ker]
  change ((∑ i : Fin 8, decode w (naturalXorLabel i)) = 0) ↔ ((∑ i : Fin 8, decode w (e i)) = 0)
  rw [← Equiv.sum_comp (e.trans naturalXorLabel.symm) (fun i => decode w (naturalXorLabel i))]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]

theorem regular_layers_of_rank_budget
    {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (W : Submodule K (I → K)) (hW : Stable T W)
    (hK : ∀ w, maskHas (regularRows 27).mask w ↔
      decode w ∈ (E.normalSpace E.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap)
    (hwide : Module.finrank K (binaryAugmentation E.blockPerm.range (E.pairSumLayer W)) +
        Module.finrank K ↥(binaryAugmentation E.blockPerm.range (E.pairConstantLayer W) ⊔
          Submodule.span K (E.pairProducts W)) + 4 ≤
        Module.finrank K (E.pairSumLayer W) + Module.finrank K (E.pairConstantLayer W)) :
    (E.pairSumLayer W = Submodule.span K ({1} : Set (Fin 8 → K)) ∧
      E.pairConstantLayer W = BinaryParityGraph.parity.ker) ∨
    (E.pairSumLayer W = E.normalSpace E.blockKernel le_rfl ∧ E.pairConstantLayer W = ⊤) := by
  let S := E.pairSumLayer W
  let L := E.pairConstantLayer W
  let P := Submodule.span K (E.pairProducts W)
  let A := elementaryEightLabelMap e
  obtain ⟨i, hS⟩ := regular_submodule_row _
    (elementaryEightLabelMap_stable e c hc he (E.pairSumLayer_stable hW))
  obtain ⟨j, hL⟩ := regular_submodule_row _
    (elementaryEightLabelMap_stable e c hc he (E.pairConstantLayer_stable hW))
  have hprod (w : Word) (hw : w ∈ productWords i) : decode w ∈ P.map A.toLinearMap := by
    obtain ⟨k, hk, h⟩ := List.mem_flatMap.mp hw
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    obtain ⟨uv, huv, hu⟩ := Submodule.mem_map.mp ((hK _).mp (List.all_eq_true.mp (basis_in_row 27) _ hk))
    obtain ⟨sv, hsv, hs'⟩ := Submodule.mem_map.mp ((hS _).mp (List.all_eq_true.mp (basis_in_row i) _ hs))
    refine Submodule.mem_map.mpr ⟨uv * sv, Submodule.subset_span ⟨uv, huv, sv, hsv, rfl⟩, ?_⟩
    rw [p423_decode_and, ← hu, ← hs']
    rfl
  have hcompat : Compatible i j := by
    apply List.all_eq_true.mpr
    intro w hw
    exact (hL w).mpr (Submodule.map_mono (E.pairProducts_span_le_constant_layer W hW) (hprod w hw))
  obtain ⟨p, hp, hp'⟩ := compatible_covered i j hcompat
  subst i
  subst j
  have dim_map (Q : Submodule K (Fin 8 → K)) :
      Module.finrank K (Q.map A.toLinearMap) = Module.finrank K Q :=
    (Submodule.equivMapOfInjective A.toLinearMap A.injective Q).finrank_eq.symm
  have hdimS := finrank_row _ _ hS
  have hdimL := finrank_row _ _ hL
  rw [dim_map] at hdimS hdimL
  have hA : (augBasis (plans p).source).length ≤ Module.finrank K (binaryAugmentation E.blockPerm.range S) := by
    rw [← dim_map, elementaryEightLabelMap_augmentation e c hc he]
    have h := augmentation_checked (plans p).source
    refine finrank_lower_of_words _ _ h.2 (fun w hw => ?_)
    exact augmentation_word_mem _ _ hS (of_decide_eq_true (List.all_eq_true.mp h.1 _ hw))
  have hD : (plans p).denominator.length ≤ Module.finrank K ↥(binaryAugmentation E.blockPerm.range L ⊔ P) := by
    rw [← dim_map, Submodule.map_sup, elementaryEightLabelMap_augmentation e c hc he]
    have h := denominators_checked p
    refine finrank_lower_of_words _ _ h.2 (fun w hw => ?_)
    rcases List.mem_append.mp (of_decide_eq_true (List.all_eq_true.mp h.1 _ hw)) with haug | hmul
    · exact Submodule.mem_sup_left (augmentation_word_mem _ _ hL haug)
    · exact Submodule.mem_sup_right (hprod w hmul)
  have hcrit := critical_checked p (by
    rw [← hdimS, ← hdimL]
    exact (Nat.add_le_add_right (Nat.add_le_add hA hD) 4).trans hwide)
  rcases hcrit with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha] at hS
    rw [hb] at hL
    exact Or.inl ⟨constant_of_row e S hS, parity_of_row e L hL⟩
  · rw [ha] at hS
    rw [hb] at hL
    right
    constructor
    · apply Submodule.map_injective_of_injective (f := A.toLinearMap) A.injective
      ext v
      rw [← decode_encode v, ← hS, hK]
    · apply top_unique
      intro v _
      rw [← decode_congr e v]
      exact (decode_mem_map_iff e L _).mp ((hL _).mp (full_row _))

end Erdos1162.BinaryRegularOuterLayers
end M423

section M428
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration ElementarySixteenMoment

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

variable (e : I ≃ BitVec 4) (c : F.blockPerm.range → BitVec 4)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)

include he in
private theorem sixteen_top_apply_symm_label (u : U) (i : BitVec 4) :
    F.blockPerm u (e.symm i) = e.symm (c (F.blockPerm.rangeRestrict u) ^^^ i) := by
  apply e.injective
  change e ((F.blockPerm.rangeRestrict u) • e.symm i) = _
  rw [he,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

include he in

theorem sixteen_bits_square_eq_delta (u : U) (hu : u^2 ∈ F.blockKernel) :
    elementarySixteenLabelMap e (F.displacement (⟨u^2,hu⟩ : F.blockKernel)) =
      delta (c (F.blockPerm.rangeRestrict u)) (elementarySixteenLabelMap e (F.displacement u)) := by
  funext i
  change F.displacement (u^2) (e.symm i) =
    F.displacement u (e.symm (c (F.blockPerm.rangeRestrict u) ^^^ i)) + F.displacement u (e.symm i)
  rw [pow_two,F.displacement_mul, F.sixteen_top_apply_symm_label e c he,add_comm]

private theorem sixteen_mixed_offset_eq_commutator (u v : U) (i : I) :
    (F.displacement u (F.blockPerm v i) + F.displacement u i) +
      (F.displacement v (F.blockPerm u i) + F.displacement v i) = F.displacement ⁅u,v⁆ (F.blockPerm (v*u) i) := by
  have hmul : ⁅u,v⁆*(v*u)=u*v := by
    rw [commutatorElement_def]
    group
  calc
    _ = F.displacement (u*v) i + F.displacement (v*u) i := by
      rw [F.displacement_mul u v,F.displacement_mul v u]
      ac_rfl
    _ = _ := by
      rw [← hmul,F.displacement_mul ⁅u,v⁆]
      exact (show ∀ a b : ZMod 2, a+b+a=b by decide +kernel) _ _

include he in

theorem sixteen_mixed_delta_mem_of_commutator_mem (D : Subgroup U) [D.Normal] (hD : D ≤ F.blockKernel)
    (u v : U) (hcomm : ⁅u,v⁆ ∈ D) :
    delta (c (F.blockPerm.rangeRestrict v)) (elementarySixteenLabelMap e (F.displacement u)) +
      delta (c (F.blockPerm.rangeRestrict u)) (elementarySixteenLabelMap e (F.displacement v)) ∈
        (F.normalSpace D hD).map (elementarySixteenLabelMap e).toLinearMap := by
  let k : F.blockKernel := ⟨⁅u,v⁆,hD hcomm⟩
  have hk : F.displacement k ∈ F.normalSpace D hD := ⟨⟨⁅u,v⁆,hcomm⟩,rfl⟩
  let t := (F.blockPerm.rangeRestrict (v*u))⁻¹
  refine Submodule.mem_map.mpr ⟨shift t (F.displacement k), F.normalSpace_stable D hD t _ hk,?_⟩
  funext i
  change F.displacement k (t⁻¹ • e.symm i) =
    (F.displacement u (e.symm (c (F.blockPerm.rangeRestrict v) ^^^ i)) + F.displacement u (e.symm i)) +
      (F.displacement v (e.symm (c (F.blockPerm.rangeRestrict u) ^^^ i)) + F.displacement v (e.symm i))
  rw [← F.sixteen_top_apply_symm_label e c he v,← F.sixteen_top_apply_symm_label e c he u]
  change F.displacement k (((F.blockPerm.rangeRestrict (v*u))⁻¹)⁻¹ • e.symm i) = _
  rw [inv_inv]
  exact (F.sixteen_mixed_offset_eq_commutator u v (e.symm i)).symm

end Erdos1162.CyclicBlockCoordinates
end M428

noncomputable section M434
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open ElementarySixteenMoment

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]

private theorem exists_regularSixteen_normalSpace (hcard : Nat.card I = 16) (hU : IsPGroup 2 U)
    (hsq : ∀ g : U, (F.blockPerm g)^2 = 1) (B : Subgroup U) [B.Normal] (hBK : B ≤ F.blockKernel) :
    ∃ W : Submodule (ZMod 2) Vector,
      Nonempty ((F.normalSpace B hBK) ≃ₗ[ZMod 2] W) ∧ Stable W ∧
      Nat.card W = 2 ^ normalGenerationNumber B * Nat.card (augmentation W) := by
  have ht (t : F.blockPerm.range) : t^2 = 1 := by
    obtain ⟨g, rfl⟩ := F.blockPerm.rangeRestrict_surjective t
    exact Subtype.ext (hsq g)
  let : Nonempty I := (Nat.card_pos_iff.mp (show 0 < Nat.card I by omega)).1
  obtain ⟨e, c, hc, he⟩ := elementarySixteen_xor_chart (Classical.choice inferInstance) hcard ht
  let L := elementarySixteenLabelMap e
  let M := F.normalSpace B hBK
  let D := relativeBurnsideDenominator B
  let hDB : D ≤ B := relativeBurnsideDenominator_le B
  let hDK : D ≤ F.blockKernel := hDB.trans hBK
  let W := M.map L.toLinearMap
  have hW : Stable W :=
    elementarySixteenLabelMap_stable e c hc he (F.normalSpace_stable B hBK)
  have hAug : (F.normalSpace D hDK).map L.toLinearMap = augmentation W := by
    change (F.normalSpace (relativeBurnsideDenominator B) hDK).map L.toLinearMap = _
    rw [F.normalSpace_relativeDenominator_eq_augmentation B hBK]
    exact elementarySixteenLabelMap_augmentation e c hc he M
  refine ⟨W, ⟨L.submoduleMap M⟩, hW, ?_⟩
  have hsize := D.relIndex_mul_card B
  change (relativeBurnsideDenominator B).relIndex B * Nat.card (D ⊓ B : Subgroup U) =
    Nat.card B at hsize
  rw [relativeBurnside_relIndex_eq_pow_normalGen hU B, inf_of_le_left hDB] at hsize
  rw [← hAug, ← Nat.card_congr (L.submoduleMap M).toEquiv,
    ← Nat.card_congr (L.submoduleMap (F.normalSpace D hDK)).toEquiv,
    F.card_normalSpace_eq B hBK, F.card_normalSpace_eq D hDK]
  exact hsize.symm

theorem finrank_blockKernel_displacement_le_eleven_of_rank_nine
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U) (hrank : 9 ≤ Group.rank U)
    (hsq : ∀ g : U, (F.blockPerm g)^2 = 1) :
    Module.finrank (ZMod 2) (F.normalSpace F.blockKernel le_rfl) ≤ 11 := by
  have hpos : 0 < Nat.card I := by omega
  let i := Classical.choice (Nat.card_pos_iff.mp hpos).1
  have htop : Group.rank F.blockPerm.range ≤ 4 := by
    have h := rank_le_natLog_card F.blockPerm.range
    rw [F.card_top_range_of_elementary i hsq, hcard] at h
    exact h
  have hker : Group.rank U ≤ normalGenerationNumber F.blockKernel + Group.rank F.blockPerm.range :=
    rank_le_normalGen_ker_add_rank_range F.blockPerm
  have hhead : 5 ≤ normalGenerationNumber F.blockKernel := by omega
  obtain ⟨W, ⟨L⟩, hW, hsize⟩ :=
    F.exists_regularSixteen_normalSpace hcard hU hsq F.blockKernel le_rfl
  have hAug : 32 * Nat.card (augmentation W) ≤ Nat.card W := by
    rw [hsize]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0 < 2) hhead)
  rw [L.finrank_eq]
  exact ElementarySixteenHeadSix.finrank_le_eleven_of_head_five W hW hAug

theorem rank_nine_elementary_kernel_card_le_2048
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U) (hrank : 9 ≤ Group.rank U)
    (hsq : ∀ g : U, (F.blockPerm g)^2 = 1) : Nat.card F.blockKernel ≤ 2048 := by
  let : Fintype I := Fintype.ofFinite I
  rw [← F.card_normalSpace_eq F.blockKernel le_rfl,
    Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  exact Nat.pow_le_pow_right (by decide : 0 < 2)
    (F.finrank_blockKernel_displacement_le_eleven_of_rank_nine hcard hU hrank hsq)

theorem elementary_normal_kernel_card_eq_2048_of_head_six
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U)
    (hsq : ∀ g : U, (F.blockPerm g)^2 = 1) (B : Subgroup U) [B.Normal]
    (hBK : B ≤ F.blockKernel) (hB : normalGenerationNumber B = 6) : Nat.card B = 2048 := by
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨W, ⟨L⟩, hW, hhead⟩ := F.exists_regularSixteen_normalSpace hcard hU hsq B hBK
  rw [hB] at hhead
  have hdim := ElementarySixteenHeadSix.finrank_eq_eleven_of_head_six W hW hhead
  rw [← F.card_normalSpace_eq B hBK, Module.natCard_eq_pow_finrank (K := ZMod 2),
    Nat.card_zmod, LinearEquiv.finrank_eq L, hdim]
  decide

end Erdos1162.CyclicBlockCoordinates
end M434

section M442
namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction

theorem extraspecial_k14_derived_center {I : Type} [Finite I] {H : Subgroup (Perm I)}
    (E : CyclicBlockCoordinates H 2 (Fin 8)) (hH : IsPGroup 2 H)
    (htop : E.blockPerm.range = ExtraspecialBlock.finBlock) (hrank : 6 ≤ Group.rank H)
    (hcard : Nat.card E.blockKernel = 8) :
    Nat.card (commutator H) = 4 ∧ Nat.card (Subgroup.center H) ≤ 4 := by
  let : IsPretransitive E.blockPerm.range (Fin 8) := by
    rw [htop]
    exact ⟨ExtraspecialBlock.finBlock_transitive⟩
  obtain ⟨hhead, _, hderived⟩ := E.extraspecial_rank_six_card_profile hH htop hrank
  let D := relativeBurnsideDenominator E.blockKernel
  have hDK : D ≤ E.blockKernel := relativeBurnsideDenominator_le _
  have hR : E.normalSpace D hDK =
      binaryAugmentation ExtraspecialBlock.finBlock (E.normalSpace E.blockKernel le_rfl) := by
    rw [← htop]
    exact E.normalSpace_relativeDenominator_eq_augmentation E.blockKernel le_rfl
  have hSize := D.relIndex_mul_card E.blockKernel
  rw [inf_eq_left.mpr hDK, hcard] at hSize
  change (relativeBurnsideDenominator E.blockKernel).relIndex E.blockKernel * Nat.card D = 8 at hSize
  rw [relativeBurnside_relIndex_eq_pow_normalGen hH, hhead] at hSize
  rw [← hR, E.card_normalSpace_eq D hDK] at hderived
  refine ⟨by omega, ?_⟩
  let Z := Subgroup.center H
  let f := E.blockPerm.rangeRestrict.comp Z.subtype
  let asFlip (z : f.ker) : E.blockKernel :=
    ⟨z.val.val, MonoidHom.mem_ker.mpr
      (congrArg Subtype.val (MonoidHom.mem_ker.mp z.property))⟩
  let ev (z : f.ker) : ZMod 2 := E.displacement (asFlip z) 0
  have hconst (z : f.ker) (i : Fin 8) : E.displacement (asFlip z) i = ev z := by
    obtain ⟨t,ht⟩ := MulAction.exists_smul_eq E.blockPerm.range i (0 : Fin 8)
    obtain ⟨u,rfl⟩ := E.blockPerm.rangeRestrict_surjective t
    have hu : E.blockPerm u i = 0 := ht
    have hui : (E.blockPerm u).symm 0 = i := (E.blockPerm u).symm_apply_eq.mpr hu.symm
    have hconj : MulAut.conjNormal u (asFlip z) = asFlip z := by
      apply Subtype.ext
      change u * z.val.val * u⁻¹ = z.val.val
      rw [Subgroup.mem_center_iff.mp z.val.property u, mul_inv_cancel_right]
    have h := E.displacement_conj u (asFlip z).property (0 : Fin 8)
    change E.displacement (MulAut.conjNormal u (asFlip z)) 0 = _ at h
    rw [hconj, show (E.blockPerm u)⁻¹ (0 : Fin 8) = i from hui] at h
    exact h.symm
  have hinj : Function.Injective ev := by
    intro a b hab
    have hbits : E.displacement (asFlip a) = E.displacement (asFlip b) :=
      funext fun i => (hconst a i).trans (hab.trans (hconst b i).symm)
    have he := E.displacementVector_injective (congrArg Multiplicative.ofAdd hbits)
    have hval : a.val.val = b.val.val := congrArg (fun k : E.blockKernel => k.val) he
    exact Subtype.ext (Subtype.ext hval)
  have hker : Nat.card f.ker ≤ 2 :=
    (Nat.card_le_card_of_injective ev hinj).trans_eq (Nat.card_zmod 2)
  have hrange : f.range ≤ Subgroup.center E.blockPerm.range := by
    intro t ht
    obtain ⟨z,rfl⟩ := ht
    exact Subgroup.map_center_le_center E.blockPerm.rangeRestrict_surjective
      ⟨z.val,z.property,rfl⟩
  have htopZ : Nat.card (Subgroup.center E.blockPerm.range) = 2 := by
    rw [htop, ExtraspecialBlock.card_center_finBlock]
  have htopCard : Nat.card f.range ≤ 2 := (Subgroup.card_le_of_le hrange).trans_eq htopZ
  exact (Subgroup.card_ker_mul_card_range f).symm.trans_le (Nat.mul_le_mul hker htopCard)

end Erdos1162.CyclicBlockCoordinates
end M442

section M445
namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction BinaryPermutationGeneration

local instance : Fintype (BitVec 3) :=
  Fintype.ofEquiv (Fin (2 ^ 3)) BitVec.equivFin.toEquiv.symm

private def displacementChoice (g : Fin 8) (a : Fin 16) : BitVec 8 :=
  if 4 ≤ g.val then BitVec.ofNat 8 a.val
  else if 2 ≤ g.val then BitVec.ofNat 8 ((a.val % 4) + 16 * (a.val / 4))
  else BitVec.ofNat 8 ((a.val % 2) + 4 * (a.val / 2 % 2) +
    16 * (a.val / 4 % 2) + 64 * (a.val / 8))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem displacementChoice_check : ∀ (g : Fin 8) (a b : Fin 16), g ≠ 0 →
    ElementaryEightModule.displacement (BitVec.ofFin g) (displacementChoice g a) =
      ElementaryEightModule.displacement (BitVec.ofFin g) (displacementChoice g b) → a = b := by
  decide +kernel

private theorem sixteen_le_card_of_all_regular_displacements
    (A : Submodule (ZMod 2) (BitVec 3 → ZMod 2)) (g : BitVec 3) (hg : g ≠ 0)
    (hA : ∀ v : BitVec 3 → ZMod 2, (fun i => v (g ^^^ i) + v i) ∈ A) :
    16 ≤ Nat.card A := by
  let f (a : Fin 16) : A := ⟨ElementaryEightModule.decode
    (ElementaryEightModule.displacement g (displacementChoice g.toFin a)), by
      rw [ElementaryEightModule.decode_displacement]
      exact hA _⟩
  have hi : Function.Injective f := by
    intro a b h
    have he := ElementaryEightModule.decode_injective (congrArg Subtype.val h)
    have hg' : g.toFin ≠ 0 := fun h => hg (BitVec.equivFin.injective h)
    exact displacementChoice_check g.toFin a b hg' he
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hi

variable {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

theorem pairConstant_injective : Function.Injective E.pairConstant := by
  exact LinearMap.funLeft_injective_of_surjective (ZMod 2) (ZMod 2) _
    (Prod.fst_surjective.comp E.coordinateEquiv.symm.surjective)

private theorem pairConstant_shift_regular (t : T) (v : Fin 8 → ZMod 2) :
    shift t (E.pairConstant v) = E.pairConstant (shift (E.blockPerm.rangeRestrict t) v) := by
  funext x
  obtain ⟨⟨i,a⟩,rfl⟩ := E.coordinateEquiv.surjective x
  change v (E.coordinateEquiv.symm (t⁻¹.val (E.coordinateEquiv (i,a)))).1 =
    v ((E.blockPerm t)⁻¹ (E.coordinateEquiv.symm (E.coordinateEquiv (i,a))).1)
  rw [E.apply_coordinateEquiv, E.coordinateEquiv.symm_apply_apply, E.coordinateEquiv.symm_apply_apply, map_inv]

theorem bits_eq_one_of_center_of_ne_one [IsPretransitive E.blockPerm.range (Fin 8)]
    (z : E.blockKernel) (hz : z.val ∈ Subgroup.center T) (hne : z.val ≠ 1) : E.displacement z = 1 := by
  have hc (i j : Fin 8) : E.displacement z j = E.displacement z i := by
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq E.blockPerm.range i j
    obtain ⟨t,rfl⟩ := E.blockPerm.rangeRestrict_surjective g
    have hconj : MulAut.conjNormal t z = z := by
      apply Subtype.ext
      change t * z.val * t⁻¹ = z.val
      rw [Subgroup.mem_center_iff.mp hz t,mul_inv_cancel_right]
    change E.blockPerm t i = j at hg
    have he : E.displacement (MulAut.conjNormal t z : T) j =
        E.displacement z ((E.blockPerm t)⁻¹ j) := by
      rw [MulAut.conjNormal_apply]
      exact E.displacement_conj t z.property j
    rw [hconj, ← hg, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at he
    exact hg ▸ he
  by_cases hzero : E.displacement z 0 = 0
  · have hb : E.displacement z = 0 := funext (fun j => (hc 0 j).trans hzero)
    exfalso
    apply hne
    have he : z = 1 := by
      apply E.displacementVector_injective
      rw [map_one]
      exact congrArg Multiplicative.ofAdd hb
    exact congrArg (fun k : E.blockKernel => k.val) he
  · have hone : E.displacement z 0 = 1 := by
      rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (E.displacement z 0) with h | h
      · exact (hzero h).elim
      · exact h
    exact funext (fun j => (hc 0 j).trans hone)

theorem regular45_normal_stabilizer_eq_bot [Finite I] [IsPretransitive E.blockPerm.range (Fin 8)]
    (hT : IsPGroup 2 T) (P : Subgroup T) [P.Normal]
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (A : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (hA : Nat.card A ≤ 8)
    (B : Submodule (ZMod 2) (I → ZMod 2))
    (hL : E.pairConstant.range ≤ B)
    (hB : ∃ v ∈ B, E.pairSum v ∉ A)
    (hdisp : ∀ t ∈ P, ∀ v ∈ B, shift t v + v ∈ A.map E.pairConstant) : P = ⊥ := by
  have hPK : P ≤ E.blockKernel := by
    intro t ht
    let g := E.blockPerm.rangeRestrict t
    let L := elementaryEightLabelMap e
    have hLcard : Nat.card (A.map L.toLinearMap) ≤ 8 :=
      (Nat.card_congr (L.submoduleMap A).toEquiv).symm.trans_le hA
    have hshift (v : Fin 8 → ZMod 2) : shift g v + v ∈ A := by
      have hv := hdisp t ht (E.pairConstant v) (hL ⟨v,rfl⟩)
      rw [E.pairConstant_shift_regular, ← map_add] at hv
      obtain ⟨a,ha,heq⟩ := Submodule.mem_map.mp hv
      exact E.pairConstant_injective heq ▸ ha
    have hmodel (v : BitVec 3 → ZMod 2) : (fun i => v (c g⁻¹ ^^^ i) + v i) ∈ A.map L.toLinearMap := by
      have hd := Submodule.mem_map_of_mem (f := L.toLinearMap) (hshift (L.symm v))
      change L (shift g (L.symm v) + L.symm v) ∈ _ at hd
      rw [map_add,elementaryEightLabelMap_shift e c he,LinearEquiv.apply_symm_apply] at hd
      exact hd
    have hzero : c g⁻¹ = 0 := by
      by_contra hneq
      have hh := sixteen_le_card_of_all_regular_displacements _ _ hneq hmodel
      omega
    have h1 : c 1 = 0 := by simpa only [one_mul,BitVec.xor_self,BitVec.ofNat_eq_ofNat] using xor_actor_mul he 1 1
    have hinv : g⁻¹ = 1 := (injective_xor_actor e.injective he) (hzero.trans h1.symm)
    exact congrArg Subtype.val (inv_eq_one.mp hinv)
  by_contra hne
  let : Group.IsNilpotent T := hT.isNilpotent
  have hcen := Group.IsNilpotent.inf_center_ne_bot_of_normal hne
  obtain ⟨t,htone⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hcen
  let z : E.blockKernel := ⟨t.val,hPK t.property.1⟩
  have hb := E.bits_eq_one_of_center_of_ne_one z t.property.2 (fun h => htone (Subtype.ext h))
  obtain ⟨v,hv,hnot⟩ := hB
  have hd := hdisp z.val⁻¹ (P.inv_mem t.property.1) v hv
  have h := E.shift_sub_eq_pair_product z v
  rw [hb] at h
  simp only [Pi.one_apply,one_mul] at h
  have hadd : shift z.val⁻¹ v - v = shift z.val⁻¹ v + v := by
    funext j
    exact CharTwo.sub_eq_add _ _
  rw [hadd] at h
  rw [h] at hd
  obtain ⟨a,ha,heq⟩ := Submodule.mem_map.mp hd
  have he : a = E.pairSum v := E.pairConstant_injective heq
  exact hnot (he ▸ ha)

end Erdos1162.CyclicBlockCoordinates
end M445

section M449
open Equiv
open scoped BigOperators commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

private def p449_offsetParity [Fintype I] : U →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (∑ i, F.displacement u i)
  map_one' := by
    apply Multiplicative.ofAdd.injective
    change (∑ i, F.displacement 1 i) = 0
    rw [F.offset_one]
    simp
  map_mul' u v := by
    apply Multiplicative.ofAdd.injective
    change (∑ i, F.displacement (u*v) i) = (∑ i, F.displacement u i) + (∑ i, F.displacement v i)
    simp only [F.displacement_mul, Finset.sum_add_distrib]
    rw [Fintype.sum_equiv (F.blockPerm v) (fun i => F.displacement u (F.blockPerm v i)) (F.displacement u)
      (fun _ => rfl), add_comm]

theorem exists_zeroOffset_derived_lift_of_even_kernel [Fintype I]
    (z : F.blockPerm.range) (hz : z ∈ commutator F.blockPerm.range)
    (hEven : ∀ v : I → ZMod 2, (∑ i, v i) = 0 → v ∈ F.normalSpace F.blockKernel le_rfl) :
    ∃ l : U, F.blockPerm l = z.val ∧ F.displacement l = 0 := by
  have hzmap : z ∈ (commutator U).map F.blockPerm.rangeRestrict := by
    rwa [map_commutator_of_surjective F.blockPerm.rangeRestrict_surjective]
  obtain ⟨u,hu,huz⟩ := hzmap
  have hparity : (∑ i, F.displacement u i) = 0 := by
    have hker := Group.Abelianization.commutator_le_ker F.p449_offsetParity hu
    exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hker)
  obtain ⟨l,hl,hl0⟩ := F.lift_mem_zeroLiftTop u (hEven (F.displacement u) hparity)
  exact ⟨l,congrArg Subtype.val (hl.trans huz),hl0⟩

theorem bits_commutator_zeroOffset_eq_shift_displacement
    (z : F.blockPerm.range) (hz : z ∈ Subgroup.center F.blockPerm.range)
    (l : U) (hl : F.blockPerm l = z.val) (hl0 : F.displacement l = 0) (u : U) :
    ∃ k : F.blockKernel, k.val = ⁅u,l⁆ ∧
      F.displacement k = shift (F.blockPerm.rangeRestrict (l*u)) (shift z⁻¹ (F.displacement u) + F.displacement u) := by
  have hk : ⁅u,l⁆ ∈ F.blockKernel := by
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,hl]
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz (F.blockPerm.rangeRestrict u))
  refine ⟨⟨⁅u,l⁆,hk⟩,rfl,?_⟩
  funext j
  let i := (F.blockPerm (l*u))⁻¹ j
  have hi : F.blockPerm (l*u) i = j := Equiv.apply_symm_apply (F.blockPerm (l*u)) j
  have hg : ⁅u,l⁆ * (l*u) = u*l := by rw [commutatorElement_def]; group
  have ho := F.displacement_mul (⁅u,l⁆) (l*u) i
  rw [hg,hi,F.displacement_mul u l,F.displacement_mul l u,hl0,hl] at ho
  simp only [Pi.zero_apply,zero_add,add_zero] at ho
  change F.displacement ⁅u,l⁆ j = F.displacement u (z.val i) + F.displacement u i
  calc
    F.displacement ⁅u,l⁆ j = (F.displacement u i + F.displacement ⁅u,l⁆ j) + F.displacement u i := by
      rw [add_comm (F.displacement u i) _,add_cancel_binary]
    _ = _ := by rw [← ho]

end Erdos1162.CyclicBlockCoordinates
end M449

noncomputable section M525
namespace Erdos1162.ActualNormalWordHistory

open BinaryPositiveEpimorphism

theorem literalSuffixRankBudget_of_prices {t : ℕ} (n : Fin (t+1) → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (R : ChainSystem (fun i => ↥(U i)))
    (hR : ∀ i, (R.chain i 0).Normal) (hpos : ∀ i, 0 < n i)
    (hU : ∀ i, IsPGroup 2 (U i))
    (htrans : ∀ i, MulAction.IsPretransitive (U i) (Fin (n i))) (e : ℝ)
    (hprice :
      let Ns := currentTailNormals (fun i => ↥(U i)) R hR
      let : ∀ i, (Ns i).val.Normal := fun i => (Ns i).property
      let W := fun i : Fin t => U i.succ ⧸ (Ns i).val
      DependentProperPrice W (fun i => n i.succ) (fun i => U i.succ) e) :
    LiteralSuffixRankBudget n U R hR e := by
  classical
  let F := fun i => ↥(U i)
  let Ns := currentTailNormals F R hR
  let : ∀ i, (Ns i).val.Normal := fun i => (Ns i).property
  let W := fun i : Fin t => U i.succ ⧸ (Ns i).val
  let β := coordinateQuotientHom Ns
  let q (i : Fin t) := QuotientGroup.mk' (Ns i).val
  have hq (i : Fin t) : Function.Surjective (q i) := QuotientGroup.mk'_surjective (Ns i).val
  intro J
  let A := J.val.map β
  have hfull (i : Fin t) : Function.Surjective (fun a : A => a.val i) := by
    intro y
    obtain ⟨x,rfl⟩ := hq i y
    obtain ⟨v,hv⟩ := J.property.choose i x
    refine ⟨⟨β v.val,Subgroup.mem_map_of_mem β v.property⟩,?_⟩
    change coordinateQuotientHom Ns v.val i = q i x
    rw [coordinateQuotientHom_apply]
    exact congrArg (q i) hv
  exact exists_tail_rank_budget W (fun i => n i.succ) (fun i => hpos i.succ)
    (fun i => U i.succ) (fun i => hU i.succ) (fun i => htrans i.succ) q hq A hfull e hprice

theorem literalSuffixRankBudget_three {t : ℕ} (n : Fin (t+1) → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (R : ChainSystem (fun i => ↥(U i)))
    (hR : ∀ i, (R.chain i 0).Normal) (hpos : ∀ i, 0 < n i)
    (hU : ∀ i, IsPGroup 2 (U i)) (htrans : ∀ i, MulAction.IsPretransitive (U i) (Fin (n i))) :
    LiteralSuffixRankBudget n U R hR 3 := by
  apply literalSuffixRankBudget_of_prices n U R hR hpos hU htrans 3
  let Ns := currentTailNormals (fun i => ↥(U i)) R hR
  let : ∀ i, (Ns i).val.Normal := fun i => (Ns i).property
  let W := fun i : Fin t => U i.succ ⧸ (Ns i).val
  change DependentProperPrice W (fun i => n i.succ) (fun i => U i.succ) 3
  exact dependentProperPrice_three W (fun i => n i.succ) (fun i => hpos i.succ)
    (fun i => U i.succ) (fun i => hU i.succ) (fun i => htrans i.succ)

end Erdos1162.ActualNormalWordHistory
end M525

section M530
open Equiv
open scoped BigOperators

namespace Erdos1162

open ActualNormalWordHistory

def BinaryChosenLocalCount (C : ℕ) (D : ℝ) : Prop :=
  ∀ (B : ℕ) {t : ℕ} (n : Fin (t+1) → ℕ)
    (U : ∀ i, Subgroup (Perm (Fin (n i)))) (R : ChainSystem (fun i => ↥(U i)))
    (hR : ∀ i m, (R.chain i m).Normal),
    ChosenHistoryChainSystem (fun i => ↥(U i)) (fun i => Erdos1162.priority (n i) (U i)) R →
    (∀ i, 0 < n i) → (∀ i, n i ≤ C) → (∀ i, IsPGroup 2 (U i)) →
    (∀ i x y, ∃ g : U i, g.val x = y) → (∑ i, n i) ≤ B →
    TerminalCaseI (fun i => ↥(U i)) n R (fun i => hR i 0) ∨
      PositiveEpiBound (fun i => ↥(U i)) n R (fun i => hR i 0) (((B:ℝ)+2)^D)

private theorem binary_chosen_suffix {t : ℕ} (n : Fin (t+1) → ℕ)
    (U : ∀ i, Subgroup (Perm (Fin (n i)))) (R : ChainSystem (fun i => ↥(U i)))
    (hR : ChosenHistoryChainSystem (fun i => ↥(U i)) (fun i => Erdos1162.priority (n i) (U i)) R) :
    ChosenHistoryChainSystem (fun (i : Fin t) => ↥(U i.succ))
      (fun i => Erdos1162.priority (n i.succ) (U i.succ))
      (suffixChainSystem (fun i => ↥(U i)) R) := by
  refine ⟨fun i m => hR.normal i.succ m.succ,?_⟩
  intro m i hmi
  exact hR.maximal m.succ i.succ (by exact Nat.succ_le_succ hmi)

theorem binary_chosen_history_of_local_count {C : ℕ} {D : ℝ}
    (hD : 0 ≤ D) (h : BinaryChosenLocalCount C D) :
    BinaryChosenHistoryBound C (D+(3+2^(2^C)+C^2 : ℕ)) := by
  intro t n U b R hb hsum hpos hcut hU htrans hChosen
  let P := ((b:ℝ)+2)^D
  have hP : 1 ≤ P := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) b]) hD
  have ht : t ≤ b := by
    rw [← hsum]
    calc
      _ = ∑ _i : Fin t, (1:ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hpos i)
  have hcount := card_fixed_history C b P hP
    (fun n U R => ChosenHistoryChainSystem (fun i => ↥(U i)) (fun i => Erdos1162.priority (n i) (U i)) R ∧
      ∀ i x y, ∃ g : U i, g.val x = y)
    (fun n U R hR => ⟨binary_chosen_suffix n U R hR.1,fun i => hR.2 i.succ⟩)
    (fun n U R hR ha hpos hcut hU hB => h b n U R hR ha.1 hpos hcut hU ha.2 hB)
    t n U R hChosen.normal ⟨hChosen,htrans⟩ hpos hcut hU hsum.le
  rw [Nat.card_congr (canonicalFibreEquiv (fun i => ↥(U i)) R)]
  apply hcount.trans
  have hpow : P^t = (2:ℝ)^(D*(t:ℝ)*Real.logb 2 ((b:ℝ)+2)) := by
    dsimp [P]
    rw [show D*(t:ℝ)*Real.logb 2 ((b:ℝ)+2) =
      Real.logb 2 ((b:ℝ)+2)*D*t by ring]
    rw [Real.rpow_mul (by norm_num),Real.rpow_natCast,Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  rw [hpow,← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold quadraticCost terminalError
  rw [hsum]
  have ht' : (t:ℝ) ≤ b := by exact_mod_cast ht
  have hl := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show (1:ℝ) ≤ (b:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) b])
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' hD) hl]

theorem canonical_binary_fixed_word_of_local_count {C : ℕ} {D : ℝ}
    (hD : 0 ≤ D) (h : BinaryChosenLocalCount C D) :
    CanonicalBinaryFixedWordBound C
      (D+(3+2^(2^C)+C^2 : ℕ)+((2^C.factorial : ℕ)+1)) :=
  canonical_binary_fixed_word_of_chosen_history (binary_chosen_history_of_local_count hD h)

end Erdos1162
end M530

noncomputable section M544
namespace Erdos1162

open Equiv MulAction BinaryPermutationGeneration
open AlgebraicNormalForm BinaryMaximalLeadingWidth
open scoped BigOperators

private theorem constant_of_shift_fixed {G I : Type} [Group G] [MulAction G I]
    [IsPretransitive G I] (f : I → ZMod 2) (hf : ∀ g : G,shift g f = f) (x y : I) :
    f x = f y := by
  obtain ⟨g,rfl⟩ := exists_smul_eq G x y
  simpa only [shift_apply,inv_smul_smul] using congrFun (hf g) (g • x)

private theorem constant_of_small_stable_space {G I : Type} [Group G] [MulAction G I]
    [IsPretransitive G I] [Finite I] {A : Submodule (ZMod 2) (I → ZMod 2)}
    (hA : Stable G A) (hdim : Module.finrank (ZMod 2) A ≤ 1)
    {f : I → ZMod 2} (hf : f ∈ A) (x y : I) : f x = f y := by
  classical
  let : Module.Finite (ZMod 2) A := Module.Finite.of_finite
  obtain ⟨b,hb⟩ := finrank_le_one_iff.mp hdim
  have hsingle (v : A) (hv : v ≠ 0) : v = b := by
    obtain ⟨c,hc⟩ := hb v
    rcases (show ∀ c : ZMod 2,c = 0 ∨ c = 1 by decide) c with rfl | rfl
    · exact (hv (by simpa only [zero_smul] using hc.symm)).elim
    · simpa only [one_smul] using hc.symm
  apply constant_of_shift_fixed (G := G) f _ x y
  intro g
  by_cases h0 : f = 0
  · rw [h0,map_zero]
  · have hg0 : shift g f ≠ 0 := by
      intro hz
      apply h0
      funext i
      simpa only [shift_apply,inv_smul_smul,Pi.zero_apply] using congrFun hz (g • i)
    let v : A := ⟨f,hf⟩
    let w : A := ⟨shift g f,hA g f hf⟩
    have hv0 : v ≠ 0 := fun h => h0 (congrArg Subtype.val h)
    have hw0 : w ≠ 0 := fun h => hg0 (congrArg Subtype.val h)
    exact congrArg Subtype.val ((hsingle w hw0).trans (hsingle v hv0).symm)

private def p544_singletonMask (i : Fin 4) : Fin 16 :=
  ⟨(2^i.val) % 16,Nat.mod_lt _ (by decide)⟩

private theorem injective_eval_of_singleton_leading (v : Fin 4 → Fin 16 → ZMod 2)
    (hv : ∀ i, IsLeadingPosition (v i) (p544_singletonMask i)) :
    Function.Injective (fun y => fun i => moebiusTransform (v i) y) := by
  intro x y hxy
  apply digitSet_injective
  ext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hmask : (p544_singletonMask i).val = 2 ^ i.val :=
      (by decide +kernel : ∀ j : Fin 4, (p544_singletonMask j).val = 2 ^ j.val) i
    have hsingle : digitSet (p544_singletonMask i) = {i} :=
      (by decide +kernel : ∀ j : Fin 4, digitSet (p544_singletonMask j) = {j}) i
    have hrest :
        ∑ a ∈ Finset.univ.erase (p544_singletonMask i), v i a * monomialFunction (digitSet a) x =
        ∑ a ∈ Finset.univ.erase (p544_singletonMask i), v i a * monomialFunction (digitSet a) y := by
      apply Finset.sum_congr rfl
      intro a ha
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp ha).1 with hlt | hgt
      · have hsmall (j : Fin 4) (hj : j ∈ digitSet a) : j < i :=
          (val_lt_two_pow_iff a i.val).mp (hmask ▸ hlt) j hj
        have hs : digitSet a ⊆ digitSet x ↔ digitSet a ⊆ digitSet y :=
          ⟨fun h _ hj => (ih _ (hsmall _ hj)).mp (h hj),
            fun h _ hj => (ih _ (hsmall _ hj)).mpr (h hj)⟩
        simp only [monomialFunction_apply, hs]
      · simp only [(hv i).apply_eq_zero_of_lt hgt, zero_mul]
    have he := congrFun hxy i
    change moebiusTransform (v i) x = moebiusTransform (v i) y at he
    rw [moebiusTransform_apply, moebiusTransform_apply,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (p544_singletonMask i)),
      ← Finset.sum_erase_add (f := fun a => v i a * monomialFunction (digitSet a) y)
        _ (Finset.mem_univ (p544_singletonMask i)), hrest] at he
    have hi := mul_right_injective₀ (hv i).apply_ne_zero (add_left_cancel he)
    rw [hsingle, monomialFunction_singleton] at hi
    by_cases hx : i ∈ digitSet x <;> by_cases hy : i ∈ digitSet y <;>
      simp [coordinateFunction_apply, hx, hy] at hi ⊢

namespace CyclicBlockCoordinates

theorem squares_act_trivially_of_singleton_kernel_masks
    {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I] [Fact (Nat.Prime 2)]
    (hU : IsPGroup 2 U) (e : I ≃ Fin 16)
    (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel) (hRank : 4 ≤ normalGenerationNumber N)
    (hSmall : ∀ a ∈ BinaryQuadraticRigidity.attainableLabels
      (ungradedCoordinates e) (F.normalSpace N hN),(digitSet a).card ≤ 1) :
    ∀ g : F.blockPerm.range,g^2 = 1 := by
  classical
  let W := F.normalSpace N hN
  let A := binaryAugmentation F.blockPerm.range W
  let C := ungradedCoordinates e
  let S := leadingSet C W
  let T : Finset (Fin 16) := Finset.univ.filter (fun a => (digitSet a).card ≤ 1)
  have hST : S ⊆ T := by
    intro a ha
    obtain ⟨v,hv,hlead⟩ := mem_leadingSet.mp ha
    have ha' : a ∈ BinaryQuadraticRigidity.attainableLabels C W :=
      (BinaryQuadraticRigidity.mem_attainableLabels C W a).mpr ⟨⟨v,hv⟩,hlead⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a,hSmall a ha'⟩
  have hTcard : T.card = 5 := by decide +kernel
  have hScard : S.card = Module.finrank (ZMod 2) W :=
    card_leadingSet (ungradedCoordinates_injective e) W
  have hWdim : Module.finrank (ZMod 2) W ≤ 5 :=
    hScard ▸ (Finset.card_le_card hST).trans_eq hTcard
  have hRankEq : normalGenerationNumber N + Module.finrank (ZMod 2) A = Module.finrank (ZMod 2) W :=
    F.normalGen_add_finrank_augmentation hU N hN
  have hdisp (g : F.blockPerm.range) (v : W) : shift g v.val + v.val ∈ A :=
    Submodule.subset_span ⟨(g,v),rfl⟩
  have hApos : 0 < Module.finrank (ZMod 2) A := by
    by_contra! hz
    have hA0 : A = ⊥ := by
      symm
      apply Submodule.eq_of_le_of_finrank_le bot_le
      omega
    have hfix (v : W) (g : F.blockPerm.range) : shift g v.val = v.val := by
      have he := hdisp g v
      rw [hA0,Submodule.mem_bot] at he
      funext i
      exact CharTwo.add_eq_zero.mp (congrFun he i)
    let x := e.symm 0
    let ev : W →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj x).comp W.subtype
    have hev : Function.Injective ev := by
      intro v w he
      apply Subtype.ext
      funext y
      have hv := constant_of_shift_fixed v.val (hfix v) y x
      have hw := constant_of_shift_fixed w.val (hfix w) x y
      exact hv.trans (he.trans hw)
    have hw := LinearMap.finrank_le_finrank_of_injective hev
    rw [Module.finrank_self] at hw
    omega
  have hA1 : Module.finrank (ZMod 2) A ≤ 1 := by omega
  have hSTeq : S = T := Finset.eq_of_subset_of_card_le hST (by omega)
  have hsingle (i : Fin 4) : p544_singletonMask i ∈ S := by
    rw [hSTeq]
    exact (by decide +kernel : ∀ i : Fin 4,p544_singletonMask i ∈
      (Finset.univ : Finset (Fin 16)).filter (fun a => (digitSet a).card ≤ 1)) i
  choose v hvW hvLead using fun i => mem_leadingSet.mp (hsingle i)
  have hEval (f : I → ZMod 2) (x : I) : moebiusTransform (C f) (e x) = f x := by
    change moebiusTransform (moebiusTransform (fun j => f (e.symm j))) (e x) = f x
    rw [moebiusTransform_involutive,Equiv.symm_apply_apply]
  have hpoint : Function.Injective (fun x : I => fun i : Fin 4 => v i x) := by
    intro x y he
    apply e.injective
    apply injective_eval_of_singleton_leading (fun i => C (v i)) hvLead
    funext i
    change moebiusTransform (C (v i)) (e x) = moebiusTransform (C (v i)) (e y)
    rw [hEval,hEval]
    exact congrFun he i
  have hAstable : Stable F.blockPerm.range A := by
    let : (relativeBurnsideDenominator N).Normal :=
      inferInstanceAs (Subgroup.normalClosure (relativeBurnsideDefects N)).Normal
    rw [show A = binaryAugmentation F.blockPerm.range (F.normalSpace N hN) from rfl,
      ← F.normalSpace_relativeDenominator_eq_augmentation N hN]
    exact F.normalSpace_stable _ _
  intro g
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change (g^2) • x = x
  apply hpoint
  funext i
  change v i ((g^2) • x) = v i x
  have h := constant_of_small_stable_space hAstable hA1
    (hdisp g⁻¹ ⟨v i,hvW i⟩) (g • x) x
  change (shift g⁻¹ (v i) + v i) (g • x) = (shift g⁻¹ (v i) + v i) x at h
  simp only [Pi.add_apply,shift_apply,inv_inv] at h
  rw [pow_two,mul_smul]
  exact add_right_cancel (h.trans (add_comm _ _))

end CyclicBlockCoordinates
end Erdos1162
end M544

section M610
namespace Erdos1162

open Equiv Filter MulAction WreathProduct

def BoundedCommutativeWreathOrbitStep : Prop :=
  ∀ B m : ℕ, 0 < m → ∃ M : ℕ, 0 < M ∧ ∀ᶠ s : ℕ in atTop,
    ∀ (A D : Type) [Group A] [Group D] [Finite A] [Finite D]
      (Q : Subgroup (Perm (Fin s))), IsPretransitive Q (Fin s) →
      Nat.card D ≤ B → ∀ ρ : A →* WreathProduct D Q (Fin s),
      Function.Injective ρ → Function.Surjective (rightHom.comp ρ) → WreathProduct.SurjectiveOnBlockStabilizers ρ →
      ∀ (N : Subgroup D) [N.Normal], N ≠ ⊥ →
        (∀ K : Subgroup D, K.Normal → K ≤ N → K = ⊥ ∨ K = N) → IsMulCommutative N →
        M*Group.rank ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).range ≤ s →
        ∀ b (J : Subgroup (Perm (Fin b))),
          Nat.card (OrbitQuotientMap J A) ≤ 2^(s*(s+b)/m) *
            Nat.card (OrbitQuotientMap J ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).range)

private theorem exists_nontrivial_minimal_normal (D : Type) [Group D] [Finite D] [Nontrivial D] :
    ∃ N : Subgroup D, N.Normal ∧ N ≠ ⊥ ∧
      ∀ K : Subgroup D, K.Normal → K ≤ N → K = ⊥ ∨ K = N := by
  classical
  let S : Set (Subgroup D) := {N | N.Normal ∧ N ≠ ⊥}
  obtain ⟨N,hN,hmin⟩ := S.toFinite.exists_minimal (show S.Nonempty from ⟨⊤,inferInstance,top_ne_bot⟩)
  refine ⟨N,hN.1,hN.2,fun K hK hKN => ?_⟩
  by_cases h : K = ⊥
  · exact Or.inl h
  · exact Or.inr (le_antisymm hKN (hmin ⟨hK,h⟩ hKN))

theorem bounded_wreath_orbit_comparison
    (hComm : BoundedCommutativeWreathOrbitStep) (B m : ℕ) (hB : 0 < B) (hm : 0 < m) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ s : ℕ in atTop,
      ∀ (A D : Type) [Group A] [Group D] [Finite A] [Finite D]
        (Q : Subgroup (Perm (Fin s))), IsPretransitive Q (Fin s) →
        Nat.card D ≤ B → ∀ ρ : A →* WreathProduct D Q (Fin s),
        Function.Injective ρ → Function.Surjective (rightHom.comp ρ) → WreathProduct.SurjectiveOnBlockStabilizers ρ →
        M*Group.rank A ≤ s → ∀ b (J : Subgroup (Perm (Fin b))),
          Nat.card (OrbitQuotientMap J A) ≤ 2^(s*(s+b)/m) * Nat.card (OrbitQuotientMap J Q) := by
  obtain ⟨M,hM,hComm⟩ := hComm B (m*B) (Nat.mul_pos hm hB)
  refine ⟨M,hM,?_⟩
  filter_upwards [hComm,bounded_semisimple_wreath_budget B (m*B) (Nat.mul_pos hm hB)] with s hc hb
  have main (n : ℕ) :
      ∀ (A D : Type) [Group A] [Group D] [Finite A] [Finite D]
        (Q : Subgroup (Perm (Fin s))), IsPretransitive Q (Fin s) →
        Nat.card D = n → n ≤ B → ∀ ρ : A →* WreathProduct D Q (Fin s),
        Function.Injective ρ → Function.Surjective (rightHom.comp ρ) → WreathProduct.SurjectiveOnBlockStabilizers ρ →
        M*Group.rank A ≤ s → ∀ b (J : Subgroup (Perm (Fin b))),
          Nat.card (OrbitQuotientMap J A) ≤ 2^(n*(s*(s+b)/(m*B))) *
            Nat.card (OrbitQuotientMap J Q) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A D _ _ _ _ Q htrans hD hn ρ hρ htop hfull hRank b J
      rcases subsingleton_or_nontrivial D with hsub | hnon
      · let := hsub
        let f := rightHom.comp ρ
        have hf : Function.Injective f := by
          intro a b h
          apply hρ
          exact SemidirectProduct.ext (Subsingleton.elim _ _) h
        rw [orbit_quotient_maps_congr J (MulEquiv.ofBijective f ⟨hf,htop⟩)]
        exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      · let := hnon
        obtain ⟨N,hN,hNb,hmin⟩ := exists_nontrivial_minimal_normal D
        let := hN
        let φ := QuotientGroup.mk' N
        let f := (WreathProduct.map φ).comp ρ
        have hlt : Nat.card (D ⧸ N) < n := by
          rw [← hD,← N.index_eq_card,← N.index_mul_card]
          exact lt_mul_of_one_lt_right (by rw [N.index_eq_card]; exact Nat.card_pos)
            (N.one_lt_card_iff_ne_bot.mpr hNb)
        have hNextTop : Function.Surjective (rightHom.comp f.range.subtype) := by
          intro q
          obtain ⟨a,ha⟩ := htop q
          exact ⟨f.rangeRestrict a,ha⟩
        have hNextFull : WreathProduct.SurjectiveOnBlockStabilizers f.range.subtype :=
          (hfull.map_comp (QuotientGroup.mk'_surjective N)).range_subtype
        have hRankNext : M*Group.rank f.range ≤ s :=
          (Nat.mul_le_mul_left M
            (Group.rank_le_of_surjective f.rangeRestrict f.rangeRestrict_surjective)).trans hRank
        let z := s*(s+b)/(m*B)
        have hstep : Nat.card (OrbitQuotientMap J A) ≤
            2^z * Nat.card (OrbitQuotientMap J f.range) := by
          by_cases hab : IsMulCommutative N
          · exact hc A D Q htrans (hD.le.trans hn) ρ hρ htop hfull N hNb hmin hab hRankNext b J
          · obtain ⟨C⟩ := nonempty_directPowerDecomposition_of_minimal N hab hmin
            have he : φ.ker = N := QuotientGroup.ker_mk' N
            let C' : DirectPowerDecomposition φ.ker :=
              { n := C.n
                n_pos := C.n_pos
                T := C.T
                equiv := (MulEquiv.subgroupCongr he).trans C.equiv }
            have horder : Nat.card φ.ker ≤ B := φ.ker.card_le_card_group.trans (hD.le.trans hn)
            have h := bounded_wreath_semisimple_compression_maps_le ρ φ hρ hfull C' horder J
            rw [Nat.card_fin] at h
            exact h.trans (Nat.mul_le_mul_right _ (hb b))
        have hNext := ih (Nat.card (D ⧸ N)) hlt f.range (D ⧸ N) Q htrans rfl
          (hlt.le.trans hn) f.range.subtype Subtype.val_injective hNextTop hNextFull hRankNext b J
        calc
          _ ≤ 2^z * Nat.card (OrbitQuotientMap J f.range) := hstep
          _ ≤ 2^z * (2^(Nat.card (D ⧸ N)*z)*Nat.card (OrbitQuotientMap J Q)) :=
            Nat.mul_le_mul_left _ hNext
          _ ≤ _ := by
            rw [← mul_assoc,← pow_add]
            apply Nat.mul_le_mul_right
            apply Nat.pow_le_pow_right (by decide)
            rw [Nat.add_comm z,← Nat.succ_mul]
            exact Nat.mul_le_mul_right z hlt
  intro A D _ _ _ _ Q ht hD ρ hρ htop hfull hRank b J
  apply (main (Nat.card D) A D Q ht rfl hD ρ hρ htop hfull hRank b J).trans
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le hm).mpr
  let z := s*(s+b)/(m*B)
  calc
    Nat.card D*z*m ≤ B*z*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hD)
    _ = z*(m*B) := by ring
    _ ≤ _ := Nat.div_mul_le_self _ _

end Erdos1162
end M610

section M635
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

theorem uniform_primitive_order_budget :
    ∃ q : ℕ → ℕ, BlockOrderLogSublinear q ∧ UniformPrimitiveOrderBudget q := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (two_pretransitive_order_le_budget.and (eventually_ge_atTop 5))
  let q (w : ℕ) := if w < N then w.factorial else (3+1)*primitiveOrderBudget w
  have hq : BlockOrderLogSublinear q := by
    intro ε hε
    filter_upwards [primitive_order_block_budget_mul 3 ε hε, eventually_ge_atTop N] with w hw hNw
    simpa only [q,ite_eq_right (not_lt.mpr hNw)] using hw
  refine ⟨q,hq,uniform_primitive_order_budget_of_labelled ?_⟩
  intro w U hU _
  let : IsPreprimitive U (Fin w) := hU
  by_cases h : w < N
  · left
    rw [show q w = w.factorial from ite_eq_left h]
    have hcard := Nat.card_le_card_of_injective (Subtype.val : U → Perm (Fin w)) Subtype.val_injective
    rw [Nat.card_perm,Nat.card_fin] at hcard
    exact hcard.trans (Nat.lt_two_pow_self (n := w.factorial)).le
  · rw [show q w = (3+1)*primitiveOrderBudget w from ite_eq_right h]
    by_cases htwo : IsMultiplyPretransitive U (Fin w) 2
    · by_cases ha : alternatingGroup (Fin w) ≤ U
      · exact Or.inr ⟨(hN w (Nat.le_of_not_gt h)).2,ha⟩
      · exact Or.inl (((hN w (Nat.le_of_not_gt h)).1 U htwo ha).trans
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3+1))))
    · have hw : 3 ≤ Fintype.card (Fin w) := by
        rw [Fintype.card_fin]
        exact (by decide : 3 ≤ 5).trans (hN w (Nat.le_of_not_gt h)).2
      have hb := babai_card_le_of_uniprimitive (G := U) hw htwo
      rw [Nat.card_fin] at hb
      exact Or.inl (hb.trans (babai_power_le_primitive_order_budget w))

theorem large_primitive_order_dichotomy : LargePrimitiveOrderDichotomy := by
  obtain ⟨q,hq,hU⟩ := uniform_primitive_order_budget
  exact large_primitive_order_dichotomy_of_uniform hq hU

theorem large_primitive_orbit_recurrence :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n,
      HasTransitiveOrbitWith w (fun U => IsPreprimitive U (Fin w)) H) ≤
        2*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) :=
  large_primitive_orbit_recurrence_of_order_dichotomy large_primitive_order_dichotomy

end Erdos1162
end M635

section M661
namespace Erdos1162

open WreathProduct MulAction

theorem wreath_compressed_image_pretransitive {P T Q I : Type} [Group P] [Group T] [Group Q]
    [MulAction Q I] [IsPretransitive Q I] (φ : P →* T) (hφ : Function.Surjective φ)
    (H : Subgroup (WreathProduct P Q I))
    (ht : Function.Surjective (fun u : H => u.val.right))
    (hfull : WreathProduct.SurjectiveOnBlockStabilizers H.subtype) :
    ∀ a b : T × I, ∃ u : H.map (WreathProduct.map φ), u.val • a = b := by
  intro ⟨a,i⟩ ⟨b,j⟩
  obtain ⟨q,hq⟩ := MulAction.exists_smul_eq Q i j
  obtain ⟨g,hg⟩ := ht q
  change g.val.right = q at hg
  let π := WreathProduct.map (Q := Q) (I := I) φ
  let c := b*(φ (g.val.left j)*a)⁻¹
  obtain ⟨d,hd⟩ := hφ c
  obtain ⟨⟨k,hk⟩,he⟩ := hfull j d
  change k.val.right • j = j at hk
  change k.val.left j = d at he
  refine ⟨⟨π (k*g).val,⟨(k*g).val,(k*g).property,rfl⟩⟩,?_⟩
  have h₁ : (k*g).val.right • i = j := by
    change (k.val.right*g.val.right) • i = j
    rw [mul_smul,hg,hq,hk]
  have h₂ : k.val.right⁻¹ • j = j := inv_smul_eq_iff.mpr hk.symm
  apply Prod.ext
  · change φ ((k*g).val.left ((k*g).val.right • i))*a = b
    rw [h₁]
    change φ (k.val.left j*g.val.left (k.val.right⁻¹ • j))*a = b
    rw [h₂,he,map_mul,hd]
    dsimp only [c]
    group
  · exact h₁

theorem card_full_simple_wreath_preimages_le
    {P T Q I S : Type} [Group P] [Group T] [Group Q] [MulAction Q I] [IsPretransitive Q I]
    [Finite P] [Finite T] [Finite Q] [Finite I] [Group S] [Finite S] [IsSimpleGroup S]
    (φ : P →* T) (eK : φ.ker ≃* S) (hZ : IsCenterless S)
    (L : Subgroup (WreathProduct T Q I)) (i₀ : I)
    (htrans : ∀ i : I, ∃ z : L, z.val.right • i₀ = i) :
    Nat.card {H : Subgroup (WreathProduct P Q I) //
      H.map (WreathProduct.map φ) = L ∧ WreathProduct.SurjectiveOnBlockStabilizers H.subtype ∧
        Function.Surjective (fun u : H => u.val.right)} ≤
      Nat.card P ^ (Nat.card I + Nat.log 2 (Nat.card L)) +
        (Nat.card I * Nat.card (MulAut S))^Nat.card I := by
  classical
  let W := WreathProduct P Q I
  let π : W →* WreathProduct T Q I := WreathProduct.map φ
  let X := {H : Subgroup W // H.map π = L ∧ WreathProduct.SurjectiveOnBlockStabilizers H.subtype ∧
    Function.Surjective (fun u : H => u.val.right)}
  let trivialKernel (H : X) := subgroupKernelRestriction π H.val = ⊥
  let e := (wreath_base_kernel_equiv (Q := Q) (I := I) φ).trans
    (MulEquiv.piCongrRight (fun _ : I => eK))
  let f (H : {H : X // trivialKernel H}) :
      {H : Subgroup W // H.map π = L ∧ subgroupKernelRestriction π H = ⊥} :=
    ⟨H.val.val,H.val.property.1,H.property⟩
  let g (H : {H : X // ¬ trivialKernel H}) :
      {H : Subgroup W // H.map π = L ∧
        IsFullSubdirect ((subgroupKernelRestriction π H).map e.toMonoidHom)} :=
    ⟨H.val.val,H.val.property.1,
      wreath_sign_kernel_full_subdirect φ eK H.val.val H.val.property.2.2 H.val.property.2.1 H.property⟩
  have hf : Function.Injective f := by
    intro H H' he
    have he' := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext he')
  have hg : Function.Injective g := by
    intro H H' he
    have he' := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext he')
  change Nat.card X ≤ _
  rw [← Nat.card_congr (Equiv.sumCompl trivialKernel),Nat.card_sum]
  exact Nat.add_le_add
    ((Nat.card_le_card_of_injective f hf).trans (card_trivial_wreath_preimages_le φ L i₀ htrans))
    ((Nat.card_le_card_of_injective g hg).trans (card_full_subdirect_preimages_le hZ π e L))

end Erdos1162
end M661

section M703
open Equiv Filter

namespace Erdos1162

theorem hasRealizedCriticalProfile_of_evenOrbitCharts {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (hn : Even n) (hH : HasEvenCriticalOrbitCharts H) :
    HasRealizedCriticalProfile n H := by
  obtain ⟨R, hR⟩ := hn
  have hn : n = 2*R := by omega
  clear hR
  cases hn
  rw [hasRealizedCriticalProfile_iff_raw]
  obtain ⟨p,label,J,hJ,hReal⟩ := exists_even_profileProductChart H hH
  let F (r : ℕ) (ε : Bool) :=
    ∃ (he : 2*r+ε.toNat = 2*R) (s : ↥(profileFiber r ε))
      (u : (Σ i : ProfileBlock ε s.val, Fin (profileOrbitDegree i.1)) ≃ Fin (2*r+ε.toNat))
      (K : Subgroup (ProfileActionProduct s)), HasFullProfileProductProjections s K ∧
        subgroupDegreeEquiv he (K.map (profileProductChartHom s u)) = H
  have hf : F R false := ⟨rfl,p,label,J,hJ,hReal⟩
  have hR' : (2*R)/2 = R := by omega
  have hpar : decide ((2*R)%2=1) = false := by simp
  have h := show F ((2*R)/2) (decide ((2*R)%2=1)) from by rw [hR',hpar]; exact hf
  obtain ⟨_,s,u,K,hK,h⟩ := h
  exact ⟨s,u,K,hK,h⟩

theorem even_noncanonical_orbit_profile_polynomial (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (fun H => HasEvenCriticalOrbitCharts H ∧
        H ∉ Set.range (configurationEmbedding n)) ≤ K/((n+1:ℕ):ℝ)^k := by
  obtain ⟨K,hK,h⟩ := even_noncanonical_realized_profile_polynomial k
  refine ⟨K,hK, ?_⟩
  filter_upwards [h] with n h
  intro hn
  apply le_trans ?_ (h hn)
  rw [subgroupFamilyRatio, subgroupFamilyRatio]
  apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos n).le
  let f (H : {H : Subgroup (Perm (Fin n)) // HasEvenCriticalOrbitCharts H ∧
      H ∉ Set.range (configurationEmbedding n)}) :
      {H : Subgroup (Perm (Fin n)) // HasRealizedCriticalProfile n H ∧
        H ∉ Set.range (configurationEmbedding n)} :=
    ⟨H.val, hasRealizedCriticalProfile_of_evenOrbitCharts H.val hn H.property.1, H.property.2⟩
  exact_mod_cast Nat.card_le_card_of_injective f
    (fun _ _ he => Subtype.ext (congrArg (fun v => v.val) he))

end Erdos1162
end M703

section M707
open Equiv MulAction
open scoped BigOperators

namespace Erdos1162

noncomputable def actualOrbitCount {n : ℕ} (H : Subgroup (Perm (Fin n))) (d : ℕ) : ℕ :=
  Nat.card {o : orbitRel.Quotient H (Fin n) // Nat.card o.orbit = d}

def HasBinaryOrbitFactors {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∀ o : orbitRel.Quotient H (Fin n), IsPGroup 2 (transitiveConstituent H o)

theorem hasBinaryOrbitFactors_iff_isPGroup {n : ℕ} (H : Subgroup (Perm (Fin n))) :
    HasBinaryOrbitFactors H ↔ IsPGroup 2 H := by
  constructor
  · intro h
    classical
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : Fintype (orbitRel.Quotient H (Fin n)) := Fintype.ofFinite _
    choose k hk using fun o => (h o).exists_card_eq
    have hproduct : IsPGroup 2 (∀ o : orbitRel.Quotient H (Fin n),
        transitiveConstituent H o) := by
      apply IsPGroup.of_card (n := ∑ o, k o)
      simp only [Nat.card_pi, hk, Finset.prod_pow_eq_pow_sum]
    exact hproduct.of_injective (simultaneousRestriction H (Fin n))
      (simultaneousRestriction_injective (G := H))
  · intro h o
    exact h.of_surjective (toTransitiveConstituent H o) (toTransitiveConstituent_surjective o)

def IsDirectFixedPointFreeBinary {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  IsPGroup 2 H ∧ ∀ x : Fin n, ∃ g : H, g.val x ≠ x

def IsDirectNoncriticalBinary {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  IsDirectFixedPointFreeBinary H ∧ ¬ HasEvenCriticalOrbitCover H

def IsFullThreePointOrbit {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (o : orbitRel.Quotient H (Fin n)) : Prop :=
  Nat.card o.orbit = 3 ∧ transitiveConstituent H o = ⊤

theorem isFullThreePointOrbit_iff_relabel {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (o : orbitRel.Quotient H (Fin n)) :
    IsFullThreePointOrbit o ↔ ∃ e : Fin 3 ≃ o.orbit,
      (symmetricBlock 3).map e.permCongrHom.toMonoidHom = transitiveConstituent H o := by
  constructor
  · rintro ⟨hcard, htop⟩
    let e : Fin 3 ≃ o.orbit := (Finite.equivFinOfCardEq hcard).symm
    exact ⟨e, (Subgroup.map_top_of_surjective _ e.permCongrHom.surjective).trans htop.symm⟩
  · rintro ⟨e, he⟩
    exact ⟨(Nat.card_congr e.symm).trans (Nat.card_fin 3),
      he.symm.trans (Subgroup.map_top_of_surjective _ e.permCongrHom.surjective)⟩

def FitsDirectMarkerProfile {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∀ o : orbitRel.Quotient H (Fin n),
    IsPGroup 2 (transitiveConstituent H o) ∨ IsFullThreePointOrbit o

def HasDirectPositiveMarkerDefect {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  FitsDirectMarkerProfile H ∧ 1 ≤ (actualOrbitCount H 3 + actualOrbitCount H 1 - n % 2) / 2

theorem orbit_card_pow_two_of_binary {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (o : orbitRel.Quotient H (Fin n)) (h : IsPGroup 2 (transitiveConstituent H o)) :
    ∃ k : ℕ, Nat.card o.orbit = 2 ^ k := by
  let u : o.orbit := ⟨o.out, (orbitRel.Quotient.mem_orbit).mpr (Quotient.out_eq' o)⟩
  let : IsPretransitive (transitiveConstituent H o) o.orbit := by
    constructor
    intro x y
    obtain ⟨g, hg⟩ := exists_smul_eq H x y
    exact ⟨toTransitiveConstituent H o g, hg⟩
  obtain ⟨k, hk⟩ := h.card_orbit u
  rw [orbit_eq_univ, Nat.card_univ] at hk
  exact ⟨k, hk⟩

theorem FitsDirectMarkerProfile.orbitCount_modEq {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (h : FitsDirectMarkerProfile H) :
    n ≡ actualOrbitCount H 3 + actualOrbitCount H 1 [MOD 2] := by
  classical
  let I := orbitRel.Quotient H (Fin n)
  let : Fintype I := Fintype.ofFinite _
  let indicator (d : ℕ) (o : I) : ℕ := if Nat.card o.orbit = d then 1 else 0
  have hindicator (d : ℕ) : ∑ o : I, indicator d o = actualOrbitCount H d := by
    let S : Finset I := Finset.univ.filter (fun o => Nat.card o.orbit = d)
    have hS (o : I) : o ∈ S ↔ Nat.card o.orbit = d := by simp only [S, Finset.mem_filter,
      Finset.mem_univ, true_and]
    calc
      _ = S.card := by
        simp only [indicator, S, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      _ = _ := by
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr (Equiv.subtypeEquivRight hS)
  have htotal : ∑ o : I, Nat.card o.orbit = n := by
    simpa only [Nat.card_sigma, Nat.card_fin] using
      Nat.card_congr (selfEquivSigmaOrbits' H (Fin n)).symm
  have hterm (o : I) : Nat.card o.orbit ≡ indicator 3 o + indicator 1 o [MOD 2] := by
    rcases h o with hb | hm
    · obtain ⟨k, hk⟩ := orbit_card_pow_two_of_binary o hb
      cases k with
      | zero =>
        simp only [indicator, hk, pow_zero]
        decide
      | succ k =>
        have hd : 2 ∣ Nat.card o.orbit := by
          rw [hk, pow_succ]
          exact dvd_mul_left 2 (2 ^ k)
        have h1 : Nat.card o.orbit ≠ 1 := by omega
        have h3 : Nat.card o.orbit ≠ 3 := by omega
        simpa only [indicator, ite_eq_right h1, ite_eq_right h3, add_zero] using Nat.modEq_zero_iff_dvd.mpr hd
    · simp only [indicator, hm.1]
      decide
  have hs := Nat.ModEq.sum (s := (Finset.univ : Finset I)) (fun o _ => hterm o)
  rwa [htotal, Finset.sum_add_distrib, hindicator, hindicator] at hs

theorem orbit_card_ne_of_actualOrbitCount_eq_zero {n : ℕ}
    {H : Subgroup (Perm (Fin n))} {d : ℕ} (h : actualOrbitCount H d = 0)
    (o : orbitRel.Quotient H (Fin n)) : Nat.card o.orbit ≠ d := by
  intro hd
  have hpos : 0 < actualOrbitCount H d := by
    unfold actualOrbitCount
    exact Nat.card_pos_iff.mpr ⟨⟨⟨o, hd⟩⟩, inferInstance⟩
  exact (Nat.ne_of_gt hpos) h

theorem FitsDirectMarkerProfile.isDirectFixedPointFreeBinary_of_zero_defect {n : ℕ}
    {H : Subgroup (Perm (Fin n))} (heven : Even n) (h : FitsDirectMarkerProfile H)
    (hzero : ¬ HasDirectPositiveMarkerDefect H) : IsDirectFixedPointFreeBinary H := by
  classical
  obtain ⟨r, hr⟩ := heven
  have hsmall : ¬ 1 ≤ (actualOrbitCount H 3 + actualOrbitCount H 1 - n % 2) / 2 :=
    fun hp => hzero ⟨h, hp⟩
  have hparity := h.orbitCount_modEq
  change n % 2 = (actualOrbitCount H 3 + actualOrbitCount H 1) % 2 at hparity
  have h1 : actualOrbitCount H 1 = 0 := by omega
  have h3 : actualOrbitCount H 3 = 0 := by omega
  refine ⟨(hasBinaryOrbitFactors_iff_isPGroup H).mp ?_, ?_⟩
  · intro o
    rcases h o with hb | hm
    · exact hb
    · exact (orbit_card_ne_of_actualOrbitCount_eq_zero h3 o hm.1).elim
  · intro x
    by_contra! hx
    let o : orbitRel.Quotient H (Fin n) := Quotient.mk'' x
    have hf : x ∈ fixedPoints H (Fin n) := mem_fixedPoints.mpr hx
    apply orbit_card_ne_of_actualOrbitCount_eq_zero h1 o
    rw [show o.orbit = orbit H x from rfl, Nat.card_eq_fintype_card]
    exact mem_fixedPoints_iff_card_orbit_eq_one.mp hf

end Erdos1162
end M707

section M731
open Equiv

namespace Erdos1162

noncomputable def criticalCyclicFourChartHom {r a : ℕ}
    (u : Fin (4*a) ↪ Fin (2*r+4*a))
    (p : ↥(profileFiber r false)) (l : ProfileLayout false p.val) :
    ProfileActionProduct p × CyclicFourPower a →* Perm (Fin (2*r+4*a)) :=
  (placeCyclicFourPacket u).comp
    ((profileProductChartHom p (profilePointLabel p l)).prodMap (MonoidHom.id _))

def HasRealizedMixedEvenCriticalProfile (r a : ℕ)
    (H : Subgroup (Perm (Fin (2*r+4*a)))) : Prop :=
  ∃ (u : Fin (4*a) ↪ Fin (2*r+4*a)) (p : ↥(profileFiber r false))
    (l : ProfileLayout false p.val) (J : Subgroup (ProfileActionProduct p × CyclicFourPower a)),
    HasFullMixedEvenCriticalProjections p a J ∧
      J.map (criticalCyclicFourChartHom u p l) = H

private theorem exists_exterior_preimage {b v : ℕ}
    (u : Fin v ↪ Fin (b+v)) {x : Fin (b+v)} (hx : x ∉ Set.range u) :
    ∃ j : Fin b, supportChart u (.inr j) = x := by
  obtain ⟨j,rfl⟩ := (supportChart u).surjective x
  cases j with
  | inl i => exact False.elim (hx ⟨i,(supportChart_inl u i).symm⟩)
  | inr i => exact ⟨i,rfl⟩

private theorem placeCyclicFourPacket_apply_outside {b a : ℕ}
    (u : Fin (4*a) ↪ Fin (b+4*a)) (g : Perm (Fin b) × MulZMod4Pow a) (j : Fin b) :
    placeCyclicFourPacket u g (supportChart u (.inr j)) = supportChart u (.inr (g.1 j)) :=
  supportAction_apply_exterior u (cyclicFourPacketPerm a).range
    (g.1,(cyclicFourPacketPerm a).rangeRestrict g.2) j

private theorem placeCyclicFourPacket_apply_inside {b a : ℕ}
    (u : Fin (4*a) ↪ Fin (b+4*a)) (g : Perm (Fin b) × MulZMod4Pow a) (i : Fin (4*a)) :
    placeCyclicFourPacket u g (u i) = u (cyclicFourPacketPerm a g.2 i) :=
  supportAction_apply u (cyclicFourPacketPerm a).range
    (g.1,(cyclicFourPacketPerm a).rangeRestrict g.2) i

private theorem mixed_exterior_has_even_critical_cover {r a : ℕ}
    (H : Subgroup (Perm (Fin (2*r+4*a)))) (u : Fin (4*a) ↪ Fin (2*r+4*a))
    (hH : H ≤ (placeCyclicFourPacket u).range)
    (hcover : ∀ x : Fin (2*r+4*a), x ∉ Set.range u →
      ∃ (i : Fin 6) (v : Fin (profileOrbitDegree i) ↪ Fin (2*r+4*a)),
        i.val < 4 ∧ x ∈ Set.range v ∧ InducesLocalAction H v (profileBlock i).group) :
    HasEvenCriticalOrbitCover ((H.comap (placeCyclicFourPacket u)).map
      (MonoidHom.fst (Perm (Fin (2*r))) (MulZMod4Pow a))) := by
  classical
  let f := placeCyclicFourPacket u
  let L := H.comap f
  let K := L.map (MonoidHom.fst (Perm (Fin (2*r))) (MulZMod4Pow a))
  let s := supportChart u
  have hs : Function.Injective s := s.injective
  have stay (g : Perm (Fin (2*r+4*a))) (hg : g ∈ H) :
      Set.MapsTo g (Set.range u) (Set.range u) := by
    obtain ⟨z,rfl⟩ := hH hg
    rintro _ ⟨i,rfl⟩
    exact ⟨_,(placeCyclicFourPacket_apply_inside u z i).symm⟩
  change HasEvenCriticalOrbitCover K
  intro x
  have hx : s (.inr x) ∉ Set.range u := by
    rintro ⟨j,hj⟩
    exact Sum.inl_ne_inr (hs ((supportChart_inl u j).trans hj))
  obtain ⟨i,v,hi,⟨j,hj⟩,hv⟩ := hcover (s (.inr x)) hx
  have hout (k : Fin (profileOrbitDegree i)) : v k ∉ Set.range u := by
    intro hk
    obtain ⟨p,hp⟩ := (profileBlock i).transitive k j
    obtain ⟨g,hg,hgv⟩ := hv.2 p
    apply hx
    rw [← hj,← hp,← hgv k]
    exact stay g hg hk
  choose w hw using fun k => exists_exterior_preimage u (hout k)
  let e : Fin (profileOrbitDegree i) ↪ Fin (2*r) :=
    ⟨w, fun k k' h => v.injective ((hw k).symm.trans ((congrArg (fun y => s (.inr y)) h).trans (hw k')))⟩
  refine ⟨i,e,hi,⟨j,?_⟩,?_⟩
  · exact Sum.inr.inj (hs ((hw j).trans hj))
  constructor
  · rintro k ⟨g,hg,rfl⟩
    obtain ⟨p,hp⟩ := hv.1 (f g) hg
    refine ⟨p,fun t => ?_⟩
    apply Sum.inr.inj
    apply hs
    change s (.inr (g.1 (w t))) = s (.inr (w (p.val t)))
    rw [← placeCyclicFourPacket_apply_outside u g (w t),hw t,hw (p.val t)]
    exact hp t
  · intro p
    obtain ⟨g,hg,hp⟩ := hv.2 p
    obtain ⟨z,hz⟩ := hH hg
    have hzL : z ∈ L := by
      change placeCyclicFourPacket u z ∈ H
      rwa [hz]
    refine ⟨z.1,⟨z,hzL,rfl⟩,fun t => ?_⟩
    apply Sum.inr.inj
    apply hs
    change s (.inr (z.1 (w t))) = s (.inr (w (p.val t)))
    rw [← placeCyclicFourPacket_apply_outside u z (w t),hw t,hw (p.val t),hz]
    exact hp t

theorem exists_criticalCyclicFourProfileChart {r a : ℕ}
    (H : Subgroup (Perm (Fin (2*r+4*a)))) (u : Fin a × MulZMod4 ↪ Fin (2*r+4*a))
    (hact : ∀ g ∈ H, ∀ i, ∃ t : MulZMod4, ∀ z, g (u (i,z)) = u (i,t*z))
    (hfull : ∀ i t, ∃ g ∈ H, ∀ z, g (u (i,z)) = u (i,t*z))
    (hcover : ∀ x : Fin (2*r+4*a), x ∉ Set.range u →
      ∃ (i : Fin 6) (v : Fin (profileOrbitDegree i) ↪ Fin (2*r+4*a)),
        i.val < 4 ∧ x ∈ Set.range v ∧ InducesLocalAction H v (profileBlock i).group) :
    HasRealizedMixedEvenCriticalProfile r a H := by
  classical
  let e := cyclicFourPacketLabels a
  let v := e.symm.toEmbedding.trans u
  have hv (i : Fin a) (z : MulZMod4) : v (e (i,z)) = u (i,z) := by
    change u (e.symm (e (i,z))) = u (i,z)
    rw [e.symm_apply_apply]
  let f := placeCyclicFourPacket v
  have hH : H ≤ f.range := by
    intro g hg
    choose t ht using hact g hg
    let c : MulZMod4Pow a := Multiplicative.ofAdd (fun i => (t i).toAdd)
    have hc (k : Fin (4*a)) : g (v k) = v (cyclicFourPacketPerm a c k) := by
      obtain ⟨⟨i,z⟩,rfl⟩ := e.surjective k
      change g (v (e (i,z))) = v (cyclicFourPacketPerm a c (cyclicFourPacketLabels a (i,z)))
      rw [cyclicFourPacketPerm_apply]
      exact (congrArg g (hv i z)).trans ((ht i z).trans (hv i (t i*z)).symm)
    obtain ⟨k,hk⟩ := exists_supportAction v (cyclicFourPacketPerm a).range g
      ((cyclicFourPacketPerm a).rangeRestrict c) hc
    exact ⟨(k,c),hk⟩
  let L := H.comap f
  let K := L.map (MonoidHom.fst (Perm (Fin (2*r))) (MulZMod4Pow a))
  have hcover' : HasEvenCriticalOrbitCover K := by
    apply mixed_exterior_has_even_critical_cover H v hH
    intro x hx
    apply hcover x
    rintro ⟨⟨i,z⟩,rfl⟩
    exact hx ⟨e (i,z),hv i z⟩
  obtain ⟨p,lab,J,hJ,heq⟩ := exists_even_profileProductChart K hcover'.hasOrbitCharts
  obtain ⟨l,P,hP,hPmap⟩ := exists_normalized_profileProductChart p lab J hJ
  rw [heq] at hPmap
  let q := profileProductChartHom p (profilePointLabel p l)
  let f' := q.prodMap (MonoidHom.id (CyclicFourPower a))
  have hPq : P.map q = K := hPmap
  have hxLift (x : L) : ∃ y : P, q y.val = x.val.1 := by
    have hmem : x.val.1 ∈ P.map q := hPq.symm ▸ ⟨x.val,x.property,rfl⟩
    obtain ⟨y,hy,he⟩ := hmem
    exact ⟨⟨y,hy⟩,he⟩
  have hLift : L ≤ f'.range := by
    intro x hx
    obtain ⟨y,hy⟩ := hxLift ⟨x,hx⟩
    exact ⟨(y.val,x.2),Prod.ext hy rfl⟩
  let W := L.comap f'
  refine ⟨v,p,l,W,⟨?_,?_⟩,?_⟩
  · intro i t
    obtain ⟨y,hy⟩ := hP i t
    have hmem : q y.val ∈ K := hPq ▸ ⟨y.val,y.property,rfl⟩
    obtain ⟨x,hx,he⟩ := hmem
    exact ⟨⟨(y.val,x.2),show f' (y.val,x.2) ∈ L from
      (Prod.ext he.symm rfl : f' (y.val,x.2) = x).symm ▸ hx⟩,hy⟩
  · intro i t
    obtain ⟨g,hg,hgact⟩ := hfull i (Multiplicative.ofAdd t)
    obtain ⟨x,hx⟩ := hH hg
    have hxL : x ∈ L := by
      change f x ∈ H
      rwa [hx]
    obtain ⟨y,hy⟩ := hxLift ⟨x,hxL⟩
    refine ⟨⟨(y.val,x.2),show f' (y.val,x.2) ∈ L from
      (Prod.ext hy rfl : f' (y.val,x.2) = x).symm ▸ hxL⟩,?_⟩
    have hxe := placeCyclicFourPacket_apply_inside v x (e (i,1))
    change f x (v (e (i,1))) =
      v (cyclicFourPacketPerm a x.2 (cyclicFourPacketLabels a (i,1))) at hxe
    rw [hx,cyclicFourPacketPerm_apply] at hxe
    change g (v (e (i,1))) = v (e (i,Multiplicative.ofAdd (x.2.toAdd i)*1)) at hxe
    rw [hv,hv,hgact,mul_one,mul_one] at hxe
    exact congrArg Multiplicative.toAdd (congrArg Prod.snd (u.injective hxe)).symm
  · change W.map (f.comp f') = H
    rw [← Subgroup.map_map, Subgroup.map_comap_eq_self hLift,
      Subgroup.map_comap_eq_self hH]

end Erdos1162
end M731

section M754
open scoped BigOperators Classical

namespace Erdos1162

private abbrev MixedProfileSubgroups {r : ℕ} (p : ↥(profileFiber r false)) (a : ℕ) :=
  {J : Subgroup (ProfileActionProduct p × CyclicFourPower a) //
    HasFullMixedEvenCriticalProjections p a J}

private theorem mixed_profile_quadratic_rank {r : ℕ} (p : ↥(profileFiber r false)) :
    2*Fintype.card (EvenQuadraticBlock p) ≤ r := by
  have he : Module.finrank (ZMod 2) (EvenCriticalFreeCoordinates p) +
      ∑ i : EvenQuadraticBlock p, Module.finrank (ZMod 2)
        (Fin (profileOrbitRank i.val.1) → (ZMod 2)) = r := by
    simpa only [Module.finrank_pi,Fintype.card_fin,Module.finrank_prod,
      Module.finrank_pi_fintype] using (evenCriticalQuotientChart p).finrank_eq.symm
  have h : 2*Fintype.card (EvenQuadraticBlock p) ≤
      ∑ i : EvenQuadraticBlock p, Module.finrank (ZMod 2) (Fin (profileOrbitRank i.val.1) → (ZMod 2)) := by
    calc
      _ = ∑ _i : EvenQuadraticBlock p, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => profile_quadratic_block_two_le_rank i.val.1 i.property
  exact h.trans ((Nat.le_add_left _ _).trans_eq he)

private theorem mixed_profile_card_le_full {r a : ℕ} (p : ↥(profileFiber r false)) :
    Nat.card (MixedProfileSubgroups p a) ≤ Nat.card
      (FullMixedCyclicFourSubgroup (mixedEvenCriticalBinaryQuotient p a)
        (mixedEvenCriticalQuotientChart p a)) := by
  let f := mixedEvenCriticalBinaryQuotient p a
  let e := mixedEvenCriticalQuotientChart p a
  let code (J : MixedProfileSubgroups p a) : FullMixedCyclicFourSubgroup f e := by
    refine ⟨J.val,?_,?_⟩
    · intro i v
      obtain ⟨g,hg⟩ := ZMod.castHom_surjective (by decide : 2 ∣ 4) v
      obtain ⟨x,hx⟩ := J.property.2 i g
      change x.val.2.toAdd i = g at hx
      refine ⟨x,?_⟩
      change (mixedEvenCriticalQuotientChart p a (mixedEvenCriticalBinaryQuotient p a x.val).toAdd).1.2 i = v
      rw [mixedEvenCriticalQuotientChart_apply_quotient]
      change (cyclicFourPacketParity a x.val.2).toAdd i = v
      rw [cyclicFourPacketParity_apply,hx]
      exact hg
    · intro i v
      obtain ⟨g,hg⟩ := (profileBlock i.val.1).quotient_surjective (Multiplicative.ofAdd v)
      obtain ⟨x,hx⟩ := J.property.1 i.val g
      change x.val.1 i.val = g at hx
      refine ⟨x,?_⟩
      change (mixedEvenCriticalQuotientChart p a (mixedEvenCriticalBinaryQuotient p a x.val).toAdd).2 i = v
      rw [mixedEvenCriticalQuotientChart_apply_quotient,evenCriticalQuotientChart_snd_apply]
      change configurationProjection p i.val (evenCriticalBinaryQuotient p x.val.1).toAdd = v
      rw [evenCriticalBinaryQuotient_coordinate,hx,hg]
      rfl
  exact Nat.card_le_card_of_injective code (fun _ _ h => Subtype.ext
    (congrArg (fun J : FullMixedCyclicFourSubgroup f e => J.val) h))

private theorem mixed_profile_card_le_incidence {r a : ℕ} (p : ↥(profileFiber r false)) :
    (Nat.card (MixedProfileSubgroups p a) : ℝ) ≤
      mixedCyclicFourIncidence (mixedEvenCriticalQuotientChart p a) (evenCriticalQuadratics p) := by
  let f := mixedEvenCriticalBinaryQuotient p a
  let e := mixedEvenCriticalQuotientChart p a
  let q := evenCriticalQuadratics p
  let κ := mixedEvenCriticalKernelEquiv p a
  apply (Nat.cast_le.mpr (mixed_profile_card_le_full (a := a) p)).trans
  have h := Nat.cast_le (α := ℝ).mpr
    (card_fullMixedCyclicFourSubgroup_le (a := a) (d := r+a)
      (G := ProfileActionProduct p × CyclicFourPower a)
      (W := EvenCriticalFreeCoordinates p) (ι := EvenQuadraticBlock p)
      (V := fun i => Fin (profileOrbitRank i.val.1) → (ZMod 2))
      f κ e q (mixedEvenCriticalSquareCoordinate p a))
  simp only [Nat.cast_sum,apply_ite,Nat.cast_pow,Nat.cast_zero,Nat.cast_ofNat] at h
  exact h

theorem card_fullMixedEvenCriticalProjections_le {r a : ℕ} (ha : 0 < a)
    (p : ↥(profileFiber r false)) :
    (Nat.card {J : Subgroup (ProfileActionProduct p × CyclicFourPower a) //
      HasFullMixedEvenCriticalProjections p a J} : ℝ) ≤
      64*(Nat.card (Submodule (ZMod 2) (Fin a → (ZMod 2))) : ℝ)*(r+a+1)*
        (Fintype.card (EvenQuadraticBlock p)+1)*(2 : ℝ)^(92-(r+2*a : ℝ)/2)*
          Nat.card (Submodule (ZMod 2) (Fin (r+2*a) → (ZMod 2))) := by
  apply (mixed_profile_card_le_incidence (a := a) p).trans
  have hc : 2*Fintype.card (EvenQuadraticBlock p) ≤ r+a-a := by
    rw [Nat.add_sub_cancel]
    exact mixed_profile_quadratic_rank p
  have h := mixedCyclicFourIncidence_le (a := a) (d := r+a)
    (W := EvenCriticalFreeCoordinates p) (ι := EvenQuadraticBlock p)
    (V := fun i => Fin (profileOrbitRank i.val.1) → (ZMod 2)) ha hc (mixedEvenCriticalQuotientChart p a) (evenCriticalQuadratics p)
    (fun i => profile_quadratic_block_two_le_rank i.val.1 i.property)
    (evenCriticalQuadratics_fibre_bound p)
  rw [show r+a+a = r+2*a by omega] at h
  push_cast at h
  have he : (r : ℝ)+a+a = r+2*a := by ring
  simpa only [he] using h

end Erdos1162
end M754

section M769
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

def WidePairLocalAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  10 ≤ w ∧ ∃ (ht : IsPretransitive U (Fin w)) (x : Fin w),
    letI := ht
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧ Nat.card B = 2

theorem wide_pair_local_forward_row {w : ℕ} (U : Subgroup (Perm (Fin w))) (hU : WidePairLocalAction U)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨hw,ht,x,B,hB,hf⟩ := hU
  let := ht
  let s := Nat.card (blockSystem U B)
  have hw' : w = 2*s := by simpa only [s,hf,Nat.card_fin] using hB.card_mul_card_blockSystem.symm
  have hs : 5 ≤ s := by omega
  obtain ⟨V,D,t,hm,hcomp⟩ := original_pair_quotient_maps_le_cold hs U hB hf (rfl : Nat.card (blockSystem U B) = s)
  let Hot (b : ℕ) (J : Subgroup (Perm (Fin b))) := BinaryCharacterHotExterior (Nat.card U) J
  have hmargin : (51/200:ℝ)*t+1/16 ≤ ((((w-s)/2:ℕ):ℝ)/4) := by
    rw [show w-s=s by omega]
    linarith only [hm]
  have hcold := local_action_cold_ratio_eventually (show s ≤ w by omega) U V
    (fun b J => ¬ Hot b J) (D:ℝ) ((51/200:ℝ)*t)
    (by positivity) (by positivity) hmargin hcomp
  exact local_action_forward_row_of_cold_hot (show s < w by omega) U Hot
    (binary_character_hot_exterior_card_eventually (Nat.card U) hcoarse) hcold

def HasBoundedWidePairOrbit (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w : Fin W, ∃ U : Subgroup (Perm (Fin w.val)), WidePairLocalAction U ∧ ∃ u, InducesLocalAction H u U

theorem has_bounded_wide_pair_orbit_of_induced {n w W : ℕ}
    {H : Subgroup (Perm (Fin n))} {U : Subgroup (Perm (Fin w))}
    [ht : IsPretransitive U (Fin w)] (x : Fin w) {B : Set (Fin w)} (hB : IsMinimalBlock U x B)
    (hf : Nat.card B = 2) (hw : 10 ≤ w) (hW : w < W)
    (u : Fin w ↪ Fin n) (hu : InducesLocalAction H u U) : HasBoundedWidePairOrbit W H :=
  ⟨⟨w,hW⟩,U,⟨hw,ht,x,B,hB,hf⟩,u,hu⟩

theorem bounded_wide_pair_orbit_forward_row (W : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedWidePairOrbit W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // WidePairLocalAction U}
  let : Fintype T := Fintype.ofFinite _
  let Row (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  have hlocal (t : T) := wide_pair_local_forward_row t.2.val t.2.property hcoarse
  choose K hK hrow using hlocal
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n h
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedWidePairOrbit W H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // Row t n H}
  have hm (H : Src) : ∃ t : T, Row t n H.val := by
    obtain ⟨w,U,hU,u,hu⟩ := H.property
    exact ⟨⟨w,U,hU⟩,u,hu⟩
  let mark (H : Src) : Σ t, Rows t := ⟨(hm H).choose,H.val,(hm H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun z : Σ t, Rows t => z.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at h
  apply (Finset.sum_le_sum (fun t _ => h t)).trans_eq
  simp only [mul_div_assoc,← Finset.sum_mul]
  rfl

end Erdos1162
end M769

section M784
open Equiv

namespace Erdos1162.TreeSylowEight

theorem critical_chart_of_exceptional_mask {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8)))
    (u : Fin 8 ↪ Fin n) (hu : InducesLocalAction H u U)
    {G : Subgroup Element} {p : Perm (Fin 8)} (e : U ≃* G)
    (he : ∀ k : U, elementPermutation (e k).val = MulAut.conj p k.val)
    (hg : Matches exceptionalSectionMask G) {x : Fin n} (hx : x ∈ Set.range u) :
    ∃ (i : Fin 6) (v : Fin (profileOrbitDegree i) ↪ Fin n),
      i.val < 4 ∧ x ∈ Set.range v ∧ InducesLocalAction H v (profileBlock i).group := by
  have hmask : maskRow exceptionalSectionMask = IndexTwoCensus.members G := by
    ext a
    rw [mem_maskRow,IndexTwoCensus.mem_members]
    exact hg a
  have hp : U.map (MulAut.conj p).toMonoidHom = ExtraspecialBlock.finBlock :=
    (map_eq_conj_of_transport e he).symm.trans (finBlock_of_exceptional_mask hmask)
  let v : Fin 8 ↪ Fin n := p.symm.toEmbedding.trans u
  have hm : InducesLocalAction H v (U.map (MulAut.conj p).toMonoidHom) := by
    constructor
    · intro g hg
      obtain ⟨l,hl⟩ := hu.1 g hg
      refine ⟨⟨MulAut.conj p l.val,⟨l.val,l.property,rfl⟩⟩,?_⟩
      intro i
      change g (u (p.symm i)) = u (p.symm (p (l.val (p.symm i))))
      rw [p.symm_apply_apply]
      exact hl (p.symm i)
    · rintro ⟨q,hq⟩
      obtain ⟨l,hl,rfl⟩ := Subgroup.mem_map.mp hq
      obtain ⟨g,hg,hg'⟩ := hu.2 ⟨l,hl⟩
      refine ⟨g,hg,?_⟩
      intro i
      change g (u (p.symm i)) = u (p.symm (p (l (p.symm i))))
      rw [p.symm_apply_apply]
      exact hg' (p.symm i)
  obtain ⟨a,rfl⟩ := hx
  refine ⟨3,v,by decide,⟨p a,?_⟩,?_⟩
  · change u (p.symm (p a)) = u a
    rw [p.symm_apply_apply]
  · change InducesLocalAction H v ExtraspecialBlock.finBlock
    exact hp ▸ hm

end Erdos1162.TreeSylowEight
end M784

section M806
open Equiv
open scoped IsMulCommutative

namespace Erdos1162

open WreathProduct

theorem simple_wreath_top_quotient_maps_le
    {A D Q I : Type} [Group A] [Finite A] [Group D] [Finite D] [IsSimpleGroup D]
    [Group Q] [MulAction Q I] [Finite I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (hfull : WreathProduct.SurjectiveOnBlockStabilizers ρ) (htop : Function.Surjective (rightHom.comp ρ))
    (hnc : ¬ IsMulCommutative D) :
    ∃ C k : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J A) ≤ C*(b+1)^k*Nat.card (OrbitQuotientMap J Q) := by
  let φ : D →* PUnit := 1
  let f := (WreathProduct.map φ).comp ρ
  let η : f.range →* Q := rightHom.comp f.range.subtype
  have hη : Function.Injective η := by
    intro x y h
    apply Subtype.ext
    exact SemidirectProduct.ext (Subsingleton.elim _ _) h
  have hη' : Function.Surjective η := by
    intro q
    obtain ⟨a,ha⟩ := htop q
    exact ⟨f.rangeRestrict a,ha⟩
  let : IsCenterless D := isCenterless_iff_not_isMulCommutative.mpr hnc
  let C : DirectPowerDecomposition φ.ker :=
    { n := 1
      n_pos := by decide
      T := D
      equiv := ((MulEquiv.subgroupCongr (show φ.ker = ⊤ from MonoidHom.ker_one)).trans
        Subgroup.topEquiv).trans (MulEquiv.funUnique (Fin 1) D).symm }
  let B := Nat.card D
  let m := B*Nat.card I
  refine ⟨2^m*(1+B^B)^m,2*m,fun b J => ?_⟩
  have hcount := bounded_wreath_semisimple_compression_maps_le ρ φ hρ hfull C
    (show Nat.card φ.ker ≤ B from φ.ker.card_le_card_group) J
  change Nat.card (OrbitQuotientMap J A) ≤ 2^m*(1+b*(b+1)*B^B)^m*Nat.card (OrbitQuotientMap J f.range) at hcount
  rw [orbit_quotient_maps_congr J (MulEquiv.ofBijective η ⟨hη,hη'⟩)] at hcount
  apply hcount.trans
  apply Nat.mul_le_mul_right
  have hh : 1+b*(b+1)*B^B ≤ (1+B^B)*(b+1)^2 := by
    have hb : b*(b+1) ≤ (b+1)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right (b+1) (Nat.le_succ b)
    have hpos : 1 ≤ (b+1)^2 := Nat.succ_le_of_lt (Nat.pow_pos (Nat.succ_pos b))
    calc
      _ ≤ (b+1)^2+(b+1)^2*B^B := Nat.add_le_add hpos (Nat.mul_le_mul_right _ hb)
      _ = _ := by ring
  calc
    _ ≤ 2^m*((1+B^B)*(b+1)^2)^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh m)
    _ = _ := by rw [mul_pow,← pow_mul,mul_assoc]

end Erdos1162
end M806

noncomputable section M869
namespace Erdos1162

variable {R : ℕ}

abbrev OddCriticalLocalGroup (i : Fin 6) := (profileBlock i).group

noncomputable def oddCriticalPairSignEquiv :
    OddCriticalLocalGroup 2 ≃* Multiplicative (Fin 1 → ZMod 2) :=
  MulEquiv.ofBijective (symmetricBlockSign 2) ⟨
    (MonoidHom.ker_eq_bot_iff _).mp (Subgroup.card_eq_one.mp cyclicBlockSign_card_ker),
    symmetricBlockSign_surjective 2⟩

noncomputable def oddCriticalTripleToPair : OddCriticalLocalGroup 4 →* OddCriticalLocalGroup 2 :=
  oddCriticalPairSignEquiv.symm.toMonoidHom.comp (symmetricBlockSign 3)

private theorem oddCriticalTripleToPair_sign (g : OddCriticalLocalGroup 4) :
    (profileBlock 2).quotient (oddCriticalTripleToPair g) = (profileBlock 4).quotient g :=
  oddCriticalPairSignEquiv.apply_symm_apply _

noncomputable def oddContractionCoord (p : ↥(profileFiber R true)) :
    (i : ProfileBlock false (oddProfileToEven p).val) →
      ProfileActionProduct p →* OddCriticalLocalGroup i.1
  | ⟨0,j⟩ => Pi.evalMonoidHom (fun i : ProfileBlock true p.val => OddCriticalLocalGroup i.1) ⟨0,j⟩
  | ⟨1,j⟩ => Pi.evalMonoidHom (fun i : ProfileBlock true p.val => OddCriticalLocalGroup i.1) ⟨1,j⟩
  | ⟨2,j⟩ => Fin.addCases (m := p.val.1.1.2) (n := p.val.2.toNat)
      (fun k => Pi.evalMonoidHom (fun i : ProfileBlock true p.val => OddCriticalLocalGroup i.1) ⟨2,k⟩)
      (fun k => oddCriticalTripleToPair.comp (Pi.evalMonoidHom (fun i : ProfileBlock true p.val => OddCriticalLocalGroup i.1) ⟨4,k⟩)) j
  | ⟨3,j⟩ => Pi.evalMonoidHom (fun i : ProfileBlock true p.val => OddCriticalLocalGroup i.1) ⟨3,j⟩
  | ⟨4,j⟩ => Fin.elim0 j
  | ⟨5,j⟩ => Fin.elim0 j

noncomputable def oddProfileContraction (p : ↥(profileFiber R true)) :
    ProfileActionProduct p →* ProfileActionProduct (oddProfileToEven p) :=
  MonoidHom.pi (oddContractionCoord p)

private theorem contraction_pair_left (p : ↥(profileFiber R true)) (g : ProfileActionProduct p)
    (k : Fin p.val.1.1.2) :
    oddProfileContraction p g ⟨2,k.castAdd p.val.2.toNat⟩ = g ⟨2,k⟩ := by
  change (Fin.addCases _ _ (k.castAdd p.val.2.toNat) : ProfileActionProduct p →* OddCriticalLocalGroup 2) g = _
  rw [Fin.addCases_left]
  rfl

private theorem contraction_pair_right (p : ↥(profileFiber R true)) (g : ProfileActionProduct p)
    (k : Fin p.val.2.toNat) :
    oddProfileContraction p g ⟨2,k.natAdd p.val.1.1.2⟩ = oddCriticalTripleToPair (g ⟨4,k⟩) := by
  change (Fin.addCases _ _ (k.natAdd p.val.1.1.2) : ProfileActionProduct p →* OddCriticalLocalGroup 2) g = _
  rw [Fin.addCases_right]
  rfl

private theorem contraction_full (p : ↥(profileFiber R true)) (J : Subgroup (ProfileActionProduct p))
    (hJ : HasFullProfileProductProjections p J) :
    HasFullProfileProductProjections (oddProfileToEven p) (J.map (oddProfileContraction p)) := by
  rintro ⟨i,j⟩ y
  suffices ∃ x : J, oddContractionCoord p ⟨i,j⟩ x.val = y by
    obtain ⟨x,hx⟩ := this
    exact ⟨⟨_,Subgroup.mem_map_of_mem _ x.property⟩,hx⟩
  fin_cases i
  · exact hJ ⟨0,j⟩ y
  · exact hJ ⟨1,j⟩ y
  · change Fin (p.val.1.1.2+p.val.2.toNat) at j
    refine Fin.addCases ?_ ?_ j
    · intro k
      obtain ⟨x,hx⟩ := hJ ⟨2,k⟩ y
      exact ⟨x,(contraction_pair_left p x.val k).trans hx⟩
    · intro k
      obtain ⟨v,hv⟩ := (oddCriticalPairSignEquiv.symm.surjective.comp (symmetricBlockSign_surjective 3)) y
      obtain ⟨x,hx⟩ := hJ ⟨4,k⟩ v
      exact ⟨x,(contraction_pair_right p x.val k).trans ((congrArg oddCriticalTripleToPair hx).trans hv)⟩
  · exact hJ ⟨3,j⟩ y
  · exact Fin.elim0 j
  · exact Fin.elim0 j

private theorem other_block_pow_four (i : Fin 6) (hi : i ≠ 4) (g : OddCriticalLocalGroup i) : g^4 = 1 := by
  have hsq : g^2 ∈ (profileBlock i).quotient.ker := by
    change (profileBlock i).quotient (g^2) = 1
    rw [map_pow,pow_two]
    apply Multiplicative.toAdd.injective
    exact ZModModule.add_self _
  by_cases hq : i = 0 ∨ i = 3
  · let B := profileQuadraticFactor i hq
    rw [show 4=2*2 by decide,pow_mul,B.square g,← pow_mul,Nat.mul_comm, pow_mul]
    have hf : B.flip.val^2 = 1 := congrArg Subtype.val B.flip_sq
    rw [hf,one_pow]
  · rw [show 4=2*2 by decide,pow_mul,even_profile_block_kernel_eq_one i hq hi _ hsq,one_pow]

private theorem ker_other_coord (p : ↥(profileFiber R true)) (g : (oddProfileContraction p).ker)
    (i : ProfileBlock true p.val) (hi : i.1 ≠ 4) : g.val i = 1 := by
  have he := MonoidHom.mem_ker.mp g.property
  obtain ⟨i,j⟩ := i
  fin_cases i
  · exact congrFun he ⟨0,j⟩
  · exact congrFun he ⟨1,j⟩
  · exact (contraction_pair_left p g.val j).symm.trans (congrFun he ⟨2,j.castAdd p.val.2.toNat⟩)
  · exact congrFun he ⟨3,j⟩
  · exact (hi rfl).elim
  · change g.val ⟨5,j⟩ = 1
    apply Subtype.ext
    exact Subsingleton.elim (α := Equiv.Perm (Fin 1)) _ _

private theorem triple_ker_fourth (x : OddCriticalLocalGroup 4) (hx : oddCriticalTripleToPair x = 1) : x^4 = x := by
  have h : x ∈ (symmetricBlockSign 3).ker := by
    change (profileBlock 4).quotient x = 1
    rw [← oddCriticalTripleToPair_sign,hx,map_one]
    rfl
  have hcube := pow_card_eq_one' (x := (⟨x,h⟩ : (symmetricBlockSign 3).ker))
  rw [threeBlockSign_card_ker] at hcube
  have hc : x^3 = 1 := congrArg Subtype.val hcube
  rw [show 4=3+1 by decide,pow_succ,hc,one_mul]

theorem oddProfileContraction_kernel_le (p : ↥(profileFiber R true)) (J : Subgroup (ProfileActionProduct p))
    (hJ : HasFullProfileProductProjections p J) : (oddProfileContraction p).ker ≤ J := by
  intro g hg
  by_cases ht : Nonempty (Fin p.val.2.toNat)
  · let k := ht.some
    let i : ProfileBlock true p.val := ⟨4,k⟩
    have hs : Subsingleton (Fin p.val.2.toNat) := by
      cases h : p.val.2 <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> infer_instance
    obtain ⟨x,hx⟩ := hJ i (g i)
    have he : x.val^4 = g := by
      funext j
      by_cases hj : j.1 = 4
      · have hji : j = i := by
          obtain ⟨a,b⟩ := j
          change a = 4 at hj
          subst a
          exact congrArg (Sigma.mk (4 : Fin 6)) (hs.elim b k)
        subst j
        change (x.val i)^4 = g i
        change x.val i = g i at hx
        rw [hx]
        apply triple_ker_fourth
        exact (contraction_pair_right p g k).symm.trans (congrFun (MonoidHom.mem_ker.mp hg) _)
      · exact (other_block_pow_four j.1 hj _).trans (ker_other_coord p ⟨g,hg⟩ j hj).symm
    exact he ▸ J.pow_mem x.property 4
  · have he : g = 1 := by
      funext j
      apply ker_other_coord p ⟨g,hg⟩
      rintro h
      obtain ⟨a,b⟩ := j
      change a = 4 at h
      subst a
      exact ht ⟨b⟩
    exact he ▸ J.one_mem

private theorem contraction_kernel_comap (p : ↥(profileFiber R true)) :
    (profileProductQuotient (oddProfileToEven p)).ker.comap (oddProfileContraction p) =
      (profileProductQuotient p).ker := by
  ext g
  change profileProductQuotient _ (oddProfileContraction p g) = 1 ↔ profileProductQuotient p g = 1
  apply Iff.trans funext_iff
  apply Iff.trans _ funext_iff.symm
  change (∀ i, (profileBlock i.1).quotient (oddProfileContraction p g i) = 1) ↔
    ∀ i, (profileBlock i.1).quotient (g i) = 1
  constructor
  · rintro h ⟨i,j⟩
    fin_cases i
    · exact h ⟨0,j⟩
    · exact h ⟨1,j⟩
    · exact (congrArg (profileBlock 2).quotient (contraction_pair_left p g j)).symm.trans (h ⟨2,j.castAdd p.val.2.toNat⟩)
    · exact h ⟨3,j⟩
    · exact (oddCriticalTripleToPair_sign _).symm.trans ((congrArg (profileBlock 2).quotient (contraction_pair_right p g j)).symm.trans (h ⟨2,j.natAdd p.val.1.1.2⟩))
    · exact Subsingleton.elim (α := Multiplicative (Fin 0 → ZMod 2)) _ _
  · rintro h ⟨i,j⟩
    fin_cases i
    · exact h ⟨0,j⟩
    · exact h ⟨1,j⟩
    · change Fin (p.val.1.1.2+p.val.2.toNat) at j
      refine Fin.addCases ?_ ?_ j
      · intro k; exact (congrArg (profileBlock 2).quotient (contraction_pair_left p g k)).trans (h ⟨2,k⟩)
      · intro k; exact (congrArg (profileBlock 2).quotient (contraction_pair_right p g k)).trans ((oddCriticalTripleToPair_sign _).trans (h ⟨4,k⟩))
    · exact h ⟨3,j⟩
    · exact Fin.elim0 j
    · exact Fin.elim0 j

theorem card_odd_noncanonical_profile_product_le_even (p : ↥(profileFiber R true)) :
    Nat.card (NoncanonicalProfileProduct p) ≤ Nat.card (NoncanonicalProfileProduct (oddProfileToEven p)) :=
  card_odd_noncanonical_profile_product_le_of_quotient p (oddProfileContraction p)
    (contraction_full p) (oddProfileContraction_kernel_le p) (contraction_kernel_comap p)

end Erdos1162
end M869

section M907
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

def HasNonabelianMinimalBlockAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (h : IsPretransitive U (Fin w)) (x : Fin w),
    letI := h
    ∃ (B : Set (Fin w)) (_hB : IsMinimalBlock U x B) (M : Subgroup (inducedGroup (stabilizer U B) B)), M.Normal ∧
      (∀ K : Subgroup (inducedGroup (stabilizer U B) B), K.Normal → K ≤ M → K = ⊥ ∨ K = M) ∧ ¬ IsMulCommutative M

def HasBoundedNonabelianMinimalBlockAction (c : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : ℕ), w < c ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasNonabelianMinimalBlockAction U ∧ ∃ u, InducesLocalAction H u U

private theorem fixed_nonabelian_minimal_block_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : HasNonabelianMinimalBlockAction U)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  have hw : 2 ≤ w := by
    obtain ⟨h,x,B,hB,M,hM,hmin,hnc⟩ := hU
    let := h
    have hp : 0 < Nat.card (blockSystem U B) := (by decide : 0 < 2).trans_le hB.two_le_card_blockSystem
    have h := hB.two_le_card.trans (Nat.le_mul_of_pos_right (Nat.card B) hp)
    rw [hB.card_mul_card_blockSystem,Nat.card_fin] at h
    exact h
  obtain ⟨v,hv⟩ : ∃ v : ℕ, w = v+2 := ⟨w-2,by omega⟩
  subst w
  obtain ⟨h,x,B,hB,M,hM,hmin,hnc⟩ := hU
  let := h
  let := hM
  exact original_minimal_block_nonaffine_forward_row U hB M hmin hnc hcoarse

theorem bounded_nonabelian_minimal_block_forward_row (c : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedNonabelianMinimalBlockAction c) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := Σ w : Fin c, {U : Subgroup (Perm (Fin w.val)) // HasNonabelianMinimalBlockAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK hrow using fun t : T => fixed_nonabelian_minimal_block_forward_row t.2.val t.2.property hcoarse
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedNonabelianMinimalBlockAction c H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,⟨U,hU⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ he =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) he)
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
end M907

section M997
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

private theorem quartet_binary_power_cold_weight {w v t₂ t₃ D : ℕ}
    (U : Subgroup (Perm (Fin w))) (V : Subgroup (Perm (Fin v))) (ht : t₃ ≤ t₂)
    (hcomp : ∀ (b M₂ M₃ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧
          Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂^t₂*M₃^t₃*Nat.card (OrbitQuotientMap J V)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      FourQuartetColdExterior (Nat.card U) J →
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        A*(2:ℝ)^(((51/200:ℝ)*((t₂-t₃:ℕ):ℝ)+(8/15:ℝ)*t₃)*b)*Nat.card (OrbitQuotientMap J V) := by
  let d := Nat.card U
  let C : ℕ := 2^d*3^d
  let k := t₂-t₃
  have hk : t₂ = k+t₃ := (Nat.sub_add_cancel ht).symm
  refine ⟨(D:ℝ)*(C:ℝ)^t₃,by positivity,fun b J hCold => ?_⟩
  obtain ⟨M₂,M₃,A₂,A₃,hchar,hM₂,hM₃,_,_,hjoint⟩ :=
    exists_bounded_index_joint_character_budget J d Nat.card_pos
  let q : ℝ := (2:ℝ)^((51/200:ℝ)*b)
  let L := min M₂ ⌊q⌋₊
  have hcap (F : Subgroup (Perm (Fin b))) (hF : F ≤ J) (hi : F.relIndex J ≤ d) :
      Nat.card (F →* Multiplicative (ZMod 2)) ≤ L ∧
        Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃ :=
    ⟨le_min (hchar F hF hi).1 (Nat.le_floor (hCold F hF hi)),(hchar F hF hi).2⟩
  have hL₀ : (L:ℝ) ≤ (⌊q⌋₊:ℝ) := by exact_mod_cast min_le_right M₂ ⌊q⌋₊
  have hL : (L:ℝ) ≤ q := hL₀.trans (Nat.floor_le (by positivity))
  have hpair₀ : L*M₃ ≤ C*(A₂*A₃) := by
    apply (Nat.mul_le_mul ((min_le_left _ _).trans hM₂) hM₃).trans_eq
    dsimp only [C]
    ring
  have hpair : (L:ℝ)*M₃ ≤ (C:ℝ)*(2:ℝ)^((8/15:ℝ)*b) := by
    have hh : (L:ℝ)*M₃ ≤ (C:ℝ)*((A₂*A₃:ℕ):ℝ) := by exact_mod_cast hpair₀
    exact hh.trans (mul_le_mul_of_nonneg_left (natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le hjoint) (by positivity))
  have hcost : (L:ℝ)^t₂*(M₃:ℝ)^t₃ ≤ (C:ℝ)^t₃*(2:ℝ)^(((51/200:ℝ)*((t₂-t₃:ℕ):ℝ)+(8/15:ℝ)*t₃)*b) := by
    calc
      _ = (L:ℝ)^k*((L:ℝ)*(M₃:ℝ))^t₃ := by
        rw [hk,pow_add,mul_pow,mul_assoc]
      _ ≤ q^k*((C:ℝ)*(2:ℝ)^((8/15:ℝ)*b))^t₃ :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hL k)
          (pow_le_pow_left₀ (by positivity) hpair t₃) (by positivity) (by positivity)
      _ = _ := by
        dsimp only [q]
        rw [mul_pow,mul_left_comm,← Real.rpow_mul_natCast (by norm_num),
          ← Real.rpow_mul_natCast (by norm_num),← Real.rpow_add (by norm_num)]
        congr 2
        dsimp only [k]
        ring
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      (D:ℝ)*(L:ℝ)^t₂*(M₃:ℝ)^t₃*Nat.card (OrbitQuotientMap J V) := by
    exact_mod_cast hcomp b L M₃ J hcap
  rw [mul_assoc (D:ℝ) ((L:ℝ)^t₂) ((M₃:ℝ)^t₃)] at hreal
  apply hreal.trans
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg D))
    (Nat.cast_nonneg (Nat.card (OrbitQuotientMap J V))))

def QuartetBinaryPowerLocalAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (ht : IsPretransitive U (Fin w)) (x : Fin w),
    letI := ht
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧ Nat.card B = 4 ∧
      ∃ k : ℕ, 3 ≤ k ∧ Nat.card (blockSystem U B) = 2^k

def HasQuartetBinaryPowerOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : ℕ) (U : Subgroup (Perm (Fin w))), QuartetBinaryPowerLocalAction U ∧
    ∃ u, InducesLocalAction H u U

theorem quartet_top_ne_binary_power_of_no_mark {n w : ℕ} {H : Subgroup (Perm (Fin n))}
    {U : Subgroup (Perm (Fin w))} [IsPretransitive U (Fin w)]
    (u : Fin w ↪ Fin n) (hu : InducesLocalAction H u U) (hH : ¬ HasQuartetBinaryPowerOrbit H)
    (x : Fin w) {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)
    (k : ℕ) (hk : 3 ≤ k) : Nat.card (blockSystem U B) ≠ 2^k := by
  intro hs
  exact hH ⟨w,U,⟨inferInstance,x,B,hB,hsize,k,hk,hs⟩,u,hu⟩

set_option maxHeartbeats 600000 in

theorem quartet_binary_power_local_forward_row {w : ℕ} (U : Subgroup (Perm (Fin w)))
    (hU : QuartetBinaryPowerLocalAction U)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨ht,x,B,hB,hsize,k,hk,hs⟩ := hU
  let := ht
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let s := Nat.card (blockSystem U B)
  let t := 2 * Grid.middleLevelNumber 2 k
  have hwidth : 4*s = w := by simpa only [hsize,Nat.card_fin,s] using hB.card_mul_card_blockSystem
  have hs8 : 8 ≤ s := by
    change 8 ≤ Nat.card (blockSystem U B)
    rw [hs]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hs8R : (8:ℝ) ≤ s := by exact_mod_cast hs8
  have hv : 2*s < w := by omega
  have hcap : (t:ℝ) ≤ (3/4:ℝ)*s := by
    have h' : (Grid.middleLevelNumber 2 k:ℝ) ≤ (3/8:ℝ)*s := by
      simpa only [s,hs,Nat.cast_pow,Nat.cast_ofNat,mul_comm] using Grid.middleLevelNumber_two_le hk
    dsimp only [t]
    push_cast
    linarith
  have hu : 1 ≤ t := by
    have hn := Grid.middleLevelNumber_pos (p := 2) (by decide) k
    dsimp only [t]
    omega
  have hBinary := quartet_translation_separates_of_induced_bound U hB hsize (n := t) (by
    intro V _ _ _ H σ hH hRank
    simpa only [hRank,t] using SubrepresentationsGeneratedByAtMost.ind_of_index_eq_pow H σ (hH.trans hs))
  have hTernary := quartet_ternary_ambient_dual_uniform_of_binary_power U hB hsize hs
  let f := quartetSignPermutation U hB hsize (rfl : 2 * Nat.card (blockSystem U B) = 2*s)
  obtain ⟨V,D,hcomp⟩ := quartet_character_count_of_translation_separates U hB hsize
    f (quartetSignPermutation_injective U hB hsize rfl) hBinary hTernary
  obtain ⟨A,hA,hweight⟩ := quartet_binary_power_cold_weight U V hu hcomp
  have hcost : (51/200:ℝ)*((t-1:ℕ):ℝ)+(8/15:ℝ)*((1:ℕ):ℝ) ≤ (23/100:ℝ)*s := by
    have ht : ((t-1:ℕ):ℝ) = (t:ℝ)-1 := by
      simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) hu)
    rw [ht]
    norm_num
    linarith only [hcap,hs8R]
  have hgap : (23/100:ℝ)*s+1/16 ≤ ((((w-2*s)/2:ℕ):ℝ)/4) := by
    rw [show (w-2*s)/2=s by omega]
    linarith only [hs8R]
  let Hot (b : ℕ) (J : Subgroup (Perm (Fin b))) := BinaryCharacterHotExterior (Nat.card U) J
  apply local_action_forward_row_of_cold_hot hv U Hot
    (binary_character_hot_exterior_card_eventually (Nat.card U) hcoarse)
  refine local_action_cold_ratio_eventually hv.le U V (fun b J => ¬ Hot b J) A ((23/100:ℝ)*s)
    hA (by positivity) hgap (fun b J hJ => ?_)
  have hcold : FourQuartetColdExterior (Nat.card U) J := by
    intro F hF hi
    exact not_lt.mp fun h => hJ ⟨F,hF,hi,h⟩
  apply (hweight b J hcold).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hcost (by positivity))) hA)
    (by positivity)

theorem bounded_quartet_binary_power_forward_row (C : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => HasOrbitCutoff C H ∧ HasQuartetBinaryPowerOrbit H) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := Σ w : Fin C, {U : Subgroup (Perm (Fin w.val)) // QuartetBinaryPowerLocalAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK hrow using fun t : T => quartet_binary_power_local_forward_row t.2.val t.2.property hcoarse
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasOrbitCutoff C H ∧ HasQuartetBinaryPowerOrbit H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨hC,w,U,hU,u,hu⟩ := H.property
    have hlocal := hU
    obtain ⟨ht,x,_⟩ := hU
    have hw := induced_transitive_width_lt_cutoff u x hu ht hC
    exact ⟨⟨⟨w,hw⟩,⟨U,hlocal⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ he =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) he)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos _).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

end Erdos1162
end M997
