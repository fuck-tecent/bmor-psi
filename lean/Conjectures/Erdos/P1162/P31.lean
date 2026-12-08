import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P07
import Conjectures.Erdos.P1162.P08
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P10
import Conjectures.Erdos.P1162.P11
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P13
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P17
import Conjectures.Erdos.P1162.P22
import Conjectures.Erdos.P1162.P24
import Conjectures.Erdos.P1162.P26
import Conjectures.Erdos.P1162.P27
import Conjectures.Erdos.P1162.P29
import Conjectures.Erdos.P1162.P30
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M329
open Equiv

namespace Erdos1162.InnerOrderThirtyTwo

open TreeSylowEight ExtraspecialBinaryModule BinaryPermutationGeneration

def axisMask (i : Fin 19) : BitVec 256 := spanMask (axisBasis i)

private def joinRow (i j : Fin 19) : Fin 19 × List (BitVec 8 × BitVec 8) :=
  joinBasis ⟨i.val * 19 + j.val, by omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem p329_orbitBasis_check (a : Fin 256) :
    let row := orbitBasis a
    (row.2.all fun w => canonicalMask.getLsbD w.val) = true ∧
      spanMask (row.2.map fun w => actWord w (BitVec.ofFin a)) = axisMask row.1 ∧
      inMask (axisMask row.1) (BitVec.ofFin a) = true := by
  revert a
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem p329_joinBasis_check (i j : Fin 19) :
    let row := joinRow i j
    (row.2.all fun (x,y) => inMask (axisMask i) x && inMask (axisMask j) y) = true ∧
      row.2.map (fun (x,y) => x ^^^ y) = axisBasis row.1 ∧
      axisMask i ||| axisMask row.1 = axisMask row.1 ∧
      axisMask j ||| axisMask row.1 = axisMask row.1 := by
  revert i j
  decide +kernel

theorem word_mem_of_bit {H : Subgroup Element} (hm : IndexTwoCensus.members H = maskRow canonicalMask)
    (w : Fin 128) (hw : canonicalMask.getLsbD w.val = true) :
    (⟨w⟩ : Element) ∈ H := by
  apply (IndexTwoCensus.mem_members).mp
  rw [hm]
  exact mem_maskRow.mpr hw

theorem vector_actWord_eq_shift {H : Subgroup Element}
    (g : H.map elementPermutation) (w : Fin 128)
    (hg : g.val = elementPermutation ⟨w⟩) (a : BitVec 8) :
    vector (actWord w a) = shift g⁻¹ (vector a) := by
  funext i
  rw [vector_actWord,shift_apply,inv_inv]
  change vector a (action (word w) i) = vector a (g.val i)
  rw [hg,elementPermutation_apply,action_word_eq_bitAction]

private theorem orbit_row_mem {H : Subgroup Element}
    (hm : IndexTwoCensus.members H = maskRow canonicalMask)
    (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hM : Stable (H.map elementPermutation) M) {a : BitVec 8} (ha : vector a ∈ M) :
    ∀ b : BitVec 8, inMask (axisMask (orbitBasis a.toFin).1) b = true → vector b ∈ M := by
  intro b hb
  obtain ⟨hw,hrow,_⟩ := p329_orbitBasis_check a.toFin
  rw [BitVec.ofFin_toFin] at hrow
  rw [← hrow,inMask_span] at hb
  apply codedSpan_mem M _ ?_ b hb
  intro x hx
  obtain ⟨w,hw',rfl⟩ := List.mem_map.mp hx
  let g : H.map elementPermutation := ⟨elementPermutation ⟨w⟩,
    ⟨_,word_mem_of_bit hm w (List.all_eq_true.mp hw w hw'),rfl⟩⟩
  rw [vector_actWord_eq_shift g w rfl a]
  exact hM g⁻¹ _ ha

private theorem join_row_mem (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (i j : Fin 19) (hi : ∀ b : BitVec 8, inMask (axisMask i) b = true → vector b ∈ M)
    (hj : ∀ b : BitVec 8, inMask (axisMask j) b = true → vector b ∈ M) :
    ∀ b : BitVec 8, inMask (axisMask (joinRow i j).1) b = true → vector b ∈ M := by
  intro b hb
  obtain ⟨hw,hrow,_,_⟩ := p329_joinBasis_check i j
  change inMask (spanMask _) b = true at hb
  rw [← hrow,inMask_span] at hb
  apply codedSpan_mem M _ ?_ b hb
  intro x hx
  obtain ⟨⟨a,c⟩,hac,rfl⟩ := List.mem_map.mp hx
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hw (a,c) hac)
  rw [vector_xor]
  exact M.add_mem (hi _ h.1) (hj _ h.2)

private def p329_rowFinset (i : Fin 19) : Finset (BitVec 8) := (codedSpan (axisBasis i)).toFinset

private theorem p329_mem_rowFinset (i : Fin 19) (a : BitVec 8) :
    a ∈ p329_rowFinset i ↔ inMask (axisMask i) a = true := by
  rw [p329_rowFinset,List.mem_toFinset,axisMask,inMask_span]

theorem exists_axisMask {H : Subgroup Element} (hm : IndexTwoCensus.members H = maskRow canonicalMask)
    (M : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (hM : Stable (H.map elementPermutation) M) :
    ∃ i : Fin 19, ∀ a : BitVec 8, vector a ∈ M ↔ inMask (axisMask i) a = true := by
  classical
  let compatible := Finset.univ.filter fun i : Fin 19 =>
    ∀ a : BitVec 8, inMask (axisMask i) a = true → vector a ∈ M
  have hzero : (orbitBasis (0 : BitVec 8).toFin).1 ∈ compatible := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,orbit_row_mem hm M hM (by rw [vector_zero]; exact M.zero_mem)⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image compatible (fun j => (p329_rowFinset j).card) ⟨_,hzero⟩
  have hi' := (Finset.mem_filter.mp hi).2
  refine ⟨i,fun a => ⟨fun ha => ?_,hi' a⟩⟩
  by_contra hnot
  let j := (orbitBasis a.toFin).1
  let k := (joinRow i j).1
  have hj : ∀ a' : BitVec 8, inMask (axisMask j) a' = true → vector a' ∈ M :=
    orbit_row_mem hm M hM ha
  have hk : k ∈ compatible := Finset.mem_filter.mpr ⟨Finset.mem_univ _,join_row_mem M i j hi' hj⟩
  obtain ⟨_,_,hik,hjk⟩ := p329_joinBasis_check i j
  have hsubset : p329_rowFinset i ⊆ p329_rowFinset k := fun v hv =>
    (p329_mem_rowFinset _ _).mpr (mask_transfer hik ((p329_mem_rowFinset _ _).mp hv))
  have haj : inMask (axisMask j) a = true := by
    simpa using (p329_orbitBasis_check a.toFin).2.2
  have hak := (p329_mem_rowFinset k a).mpr (mask_transfer hjk haj)
  exact (Nat.not_lt_of_ge (hmax k hk))
    (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsubset,fun he =>
      hnot ((p329_mem_rowFinset _ _).mp (he.symm ▸ hak))⟩))

end Erdos1162.InnerOrderThirtyTwo
end M329

section M352
namespace Erdos1162.ExtraspecialOuterCarry

open ExtraspecialBinaryModule

def zeroLayer (v : Vector) (i : Fin 8) : ZMod 2 := v (eightPairPointIndex (i,0))

def sumLayer (v : Vector) (i : Fin 8) : ZMod 2 :=
  v (eightPairPointIndex (i,0)) + v (eightPairPointIndex (i,1))

private theorem index_zero : ∀ i : Fin 8, eightPairPointIndex (i,0) = i.castAdd 8 := by
  decide +kernel

private theorem index_one : ∀ i : Fin 8, eightPairPointIndex (i,1) = i.natAdd 8 := by
  decide +kernel

private def p352_layerRow (r : BitVec 8) (v : Fin 8 → ZMod 2) : ZMod 2 :=
  ∑ i, scalar (r.getLsbD i.val) * v i

private theorem rowValue_zeroLayer (m : BitVec 16) (r : BitVec 8) (v : Vector)
    (hlo : ∀ i : Fin 8, m.getLsbD i.val = r.getLsbD i.val)
    (hhi : ∀ i : Fin 8, m.getLsbD (8+i.val) = false) :
    rowValue m v = p352_layerRow r (zeroLayer v) := by
  unfold rowValue p352_layerRow zeroLayer
  rw [Fin.sum_univ_add (a := 8) (b := 8)]
  change (∑ i : Fin 8, scalar (m.getLsbD i.val) * v (i.castAdd 8)) +
    (∑ i : Fin 8, scalar (m.getLsbD (8+i.val)) * v (i.natAdd 8)) = _
  simp [hlo,hhi,index_zero,scalar]

private theorem rowValue_sumLayer (m : BitVec 16) (r : BitVec 8) (v : Vector)
    (hlo : ∀ i : Fin 8, m.getLsbD i.val = r.getLsbD i.val)
    (hhi : ∀ i : Fin 8, m.getLsbD (8+i.val) = r.getLsbD i.val) :
    rowValue m v = p352_layerRow r (sumLayer v) := by
  unfold rowValue p352_layerRow sumLayer
  rw [Fin.sum_univ_add (a := 8) (b := 8)]
  change (∑ i : Fin 8, scalar (m.getLsbD i.val) * v (i.castAdd 8)) +
    (∑ i : Fin 8, scalar (m.getLsbD (8+i.val)) * v (i.natAdd 8)) = _
  simp only [hlo,hhi,index_zero,index_one,mul_add,Finset.sum_add_distrib]

private def stateSumRows : Fin 5 → BitVec 8 := ![3,166,170,48,192]
private def radicalZeroRows : Fin 3 → BitVec 8 := ![195,204,240]
private def radicalSumRows : Fin 7 → BitVec 8 := ![3,6,10,18,34,66,130]

private theorem stateRow_zero (v : Vector) : rowValue (stateRows 0) v = ∑ i, zeroLayer v i := by
  have hlo : ∀ i : Fin 8, (stateRows 0).getLsbD i.val = (255#8).getLsbD i.val := by decide +kernel
  have hhi : ∀ i : Fin 8, (stateRows 0).getLsbD (8+i.val) = false := by decide +kernel
  have hfull : ∀ i : Fin 8, (255#8).getLsbD i.val = true := by decide +kernel
  rw [rowValue_zeroLayer _ _ v hlo hhi]
  simp only [p352_layerRow,hfull,scalar,ite_true,one_mul]

private theorem stateRow_sum (v : Vector) (i : Fin 5) :
    rowValue (stateRows i.succ) v = p352_layerRow (stateSumRows i) (sumLayer v) := by
  have hlo : ∀ (i : Fin 5) (q : Fin 8),
      (stateRows i.succ).getLsbD q.val = (stateSumRows i).getLsbD q.val := by decide +kernel
  have hhi : ∀ (i : Fin 5) (q : Fin 8),
      (stateRows i.succ).getLsbD (8+q.val) = (stateSumRows i).getLsbD q.val := by decide +kernel
  exact rowValue_sumLayer _ _ v (hlo i) (hhi i)

private theorem radicalRow_zero (v : Vector) (i : Fin 3) :
    rowValue (radicalRows (i.castAdd 7)) v = p352_layerRow (radicalZeroRows i) (zeroLayer v) := by
  have hlo : ∀ (i : Fin 3) (q : Fin 8),
      (radicalRows (i.castAdd 7)).getLsbD q.val = (radicalZeroRows i).getLsbD q.val := by decide +kernel
  have hhi : ∀ (i : Fin 3) (q : Fin 8),
      (radicalRows (i.castAdd 7)).getLsbD (8+q.val) = false := by decide +kernel
  exact rowValue_zeroLayer _ _ v (hlo i) (hhi i)

private theorem radicalRow_sum (v : Vector) (i : Fin 7) :
    rowValue (radicalRows (i.natAdd 3)) v = p352_layerRow (radicalSumRows i) (sumLayer v) := by
  have hlo : ∀ (i : Fin 7) (q : Fin 8),
      (radicalRows (i.natAdd 3)).getLsbD q.val = (radicalSumRows i).getLsbD q.val := by decide +kernel
  have hhi : ∀ (i : Fin 7) (q : Fin 8),
      (radicalRows (i.natAdd 3)).getLsbD (8+q.val) = (radicalSumRows i).getLsbD q.val := by decide +kernel
  exact rowValue_sumLayer _ _ v (hlo i) (hhi i)

private def layerFunctional (r : BitVec 8) : (Fin 8 → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun := p352_layerRow r
  map_add' a b := by simp [p352_layerRow,mul_add,Finset.sum_add_distrib]
  map_smul' a b := by simp [p352_layerRow,smul_eq_mul,Finset.mul_sum,mul_left_comm]

private theorem maskMem_iff_layerRows {n : ℕ} (rows : Fin n → BitVec 8) (m : BitVec 256)
    (h : ∀ a : Fin 256, (∀ i, p352_layerRow (rows i) (vector (BitVec.ofFin a)) = 0) ↔
      inMask m (BitVec.ofFin a) = true) (v : Fin 8 → ZMod 2) :
    carryMaskMem m v ↔ ∀ i, p352_layerRow (rows i) v = 0 := by
  let M : Submodule (ZMod 2) (Fin 8 → ZMod 2) := ⨅ i, (layerFunctional (rows i)).ker
  have hM (y : Fin 8 → ZMod 2) : y ∈ M ↔ ∀ i, p352_layerRow (rows i) y = 0 := by
    simp [M,Submodule.mem_iInf,LinearMap.mem_ker,layerFunctional]
  apply (carryMaskMem_iff (M := M) ?_).trans (hM v)
  intro a
  rw [hM]
  simpa using h a.toFin

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem state_mask_rows (v : Fin 8 → ZMod 2) :
    carryMaskMem k14Masks.1 v ↔ ∀ i, p352_layerRow (stateSumRows i) v = 0 := by
  apply maskMem_iff_layerRows
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem radical_mask_rows (v : Fin 8 → ZMod 2) :
    carryMaskMem k14Masks.2 v ↔ ∀ i, p352_layerRow (radicalSumRows i) v = 0 := by
  apply maskMem_iff_layerRows
  decide +kernel

theorem pointState_iff_zeroLayer_sumLayer (v : Vector) :
    pointState v ↔ (∑ i, zeroLayer v i) = 0 ∧ carryMaskMem k14Masks.1 (sumLayer v) := by
  constructor
  · intro h
    refine ⟨(stateRow_zero v) ▸ h 0,(state_mask_rows _).mpr ?_⟩
    intro i
    exact (stateRow_sum v i) ▸ h i.succ
  · rintro ⟨hzero,hsum⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · rwa [stateRow_zero]
    · rw [stateRow_sum]
      exact (state_mask_rows _).mp hsum j

private def k14Codes : Fin 8 → BitVec 8 := ![0,15,51,60,195,204,240,255]

private theorem k14_codes_checked : ∀ b : Fin 256,
    inMask k14Masks.1 (BitVec.ofFin b) = true ↔ ∃ i, k14Codes i = BitVec.ofFin b := by
  decide +kernel

def orthogonalK14 (v : Fin 8 → ZMod 2) : Prop :=
  ∀ a : BitVec 8, inMask k14Masks.1 a = true → (∑ i, vector a i * v i) = 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem orthogonal_codes : ∀ a : Fin 256,
    (∀ i, p352_layerRow (radicalZeroRows i) (vector (BitVec.ofFin a)) = 0) ↔
    (∀ i, (∑ j, vector (k14Codes i) j * vector (BitVec.ofFin a) j) = 0) := by
  decide +kernel

private theorem orthogonal_iff_radical_rows (v : Fin 8 → ZMod 2) :
    orthogonalK14 v ↔ ∀ i, p352_layerRow (radicalZeroRows i) v = 0 := by
  obtain ⟨a,rfl⟩ := vector_surjective v
  have he := orthogonal_codes a.toFin
  rw [BitVec.ofFin_toFin] at he
  rw [he]
  constructor
  · intro h i
    exact h _ (by
      have hc := (k14_codes_checked (k14Codes i).toFin).mpr
      simpa using hc ⟨i,(BitVec.ofFin_toFin _).symm⟩)
  · intro h b hb
    have hc := k14_codes_checked b.toFin
    rw [BitVec.ofFin_toFin] at hc
    obtain ⟨i,rfl⟩ := hc.mp hb
    exact h i

theorem pointRadical_iff_zeroLayer_sumLayer (v : Vector) :
    pointRadical v ↔ orthogonalK14 (zeroLayer v) ∧ carryMaskMem k14Masks.2 (sumLayer v) := by
  constructor
  · intro h
    refine ⟨(orthogonal_iff_radical_rows _).mpr ?_,(radical_mask_rows _).mpr ?_⟩
    · intro i
      exact (radicalRow_zero v i) ▸ h (i.castAdd 7)
    · intro i
      exact (radicalRow_sum v i) ▸ h (i.natAdd 3)
  · rintro ⟨hzero,hsum⟩ i
    by_cases hi : i.val < 3
    · let j : Fin 3 := ⟨i.val,hi⟩
      have hj : j.castAdd 7 = i := Fin.ext rfl
      rw [← hj,radicalRow_zero]
      exact (orthogonal_iff_radical_rows _).mp hzero j
    · let j : Fin 7 := ⟨i.val-3,by omega⟩
      have hj : j.natAdd 3 = i := by
        apply Fin.ext
        change 3 + (i.val-3) = i.val
        omega
      rw [← hj,radicalRow_sum]
      exact (radical_mask_rows _).mp hsum j

end Erdos1162.ExtraspecialOuterCarry
end M352

noncomputable section M474
open scoped Classical BigOperators

namespace Erdos1162.AbelianQuotientWord

variable {t : ℕ} (F : Fin t → Type) [∀ i, Group (F i)]

def IsAbelian (i : Fin t) : Prop := ∀ x y : F i, x * y = y * x

abbrev AbelianIndex := {i : Fin t // IsAbelian F i}
abbrev NonabelianIndex := {i : Fin t // ¬ IsAbelian F i}

abbrev AbelianFactor (i : AbelianIndex F) := F i.val

instance (i : AbelianIndex F) : CommGroup (AbelianFactor F i) :=
  { (inferInstance : Group (F i.val)) with mul_comm := i.property }

abbrev AbelianBlock := ∀ i : AbelianIndex F, AbelianFactor F i

def factorSplit : (∀ i, F i) ≃* (∀ i : NonabelianIndex F, F i.val) × AbelianBlock F where
  toFun x := (fun i => x i.val, fun i => x i.val)
  invFun x i := if h : IsAbelian F i then x.2 ⟨i, h⟩ else x.1 ⟨i, h⟩
  left_inv x := by
    funext i
    by_cases h : IsAbelian F i <;> simp [h]
  right_inv x := by
    apply Prod.ext
    · funext i
      simp [i.property]
    · funext i
      simp [i.property]
  map_mul' _ _ := rfl

abbrev SplitFamily :=
  {H : Subgroup ((∀ i : NonabelianIndex F, F i.val) × AbelianBlock F) //
    ∀ i : NonabelianIndex F, Function.Surjective (fun h : H => h.val.1 i)}

def splitCode (H : SubdirectFamily F) : SplitFamily F := by
  refine ⟨H.val.map (factorSplit F).toMonoidHom, ?_⟩
  intro i y
  obtain ⟨x, hx⟩ := H.property i.val y
  exact ⟨⟨factorSplit F x.val, Subgroup.mem_map_of_mem _ x.property⟩, hx⟩

theorem splitCode_injective : Function.Injective (splitCode F) := by
  intro H K h
  apply Subtype.ext
  exact Subgroup.map_injective (f := (factorSplit F).toMonoidHom) (factorSplit F).injective
    (congrArg Subtype.val h)

theorem card_subdirect_le_split [∀ i, Finite (F i)] :
    Nat.card (SubdirectFamily F) ≤ Nat.card (SplitFamily F) :=
  Nat.card_le_card_of_injective (splitCode F) (splitCode_injective F)

def abelianDegree (n : Fin t → ℕ) : ℕ := ∑ i : AbelianIndex F, n i.val

theorem abelianDegree_add_nonabelianDegree (n : Fin t → ℕ) :
    abelianDegree F n + (∑ i : NonabelianIndex F, n i.val) = ∑ i, n i :=
  Fintype.sum_subtype_add_sum_subtype (IsAbelian F) n

private theorem card_pi_le_pow_half_sum {I : Type} [Fintype I]
    (V : I → Type) [∀ i, Finite (V i)] (n : I → ℕ)
    (hcard : ∀ i, Nat.card (V i) ≤ 2 ^ (n i / 2)) :
    Nat.card (∀ i, V i) ≤ 2 ^ ((∑ i, n i) / 2) := by
  have hsum : (∑ i, n i / 2) ≤ (∑ i, n i) / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun _ _ => Nat.div_mul_le_self _ _
  rw [Nat.card_pi]
  calc
    _ ≤ ∏ i, 2 ^ (n i / 2) := Finset.prod_le_prod (fun i _ => hcard i)
    _ = 2 ^ (∑ i, n i / 2) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hsum

theorem isPGroup_two_pi {I : Type*} [Finite I] (V : I → Type*) [∀ i, Group (V i)]
    (hV : ∀ i, IsPGroup 2 (V i)) : IsPGroup 2 (∀ i, V i) := by
  let : Fintype I := Fintype.ofFinite I
  intro g
  choose k hk using fun i => (hV i).exists_orderOf_dvd_pow (g i)
  refine ⟨Finset.univ.sup k, funext fun i => ?_⟩
  change (g i) ^ (2 ^ Finset.univ.sup k) = 1
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact (hk i).trans (pow_dvd_pow 2 (Finset.le_sup (f := k) (Finset.mem_univ i)))

theorem card_le_two_pow_div_two_of_surjective {n : ℕ} (U : Subgroup (Equiv.Perm (Fin n)))
    (hU : IsPGroup 2 U) {A : Type*} [CommGroup A] (q : U →* A) (hq : Function.Surjective q) :
    Nat.card A ≤ 2 ^ (n / 2) := by
  simpa only [Nat.card_fin] using card_le_pow_of_isPGroup_of_surjective (Y := Fin n) hU q hq

variable [∀ i, Finite (F i)]

omit [∀ i, Finite (F i)] in
theorem abelianBlock_is_binary (hF : ∀ i, IsPGroup 2 (F i)) : IsPGroup 2 (AbelianBlock F) :=
  isPGroup_two_pi (AbelianFactor F) fun i => hF i.val

theorem card_abelianBlock_le (n : Fin t → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hU : ∀ i, IsPGroup 2 (U i))
    (q : ∀ i, U i →* F i) (hq : ∀ i, Function.Surjective (q i)) :
    Nat.card (AbelianBlock F) ≤ 2 ^ (abelianDegree F n / 2) :=
  card_pi_le_pow_half_sum (AbelianFactor F) (fun i => n i.val) fun i =>
    card_le_two_pow_div_two_of_surjective (U i.val) (hU i.val) (q i.val) (hq i.val)

theorem card_abelianBlock_le_rpow (n : Fin t → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hU : ∀ i, IsPGroup 2 (U i))
    (q : ∀ i, U i →* F i) (hq : ∀ i, Function.Surjective (q i)) :
    (Nat.card (AbelianBlock F) : ℝ) ≤ (2 : ℝ) ^ ((abelianDegree F n : ℝ) / 2) := by
  calc
    _ ≤ (2 : ℝ) ^ (abelianDegree F n / 2 : ℕ) := by
      exact_mod_cast card_abelianBlock_le F n U hU q hq
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) Nat.cast_div_le

theorem card_subdirect_all_abelian_nat (n : Fin t → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hU : ∀ i, IsPGroup 2 (U i))
    (q : ∀ i, U i →* F i) (hq : ∀ i, Function.Surjective (q i))
    (hF : ∀ i, IsAbelian F i) :
    Nat.card (SubdirectFamily F) ≤
      ((∑ i, n i) / 2 + 1) * 2 ^ (((∑ i, n i) / 2 + 1) ^ 2 / 4) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc : Nat.card (∀ i, F i) ≤ 2 ^ ((∑ i, n i) / 2) := by
    apply card_pi_le_pow_half_sum F n
    intro i
    let : CommGroup (F i) := { (inferInstance : Group (F i)) with mul_comm := hF i }
    exact card_le_two_pow_div_two_of_surjective (U i) (hU i) (q i) (hq i)
  have hP : IsPGroup 2 (∀ i, F i) :=
    isPGroup_two_pi F fun i => (hU i).of_surjective (q i) (hq i)
  have hsub : Nat.card (SubdirectFamily F) ≤ Nat.card (Subgroup (∀ i, F i)) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact hsub.trans (card_subgroups_pGroup_le_of_card_le 2 _ hP hc)

theorem half_order_subgroup_budget_le (b : ℕ) :
    (((b / 2 + 1) * 2 ^ ((b / 2 + 1) ^ 2 / 4) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((b : ℝ) ^ 2 / 16 + (b : ℝ) + 1) := by
  let a : ℕ := b / 2
  let e : ℕ := (a + 1) ^ 2 / 4
  have ha : (a : ℝ) ≤ (b : ℝ) / 2 := Nat.cast_div_le
  have hNat : (a + 1) * 2 ^ e ≤ 2 ^ (a + e) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  have hquad : (e : ℝ) ≤ (b : ℝ) ^ 2 / 16 + (b : ℝ) / 4 + 1 / 4 := by
    have hs : ((a : ℝ) + 1) ^ 2 ≤ ((b : ℝ) / 2 + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (add_le_add ha (le_refl 1)) 2
    calc
      _ ≤ ((a : ℝ) + 1) ^ 2 / 4 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
        change ((((a + 1) ^ 2 / 4 : ℕ) : ℝ) * 4) ≤ ((a : ℝ) + 1) ^ 2
        exact_mod_cast Nat.div_mul_le_self ((a + 1) ^ 2) 4
      _ ≤ (((b : ℝ) / 2 + 1) ^ 2) / 4 := div_le_div_of_nonneg_right hs (by norm_num)
      _ = _ := by ring
  change (((a + 1) * 2 ^ e : ℕ) : ℝ) ≤ _
  apply (show (((a + 1) * 2 ^ e : ℕ) : ℝ) ≤ (2 : ℝ) ^ (a + e : ℕ) by
    exact_mod_cast hNat).trans
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith only [hquad, ha, Nat.cast_nonneg (α := ℝ) b]

theorem card_subdirect_all_abelian (n : Fin t → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hU : ∀ i, IsPGroup 2 (U i))
    (q : ∀ i, U i →* F i) (hq : ∀ i, Function.Surjective (q i))
    (hF : ∀ i, IsAbelian F i) {b : ℕ} (hdeg : (∑ i, n i) = b) :
    (Nat.card (SubdirectFamily F) : ℝ) ≤
      (2 : ℝ) ^ ((b : ℝ) ^ 2 / 16 + (b : ℝ) * Real.logb 2 ((b : ℝ) + 2) + 4) := by
  have h := card_subdirect_all_abelian_nat F n U hU q hq hF
  rw [hdeg] at h
  have hc := (show (Nat.card (SubdirectFamily F) : ℝ) ≤ _ from by exact_mod_cast h).trans
    (half_order_subgroup_budget_le b)
  have hL : 1 ≤ Real.logb 2 ((b : ℝ) + 2) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity), Real.rpow_one]
    linarith [Nat.cast_nonneg (α := ℝ) b]
  apply hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have h := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) b)
  linarith

end Erdos1162.AbelianQuotientWord
end M474

section M493
open scoped commutatorElement

namespace Erdos1162.TreeSylowEight

def maskLe (m n : Mask) : Bool := (m &&& n) == m

theorem maskLe_sound {m n : Mask} (h : maskLe m n = true) {x : Element}
    (hm : maskHas m x) : maskHas n x := by
  have he : m &&& n = m := beq_iff_eq.mp h
  have hx := congrArg (fun t => maskHas t x) he
  change (m &&& n).getLsbD x.val.val = m.getLsbD x.val.val at hx
  have hm' : m.getLsbD x.val.val = true := hm
  change n.getLsbD x.val.val = true
  simpa [hm',BitVec.getLsbD_and] using hx

theorem maskLe_matches {m n : Mask} {M N : Subgroup Element}
    (hm : Matches m M) (hn : Matches n N) (h : maskLe m n = true) : M ≤ N :=
  fun _ hx => (hn _).mp (maskLe_sound h ((hm _).mpr hx))

theorem matches_inf {m n : Mask} {M N : Subgroup Element} (hm : Matches m M) (hn : Matches n N) :
    Matches (m &&& n) (M ⊓ N) := by
  intro x
  change (m &&& n).getLsbD x.val.val = true ↔ x ∈ M ∧ x ∈ N
  rw [BitVec.getLsbD_and,Bool.and_eq_true]
  exact and_congr (hm x) (hn x)

def centralUpperCheck (gm nm cm : Mask) (fs : List Element) : Bool :=
  (packetElements gm).all fun x => maskHas cm x || fs.any fun y => !(maskHas nm ⁅x,y⁆)

def quotientBoundsCheck (dm nm cm : Mask) : Bool :=
  let z := (maskRow cm).card / (maskRow nm).card
  let d := (maskRow dm).card / (maskRow (nm &&& dm)).card
  decide (z ≤ 4) && decide (d*z ≤ 16)

theorem packet_logs_of_card_bounds {Q : Type*} [Group Q] (F : Subgroup Q)
    (hz : Nat.card (Subgroup.centralizer (F : Set Q)) ≤ 4)
    (hc : Nat.card (⁅F,(⊤ : Subgroup Q)⁆ : Subgroup Q) *
      Nat.card (Subgroup.centralizer (F : Set Q)) ≤ 16)
    [Finite Q] : commutatorLog F + centralizerLog F ≤ 4 ∧ centralizerLog F ≤ 2 := by
  have hzp : (0 : ℝ) < Nat.card (Subgroup.centralizer (F : Set Q)) := by
    exact_mod_cast Nat.card_pos (α := Subgroup.centralizer (F : Set Q))
  have hcp : (0 : ℝ) < Nat.card (⁅F,(⊤ : Subgroup Q)⁆ : Subgroup Q) := by
    exact_mod_cast Nat.card_pos (α := (⁅F,(⊤ : Subgroup Q)⁆ : Subgroup Q))
  constructor
  · unfold commutatorLog centralizerLog
    rw [← Real.logb_mul hcp.ne' hzp.ne']
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (mul_pos hcp hzp)).mpr
    norm_num
    exact_mod_cast hc
  · unfold centralizerLog
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hzp).mpr
    norm_num
    exact_mod_cast hz

theorem quotient_packet_of_masks {gm fm dm nm cm : Mask} {fs : List Element}
    {G F D : Subgroup Element} (N : Subgroup G) [N.Normal]
    (hg : Matches gm G) (hf : Matches fm F) (hd : Matches dm D)
    (hn : Matches nm (N.map G.subtype)) (hFG : F ≤ G) (hDG : D ≤ G)
    (hFn : (F.comap G.subtype).Normal)
    (hcomm : ⁅F.comap G.subtype,(⊤ : Subgroup G)⁆ ≤ D.comap G.subtype)
    (hfgen : packetGenerationCheck fm fs = true) (hcu : centralUpperCheck gm nm cm fs = true)
    (hnum : quotientBoundsCheck dm nm cm = true) :
    ∃ P : Subgroup (G ⧸ N), P.Normal ∧ commutatorLog P + centralizerLog P ≤ 4 ∧ centralizerLog P ≤ 2 := by
  let q := QuotientGroup.mk' N
  let F₀ := F.comap G.subtype
  let D₀ := D.comap G.subtype
  let P := F₀.map q
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  let : F₀.Normal := hFn
  let C := Subgroup.centralizer (P : Set (G ⧸ N))
  let C₀ := C.comap q
  have hC : ∀ x : C₀, maskHas cm x.val.val := by
    intro x
    have h := List.all_eq_true.mp hcu x.val.val
      ((mem_packetElements _ _).mpr ((hg _).mpr x.val.property))
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact h
    obtain ⟨y,hy,hyN⟩ := List.any_eq_true.mp h
    have hyF := (hf y).mp (packetGenerator_mem hfgen hy)
    let a : G := ⟨y,hFG hyF⟩
    have ha : a ∈ F₀ := hyF
    have hac : ⁅q x.val,q a⁆ = 1 :=
      Subgroup.mem_centralizer_iff_commutator_eq_one'.mp x.property _ ⟨a,ha,rfl⟩
    have han : ⁅x.val,a⁆ ∈ N := (QuotientGroup.eq_one_iff _).mp (by
      change q ⁅x.val,a⁆ = 1
      rwa [map_commutatorElement])
    have hay : maskHas nm ⁅x.val.val,y⁆ := (hn _).mpr ⟨_,han,rfl⟩
    simp [hay] at hyN
  let cEmb : C₀ → ↥(maskRow cm) := fun x => ⟨x.val.val,mem_maskRow.mpr (hC x)⟩
  have hcardC : Nat.card C₀ ≤ (maskRow cm).card := by
    have h := Nat.card_le_card_of_injective cEmb (fun a b eq =>
      Subtype.ext (Subtype.ext (congrArg (fun x : ↥(maskRow cm) => x.val) eq)))
    have hm : Nat.card ↥(maskRow cm) = (maskRow cm).card := by
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact h.trans_eq hm
  have hNC : N ≤ C₀ := by
    intro x hx
    change q x ∈ C
    have hqx : q x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [hqx]
    exact C.one_mem
  have hker : q.ker = N := QuotientGroup.ker_mk' N
  have hCq : C₀.map q = C := Subgroup.map_comap_eq_self_of_surjective hq C
  have hzN : Nat.card C * Nat.card N = Nat.card C₀ := by
    have h := q.ker.relIndex_mul_card (K := C₀)
    rw [Subgroup.relIndex_ker,hCq,hker,inf_eq_left.mpr hNC] at h
    exact h
  have hNcard : Nat.card N = (maskRow nm).card := by
    rw [matches_card hn,N.card_map_of_injective G.subtype_injective]
  have hDmap : D₀.map G.subtype = D := by
    apply Subgroup.map_comap_eq_self
    simpa only [G.range_subtype] using hDG
  have hDcard : Nat.card D₀ = (maskRow dm).card := by
    rw [matches_card hd,← hDmap,D₀.card_map_of_injective G.subtype_injective]
  have hNDcard : Nat.card (N ⊓ D₀ : Subgroup G) = (maskRow (nm &&& dm)).card := by
    rw [matches_card (matches_inf hn hd),← hDmap,← Subgroup.map_inf _ _ _ G.subtype_injective,
      (N ⊓ D₀ : Subgroup G).card_map_of_injective G.subtype_injective]
  have hcommRel : Nat.card (D₀.map q) * Nat.card (N ⊓ D₀ : Subgroup G) = Nat.card D₀ := by
    have h := q.ker.relIndex_mul_card (K := D₀)
    rwa [Subgroup.relIndex_ker,hker] at h
  have hcq : ⁅P,(⊤ : Subgroup (G ⧸ N))⁆ ≤ D₀.map q := by
    have h := Subgroup.map_mono (f := q) hcomm
    rwa [Subgroup.map_commutator,Subgroup.map_top_of_surjective _ hq] at h
  have hZle : Nat.card C ≤ (maskRow cm).card / (maskRow nm).card := by
    rw [← hNcard]
    apply (Nat.le_div_iff_mul_le Nat.card_pos).mpr
    exact hzN.le.trans hcardC
  have hDle : Nat.card (⁅P,(⊤ : Subgroup (G ⧸ N))⁆ : Subgroup (G ⧸ N)) ≤
      (maskRow dm).card / (maskRow (nm &&& dm)).card := by
    apply (Subgroup.card_le_of_le hcq).trans
    rw [← hDcard,← hNDcard]
    exact (Nat.le_div_iff_mul_le Nat.card_pos).mpr hcommRel.le
  simp only [quotientBoundsCheck,Bool.and_eq_true,decide_eq_true_eq] at hnum
  obtain ⟨hc,hz⟩ := packet_logs_of_card_bounds P (hZle.trans hnum.1)
    ((Nat.mul_le_mul hDle hZle).trans hnum.2)
  exact ⟨P,Subgroup.Normal.map inferInstance _ hq,hc,hz⟩

end Erdos1162.TreeSylowEight
end M493

section M514
open scoped BigOperators

namespace Erdos1162

variable {t : ℕ} (F : Fin (t+1) → Type*) [∀ i, Group (F i)]

def wordTailHead : (∀ i, F i) ≃* ((∀ i : Fin t, F i.succ) × F 0) where
  toEquiv := (Fin.consEquiv F).symm.trans (Equiv.prodComm _ _)
  map_mul' _ _ := rfl

@[simp] theorem wordTailHead_fst_apply (a : ∀ i, F i) (j : Fin t) :
    (wordTailHead F a).1 j = a j.succ := by
  unfold wordTailHead
  rfl

@[simp] theorem wordTailHead_snd (a : ∀ i, F i) : (wordTailHead F a).2 = a 0 := by
  unfold wordTailHead
  rfl

abbrev CanonicalBinaryNormalStage (suffixes : Set (Subgroup (∀ i : Fin t, F i.succ)))
    (N : Subgroup (F 0)) :=
  {S : SubdirectFamily F //
    let H := S.val.map (wordTailHead F).toMonoidHom
    H.map (MonoidHom.fst (∀ i : Fin t, F i.succ) (F 0)) ∈ suffixes ∧ H.goursatSnd = N}

def canonicalNormalStageToWordStep
    {suffixes : Set (Subgroup (∀ i : Fin t, F i.succ))} {N : Subgroup (F 0)}
    (S : CanonicalBinaryNormalStage F suffixes N) : FixedNormalWordStep suffixes N := by
  let e := wordTailHead F
  refine ⟨S.val.val.map e.toMonoidHom,S.property.1,?_,S.property.2⟩
  apply top_unique
  intro y _
  obtain ⟨x,hx⟩ := S.val.property 0 y
  exact ⟨e x.val,⟨x.val,x.property,rfl⟩,hx⟩

@[simp] theorem canonicalNormalStageToWordStep_val
    {suffixes : Set (Subgroup (∀ i : Fin t, F i.succ))} {N : Subgroup (F 0)}
    (S : CanonicalBinaryNormalStage F suffixes N) :
    (canonicalNormalStageToWordStep F S).val = S.val.val.map (wordTailHead F).toMonoidHom := by
  unfold canonicalNormalStageToWordStep
  rfl

theorem canonicalNormalStageToWordStep_injective
    {suffixes : Set (Subgroup (∀ i : Fin t, F i.succ))} {N : Subgroup (F 0)} :
    Function.Injective (canonicalNormalStageToWordStep F (suffixes := suffixes) (N := N)) := by
  intro S T h
  exact Subtype.ext (Subtype.ext (Subgroup.map_injective (wordTailHead F).injective
    (congrArg Subtype.val h)))

theorem card_canonicalBinaryNormalStage [∀ i, Finite (F i)]
    (suffixes : Set (Subgroup (∀ i : Fin t, F i.succ))) [Fintype suffixes]
    (N : Subgroup (F 0)) [N.Normal] :
    Nat.card (CanonicalBinaryNormalStage F suffixes N) ≤
      ∑ J : suffixes, Nat.card {f : J.val →* F 0 ⧸ N // Function.Surjective f} := by
  rw [← card_fixedNormalWordStep suffixes N]
  exact Nat.card_le_card_of_injective (canonicalNormalStageToWordStep F)
    (canonicalNormalStageToWordStep_injective F)

theorem card_canonicalBinaryNormalStage_image [∀ i, Finite (F i)]
    (suffixes : Set (Subgroup (∀ i : Fin t, F i.succ))) [Fintype suffixes]
    {Q : Type*} [Group Q] (P : (∀ i : Fin t, F i.succ) →* Q) (N : Subgroup (F 0)) [N.Normal] :
    Nat.card {S : CanonicalBinaryNormalStage F suffixes N //
      containsSuffixKernel P (canonicalNormalStageToWordStep F S).val} ≤
      ∑ J : suffixes, Nat.card {f : J.val.map P →* F 0 ⧸ N // Function.Surjective f} := by
  let : ∀ J : suffixes, Finite (J.val.map P) := fun J =>
    Finite.of_surjective _ (suffixImageHom_surjective P J.val)
  let : ∀ J : suffixes, Finite (J.val.map P →* F 0 ⧸ N) := fun J =>
    Finite.of_injective (fun f : J.val.map P →* F 0 ⧸ N => (f : J.val.map P → F 0 ⧸ N))
      DFunLike.coe_injective
  let : ∀ J : suffixes, Finite {f : J.val.map P →* F 0 ⧸ N // Function.Surjective f} := fun _ =>
    Finite.of_injective Subtype.val Subtype.val_injective
  let f (S : {S : CanonicalBinaryNormalStage F suffixes N //
      containsSuffixKernel P (canonicalNormalStageToWordStep F S).val}) :
      {S : FixedNormalWordStep suffixes N // containsSuffixKernel P S.val} :=
    ⟨canonicalNormalStageToWordStep F S.val,S.property⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext
    (canonicalNormalStageToWordStep_injective F (congrArg Subtype.val h))
  calc
    _ ≤ Nat.card {S : FixedNormalWordStep suffixes N // containsSuffixKernel P S.val} :=
      Nat.card_le_card_of_injective f hf
    _ = _ := by rw [Nat.card_congr (fixedNormalWordImageEquiv suffixes P N),Nat.card_sigma]

theorem card_canonicalBinaryNormalStage_quotient_images [∀ i, Finite (F i)]
    (suffixes : Set (Subgroup (∀ i : Fin t, F i.succ))) [Fintype suffixes]
    (Ns : ∀ i : Fin t, {M : Subgroup (F i.succ) // M.Normal})
    (N : Subgroup (F 0)) [N.Normal] :
    let : ∀ i, (Ns i).val.Normal := fun i => (Ns i).property
    Nat.card {S : CanonicalBinaryNormalStage F suffixes N //
      ∀ i (x : F i.succ), x ∈ (Ns i).val →
        (Pi.mulSingle i x,1) ∈ (canonicalNormalStageToWordStep F S).val} ≤
      ∑ J : suffixes, Nat.card
        {f : J.val.map (coordinateQuotientHom Ns) →* F 0 ⧸ N // Function.Surjective f} := by
  let : ∀ i, (Ns i).val.Normal := fun i => (Ns i).property
  let P := coordinateQuotientHom Ns
  let f (S : {S : CanonicalBinaryNormalStage F suffixes N //
      ∀ i (x : F i.succ), x ∈ (Ns i).val →
        (Pi.mulSingle i x,1) ∈ (canonicalNormalStageToWordStep F S).val}) :
      {S : CanonicalBinaryNormalStage F suffixes N //
        containsSuffixKernel P (canonicalNormalStageToWordStep F S).val} :=
    ⟨S.val, containsSuffixKernel_of_coordinate Ns _ S.property⟩
  have hf : Function.Injective f := by
    intro S T h
    have he := congrArg Subtype.val h
    exact Subtype.ext he
  exact (Nat.card_le_card_of_injective f hf).trans
    (card_canonicalBinaryNormalStage_image F suffixes P N)

end Erdos1162
end M514

noncomputable section M526
open scoped Classical

namespace Erdos1162.ActualNormalWordHistory

variable {t : ℕ} (F : Fin t → Type) [∀ i, Group (F i)]

def priority (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ)
    (H : SubdirectFamily F) (i : Fin t) (S : Finset (Fin t)) : ℝ :=
  score i ⟨isolated F H S i,isolated_normal F H S i⟩

def chosenList (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ)
    (H : SubdirectFamily F) : List (Fin t) :=
  (exists_isGreedyPeeling (priority F score H) Finset.univ).choose

theorem chosenPlan (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ)
    (H : SubdirectFamily F) : IsGreedyPeeling (priority F score H) Finset.univ (chosenList F score H) :=
  (exists_isGreedyPeeling (priority F score H) Finset.univ).choose_spec

theorem plan_length {ρ : Fin t → Finset (Fin t) → ℝ} {l : List (Fin t)}
    (h : IsGreedyPeeling ρ Finset.univ l) : t = l.length := by
  simpa only [Finset.card_univ,Fintype.card_fin] using h.length_eq.symm

def headOrder {ρ : Fin t → Finset (Fin t) → ℝ} {l : List (Fin t)}
    (h : IsGreedyPeeling ρ Finset.univ l) : Equiv.Perm (Fin t) :=
  (finCongr (plan_length h)).trans
    (List.Nodup.getEquivOfForallMemList l (IsGreedyPeeling.nodup h)
      (fun i => List.mem_toFinset.mp (by rw [h.toFinset_eq]; simp)))

theorem headOrder_apply {ρ : Fin t → Finset (Fin t) → ℝ} {l : List (Fin t)}
    (h : IsGreedyPeeling ρ Finset.univ l) (i : Fin t) :
    headOrder h i = l[i.val]'(plan_length h ▸ i.isLt) := rfl

theorem laterLabels_headOrder_eq_drop {ρ : Fin t → Finset (Fin t) → ℝ}
    {l : List (Fin t)} (h : IsGreedyPeeling ρ Finset.univ l) (m : ℕ) :
    laterLabels (headOrder h) m = (l.drop m).toFinset := by
  ext i
  rw [mem_laterLabels,List.mem_toFinset,List.mem_iff_getElem]
  constructor
  · intro hi
    let j := (headOrder h).symm i
    have hj : j.val < l.length := plan_length h ▸ j.isLt
    change m ≤ j.val at hi
    have hd : j.val-m < (l.drop m).length := by rw [List.length_drop]; omega
    refine ⟨j.val-m,hd,?_⟩
    rw [List.getElem_drop]
    have hmi : m+(j.val-m) = j.val := by omega
    simpa only [hmi,headOrder_apply] using (headOrder h).apply_symm_apply i
  · rintro ⟨k,hk,hki⟩
    have hmk : m+k < l.length := by rw [List.length_drop] at hk; omega
    let j : Fin t := ⟨m+k,plan_length h ▸ hmk⟩
    have he : headOrder h j = i := by
      rw [headOrder_apply]
      simpa only [j,List.getElem_drop] using hki
    have hji : (headOrder h)⁻¹ i = j := by rw [← he,Equiv.Perm.inv_def,Equiv.symm_apply_apply]
    rw [hji]
    change m ≤ m+k
    omega

def chosenOrder (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ)
    (H : SubdirectFamily F) : Equiv.Perm (Fin t) :=
  headOrder (chosenPlan F score H)

theorem chosenOrder_maximum (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ)
    (H : SubdirectFamily F) (m : Fin t) {i : Fin t}
    (hi : i ∈ laterLabels (chosenOrder F score H) m.val) :
    priority F score H i (laterLabels (chosenOrder F score H) m.val) ≤
      priority F score H (chosenOrder F score H m) (laterLabels (chosenOrder F score H) m.val) := by
  let h := chosenPlan F score H
  change i ∈ laterLabels (headOrder h) m.val at hi
  change priority F score H i (laterLabels (headOrder h) m.val) ≤
    priority F score H (headOrder h m) (laterLabels (headOrder h) m.val)
  rw [laterLabels_headOrder_eq_drop] at hi ⊢
  rw [headOrder_apply h m]
  exact h.score_le (plan_length h ▸ m.isLt) hi

def chosenKey (score : ∀ i, {N : Subgroup (F i) // N.Normal} → ℕ)
    (H : SubdirectFamily F) : Key F :=
  ⟨chosenOrder F score H,historyChainSystem F H (chosenOrder F score H)⟩

end Erdos1162.ActualNormalWordHistory
end M526

noncomputable section M557
namespace Erdos1162.CyclicBlockCoordinates

open AlgebraicNormalForm
open BinaryHeadFourChainCertificate
open BinaryMaximalLeadingWidth BinaryPermutationGeneration

variable {X I : Type} {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)

theorem generated_of_ranked_pair_words {n k : ℕ} (e : I ≃ Fin 16)
    (shears : Fin n → Fin 16) (colour : Fin 32 → Fin k) (rank : Fin 32 → ℕ)
    (hwords : ∀ a b : Fin 32, rank a ≤ rank b → colour a = colour b →
      ∃ ops : List (Op n), runSteps (step shears) ops a = some b)
    (htranslations : ∀ i : Fin 4, ∃ u : U, ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i))
    (hextra : ∃ u : U, ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (AlgebraicNormalForm.shear j))
    (hshears : ∀ j : Fin n, ∃ u : F.blockKernel, IsLeadingPosition
      (ungradedCoordinates e (F.displacement u)) (shears j))
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M k := by
  let C := (F.twoLayerCoordinateVector e).toLinearMap
  have hstep (op : Op n) (a b : TwoLayerMonomial) (hab : shearLabelStep shears op a = some b)
      (w : X → ZMod 2) (hw : IsLeadingCoordinate C w (TwoLayerMonomial.positionEquiv a)) :
      ∃ u : U, IsLeadingCoordinate C (shift u w - w) (TwoLayerMonomial.positionEquiv b) := by
    rcases a with ⟨l, a⟩
    cases op with
    | derivative i =>
      rw [shearLabelStep_derivative] at hab
      split_ifs at hab with hi
      have he : (l, digitErase a i) = b := Option.some.inj hab
      subst b
      obtain ⟨u, hu⟩ := htranslations i
      exact ⟨u, F.isLeadingCoordinate_shift_sub e hu hi hw⟩
    | extra =>
      rw [shearLabelStep_extra] at hab
      split_ifs at hab with hi
      have he : (l, shearTarget a) = b := Option.some.inj hab
      subst b
      obtain ⟨u, hu⟩ := hextra
      have h := zero_mem_digitSet_and_three_notMem_digitSet_iff.mp hi
      refine ⟨u, ?_⟩
      cases l
      · exact F.pair_hasLeading_shift_sub_extra e u hu w a false hw h.1 h.2
      · exact F.pair_hasLeading_shift_sub_extra e u hu w a true hw h.1 h.2
    | shear k =>
      rw [shearLabelStep_shear] at hab
      split_ifs at hab with hi
      obtain ⟨rfl, hdisj⟩ := hi
      have he : ((.lower : Layer), digitUnion (shears k) a) = b := Option.some.inj hab
      subst b
      obtain ⟨u, hu⟩ := hshears k
      exact ⟨u.val⁻¹, F.hasLeading_stackedPairCoordinates_shift_sub_of_ker e u w (shears k) a hu hdisj hw⟩
  have hindexed (op : Op n) (a b : Fin 32) (hab : step shears op a = some b)
      (w : X → ZMod 2) (hw : IsLeadingCoordinate C w a) :
      ∃ u : U, IsLeadingCoordinate C (shift u w - w) b := by
    obtain ⟨a, rfl⟩ := TwoLayerMonomial.positionEquiv.surjective a
    rw [step_index] at hab
    cases hs : shearLabelStep shears op a with
    | none => simp [hs] at hab
    | some m =>
      have he : TwoLayerMonomial.positionEquiv m = b := Option.some.inj (by simpa only [hs, Option.map_some] using hab)
      obtain ⟨u, hu⟩ := hstep op a m hs w hw
      exact ⟨u, he ▸ hu⟩
  have hpath (v : X → ZMod 2) (ops : List (Op n)) (a b : Fin 32)
      (hab : runSteps (step shears) ops a = some b)
      (w : X → ZMod 2) (hw : w ∈ translateSpan U v) (ha : IsLeadingCoordinate C w a) :
      ∃ w' ∈ translateSpan U v, IsLeadingCoordinate C w' b := by
    induction ops generalizing a w with
    | nil =>
      have he : a = b := Option.some.inj hab
      exact ⟨w, hw, he ▸ ha⟩
    | cons op ops ih =>
      cases hs : step shears op a with
      | none => simp [runSteps, hs] at hab
      | some m =>
        have hrest : runSteps (step shears) ops m = some b := by
          simpa only [runSteps, hs, Option.bind_some] using hab
        obtain ⟨u, hu⟩ := hindexed op a m hs w ha
        exact ih m hrest (shift u w - w) (shift_sub_mem_translateSpan U v u hw) hu
  apply generated_of_ranked_leading_chains U M hM C (F.twoLayerCoordinateVector e).injective
    colour rank
  intro v _ a b hrank hcolour hv
  obtain ⟨ops, hops⟩ := hwords a b hrank hcolour
  exact hpath v ops a b hops v (mem_translateSpan_self U v) hv

end Erdos1162.CyclicBlockCoordinates
end M557

section M575
namespace Erdos1162

theorem card_boundedOddNilpotentFamily_le (C b : ℕ) :
    (Nat.card (BoundedOddNilpotentFamily C b) : ℝ) ≤
      (2 : ℝ) ^ ((b : ℝ) ^ 2 / 16 + ((2 : ℝ) ^ C.factorial + 3 + C.factorial + C.factorial ^ 2) *
        b * Real.logb 2 (b + 2)) := by
  have h := BoundedOddNilpotentCount.card_le oddSubdirectCountBound C b
  push_cast at h
  exact h

theorem exists_card_boundedOddNilpotentFamily_le (C : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ b : ℕ, (Nat.card (BoundedOddNilpotentFamily C b) : ℝ) ≤
      (2 : ℝ) ^ ((b : ℝ) ^ 2 / 16 + B * b * Real.logb 2 (b + 2)) :=
  ⟨(2 : ℝ) ^ C.factorial + 3 + C.factorial + C.factorial ^ 2, by positivity,
    card_boundedOddNilpotentFamily_le C⟩

end Erdos1162
end M575

section M596
namespace Erdos1162.BoundedOrbitCount

theorem nilpotentGeneration (C : ℕ) :
    NilpotentGeneration C (2 * C.factorial ^ 2 * (C.factorial.factorial + 1)) := by
  have h := nilpotentGeneration_of_bounded_socle_induction
    isGeneratedOverNilpotent_of_hasSocleLengthAtMost C
  simpa only [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

end Erdos1162.BoundedOrbitCount
end M596

section M654
open Filter MulAction
open scoped IsMulCommutative

namespace Erdos1162

theorem bounded_commutative_wreath_normal_generation :
    BoundedCommutativeWreathNormalGeneration := by
  intro B ε hε
  filter_upwards [bounded_commutative_compression_capacities_of_induced
    induced_uniform_eventually_small B ε hε] with s hs
  intro A D _ _ _ _ Q ht hD ρ hρ hTop _ N _ hN hMin hComm
  obtain ⟨_,_,_,_,_,_,hRank,_⟩ := hs Q ht hD ρ hρ hTop N hN hMin hComm
  exact hRank

theorem bounded_commutative_wreath_rank_increment :
    BoundedCommutativeWreathRankIncrement :=
  bounded_commutative_wreath_rank_increment_of_normal_generation
    bounded_commutative_wreath_normal_generation

end Erdos1162
end M654

section M679
open Equiv

namespace Erdos1162

local instance finiteAffineCharacterMonoidHom {A B : Type} [Monoid A] [Monoid B] [Finite A] [Finite B] :
    Finite (A →* B) := Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

def affineThirtyTwoOrder : ℕ := 2^15 * 3^2 * 5 * 7 * 31

private def affineThirtyTwoPrimeFactors : List ℕ := List.replicate 15 2 ++ [3,3,5,7,31]

private theorem affineThirtyTwoPrimeFactors_perm :
    List.Perm affineThirtyTwoPrimeFactors affineThirtyTwoOrder.primeFactorsList := by
  apply Nat.primeFactorsList_unique
  · norm_num [affineThirtyTwoPrimeFactors,affineThirtyTwoOrder,List.prod_append,List.prod_replicate]
  · intro p hp
    simp only [affineThirtyTwoPrimeFactors,List.mem_append,List.mem_replicate,List.mem_cons,
      List.not_mem_nil,or_false] at hp
    rcases hp with ⟨_,rfl⟩ | rfl | rfl | rfl | rfl | rfl <;> decide

theorem natCast_le_two_rpow_seventeen_thirty_seconds_mul_of_pow_three_le {a b : ℕ}
    (h : a^3 ≤ 3^b) : (a : ℝ) ≤ (2 : ℝ)^((17/32 : ℝ)*b) := by
  have hnat : a^96 ≤ 2^(51*b) :=
    calc
      a^96 = (a^3)^32 := by rw [← pow_mul]
      _ ≤ (3^b)^32 := Nat.pow_le_pow_left h 32
      _ = (3^32)^b := by rw [← pow_mul,mul_comm,pow_mul]
      _ ≤ (2^51)^b := Nat.pow_le_pow_left (by norm_num) b
      _ = 2^(51*b) := by rw [pow_mul]
  have hpow : ((2 : ℝ)^((17/32 : ℝ)*b))^96 = (2 : ℝ)^(51*b) := by
    rw [← Real.rpow_natCast _ 96,← Real.rpow_mul (by norm_num),← Real.rpow_natCast _ (51*b)]
    congr 1
    push_cast
    ring
  refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg a) (by positivity) (by norm_num : 96 ≠ 0)).mp ?_
  rw [hpow]
  exact_mod_cast hnat

theorem exists_affineThirtyTwo_character_budget {b : ℕ} (J : Subgroup (Perm (Fin b)))
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ M : ℕ → ℕ, (∀ p, 1 ≤ M p) ∧
      (∀ p (F : Subgroup (Perm (Fin b))), F ≤ J → F.relIndex J ≤ d →
        Nat.card (F →* Multiplicative (ZMod p)) ≤ M p) ∧
      ∀ (r n : ℕ), n ∣ affineThirtyTwoOrder →
        (((n.primeFactorsList.map (fun p => M p ^ r)).prod : ℕ):ℝ) ≤
          ((312480:ℝ)^d)^r*(2:ℝ)^((245/32:ℝ)*r*b) := by
  classical
  let P := {F : Subgroup (Perm (Fin b)) // F ≤ J ∧ F.relIndex J ≤ d}
  let : Fintype P := Fintype.ofFinite _
  let chars (p : ℕ) (F : Subgroup (Perm (Fin b))) := Nat.card (F →* Multiplicative (ZMod p))
  let M (p : ℕ) := max 1 (Finset.univ.sup (fun F : P => chars p F.val))
  have hM (p : ℕ) : 1 ≤ M p := le_max_left ..
  have hc (p : ℕ) (F : Subgroup (Perm (Fin b))) (hF : F ≤ J) (hi : F.relIndex J ≤ d) :
      chars p F ≤ M p :=
    (Finset.le_sup (f := fun F : P => chars p F.val) (Finset.mem_univ ⟨F,hF,hi⟩)).trans (le_max_right ..)
  have hupper (p K : ℕ) (hK : 1 ≤ K) (hu : ∀ F : P, chars p F.val ≤ K) : M p ≤ K :=
    max_le hK (Finset.sup_le (fun F _ => hu F))
  let E : ℝ := (2:ℝ)^((17/32:ℝ)*b)
  let T : ℝ := (2:ℝ)^((1/2:ℝ)*b)
  have h2 : (M 2:ℝ) ≤ T := by
    have hu : M 2 ≤ 2^(b/2) := hupper 2 _ (Nat.one_le_pow _ _ (by decide))
      (fun F => permutation_prime_character_card_le Nat.prime_two F.val)
    apply (show (M 2:ℝ) ≤ (2:ℝ)^(b/2:ℕ) by exact_mod_cast hu).trans
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (2:ℝ)*((b/2:ℕ):ℝ) ≤ b := by exact_mod_cast Nat.mul_div_le b 2
    linarith
  have hpair (p : ℕ) (hp : 0 < p) (hcop : Nat.Coprime 2 p) :
      (M 2:ℝ)*(M p:ℝ) ≤ ((2:ℝ)*p)^d*E := by
    obtain ⟨A,B,X,Y,hall,hA,hB,hjoint⟩ :=
      exists_bounded_index_coprime_character_budget (by decide : 0 < 2) hp hcop J d hd
    let : NeZero p := ⟨hp.ne'⟩
    let F₀ : P := ⟨J,le_rfl,by simpa using hd⟩
    have hF₀ := hall F₀.val F₀.property.1 F₀.property.2
    have hApos : 1 ≤ A := (show 1 ≤ chars 2 F₀.val from Nat.card_pos).trans hF₀.1
    have hBpos : 1 ≤ B := (show 1 ≤ chars p F₀.val from Nat.card_pos).trans hF₀.2
    have hM2 := hupper 2 A hApos (fun F => (hall F.val F.property.1 F.property.2).1)
    have hMp := hupper p B hBpos (fun F => (hall F.val F.property.1 F.property.2).2)
    have hnat : M 2 * M p ≤ (2*p)^d*(X*Y) := by
      apply (Nat.mul_le_mul (hM2.trans hA) (hMp.trans hB)).trans_eq
      rw [mul_pow]
      ring
    have hreal : (M 2:ℝ)*(M p:ℝ) ≤ ((2:ℝ)*p)^d*((X*Y:ℕ):ℝ) := by exact_mod_cast hnat
    exact hreal.trans (mul_le_mul_of_nonneg_left
      (natCast_le_two_rpow_seventeen_thirty_seconds_mul_of_pow_three_le hjoint) (by positivity))
  have h3 := hpair 3 (by decide) (by decide)
  have h5 := hpair 5 (by decide) (by decide)
  have h7 := hpair 7 (by decide) (by decide)
  have h31 := hpair 31 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat,show (2:ℝ)*3 = 6 by norm_num,
    show (2:ℝ)*5 = 10 by norm_num,show (2:ℝ)*7 = 14 by norm_num,
    show (2:ℝ)*31 = 62 by norm_num] at h3 h5 h7 h31
  have hprod : ((affineThirtyTwoPrimeFactors.map M).prod:ℝ) =
      (M 2:ℝ)^10*((M 2:ℝ)*M 3)^2*((M 2:ℝ)*M 5)*((M 2:ℝ)*M 7)*((M 2:ℝ)*M 31) := by
    simp only [affineThirtyTwoPrimeFactors,List.map_append,List.prod_append,List.map_replicate,
      List.prod_replicate,List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_one]
    ring
  have hconst : ((6:ℝ)^d)^2*(10:ℝ)^d*(14:ℝ)^d*(62:ℝ)^d = (312480:ℝ)^d := by
    rw [← pow_mul,mul_comm d 2,pow_mul,← mul_pow,← mul_pow,← mul_pow]
    norm_num
  have hexp : T^10*E^5 = (2:ℝ)^((245/32:ℝ)*b) := by
    dsimp only [T,E]
    rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_mul_natCast (by norm_num),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  have hone : ((affineThirtyTwoPrimeFactors.map M).prod:ℝ) ≤
      (312480:ℝ)^d*(2:ℝ)^((245/32:ℝ)*b) := by
    rw [hprod]
    calc
      _ ≤ T^10*((6:ℝ)^d*E)^2*((10:ℝ)^d*E)*((14:ℝ)^d*E)*((62:ℝ)^d*E) := by gcongr
      _ = (((6:ℝ)^d)^2*(10:ℝ)^d*(14:ℝ)^d*(62:ℝ)^d)*(T^10*E^5) := by ring
      _ = _ := by rw [hconst,hexp]
  refine ⟨M,hM,hc,?_⟩
  intro r n hn
  obtain ⟨c,hc'⟩ := hn
  have hnc : n*c ≠ 0 := hc' ▸ (by decide : affineThirtyTwoOrder ≠ 0)
  have hfac := affineThirtyTwoPrimeFactors_perm.trans
    (hc' ▸ Nat.perm_primeFactorsList_mul (left_ne_zero_of_mul hnc) (right_ne_zero_of_mul hnc))
  have hpad : (n.primeFactorsList.map (fun p => M p ^ r)).prod ≤
      (affineThirtyTwoPrimeFactors.map (fun p => M p ^ r)).prod := by
    rw [(hfac.map _).prod_eq,List.map_append,List.prod_append]
    apply Nat.le_mul_of_pos_right
    apply List.prod_pos
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.pow_pos (hM p)
  have hpow : (affineThirtyTwoPrimeFactors.map (fun p => M p ^ r)).prod =
      ((affineThirtyTwoPrimeFactors.map M).prod)^r := by
    simpa only [List.map_map,Function.comp_def,powMonoidHom_apply] using
      ((powMonoidHom (α := ℕ) r).map_list_prod (affineThirtyTwoPrimeFactors.map M)).symm
  rw [hpow] at hpad
  calc
    _ ≤ ((affineThirtyTwoPrimeFactors.map M).prod:ℝ)^r := by exact_mod_cast hpad
    _ ≤ ((312480:ℝ)^d*(2:ℝ)^((245/32:ℝ)*b))^r := pow_le_pow_left₀ (by positivity) hone r
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast (by norm_num),
        show ((245/32:ℝ)*b)*r = (245/32:ℝ)*r*b by ring]

end Erdos1162
end M679

section M727
open Equiv

namespace Erdos1162

def HasLargeCyclicFourPacket {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ a, 64*(Nat.log 2 n+1) ≤ a ∧
    ∃ b, ∃ he : b+4*a = n, HasCyclicFourPacket b a ((subgroupDegreeEquiv he).symm H)

theorem hasLargeCyclicFourPacket_of_charts {n a : ℕ} (H : Subgroup (Perm (Fin n)))
    (ha : 64*(Nat.log 2 n+1) ≤ a) (u : Fin a × MulZMod4 ↪ Fin n)
    (h : ∀ g ∈ H, ∀ i, ∃ t : MulZMod4, ∀ z, g (u (i,z)) = u (i,t*z)) :
    HasLargeCyclicFourPacket H := by
  have hsize := Fintype.card_le_of_injective u u.injective
  rw [Fintype.card_congr (cyclicFourPacketLabels a),Fintype.card_fin,Fintype.card_fin] at hsize
  let b := n-4*a
  have he : b+4*a = n := Nat.sub_add_cancel hsize
  refine ⟨a,ha,b,he,?_⟩
  have transport {m : ℕ} (he : b+4*a = m) (H : Subgroup (Perm (Fin m)))
      (u : Fin a × MulZMod4 ↪ Fin m)
      (h : ∀ g ∈ H, ∀ i, ∃ t : MulZMod4, ∀ z, g (u (i,z)) = u (i,t*z)) :
      HasCyclicFourPacket b a ((subgroupDegreeEquiv he).symm H) := by
    subst m
    change HasCyclicFourPacket b a H
    let e := cyclicFourPacketLabels a
    let v := e.symm.toEmbedding.trans u
    apply hasCyclicFourPacket_of_action H v
    intro g hg
    choose t ht using h g hg
    refine ⟨Multiplicative.ofAdd (fun i => (t i).toAdd),?_⟩
    intro j
    obtain ⟨⟨i,z⟩,rfl⟩ := e.surjective j
    change g (v (cyclicFourPacketLabels a (i,z))) =
      v (cyclicFourPacketPerm a _ (cyclicFourPacketLabels a (i,z)))
    rw [cyclicFourPacketPerm_apply]
    simpa only [v,e,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply,
      toAdd_ofAdd,ofAdd_toAdd] using ht i z
  exact transport he H u h

def IsRegularCyclicFourSupport {X : Type*} (H : Subgroup (Perm X)) (S : Set X) : Prop :=
  ∃ e : MulZMod4 ↪ X, Set.range e = S ∧
    (∀ g ∈ H, ∃ t, ∀ z, g (e z) = e (t*z)) ∧
    (∀ t, ∃ g ∈ H, ∀ z, g (e z) = e (t*z))

def regularCyclicFourSupports {X : Type*} (H : Subgroup (Perm X)) : Set (Set X) :=
  {S | IsRegularCyclicFourSupport H S}

theorem IsRegularCyclicFourSupport.exists_orbit {X : Type*} {H : Subgroup (Perm X)} {S : Set X}
    (hS : IsRegularCyclicFourSupport H S) : ∃ x : X, MulAction.orbit H x = S := by
  obtain ⟨e,rfl,hmove,hfull⟩ := hS
  refine ⟨e 1,?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨⟨g,hg⟩,he⟩ := MulAction.mem_orbit_iff.mp hy
    change g (e 1) = y at he
    obtain ⟨t,ht⟩ := hmove g hg
    exact ⟨t, by simpa only [mul_one] using (ht 1).symm.trans he⟩
  · rintro ⟨t,rfl⟩
    obtain ⟨g,hg,ht⟩ := hfull t
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨⟨g,hg⟩,?_⟩
    change g (e 1) = e t
    simpa only [mul_one] using ht 1

theorem IsRegularCyclicFourSupport.disjoint_of_ne {X : Type*} {H : Subgroup (Perm X)} {S T : Set X}
    (hS : IsRegularCyclicFourSupport H S) (hT : IsRegularCyclicFourSupport H T) (hne : S ≠ T) :
    Disjoint S T := by
  obtain ⟨x,rfl⟩ := hS.exists_orbit
  obtain ⟨y,rfl⟩ := hT.exists_orbit
  rw [Set.disjoint_left]
  intro z hz hz'
  exact hne ((MulAction.orbit_eq_iff.mpr hz).symm.trans (MulAction.orbit_eq_iff.mpr hz'))

theorem exists_regularCyclicFourPacket_charts {X : Type*} [Finite X] (H : Subgroup (Perm X))
    (S : Set (Set X)) (hS : S ⊆ regularCyclicFourSupports H) {a : ℕ} (ha : a ≤ Nat.card S) :
    ∃ u : Fin a × MulZMod4 ↪ X,
      (∀ i, Set.range (fun z => u (i,z)) ∈ S) ∧
      (∀ g ∈ H, ∀ i, ∃ t : MulZMod4, ∀ z, g (u (i,z)) = u (i,t*z)) ∧
      (∀ i t, ∃ g ∈ H, ∀ z, g (u (i,z)) = u (i,t*z)) := by
  classical
  let : Fintype S := Fintype.ofFinite _
  have hs : Fintype.card (Fin a) ≤ Fintype.card S := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact ha
  let f : Fin a ↪ S := Classical.choice (Function.Embedding.nonempty_iff_card_le.mpr hs)
  have hchart (i : Fin a) := hS (f i).property
  choose e he hact hfull using hchart
  let u : Fin a × MulZMod4 ↪ X := ⟨fun x => e x.1 x.2,by
    rintro ⟨i,z⟩ ⟨j,w⟩ hij
    change e i z = e j w at hij
    have heq : i = j := by
      by_contra hne
      have hne' : (f i).val ≠ (f j).val := fun h => hne (f.injective (Subtype.ext h))
      have hdis := IsRegularCyclicFourSupport.disjoint_of_ne (hS (f i).property) (hS (f j).property) hne'
      rw [← he i,← he j, Set.disjoint_left] at hdis
      exact hdis (Set.mem_range_self z) ⟨w,hij.symm⟩
    subst j
    exact Prod.ext rfl ((e i).injective hij)⟩
  refine ⟨u,fun i => ?_,fun g hg i => hact i g hg,fun i t => hfull i t⟩
  change Set.range (e i) ∈ S
  rw [he i]
  exact (f i).property

theorem hasLargeCyclicFourPacket_of_supports {n : ℕ} (H : Subgroup (Perm (Fin n))) (S : Set (Set (Fin n)))
    (hS : S ⊆ regularCyclicFourSupports H) (hcount : 64*(Nat.log 2 n+1) ≤ Nat.card S) :
    HasLargeCyclicFourPacket H := by
  obtain ⟨u,_,h⟩ := exists_regularCyclicFourPacket_charts H S hS hcount
  exact hasLargeCyclicFourPacket_of_charts H le_rfl u h.1

theorem regularCyclicFourSupports_card_lt_of_not_large {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (h : ¬ HasLargeCyclicFourPacket H) :
    Nat.card (regularCyclicFourSupports H) < 64*(Nat.log 2 n+1) := by
  by_contra! hcount
  exact h (hasLargeCyclicFourPacket_of_supports H (regularCyclicFourSupports H) Set.Subset.rfl hcount)

end Erdos1162
end M727

noncomputable section M752
open scoped BigOperators Classical

namespace Erdos1162

local instance {α : Type*} [Finite α] : Fintype α := Fintype.ofFinite α

variable {a d : ℕ} {W ι : Type} [Fintype ι] [AddCommGroup W] [Module (ZMod 2) W]
  [FiniteDimensional (ZMod 2) W] [Finite W]
  {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod 2) (V i)]
  [∀ i, FiniteDimensional (ZMod 2) (V i)] [∀ i, Finite (V i)]

def mixedCyclicFourIncidence
    (e : (Fin d → (ZMod 2)) ≃ₗ[(ZMod 2)] ((W × ((Fin a → (ZMod 2)))) × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) : ℝ :=
  ∑ L : Submodule (ZMod 2) (((Fin a → (ZMod 2))) × (ι → (ZMod 2))), ∑ U : Submodule (ZMod 2) (Fin d → (ZMod 2)),
    if IsFullMixedSubspace e q L U then
      (2 : ℝ)^(Module.finrank (ZMod 2) U * Module.finrank (ZMod 2) L) else 0

private theorem mixed_relation_sum_by_rank
    (f : Submodule (ZMod 2) (((Fin a → (ZMod 2))) × (ι → (ZMod 2))) → ℝ) :
    ∑ L, f L = ∑ j : Fin (Fintype.card ι+1),
      ∑ L : {L : Submodule (ZMod 2) (((Fin a → (ZMod 2))) × (ι → (ZMod 2))) //
        Module.finrank (ZMod 2) (binaryProductProjectRight L) = j.val}, f L.val := by
  let rank : Submodule (ZMod 2) (((Fin a → (ZMod 2))) × (ι → (ZMod 2))) → Fin (Fintype.card ι+1) := fun L =>
    ⟨Module.finrank (ZMod 2) (binaryProductProjectRight L),Nat.lt_succ_of_le
      (by simpa only [Module.finrank_pi] using (binaryProductProjectRight L).finrank_le)⟩
  calc
    _ = ∑ j, ∑ L : {L // rank L = j}, f L.val := (Fintype.sum_fiberwise rank f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      let h : {L // rank L = j} ≃ {L : Submodule (ZMod 2) (((Fin a → (ZMod 2))) × (ι → (ZMod 2))) //
          Module.finrank (ZMod 2) (binaryProductProjectRight L) = j.val} :=
        Equiv.subtypeEquivRight fun _ => Fin.ext_iff
      exact Fintype.sum_equiv h _ _ (fun _ => rfl)

omit [FiniteDimensional (ZMod 2) W] [Finite W]
  [∀ i, FiniteDimensional (ZMod 2) (V i)] [∀ i, Finite (V i)] in

theorem mixedCyclicFourIncidence_eq_byRank
    (e : (Fin d → (ZMod 2)) ≃ₗ[(ZMod 2)] ((W × ((Fin a → (ZMod 2)))) × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) :
    mixedCyclicFourIncidence e q = ∑ j : Fin (Fintype.card ι+1), ∑ k ∈ Finset.range (d+1),
      ∑ L : {L : Submodule (ZMod 2) (((Fin a → (ZMod 2))) × (ι → (ZMod 2))) //
        Module.finrank (ZMod 2) (binaryProductProjectRight L) = j.val},
        (Nat.card {U : Submodule (ZMod 2) (Fin d → (ZMod 2)) //
          Module.finrank (ZMod 2) U = k ∧ IsFullMixedSubspace e q L.val U} : ℝ) *
          (2 : ℝ)^(k*Module.finrank (ZMod 2) L.val) := by
  unfold mixedCyclicFourIncidence
  rw [mixed_relation_sum_by_rank]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ L : {L : Submodule (ZMod 2) (((Fin a → (ZMod 2))) × (ι → (ZMod 2))) //
        Module.finrank (ZMod 2) (binaryProductProjectRight L) = j.val}, ∑ k ∈ Finset.range (d+1),
        (Nat.card {U : Submodule (ZMod 2) (Fin d → (ZMod 2)) //
          Module.finrank (ZMod 2) U = k ∧ IsFullMixedSubspace e q L.val U} : ℝ) *
          (2 : ℝ)^(k*Module.finrank (ZMod 2) L.val) := by
      apply Finset.sum_congr rfl
      intro L _
      exact sum_ite_finrank_eq_sum_range _ fun k => (2 : ℝ)^(k*Module.finrank (ZMod 2) L.val)
    _ = _ := Finset.sum_comm

omit [Finite W] [∀ i, Finite (V i)] in

theorem mixedCyclicFourIncidence_le (ha : 0 < a)
    (hc : 2*Fintype.card ι ≤ d-a)
    (e : (Fin d → (ZMod 2)) ≃ₗ[(ZMod 2)] ((W × ((Fin a → (ZMod 2)))) × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (hv : ∀ i, 2 ≤ Module.finrank (ZMod 2) (V i))
    (hM : ∀ k : ℕ, PullbackMultiplicityAtMost q (2^16) (Fin k → (ZMod 2))) :
    mixedCyclicFourIncidence e q ≤
      64*(Nat.card (Submodule (ZMod 2) ((Fin a → (ZMod 2)))) : ℝ)*(d+1)*(Fintype.card ι+1)*
        (2 : ℝ)^(92-(d+a : ℝ)/2)*Nat.card (Submodule (ZMod 2) (Fin (d+a) → (ZMod 2))) := by
  let c := Fintype.card ι
  let t := Nat.card (Submodule (ZMod 2) ((Fin a → (ZMod 2))))
  let m : ℝ := (2 : ℝ)^(92-(d+a : ℝ)/2)*Nat.card (Submodule (ZMod 2) (Fin (d+a) → (ZMod 2)))
  have had : a ≤ d := by
    have he : Module.finrank (ZMod 2) W + a + ∑ i, Module.finrank (ZMod 2) (V i) = d := by
      simpa only [Module.finrank_pi, Fintype.card_fin, Module.finrank_prod,
        Module.finrank_pi_fintype] using e.finrank_eq.symm
    omega
  have hterm (j k : ℕ) (hj : j ≤ c) (hk : k ≤ d) :
      (∑ L : {L : Submodule (ZMod 2) (((Fin a → (ZMod 2))) × (ι → (ZMod 2))) //
        Module.finrank (ZMod 2) (binaryProductProjectRight L) = j},
        (Nat.card {U : Submodule (ZMod 2) (Fin d → (ZMod 2)) //
          Module.finrank (ZMod 2) U = k ∧ IsFullMixedSubspace e q L.val U} : ℝ) *
          (2 : ℝ)^(k*Module.finrank (ZMod 2) L.val)) ≤ 64*(t : ℝ)*m := by
    let B := {L : Submodule (ZMod 2) (((Fin a → (ZMod 2))) × (ι → (ZMod 2))) //
      Module.finrank (ZMod 2) (binaryProductProjectRight L) = j}
    let w : ℝ := 4*(binaryRankCount d k : ℝ)*((2^16 : ℕ) : ℝ)^j*
      (2 : ℝ)^(k*(a-1))/(2 : ℝ)^(k*j)
    have hB : (Nat.card B : ℝ) ≤ (t : ℝ)*(binaryRankCount c j : ℝ)*(2 : ℝ)^(a*j) := by
      exact_mod_cast card_binaryProductRelations_atRightRank_le_fintype a j ι
    have h₁ : (binaryRankCount d k : ℝ) ≤ 4*(2 : ℝ)^((d-k)*k) := by
      exact_mod_cast binaryRankCount_le_four_mul_pow d k
    let E : ℝ := (k : ℝ)*(((d-a : ℕ) : ℝ)+a-2*j+((a-1 : ℕ) : ℝ)+j-k)+(j : ℝ)*(a+16)
    have hE : E = (k : ℝ)*(d+a-1-k-j)+(j : ℝ)*(a+16) := by
      dsimp only [E]
      rw [Nat.cast_sub had, Nat.cast_sub (Nat.succ_le_iff.mpr ha)]
      push_cast
      ring
    have hnum : (binaryRankCount c j : ℝ)*(2 : ℝ)^E ≤ 4*m := by
      have hh := cyclicFour_mixedRankTerm_le (d-a) a c k (a-1) j hc (by omega) hj
      have hN : d-a+2*a = d+a := by omega
      rw [hN] at hh
      have hr : (((d-a : ℕ) : ℝ)+2*a) = (d+a : ℝ) := by
        rw [Nat.cast_sub had]
        ring
      rw [hr] at hh
      simpa only [E,m,mul_assoc] using hh
    calc
      _ ≤ ∑ _L : B, w := by
        apply Finset.sum_le_sum
        intro L _
        simpa only [w,L.property] using
          natCard_isFullMixedSubspace_mul_le e q hv ha L.val hk (M := _) (hM k)
      _ = (Nat.card B : ℝ)*w := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
      _ ≤ ((t : ℝ)*(binaryRankCount c j : ℝ)*(2 : ℝ)^(a*j))*w :=
        mul_le_mul_of_nonneg_right hB (by positivity)
      _ ≤ ((t : ℝ)*(binaryRankCount c j : ℝ)*(2 : ℝ)^(a*j)) *
          (4*(4*(2 : ℝ)^((d-k)*k))*((2^16 : ℕ) : ℝ)^j*
            (2 : ℝ)^(k*(a-1))/(2 : ℝ)^(k*j)) := by
        dsimp only [w]
        gcongr
      _ = 16*(t : ℝ)*((binaryRankCount c j : ℝ)*(2 : ℝ)^E) := by
        rw [hE]
        have h16 : ((2^16 : ℕ) : ℝ)^j = (2 : ℝ)^(16*(j : ℝ)) := by
          rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← Real.rpow_natCast,Nat.cast_mul,Nat.cast_ofNat]
        rw [h16,← Real.rpow_natCast (2 : ℝ) (a*j),← Real.rpow_natCast (2 : ℝ) ((d-k)*k),
          ← Real.rpow_natCast (2 : ℝ) (k*(a-1)),← Real.rpow_natCast (2 : ℝ) (k*j)]
        simp only [Nat.cast_mul,Nat.cast_sub hk,Nat.cast_sub (Nat.succ_le_iff.mpr ha),Nat.cast_one]
        rw [show (k : ℝ)*(d+a-1-k-j)+(j : ℝ)*(a+16) =
          (a : ℝ)*j+((d-k : ℝ)*k)+16*j+(k : ℝ)*(a-1)-k*j by ring]
        rw [Real.rpow_sub (by positivity),Real.rpow_add (by positivity),
          Real.rpow_add (by positivity),Real.rpow_add (by positivity)]
        ring
      _ ≤ 16*(t : ℝ)*(4*m) := mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = _ := by ring
  rw [mixedCyclicFourIncidence_eq_byRank]
  calc
    _ ≤ ∑ j : Fin (c+1), ∑ k ∈ Finset.range (d+1), 64*(t : ℝ)*m := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k hk
      exact hterm j k (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_add,Nat.cast_one,m,t,c]
      ring

end Erdos1162
end M752

section M768
open Equiv MulAction
open scoped IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

private theorem many_pair_capacity_margin {s t : ℕ} (hs : 5 ≤ s)
    (h : (t:ℝ) ≤ 3*(s:ℝ)/8) : (51/200:ℝ)*t ≤ ((s/2:ℕ):ℝ)/4-1/12 := by
  have hf : (s:ℝ) ≤ 2*((s/2:ℕ):ℝ)+1 := by
    exact_mod_cast (show s ≤ 2*(s/2)+1 by omega)
  by_cases hlarge : 8 ≤ s
  · have hsR : (8:ℝ) ≤ s := by exact_mod_cast hlarge
    linarith
  · have ht : 8*t ≤ 3*s := by
      exact_mod_cast (show (8:ℝ)*t ≤ 3*s by linarith)
    interval_cases s
    · have htR : (t:ℝ) ≤ 1 := by exact_mod_cast (show t ≤ 1 by omega)
      norm_num
      linarith
    · have htR : (t:ℝ) ≤ 2 := by exact_mod_cast (show t ≤ 2 by omega)
      norm_num
      linarith
    · have htR : (t:ℝ) ≤ 2 := by exact_mod_cast (show t ≤ 2 by omega)
      norm_num
      linarith

theorem original_pair_quotient_maps_le_cold {w s : ℕ} (hs : 5 ≤ s)
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)] {x : Fin w}
    {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hfibre : Nat.card B = 2)
    (hpoints : Nat.card (blockSystem U B) = s) :
    ∃ (V : Subgroup (Perm (Fin s))) (D : ℕ) (t : ℕ),
      (51/200:ℝ)*t ≤ ((s/2:ℕ):ℝ)/4-1/12 ∧
      ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), ¬ BinaryCharacterHotExterior (Nat.card U) J →
        (Nat.card (OrbitQuotientMap J U):ℝ) ≤
          (D:ℝ)*(2:ℝ)^(((51/200:ℝ)*t)*b)*Nat.card (OrbitQuotientMap J V) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T := inducedGroup U (blockSystem U B)
  let ρ : U →* WreathProduct (inducedGroup (stabilizer U B) B) T (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let β : U →* T := toInducedGroup U (blockSystem U B)
  have hρ : Function.Injective ρ := hB.canonicalLabelling.imprimitiveEmbedding_injective _
  have hβ : Function.Surjective β := toInducedGroup_surjective
  let φ : inducedGroup (stabilizer U B) B →* PUnit := 1
  let K := ((WreathProduct.map φ).comp ρ).ker
  have hker : β.ker = K := by
    ext g
    change ((ρ g).right = 1) ↔ (ρ g) ∈ (WreathProduct.map φ).ker
    rw [mem_ker_map]
    simp [φ]
  let : IsMulCommutative (Perm B) := Equiv.Perm.isMulCommutative_iff_card_le_two.mpr hfibre.le
  let : IsMulCommutative φ.ker := isMulCommutative_iff.mpr fun a b =>
    Subtype.ext (Subtype.ext (mul_comm a.val.val b.val.val))
  have hlocal (a : φ.ker) : a^2 = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    have h := pow_card_eq_one' (x := a.val.val)
    rwa [Nat.card_perm,hfibre,Nat.factorial_two] at h
  obtain ⟨hKab,hKpow⟩ := elementary_compression_kernel_properties ρ φ hρ hlocal
  let : IsMulCommutative K := hKab
  let : IsMulCommutative β.ker := hker ▸ hKab
  let := zmodModule hlocal
  let := zmodModule hKpow
  let : Finite (Additive φ.ker) := inferInstanceAs (Finite φ.ker)
  let : Module.Finite (ZMod 2) (Additive φ.ker) := Module.Finite.of_finite
  have hcard : Nat.card φ.ker ≤ 2 := by
    calc
      _ ≤ Nat.card (inducedGroup (stabilizer U B) B) :=
        Nat.card_le_card_of_injective φ.ker.subtype φ.ker.subtype_injective
      _ ≤ Nat.card (Perm B) := Nat.card_le_card_of_injective (inducedGroup (stabilizer U B) B).subtype
        (inducedGroup (stabilizer U B) B).subtype_injective
      _ = 2 := by rw [Nat.card_perm,hfibre,Nat.factorial_two]
  have hdim : Module.finrank (ZMod 2) (Additive φ.ker) ≤ 1 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive φ.ker)
    rw [Nat.card_congr Additive.toMul,Nat.card_zmod] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      (by simpa only [pow_one] using h.symm.le.trans hcard)
  let i := blockSystem.baseBlock U B
  let H := compressionCoordinateStabilizer ρ i
  let σ := elementaryCompressionStabilizerRep ρ φ hlocal i
  have hindex : H.index = s := (compressionCoordinateStabilizer_index ρ hβ i).trans hpoints
  obtain ⟨t,ht,hind⟩ := binary_induced_uniform_many_pairs H σ.dual (by rwa [hindex])
    (by rwa [Subspace.dual_finrank_eq])
  rw [hindex] at ht
  let e : β.ker ≃* Multiplicative (Additive K) := MulEquiv.subgroupCongr hker
  have hsep : OrbitFibre.SeparatesKernelQuotients β (Multiplicative (ZMod 2)) t :=
    separates_of_dual_generators 2 β e (conjRepresentation K 2) id
      (fun g k => by rw [conjRepresentation_apply_eq_ofMul]; rfl)
      (elementary_compression_dual_uniform_of_induced_dual ρ φ hρ hβ hlocal hKpow i t hind)
  let f := (Finite.equivFinOfCardEq hpoints).permCongrHom.toMonoidHom.comp T.subtype
  have hf : Function.Injective f := (Finite.equivFinOfCardEq hpoints).permCongrHom.injective.comp T.subtype_injective
  let D := Nat.card (OrbitFibre.InvariantKernelSubgroups β) * Nat.card β.ker ^ Group.rank T
  refine ⟨f.range,D,t,many_pair_capacity_margin hs ht,fun b J hc => ?_⟩
  let M : ℕ := ⌊(2:ℝ)^((51/200:ℝ)*b)⌋₊
  have htcard : Nat.card T ≤ Nat.card U := Nat.card_le_card_of_surjective β hβ
  have hchar (F : OrbitFibre J T) : Nat.card (F.exteriorKernel →* Multiplicative (ZMod 2)) ≤ M := by
    have ⟨hle,hi⟩ := exteriorKernel_index_le F
    exact Nat.le_floor (not_lt.mp fun hz => hc ⟨F.exteriorKernel,hle,hi.trans htcard,hz⟩)
  have hnat := quotient_maps_le_of_exterior_character_bound β hβ J hsep hchar
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at hnat
  have hM : (M:ℝ) ≤ (2:ℝ)^((51/200:ℝ)*b) := Nat.floor_le (by positivity)
  have hpow : (M:ℝ)^t ≤ (2:ℝ)^(((51/200:ℝ)*t)*b) := by
    apply (pow_le_pow_left₀ (by positivity) hM t).trans_eq
    rw [← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    ring
  calc
    _ ≤ (D:ℝ)*(M:ℝ)^t*Nat.card (OrbitQuotientMap J f.range) := by
      exact_mod_cast hnat
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)

end Erdos1162
end M768

section M793
namespace Erdos1162.TreeSylowEight

private structure MatchedDihedralRow where
  source : Mask
  axis : Mask
  codes : Array (Fin 32)
  generators : List Element
  representatives : Array (Fin 128)

private def MatchedDihedralRow.code (r : MatchedDihedralRow) (x : Element) : Fin 32 :=
  r.codes[x.val.val]?.getD 0

private def MatchedDihedralRow.representative (r : MatchedDihedralRow) (c : Fin 32) : Element :=
  Element.mk (r.representatives[c.val]?.getD 0)

private def MatchedDihedralRow.check (r : MatchedDihedralRow) : Bool :=
  let members := packetElements r.source
  packetGenerationCheck r.source r.generators &&
  decide (r.code 1 = 0) &&
  members.all (fun x => decide (r.code x = 0 ↔ maskHas r.axis x)) &&
  r.generators.all (fun x => members.all (fun y =>
    decide (r.code (x * y) = matchedDihedralCodeMul (r.code x) (r.code y)))) &&
  (List.finRange 32).all (fun c =>
    maskHas r.source (r.representative c) && decide (r.code (r.representative c) = c))

private theorem MatchedDihedralRow.sound (r : MatchedDihedralRow) (hc : r.check = true)
    {G : Subgroup Element} (N : Subgroup G)
    (hg : Matches r.source G) (hn : Matches r.axis (N.map G.subtype)) :
    ∃ p : G →* matchedDihedral, Function.Surjective p ∧ p.ker = N := by
  simp only [MatchedDihedralRow.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hgens, hone⟩, hkernel⟩, hsteps⟩, hsurj⟩ := hc
  let f : G → matchedDihedral := fun x => matchedDihedralCode (r.code x.val)
  have hf1 : f 1 = 1 := by
    change matchedDihedralCode (r.code 1) = 1
    rw [hone, matchedDihedralCode_zero]
  let Good : Subgroup G := {
    carrier := {x | ∀ y, f (x * y) = f x * f y}
    one_mem' := by
      change ∀ y : G, f (1 * y) = f 1 * f y
      intro y
      rw [one_mul, hf1, one_mul]
    mul_mem' {a b} ha hb := by
      change ∀ y : G, f (a * y) = f a * f y at ha
      change ∀ y : G, f (b * y) = f b * f y at hb
      change ∀ y : G, f ((a * b) * y) = f (a * b) * f y
      intro y
      rw [mul_assoc a b y, ha (b * y), hb y, ha b, mul_assoc]
    inv_mem' {a} ha := by
      change ∀ y : G, f (a * y) = f a * f y at ha
      change ∀ y : G, f (a⁻¹ * y) = f a⁻¹ * f y
      have h1 := ha a⁻¹
      rw [mul_inv_cancel, hf1] at h1
      have hi : f a⁻¹ = (f a)⁻¹ := eq_inv_of_mul_eq_one_right h1.symm
      intro y
      have hy := ha (a⁻¹ * y)
      rw [← mul_assoc, mul_inv_cancel, one_mul] at hy
      rw [hi, hy, inv_mul_cancel_left] }
  have hgood : G.comap G.subtype ≤ Good := by
    apply packetGenerationCheck_sound hg le_rfl hgens Good
    intro x hx
    change ∀ y : G, f (x * y) = f x * f y
    intro y
    have hy : y.val ∈ packetElements r.source := (mem_packetElements _ _).mpr
      ((hg _).mpr y.property)
    have h := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp hsteps x.val hx) y.val hy)
    change matchedDihedralCode (r.code (x.val * y.val)) =
      matchedDihedralCode (r.code x.val) * matchedDihedralCode (r.code y.val)
    rw [h, matchedDihedralCode_mul]
  let p : G →* matchedDihedral := {
    toFun := f
    map_one' := hf1
    map_mul' x y := hgood (show x ∈ G.comap G.subtype from x.property) y }
  refine ⟨p, ?_, ?_⟩
  · intro z
    obtain ⟨c, rfl⟩ := matchedDihedralCode_surjective z
    have h := List.all_eq_true.mp hsurj c (List.mem_finRange c)
    obtain ⟨hmem, hcode⟩ := Bool.and_eq_true_iff.mp h
    let x : G := ⟨r.representative c, (hg _).mp hmem⟩
    refine ⟨x, ?_⟩
    change matchedDihedralCode (r.code (r.representative c)) = matchedDihedralCode c
    rw [of_decide_eq_true hcode]
  · ext x
    have hx : x.val ∈ packetElements r.source := (mem_packetElements _ _).mpr
      ((hg _).mpr x.property)
    have hk := of_decide_eq_true (List.all_eq_true.mp hkernel x.val hx)
    change matchedDihedralCode (r.code x.val) = 1 ↔ x ∈ N
    rw [← matchedDihedralCode_zero]
    exact matchedDihedralCode_injective.eq_iff.trans
      (hk.trans ((hn _).trans (Subgroup.mem_map_iff_mem G.subtype_injective)))

private def carrier0 : MatchedDihedralRow where
  source := 112984386376317983100976908038895042645
  axis := 1
  codes := #[0, 0, 1, 0, 4, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 8, 0, 13, 0, 12, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 24, 0, 18, 0, 26,
    0, 25, 0, 17, 0, 27, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 0, 30, 0, 20, 0, 28,
    0, 31, 0, 23, 0, 29, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0,
    6, 0, 7, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 14, 0, 11, 0, 10, 0]
  generators := [⟨41⟩, ⟨96⟩, ⟨24⟩, ⟨4⟩, ⟨2⟩]
  representatives := #[0, 2, 100, 102, 4, 6, 96, 98, 26, 24, 126, 124, 30, 28, 122, 120,
    41, 51, 45, 55, 77, 87, 73, 83, 43, 49, 47, 53, 79, 85, 75, 81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem carrier0_checked : carrier0.check = true := by decide +kernel

private def carrier1 : MatchedDihedralRow where
  source := 259512229402444357352478392854987422915
  axis := 1329227995784915872903807060280344577
  codes := #[0, 1, 0, 0, 0, 0, 4, 5, 0, 0, 24, 26, 16, 18, 0, 0,
    0, 0, 20, 22, 28, 30, 0, 0, 12, 13, 0, 0, 0, 0, 8, 9,
    0, 0, 19, 17, 27, 25, 0, 0, 11, 10, 0, 0, 0, 0, 15, 14,
    7, 6, 0, 0, 0, 0, 3, 2, 0, 0, 31, 29, 23, 21, 0, 0,
    0, 0, 31, 29, 23, 21, 0, 0, 7, 6, 0, 0, 0, 0, 3, 2,
    11, 10, 0, 0, 0, 0, 15, 14, 0, 0, 19, 17, 27, 25, 0, 0,
    12, 13, 0, 0, 0, 0, 8, 9, 0, 0, 20, 22, 28, 30, 0, 0,
    0, 0, 24, 26, 16, 18, 0, 0, 0, 1, 0, 0, 0, 0, 4, 5]
  generators := [⟨10⟩, ⟨40⟩, ⟨24⟩, ⟨120⟩, ⟨6⟩, ⟨1⟩]
  representatives := #[0, 1, 55, 54, 6, 7, 49, 48, 30, 31, 41, 40, 24, 25, 47, 46,
    12, 35, 13, 34, 18, 61, 19, 60, 10, 37, 11, 36, 20, 59, 21, 58]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem carrier1_checked : carrier1.check = true := by decide +kernel

private def carrier2 : MatchedDihedralRow where
  source := 260215927645423530883757052741940396995
  axis := 1329227995784915872903807060280344577
  codes := #[0, 1, 0, 0, 0, 0, 4, 5, 16, 18, 0, 0, 0, 0, 24, 26,
    28, 30, 0, 0, 0, 0, 20, 22, 12, 13, 0, 0, 0, 0, 8, 9,
    19, 17, 0, 0, 0, 0, 27, 25, 3, 2, 0, 0, 0, 0, 7, 6,
    15, 14, 0, 0, 0, 0, 11, 10, 31, 29, 0, 0, 0, 0, 23, 21,
    31, 29, 0, 0, 0, 0, 23, 21, 15, 14, 0, 0, 0, 0, 11, 10,
    3, 2, 0, 0, 0, 0, 7, 6, 19, 17, 0, 0, 0, 0, 27, 25,
    12, 13, 0, 0, 0, 0, 8, 9, 28, 30, 0, 0, 0, 0, 20, 22,
    16, 18, 0, 0, 0, 0, 24, 26, 0, 1, 0, 0, 0, 0, 4, 5]
  generators := [⟨8⟩, ⟨40⟩, ⟨24⟩, ⟨120⟩, ⟨6⟩, ⟨1⟩]
  representatives := #[0, 1, 41, 40, 6, 7, 47, 46, 30, 31, 55, 54, 24, 25, 49, 48,
    8, 33, 9, 32, 22, 63, 23, 62, 14, 39, 15, 38, 16, 57, 17, 56]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem carrier2_checked : carrier2.check = true := by decide +kernel

private def carrier3 : MatchedDihedralRow where
  source := 338953159128334988727876886729473392895
  axis := 1
  codes := #[0, 16, 1, 17, 2, 18, 3, 19, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 4, 20, 5, 21, 6, 22, 7, 23,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    8, 24, 9, 25, 10, 26, 11, 27, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 12, 28, 13, 29, 14, 30, 15, 31]
  generators := [⟨24⟩, ⟨120⟩, ⟨2⟩, ⟨6⟩, ⟨1⟩]
  representatives := #[0, 2, 4, 6, 24, 26, 28, 30, 96, 98, 100, 102, 120, 122, 124, 126,
    1, 3, 5, 7, 25, 27, 29, 31, 97, 99, 101, 103, 121, 123, 125, 127]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem carrier3_checked : carrier3.check = true := by decide +kernel

private def carrier4 : MatchedDihedralRow where
  source := 338953159128644469015403805423079260415
  axis := 1329227995784915872903807060280344577
  codes := #[0, 1, 16, 18, 19, 17, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 28, 30, 31, 29, 15, 14,
    0, 0, 0, 0, 0, 0, 0, 0, 4, 5, 20, 22, 23, 21, 7, 6,
    8, 9, 24, 26, 27, 25, 11, 10, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 24, 26, 27, 25, 11, 10,
    4, 5, 20, 22, 23, 21, 7, 6, 0, 0, 0, 0, 0, 0, 0, 0,
    12, 13, 28, 30, 31, 29, 15, 14, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16, 18, 19, 17, 3, 2]
  generators := [⟨40⟩, ⟨24⟩, ⟨120⟩, ⟨2⟩, ⟨6⟩, ⟨1⟩]
  representatives := #[0, 1, 7, 6, 40, 41, 47, 46, 48, 49, 55, 54, 24, 25, 31, 30,
    2, 5, 3, 4, 42, 45, 43, 44, 50, 53, 51, 52, 26, 29, 27, 28]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem carrier4_checked : carrier4.check = true := by decide +kernel

private def carrier5 : MatchedDihedralRow where
  source := 340282366920938463463374607431768211455
  axis := 1329228075013078387168144653841072129
  codes := #[0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23,
    4, 20, 5, 21, 6, 22, 7, 23, 0, 16, 1, 17, 2, 18, 3, 19,
    8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31,
    12, 28, 13, 29, 14, 30, 15, 31, 8, 24, 9, 25, 10, 26, 11, 27,
    8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31,
    12, 28, 13, 29, 14, 30, 15, 31, 8, 24, 9, 25, 10, 26, 11, 27,
    0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23,
    4, 20, 5, 21, 6, 22, 7, 23, 0, 16, 1, 17, 2, 18, 3, 19]
  generators := [⟨8⟩, ⟨40⟩, ⟨24⟩, ⟨120⟩, ⟨2⟩, ⟨6⟩, ⟨1⟩]
  representatives := #[0, 2, 4, 6, 8, 10, 12, 14, 32, 34, 36, 38, 40, 42, 44, 46,
    1, 3, 5, 7, 9, 11, 13, 15, 33, 35, 37, 39, 41, 43, 45, 47]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem carrier5_checked : carrier5.check = true := by decide +kernel

def matchedDihedralCarrierAxes : List (Mask × Mask) :=
  [(112984386376317983100976908038895042645, 1),
   (259512229402444357352478392854987422915, 1329227995784915872903807060280344577),
   (260215927645423530883757052741940396995, 1329227995784915872903807060280344577),
   (338953159128334988727876886729473392895, 1),
   (338953159128644469015403805423079260415, 1329227995784915872903807060280344577),
   (340282366920938463463374607431768211455, 1329228075013078387168144653841072129)]

private def carriers : List MatchedDihedralRow := [carrier0, carrier1, carrier2, carrier3, carrier4, carrier5]

private theorem carriers_matches :
    carriers.map (fun r => (r.source, r.axis)) = matchedDihedralCarrierAxes := rfl

private theorem carriers_checked : carriers.all MatchedDihedralRow.check = true := by
  simp only [carriers, List.all_cons, List.all_nil, Bool.and_true, carrier0_checked, carrier1_checked, carrier2_checked, carrier3_checked, carrier4_checked, carrier5_checked]

theorem exists_matchedDihedral_epi_of_carrier_axis {G : Subgroup Element} (N : Subgroup G)
    {gm nm : Mask} (hrow : (gm, nm) ∈ matchedDihedralCarrierAxes)
    (hg : Matches gm G) (hn : Matches nm (N.map G.subtype)) :
    ∃ p : G →* matchedDihedral, Function.Surjective p ∧ p.ker = N := by
  rw [← carriers_matches] at hrow
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hrow
  have hsource : r.source = gm := congrArg Prod.fst he
  have haxis : r.axis = nm := congrArg Prod.snd he
  exact r.sound (List.all_eq_true.mp carriers_checked r hr) N
    (hsource.symm ▸ hg) (haxis.symm ▸ hn)

theorem nonempty_matchedDihedral_quotient_of_carrier_axis {G : Subgroup Element}
    (N : Subgroup G) [N.Normal]
    {gm nm : Mask} (hrow : (gm, nm) ∈ matchedDihedralCarrierAxes)
    (hg : Matches gm G) (hn : Matches nm (N.map G.subtype)) :
    Nonempty (G ⧸ N ≃* matchedDihedral) := by
  obtain ⟨p, hp, hker⟩ := exists_matchedDihedral_epi_of_carrier_axis N hrow hg hn
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective p hp)⟩

end Erdos1162.TreeSylowEight
end M793

section M795
open Equiv
open scoped BigOperators

namespace Erdos1162

private abbrev p795_Bit := Multiplicative (ZMod 2)

local instance finiteMatchedHom {A B : Type*} [Monoid A] [Monoid B] [Finite A] [Finite B] :
    Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

local instance : DecidableEq dihedralBlock := fun g h =>
  decidable_of_iff (g.val = h.val) ⟨Subtype.ext,congrArg Subtype.val⟩

private def firstPairFlip (g : dihedralBlock) : p795_Bit := Multiplicative.ofAdd (g.val 0).val

set_option maxRecDepth 10000 in
private theorem firstPairFlip_mul (g h : dihedralBlock)
    (hg : dihedralPairExchange g = 1) (hh : dihedralPairExchange h = 1) :
    firstPairFlip (g*h) = firstPairFlip g * firstPairFlip h := by
  revert g h
  decide +kernel

private def firstPairCharacter : dihedralPairExchange.ker →* p795_Bit where
  toFun g := firstPairFlip g.val
  map_one' := by decide +kernel
  map_mul' g h := firstPairFlip_mul g.val h.val g.property h.property

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in

private theorem eq_of_firstPairFlips (d g h : dihedralBlock)
    (hd : dihedralPairExchange d ≠ 1)
    (hg : dihedralPairExchange g = 1) (hh : dihedralPairExchange h = 1)
    (h₁ : firstPairFlip g = firstPairFlip h)
    (h₂ : firstPairFlip (d*g*d⁻¹) = firstPairFlip (d*h*d⁻¹)) : g = h := by
  revert d g h
  decide +kernel

private def firstPairOfLift {J : Type*} [Group J] (χ : J →* p795_Bit)
    (f : J →* dihedralBlock) (h : dihedralPairExchange.comp f = χ) : χ.ker →* p795_Bit :=
  firstPairCharacter.comp ((f.comp χ.ker.subtype).codRestrict dihedralPairExchange.ker
    (fun k => (DFunLike.congr_fun h k.val).trans k.property))

private theorem dihedral_lift_eq {J : Type*} [Group J] (χ : J →* p795_Bit)
    (f g : J →* dihedralBlock) (hf : dihedralPairExchange.comp f = χ)
    (hg : dihedralPairExchange.comp g = χ) (t : J) (ht : χ t ≠ 1)
    (htEq : f t = g t) (hpair : firstPairOfLift χ f hf = firstPairOfLift χ g hg) : f = g := by
  have hflip (k : χ.ker) : firstPairFlip (f k.val) = firstPairFlip (g k.val) :=
    DFunLike.congr_fun hpair k
  have hker (k : χ.ker) : f k.val = g k.val := by
    have hd : dihedralPairExchange (f t) ≠ 1 := fun he =>
      ht ((DFunLike.congr_fun hf t).symm.trans he)
    apply eq_of_firstPairFlips (f t) (f k.val) (g k.val) hd
      ((DFunLike.congr_fun hf k.val).trans k.property)
      ((DFunLike.congr_fun hg k.val).trans k.property) (hflip k)
    have hk := hflip (MulAut.conjNormal t k)
    change firstPairFlip (f (t*k.val*t⁻¹)) = firstPairFlip (g (t*k.val*t⁻¹)) at hk
    simpa only [map_mul,map_inv,← htEq] using hk
  apply MonoidHom.ext
  intro x
  by_cases hx : χ x = 1
  · exact hker ⟨x,hx⟩
  have hbit : ∀ a b : p795_Bit, a ≠ 1 → b ≠ 1 → a = b := by decide +kernel
  let k : χ.ker := ⟨t⁻¹*x,by
    change χ (t⁻¹*x) = 1
    rw [map_mul,map_inv,hbit (χ x) (χ t) hx ht,inv_mul_cancel]⟩
  have hkx : t*k.val = x := by simp [k]
  calc
    f x = f t * f k.val := by rw [← f.map_mul,hkx]
    _ = g t * g k.val := congrArg₂ (· * ·) htEq (hker k)
    _ = g x := by rw [← g.map_mul,hkx]

private def matchedFirst : matchedDihedral →* dihedralBlock :=
  (MonoidHom.fst _ _).comp matchedDihedral.subtype

private def matchedSecond : matchedDihedral →* dihedralBlock :=
  (MonoidHom.snd _ _).comp matchedDihedral.subtype

private def matchedDihedralExchange : matchedDihedral →* p795_Bit := dihedralPairExchange.comp matchedFirst

private theorem matchedDihedralExchange_surjective : Function.Surjective matchedDihedralExchange :=
  dihedralPairExchange_surjective.comp matchedDihedral_fst_surjective

private theorem matched_second_exchange (q : matchedDihedral) :
    dihedralPairExchange (matchedSecond q) = matchedDihedralExchange q :=
  ((mem_matchedDihedral q.val).mp q.property).symm

private abbrev ExchangeFibre {J : Type*} [Group J] (χ : J →* p795_Bit) :=
  {f : J →* matchedDihedral // matchedDihedralExchange.comp f = χ}

private theorem card_matched_dihedral_exchange_fibre_le {J : Type*} [Group J] [Finite J]
    (χ : J →* p795_Bit) (hχ : Function.Surjective χ) :
    Nat.card (ExchangeFibre χ) ≤ Nat.card matchedDihedral * Nat.card (χ.ker →* p795_Bit)^2 := by
  let c : p795_Bit := Multiplicative.ofAdd (1 : ZMod 2)
  obtain ⟨t,ht⟩ := hχ c
  have hne : χ t ≠ 1 := ht.trans_ne (by decide)
  let first (f : ExchangeFibre χ) := matchedFirst.comp f.val
  let second (f : ExchangeFibre χ) := matchedSecond.comp f.val
  have hfirst (f : ExchangeFibre χ) : dihedralPairExchange.comp (first f) = χ := f.property
  have hsecond (f : ExchangeFibre χ) : dihedralPairExchange.comp (second f) = χ := by
    apply MonoidHom.ext
    intro x
    exact (matched_second_exchange (f.val x)).trans (DFunLike.congr_fun f.property x)
  let code (f : ExchangeFibre χ) : matchedDihedral × ((χ.ker →* p795_Bit) × (χ.ker →* p795_Bit)) :=
    ⟨f.val t,firstPairOfLift χ (first f) (hfirst f),firstPairOfLift χ (second f) (hsecond f)⟩
  have hi : Function.Injective code := by
    intro f g he
    have htEq := congrArg Prod.fst he
    have h₁ := dihedral_lift_eq χ (first f) (first g) (hfirst f) (hfirst g) t hne
      (congrArg (fun x : matchedDihedral => x.val.1) htEq) (congrArg (fun x => x.2.1) he)
    have h₂ := dihedral_lift_eq χ (second f) (second g) (hsecond f) (hsecond g) t hne
      (congrArg (fun x : matchedDihedral => x.val.2) htEq) (congrArg (fun x => x.2.2) he)
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    exact Subtype.ext (Prod.ext (DFunLike.congr_fun h₁ x) (DFunLike.congr_fun h₂ x))
  simpa only [Nat.card_prod,pow_two] using Nat.card_le_card_of_injective code hi

private theorem card_cold_exchange_kernel_characters_le {b : ℕ} (J : Subgroup (Perm (Fin b)))
    (hJ : ¬ BinaryCharacterHotExterior 2 J) (χ : J →* p795_Bit)
    (hχ : Function.Surjective χ) :
    (Nat.card (χ.ker →* p795_Bit) : ℝ) ≤ (2:ℝ)^((51/200:ℝ)*b) := by
  let F := χ.ker.map J.subtype
  have hF : F ≤ J := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have hidx : F.relIndex J = 2 := by
    have h := Subgroup.relIndex_map_map_of_injective χ.ker (⊤ : Subgroup J) J.subtype_injective
    rw [← MonoidHom.range_eq_map,J.range_subtype,Subgroup.relIndex_top_right,Subgroup.index_ker,
      MonoidHom.range_eq_top.mpr hχ,Subgroup.card_top] at h
    rwa [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod] at h
  let e := χ.ker.equivMapOfInjective J.subtype J.subtype_injective
  rw [Nat.card_congr e.monoidHomCongrLeftEquiv]
  exact le_of_not_gt (fun hm => hJ ⟨F,hF,hidx.le,hm⟩)

theorem card_matched_dihedral_epi_le_of_cold {b : ℕ} (J : Subgroup (Perm (Fin b)))
    (hJ : ¬ BinaryCharacterHotExterior 2 J) :
    (Nat.card {f : J →* matchedDihedral // Function.Surjective f} : ℝ) ≤
      Nat.card matchedDihedral * (2:ℝ)^((153/200:ℝ)*b) := by
  classical
  let C := {f : J →* p795_Bit // Function.Surjective f}
  let D := Σ c : C, ExchangeFibre c.val
  let code (f : {f : J →* matchedDihedral // Function.Surjective f}) : D :=
    ⟨⟨matchedDihedralExchange.comp f.val,matchedDihedralExchange_surjective.comp f.property⟩,
      ⟨f.val,rfl⟩⟩
  have hi : Function.Injective code := fun _ _ h =>
    Subtype.ext (congrArg (fun z : D => z.2.val) h)
  let : Fintype C := Fintype.ofFinite _
  let p := (2:ℝ)^((51/200:ℝ)*b)
  have hJchar : (Nat.card (J →* p795_Bit) : ℝ) ≤ p :=
    le_of_not_gt (fun hc => hJ ⟨J,le_rfl,by rw [Subgroup.relIndex_self]; decide,hc⟩)
  have hC : (Nat.card C : ℝ) ≤ p :=
    (by exact_mod_cast (Nat.card_le_card_of_injective (Subtype.val : C → J →* p795_Bit)
      Subtype.val_injective) : (Nat.card C:ℝ) ≤ Nat.card (J →* p795_Bit)).trans hJchar
  have h := Nat.card_le_card_of_injective code hi
  rw [Nat.card_sigma] at h
  have hreal : (Nat.card {f : J →* matchedDihedral // Function.Surjective f} : ℝ) ≤
      ∑ c : C, (Nat.card (ExchangeFibre c.val) : ℝ) := by exact_mod_cast h
  apply hreal.trans
  calc
    _ ≤ ∑ _ : C, (Nat.card matchedDihedral : ℝ)*p^2 := by
      apply Finset.sum_le_sum
      intro c _
      apply (by exact_mod_cast card_matched_dihedral_exchange_fibre_le c.val c.property :
        (Nat.card (ExchangeFibre c.val) : ℝ) ≤
          Nat.card matchedDihedral * (Nat.card (c.val.ker →* p795_Bit) : ℝ)^2).trans
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (card_cold_exchange_kernel_characters_le J hJ c.val c.property) _) (Nat.cast_nonneg _)
    _ = (Nat.card C : ℝ)*((Nat.card matchedDihedral : ℝ)*p^2) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
    _ ≤ p*((Nat.card matchedDihedral : ℝ)*p^2) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by
      rw [show p*((Nat.card matchedDihedral : ℝ)*p^2) = (Nat.card matchedDihedral : ℝ)*(p*p*p) by ring]
      dsimp only [p]
      rw [← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
      congr 2
      ring

end Erdos1162
end M795

section M826
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

def quartetTernaryScalar : ℤˣ →* (ZMod 3)ˣ := Units.map (Int.castRingHom (ZMod 3)).toMonoidHom

def quartetTernaryRepresentation : Representation (ZMod 3) ℤˣ (ZMod 3) where
  toFun u := LinearMap.lsmul (ZMod 3) (ZMod 3) (quartetTernaryScalar u).val
  map_one' := by
    apply LinearMap.ext
    intro x
    change (quartetTernaryScalar 1).val*x = x
    simp
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    change (quartetTernaryScalar (a*b)).val * x =
      (quartetTernaryScalar a).val * ((quartetTernaryScalar b).val*x)
    simp only [map_mul, Units.val_mul, mul_assoc]

@[simp] theorem quartetTernaryRepresentation_apply (u : ℤˣ) (x : ZMod 3) :
    quartetTernaryRepresentation u x = (quartetTernaryScalar u).val*x := rfl

private theorem ternary_conj_by_sign : ∀ g k : Perm (Fin 3), Perm.sign k = 1 →
    g*k*g⁻¹ = if Perm.sign g = 1 then k else k⁻¹ := by decide

noncomputable def quartetTernaryKernelEquiv (L : Subgroup (Perm (Fin 3)))
    (hL : 3 ∣ Nat.card L) : (Perm.sign.comp L.subtype).ker ≃* Multiplicative (ZMod 3) := by
  let := isCyclic_of_prime_card (quartet_pairing_sign_kernel_card_three L hL)
  apply mulEquivOfCyclicCardEq
  rw [quartet_pairing_sign_kernel_card_three L hL, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem quartetTernaryKernelEquiv_conj (L : Subgroup (Perm (Fin 3))) (hL : 3 ∣ Nat.card L)
    (g : L) (k : (Perm.sign.comp L.subtype).ker) :
    (quartetTernaryKernelEquiv L hL (MulAut.conjNormal g k)).toAdd =
      quartetTernaryRepresentation (Perm.sign g.val) (quartetTernaryKernelEquiv L hL k).toAdd := by
  have h := ternary_conj_by_sign g.val k.val.val k.property
  let e := quartetTernaryKernelEquiv L hL
  rcases Int.units_eq_one_or (Perm.sign g.val) with hg | hg
  · have hk : MulAut.conjNormal g k = k := by
      apply Subtype.ext
      apply Subtype.ext
      change g.val*k.val.val*g.val⁻¹ = k.val.val
      simpa only [hg, ite_true] using h
    rw [hk, hg, map_one]
    rfl
  · have hne : Perm.sign g.val ≠ 1 := hg.trans_ne (by decide)
    have hk : MulAut.conjNormal g k = k⁻¹ := by
      apply Subtype.ext
      apply Subtype.ext
      change g.val*k.val.val*g.val⁻¹ = k.val.val⁻¹
      simpa only [ite_eq_right hne] using h
    rw [hk, hg, map_inv, quartetTernaryRepresentation_apply]
    change -(e k).toAdd = (-1 : ZMod 3)*(e k).toAdd
    rw [neg_one_mul]

private theorem ternary_order_three_cycle : ∀ g : Perm (Fin 3), g^3 = 1 → g ≠ 1 →
    ∀ i : Fin 3, ∃ n : Fin 3, (g^(n:ℕ)) 0 = i := by decide

private theorem exists_cycle_of_card_three {X : Type} [Finite X] (J : Subgroup (Perm X))
    [IsPretransitive J X] (hs : Nat.card X = 3) (e : X ≃ Fin 3) :
    ∃ q : J, ∀ i : X, ∃ n : ℕ, ((q.val)^n) (e.symm 0) = i := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdiv : 3 ∣ Nat.card J := by
    have h := (stabilizer J (e.symm 0)).card_eq_card_quotient_mul_card_subgroup
    rw [← Subgroup.index, index_stabilizer_of_transitive J (e.symm 0), hs] at h
    exact ⟨_,h⟩
  obtain ⟨q,hq⟩ := exists_prime_orderOf_dvd_card' 3 hdiv
  have hq3 : q^3 = 1 := (orderOf_eq_prime_iff.mp hq).1
  have hqne : q ≠ 1 := (orderOf_eq_prime_iff.mp hq).2
  let f := e.permCongrHom.toMonoidHom.comp J.subtype
  have hf : Function.Injective f := e.permCongrHom.injective.comp Subtype.val_injective
  have hp3 : (f q)^3 = 1 := by rw [← map_pow,hq3,map_one]
  have hpne : f q ≠ 1 := fun h => hqne (hf (h.trans (map_one _).symm))
  refine ⟨q,fun i => ?_⟩
  obtain ⟨n,hn⟩ := ternary_order_three_cycle (f q) hp3 hpne (e i)
  refine ⟨n.val,e.injective ?_⟩
  rw [← map_pow] at hn
  exact hn

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

noncomputable abbrev quartetSignWreath := QuotientGroup.kerLift ((WreathProduct.map
  (Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)).comp
    (quartetPairingWreath U hB hsize))

noncomputable def threeQuartetSignLabels (hs : Nat.card (blockSystem U B) = 3) :
    ℤˣ × blockSystem U B ≃ Fin 6 :=
  Finite.equivFinOfCardEq (by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int, hs])

noncomputable def threeQuartetSignPermutation (hs : Nat.card (blockSystem U B) = 3) :
    ((U ⧸ quartetTranslationKernel U hB hsize) ⧸ ((WreathProduct.map
      (Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)).comp
        (quartetPairingWreath U hB hsize)).ker) →* Perm (Fin 6) :=
  (threeQuartetSignLabels U hs).permCongrHom.toMonoidHom.comp
    ((WreathProduct.toPerm ℤˣ (inducedGroup U (blockSystem U B)) (blockSystem U B) ℤˣ).comp
      (quartetSignWreath U hB hsize))

theorem threeQuartetSignPermutation_injective (hs : Nat.card (blockSystem U B) = 3) :
    Function.Injective (threeQuartetSignPermutation U hB hsize hs) :=
  (threeQuartetSignLabels U hs).permCongrHom.injective.comp
    (WreathProduct.toPerm_injective.comp (QuotientGroup.kerLift_injective _))

theorem three_quartet_ternary_ambient_dual_uniform (hs : Nat.card (blockSystem U B) = 3) :
    SubrepresentationsGeneratedByAtMost
      (wreathCoordinateRepresentation (quartetSignWreath U hB hsize) quartetTernaryRepresentation).dual 1 := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let ρ := quartetSignWreath U hB hsize
  let Q := inducedGroup U (blockSystem U B)
  let top := Q.subtype.comp (wreathTopHom ρ)
  let J := top.range
  let : IsPretransitive J (blockSystem U B) := ⟨fun i j => by
    obtain ⟨a,ha⟩ := quartetPairingWreath_top_transitive U hB hsize i j
    refine ⟨top.rangeRestrict (QuotientGroup.mk' _ a),?_⟩
    exact ha⟩
  let e : blockSystem U B ≃ Fin 3 := Finite.equivFinOfCardEq hs

  exact (exists_cycle_of_card_three J hs e).elim fun q hcycle =>
    (MonoidHom.mem_range.mp q.property).elim fun g hg =>
      (cyclic_wreath_scalar_uniform ρ quartetTernaryRepresentation g (e.symm 0) fun i =>
        (hcycle i).imp fun n hn => by
          have he : (top g)^n = Q.subtype (((ρ g).right)^n) := (map_pow Q.subtype _ _).symm
          rw [← hg, he] at hn
          exact hn).2

end Erdos1162
end M826

section M912
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

set_option synthInstance.maxSize 256 in
set_option maxRecDepth 4096 in
private theorem order_three_four_point_two_seeds : ∀ g : Perm (Fin 4), g^3 = 1 → g ≠ 1 →
    ∃ seed : Fin 2 → Fin 4, ∀ i : Fin 4, ∃ j : Fin 2, ∃ n : Fin 3, (g^(n:ℕ)) (seed j) = i := by
  decide

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

noncomputable def fourQuartetTopPermutation (hs : Nat.card (blockSystem U B) = 4) :
    (U ⧸ quartetTranslationKernel U hB hsize) →* Perm (Fin 4) :=
  (Finite.equivFinOfCardEq hs).permCongrHom.toMonoidHom.comp
    ((inducedGroup U (blockSystem U B)).subtype.comp
      (wreathTopHom (quartetPairingWreath U hB hsize)))

theorem fourQuartetTopPermutation_injective (hs : Nat.card (blockSystem U B) = 4)
    (hN : quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype = ⊥) :
    Function.Injective (fourQuartetTopPermutation U hB hsize hs) :=
  (Finite.equivFinOfCardEq hs).permCongrHom.injective.comp
    (Subtype.val_injective.comp (quartet_pairing_top_injective_of_trivial_cubic_core U hB hsize hN))

theorem four_quartet_translation_dual_uniform_of_trivial_cubic_core
    (hs : Nat.card (blockSystem U B) = 4)
    (hN : quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype = ⊥) :
    SubrepresentationsGeneratedByAtMost
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual 4 := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let R := U ⧸ quartetTranslationKernel U hB hsize
  let ρ := quartetPairingWreath U hB hsize
  let L := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
  let : MulAction R (blockSystem U B) := MulAction.compHom (blockSystem U B) (wreathTopHom ρ)
  let F := fourQuartetTopPermutation U hB hsize hs
  have hF : Function.Injective F := fourQuartetTopPermutation_injective U hB hsize hs hN
  have hr : 3 ∣ Nat.card R := three_dvd_order_of_full_cubic_component ρ (blockSystem.baseBlock U B)
    (quartetPairingWreath_fullComponent U hB hsize)
    (quartet_pairing_range_three_dvd (inducedGroup (stabilizer U B) B) hsize)
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 3 hr
  have hg₃ : (F g)^3 = 1 := by rw [← map_pow,(orderOf_eq_prime_iff.mp hg).1,map_one]
  have hgne : F g ≠ 1 := fun h => (orderOf_eq_prime_iff.mp hg).2 (hF (h.trans (map_one F).symm))
  obtain ⟨s,hscover⟩ := order_three_four_point_two_seeds (F g) hg₃ hgne
  let e : blockSystem U B ≃ Fin 4 := Finite.equivFinOfCardEq hs
  let P := Subgroup.zpowers g
  let O := orbitRel.Quotient P (blockSystem U B)
  let : Setoid (blockSystem U B) := orbitRel P (blockSystem U B)
  let q (j : Fin 2) : O := Quotient.mk' (e.symm (s j))
  have hq : Function.Surjective q := by
    intro o
    refine Quotient.inductionOn o ?_
    intro i
    obtain ⟨j,n,hn⟩ := hscover (e i)
    refine ⟨j,Quotient.sound ?_⟩
    apply orbitRel_apply.mpr
    apply mem_orbit_symm.mp
    let a : P := ⟨g^(n:ℕ),P.pow_mem (Subgroup.mem_zpowers g) _⟩
    refine ⟨a,e.injective ?_⟩
    rw [← map_pow] at hn
    exact hn
  have hcount : Nat.card O ≤ 2 := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective q hq
  let ℓ : Representation (ZMod 2) L QuartetBinaryPlane := quartetPairingRepresentation.comp L.subtype
  let D := Module.Dual (ZMod 2) QuartetBinaryPlane
  let A : Representation (ZMod 2) R (blockSystem U B → D) := wreathCoordinateRepresentation ρ ℓ.dual
  let basis : Module.Basis (Fin 2) (ZMod 2) D :=
    Module.finBasisOfFinrankEq _ _ (by
      rw [Subspace.dual_finrank_eq,Module.finrank_fin_fun])
  have hgen : GeneratedByAtMost (A.comp P.subtype) 4 :=
    wreath_coordinate_generatedBy_of_orbit_basis (ρ.comp P.subtype) ℓ.dual basis (by
      change Nat.card O * Fintype.card (Fin 2) ≤ 4
      rw [Fintype.card_fin]
      omega)
  let : NeZero (Nat.card P : ZMod 2) := ⟨by
    rw [Nat.card_zpowers,hg]
    decide⟩
  have h := SubrepresentationsGeneratedByAtMost.of_precomp (ρ := A) P.subtype
    (GeneratedByAtMost.subrepresentations_of_natCard_ne_zero (A.comp P.subtype) hgen)
  exact SubrepresentationsGeneratedByAtMost.of_surjective_intertwining h
    (quartetTranslationDualProjection U hB hsize)
    (quartetTranslationDualProjection_surjective U hB hsize)

end Erdos1162
end M912

section M917
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

private theorem binary_uniform_of_fixedFree_and_cyclic {G L V : Type*}
    [Group G] [Group L] [Finite L] [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] [NeZero (Nat.card L : ZMod 2)]
    (A : Representation (ZMod 2) G V) (f : L →* G) (g : L)
    (hfixed : ∀ v : V, A (f g) v = v → v = 0)
    (hgen : GeneratedByAtMost A 1) {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank (ZMod 2) V ≤ 2*n+2) :
    SubrepresentationsGeneratedByAtMost A n := by
  intro M
  by_cases hM : M.toSubmodule = ⊤
  · let i : A.IntertwiningMap M.toRepresentation :=
      { toLinearMap := (LinearMap.id : V →ₗ[ZMod 2] V).codRestrict _
          (fun v => by rw [hM]; exact Submodule.mem_top)
        isIntertwining' := by
          intro a
          apply LinearMap.ext
          intro v
          exact Subtype.ext rfl }
    have hi : Function.Surjective i := fun v => ⟨v.val, Subtype.ext rfl⟩
    obtain ⟨s,hs⟩ := hgen.of_surjective_intertwining i hi
    exact GeneratedByAtMost.of_card_le s (by simpa using hn) hs
  · have hMdim : Module.finrank (ZMod 2) M.toSubmodule < 2*n+2 :=
      (Submodule.finrank_lt hM).trans_le hdim
    have hMfixed (v : M.toSubmodule) (hv : M.toRepresentation (f g) v = v) : v = 0 :=
      Subtype.ext (hfixed v.val (congrArg Subtype.val hv))
    obtain ⟨s,hs⟩ := binary_generatedBy_half_of_fixedFree
      (M.toRepresentation.comp f) g hMfixed
    apply GeneratedByAtMost.of_precomp (ρ := M.toRepresentation) f
    exact GeneratedByAtMost.of_card_le s (by simpa only [Fintype.card_fin] using
      (show Module.finrank (ZMod 2) M.toSubmodule / 2 ≤ n by omega)) hs

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

theorem quartet_common_type_translation_dual_uniform
    {m : ℕ} (hm : 1 ≤ m) (hs : Nat.card (blockSystem U B) = m+1)
    (hN : Nat.card (quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype) = 3) :
    SubrepresentationsGeneratedByAtMost
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual m := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let R := U ⧸ quartetTranslationKernel U hB hsize
  let ρ := quartetPairingWreath U hB hsize
  let L := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
  let f := L.subtype
  let N := quartetCubicCore ρ f
  let ℓ : Representation (ZMod 2) L QuartetBinaryPlane := quartetPairingRepresentation.comp f
  let D := Module.Dual (ZMod 2) QuartetBinaryPlane
  let A : Representation (ZMod 2) R (blockSystem U B → D) := wreathCoordinateRepresentation ρ ℓ.dual
  have hNne : N ≠ ⊥ := by
    intro h
    change Nat.card N = 3 at hN
    rw [h, Nat.card_unique] at hN
    norm_num at hN
  have hvector : ∀ i : blockSystem U B, ∃ v : D, ∀ z : D, z ≠ 0 → ∃ a : R,
      (ρ a).right • i = i ∧ ℓ.dual ((ρ a).left i) v = z := by
    intro i
    obtain ⟨v,_,hv⟩ := quartetPairingWreath_cubic_dual_orbit U hB hsize i hNne
    refine ⟨v,fun z hz => ?_⟩
    obtain ⟨g,hg⟩ := hv z hz
    refine ⟨g.val,?_,?_⟩
    · rw [quartet_cubic_core_top ρ f g, one_smul]
    · change ℓ.dual (quartetCubicCoordinate ρ f i g) v = z
      rw [Representation.dual_apply] at hg ⊢
      change (Module.Dual.transpose (quartetPairingRepresentation
        (f ((quartetCubicCoordinate ρ f i g)⁻¹)))) v = z
      rw [map_inv]
      exact hg
  have hgen : GeneratedByAtMost A 1 := by
    apply wreath_coordinate_generatedBy_orbits ρ ℓ.dual hvector
    let : MulAction R (blockSystem U B) := MulAction.compHom (blockSystem U B) (wreathTopHom ρ)
    have htrans : IsPretransitive R (blockSystem U B) :=
      ⟨quartetPairingWreath_top_transitive U hB hsize⟩
    let : Subsingleton (orbitRel.Quotient R (blockSystem U B)) :=
      (pretransitive_iff_subsingleton_quotient R (blockSystem U B)).mp htrans
    have h := Nat.card_le_card_of_injective
      (f := fun _ : orbitRel.Quotient R (blockSystem U B) => (0 : Fin 1))
      (fun _ _ _ => Subsingleton.elim _ _)
    simpa only [Nat.card_fin] using h
  let : NeZero (Nat.card N : ZMod 2) :=
    ⟨by rw [show Nat.card N = 3 from hN]; decide⟩
  have hdim : Module.finrank (ZMod 2) (blockSystem U B → D) ≤ 2*m+2 := by
    have hD : Module.finrank (ZMod 2) D = 2 := by
      change Module.finrank (ZMod 2) (Module.Dual (ZMod 2) QuartetBinaryPlane) = 2
      rw [Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hslots :
        Module.finrank (ZMod 2) (blockSystem U B → D) = 2 * Nat.card (blockSystem U B) := by
      rw [Module.finrank_pi_fintype,hD,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        ← Nat.card_eq_fintype_card]
      exact Nat.mul_comm _ _
    rw [hslots,hs,Nat.mul_add,Nat.mul_one]
  obtain ⟨g,hg⟩ := quartet_cubic_core_fixedFree_of_card_three U hB hsize hN
  have hb := binary_uniform_of_fixedFree_and_cyclic A N.subtype g hg hgen hm hdim
  exact SubrepresentationsGeneratedByAtMost.of_surjective_intertwining hb
    (quartetTranslationDualProjection U hB hsize)
    (quartetTranslationDualProjection_surjective U hB hsize)

theorem four_quartet_common_type_translation_dual_uniform
    (hs : Nat.card (blockSystem U B) = 4)
    (hN : Nat.card (quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype) = 3) :
    SubrepresentationsGeneratedByAtMost
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual 3 :=
  quartet_common_type_translation_dual_uniform U hB hsize (by decide) hs hN

end Erdos1162
end M917

section M924
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

theorem sylow_stabilizer_index_not_dvd_of_orbit_card_dvd_degree
    {G I : Type} [Group G] [Finite G] [Finite I] [MulAction G I] [IsPretransitive G I]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (i : I)
    (hdvd : Nat.card (orbit P i) ∣ Nat.card I) :
    ¬ p ∣ ((P : Subgroup G).subgroupOf (stabilizer G i)).index := by
  let H := stabilizer G i
  let S : Subgroup G := P
  have hi : (S.subgroupOf H).index * H.index = H.relIndex S * S.index := by
    change S.relIndex H * H.index = H.relIndex S * S.index
    rw [← Subgroup.index_inf, ← Subgroup.index_inf, inf_comm]
  have hs : H.relIndex S = Nat.card (orbit P i) := by
    dsimp only [H,Subgroup.relIndex]
    rw [stabilizer_subgroupOf,index_stabilizer,← Nat.card_coe_set_eq]
  let : Nonempty (orbit P i) := ⟨⟨i,mem_orbit_self i⟩⟩
  obtain ⟨k,hk⟩ := hdvd
  have hH : H.index = Nat.card I := index_stabilizer_of_transitive G i
  rw [hs,hH,hk,mul_left_comm] at hi
  have he : (S.subgroupOf H).index*k = S.index := Nat.eq_of_mul_eq_mul_left Nat.card_pos hi
  intro h
  exact P.not_dvd_index (he ▸ dvd_mul_of_dvd_left h k)

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

theorem quartet_translation_dual_uniform_of_sylow_orbit_dvd {e : ℕ}
    (hdiv : 3^e ∣ Nat.card (blockSystem U B))
    (P : Sylow 3 (U ⧸ quartetTranslationKernel U hB hsize))
    (hP :
      letI := MulAction.compHom (blockSystem U B) (wreathTopHom (quartetPairingWreath U hB hsize))
      ∀ i : blockSystem U B, Nat.card (orbit P i) ∣ Nat.card (blockSystem U B)) :
    SubrepresentationsGeneratedByAtMost
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual
      (Nat.card (blockSystem U B) / 3^e) := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let R := U ⧸ quartetTranslationKernel U hB hsize
  let ρ := quartetPairingWreath U hB hsize
  let L := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
  let S : Subgroup R := P
  let : MulAction R (blockSystem U B) := MulAction.compHom (blockSystem U B) (wreathTopHom ρ)
  let : IsPretransitive R (blockSystem U B) := ⟨quartetPairingWreath_top_transitive U hB hsize⟩
  let ℓ : Representation (ZMod 2) L QuartetBinaryPlane := quartetPairingRepresentation.comp L.subtype
  let D := Module.Dual (ZMod 2) QuartetBinaryPlane
  let A : Representation (ZMod 2) R (blockSystem U B → D) := wreathCoordinateRepresentation ρ ℓ.dual
  have hvector : ∀ i : blockSystem U B, ∃ v : D, ∀ z : D, z ≠ 0 → ∃ a : S,
      (ρ a.val).right • i = i ∧ ℓ.dual ((ρ a.val).left i) v = z := by
    intro i
    let H := stabilizer R i
    let K := S.subgroupOf H
    let φ : H →* L := blockCoordinate ρ i
    have hφ : Function.Surjective φ := quartetPairingWreath_fullComponent U hB hsize i
    let E := K.map φ
    have hn : ¬ 3 ∣ K.index := sylow_stabilizer_index_not_dvd_of_orbit_card_dvd_degree P i (hP i)
    have hnE : ¬ 3 ∣ E.index := fun h => hn (h.trans (K.index_map_dvd hφ))
    have hL : 3 ∣ Nat.card L :=
      quartet_pairing_range_three_dvd (inducedGroup (stabilizer U B) B) hsize
    rw [← E.card_mul_index] at hL
    have hE : 3 ∣ Nat.card E := ((Nat.Prime.dvd_mul Nat.prime_three).mp hL).resolve_right hnE
    obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' 3 hE
    let C := Subgroup.zpowers a
    have hc : Nat.card C = 3 := (Nat.card_zpowers a).trans ha
    let f := L.subtype.comp (E.subtype.comp C.subtype)
    have hf : Function.Injective (quartetPairingRepresentation.comp f) :=
      quartetPairingRepresentation_injective.comp
        (Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective))
    obtain ⟨v,_,hv⟩ := quartet_binary_dual_orbit_of_card_three _ hc hf
    refine ⟨v,fun z hz => ?_⟩
    obtain ⟨a,ha⟩ := hv z hz
    obtain ⟨g,hg,hg'⟩ := a.val.property
    refine ⟨⟨g.val,hg⟩,g.property,?_⟩
    change ℓ.dual (φ g) v = z
    rw [hg']
    exact ha
  have hcount := card_orbitRel_quotient_le_div_of_sylow P hdiv
  have hgen : GeneratedByAtMost (A.comp S.subtype) (Nat.card (blockSystem U B) / 3^e) :=
    wreath_coordinate_generatedBy_orbits (ρ.comp S.subtype) ℓ.dual hvector hcount
  obtain ⟨a,ha⟩ := P.isPGroup'.exists_card_eq
  let : NeZero (Nat.card S : ZMod 2) := ⟨by
    change (Nat.card P : ZMod 2) ≠ 0
    rw [ha,Nat.cast_pow]
    exact pow_ne_zero a (by decide : ((3:ℕ) : ZMod 2) ≠ 0)⟩
  have h := SubrepresentationsGeneratedByAtMost.of_precomp (ρ := A) S.subtype
    (GeneratedByAtMost.subrepresentations_of_natCard_ne_zero (A.comp S.subtype) hgen)
  exact SubrepresentationsGeneratedByAtMost.of_surjective_intertwining h
    (quartetTranslationDualProjection U hB hsize)
    (quartetTranslationDualProjection_surjective U hB hsize)

end Erdos1162
end M924

section M934
open Equiv MulAction

namespace Erdos1162

theorem normal_cycle_five_quotient_comparison
    (U : Subgroup (Perm (Fin 5))) (P : Subgroup U) [P.Normal]
    (hP : Nat.card P = 5) {v : ℕ} (hv : Nat.card (U ⧸ P) ≤ v) :
    ∃ V : Subgroup (Perm (Fin v)), Nonempty ((U ⧸ P) ≃* V) ∧
      (Nat.card (U ⧸ P) = v → IsPretransitive V (Fin v)) ∧
      ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
        Nat.card (OrbitQuotientMap J U) ≤
          (Nat.card (U ≃* U)+1)*5^(b/5) + Nat.card (OrbitQuotientMap J V) := by
  classical
  let Q := U ⧸ P
  let : Fintype Q := Fintype.ofFinite Q
  let e : Q ↪ Fin v := (Function.Embedding.nonempty_of_card_le
    (by rwa [Fintype.card_fin,← Nat.card_eq_fintype_card])).some
  let f := (Perm.viaEmbeddingHom e).comp (toPermHom Q Q)
  have hf : Function.Injective f :=
    (Perm.viaEmbeddingHom_injective e).comp toPerm_injective
  refine ⟨f.range,⟨MonoidHom.ofInjective hf⟩,?_,fun b J => ?_⟩
  · intro h
    have he : Function.Surjective e := (Fintype.bijective_iff_injective_and_card e).mpr
      ⟨e.injective,by simpa only [Nat.card_fin,← Nat.card_eq_fintype_card] using h⟩ |>.surjective
    constructor
    intro x y
    obtain ⟨a,rfl⟩ := he x
    obtain ⟨b,rfl⟩ := he y
    refine ⟨f.rangeRestrict (b*a⁻¹),?_⟩
    change f (b*a⁻¹) (e a) = e b
    rw [MonoidHom.comp_apply,Perm.viaEmbeddingHom_apply,Perm.viaEmbedding_apply]
    congr 1
    change b*a⁻¹*a = b
    simp [mul_assoc]
  · let π := QuotientGroup.mk' P
    have hπ : Function.Surjective π := QuotientGroup.mk'_surjective P
    have hp : Nat.Prime 5 := by decide
    have hker (N : Subgroup U) (hN : N.Normal) (hne : N ≠ ⊥) : π.ker ≤ N := by
      rw [QuotientGroup.ker_mk' P]
      exact normal_prime_cycle_le_nontrivial_normal hp U P hP N hN hne
    have hsplit := card_orbitQuotientMap_le_of_ker_le J π hπ hker
    rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at hsplit
    apply hsplit.trans
    rw [add_comm (Nat.card (OrbitQuotientMap J f.range))]
    exact Nat.add_le_add_right (normal_prime_cycle_epimorphisms_le hp U P hP J) _

end Erdos1162
end M934

section M938
open Equiv MulAction

namespace Erdos1162

private theorem kleinBlock_not_isCyclic : ¬ IsCyclic kleinBlock := by
  intro h
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp h
  have ho := orderOf_eq_card_of_zpowers_eq_top hg
  rw [card_kleinBlock] at ho
  have hs : g^2 = 1 := by
    apply kleinBlockBinaryEquiv.injective
    rw [map_pow,map_one,pow_two]
    apply Multiplicative.toAdd.injective
    funext i
    change (kleinBlockBinaryEquiv g).toAdd i + (kleinBlockBinaryEquiv g).toAdd i = 0
    exact (by decide : ∀ a : ZMod 2, a+a=0) _
  have hh := orderOf_dvd_of_pow_eq_one hs
  rw [ho] at hh
  omega

private theorem degree_four_order_four_profile :
    ∀ i : Fin 6, profileOrbitDegree i = 4 →
      profileOrbitKernelCard i * 2^profileOrbitRank i = 4 → i = 1 := by
  decide

private theorem regular_cyclic_four_not_on_profile {R : ℕ} {ε : Bool}
    (c : LabelledConfiguration R ε) (hc : ConfigurationFull c)
    (L : Subgroup (Perm (Fin 4))) [IsPretransitive L (Fin 4)] [IsCyclic L]
    (hL : Nat.card L = 4) (u : Fin 4 ↪ Fin (2*R+ε.toNat))
    (hu : InducesLocalAction (realizeProfileConfiguration profileBlock c) u L) : False := by
  let label := profilePointLabel c.1 c.2.1
  let z := label.symm (u 0)
  have hchart : IsOrbitChart (realizeProfileConfiguration profileBlock c) L u :=
    ⟨u.injective,fun g => hu.1 g.val g.property,fun l => by
      obtain ⟨g,hg,he⟩ := hu.2 l
      exact ⟨⟨g,hg⟩,he⟩⟩
  have hblock := hasProfileCharts_realize profileBlock c hc z.1
  have ht : ∀ x y : Fin 4, ∃ g : L, g.val x = y := exists_smul_eq L
  obtain ⟨e,_,he⟩ := hchart.exists_equiv hblock ht (profileBlock z.1.1).transitive
    ⟨0,z.2,(label.apply_symm_apply (u 0)).symm⟩
  let E := (L.equivMapOfInjective e.permCongrHom.toMonoidHom e.permCongrHom.injective).trans
    (MulEquiv.subgroupCongr he)
  have hd : profileOrbitDegree z.1.1 = 4 := by
    simpa only [Nat.card_fin] using (Nat.card_congr e).symm
  have hcard := (Nat.card_congr E.toEquiv).symm.trans hL
  rw [(profileBlock z.1.1).card_group] at hcard
  have hi : z.1.1 = 1 := degree_four_order_four_profile z.1.1 hd hcard
  have hcyclic : IsCyclic (profileBlock z.1.1).group :=
    isCyclic_of_injective E.symm.toMonoidHom E.symm.injective
  rw [hi] at hcyclic
  exact kleinBlock_not_isCyclic hcyclic

private theorem induced_of_degree_equiv {m n w : ℕ} (e : m = n)
    (H : Subgroup (Perm (Fin m))) (L : Subgroup (Perm (Fin w))) (u : Fin w ↪ Fin n)
    (hu : InducesLocalAction (subgroupDegreeEquiv e H) u L) :
    InducesLocalAction H (u.trans (finCongr e.symm).toEmbedding) L := by
  subst n
  exact hu

theorem even_regular_cyclic_four_not_canonical {n : ℕ} (hn : Even n)
    (L : Subgroup (Perm (Fin 4))) [IsPretransitive L (Fin 4)] [IsCyclic L]
    (hL : Nat.card L = 4) (H : Subgroup (Perm (Fin n))) (u : Fin 4 ↪ Fin n)
    (hu : InducesLocalAction H u L) : H ∉ Set.range (configurationEmbedding n) := by
  obtain ⟨r,rfl⟩ := hn
  rintro ⟨c,rfl⟩
  exact regular_cyclic_four_not_on_profile c.val c.property L hL _
    (induced_of_degree_equiv (degree_from_rank_parity (r+r)) _ L u hu)

end Erdos1162
end M938
