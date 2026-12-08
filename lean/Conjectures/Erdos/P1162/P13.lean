import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P07
import Conjectures.Erdos.P1162.P08
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P10
import Conjectures.Erdos.P1162.P11
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Data.SetLike.Fintype
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Antichain
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.RelSeries
import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M318
namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryPermutationGeneration

variable {X I : Type*} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

def pairSum : (X → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2) where
  toFun f i := f (F.coordinateEquiv (i,0)) + f (F.coordinateEquiv (i,1))
  map_add' f g := by
    funext i
    exact add_add_add_comm _ _ _ _
  map_smul' a f := by
    funext i
    exact (mul_add a (f (F.coordinateEquiv (i,0))) (f (F.coordinateEquiv (i,1)))).symm

def pairConstant : (I → ZMod 2) →ₗ[ZMod 2] (X → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) (fun x => (F.coordinateEquiv.symm x).1)

private theorem pairSum_shift (u : U) (v : X → ZMod 2) :
    F.pairSum (shift u v) = shift (F.blockPerm.rangeRestrict u) (F.pairSum v) := by
  funext i
  change v ((u⁻¹ : U).val (F.coordinateEquiv (i,0))) + v ((u⁻¹ : U).val (F.coordinateEquiv (i,1))) =
    v (F.coordinateEquiv ((F.blockPerm u)⁻¹ i,0)) + v (F.coordinateEquiv ((F.blockPerm u)⁻¹ i,1))
  rw [F.apply_coordinateEquiv,F.apply_coordinateEquiv,map_inv]
  rcases (show ∀ a : ZMod 2,a = 0 ∨ a = 1 by decide) (F.displacement u⁻¹ i) with h | h
  · rw [h,zero_add,add_zero]
  · rw [h,zero_add,show (1 : ZMod 2)+1 = 0 by decide,add_comm]

private theorem pairConstant_shift (u : U) (v : I → ZMod 2) :
    F.pairConstant (shift (F.blockPerm.rangeRestrict u) v) = shift u (F.pairConstant v) := by
  funext x
  obtain ⟨⟨i,a⟩,rfl⟩ := F.coordinateEquiv.surjective x
  change v ((F.blockPerm u)⁻¹ (F.coordinateEquiv.symm (F.coordinateEquiv (i,a))).1) =
    v (F.coordinateEquiv.symm ((u⁻¹ : U).val (F.coordinateEquiv (i,a)))).1
  rw [F.coordinateEquiv.symm_apply_apply,F.apply_coordinateEquiv,F.coordinateEquiv.symm_apply_apply,map_inv]

theorem pairSum_ker_eq_range_pairConstant : F.pairSum.ker = F.pairConstant.range := by
  apply SetLike.ext
  intro v
  constructor
  · intro hv
    have hz := LinearMap.mem_ker.mp hv
    refine ⟨fun i => v (F.coordinateEquiv (i,0)),?_⟩
    funext x
    obtain ⟨⟨i,a⟩,rfl⟩ := F.coordinateEquiv.surjective x
    change v (F.coordinateEquiv ((F.coordinateEquiv.symm (F.coordinateEquiv (i,a))).1,0)) = v (F.coordinateEquiv (i,a))
    rw [F.coordinateEquiv.symm_apply_apply]
    rcases (show ∀ b : ZMod 2,b = 0 ∨ b = 1 by decide) a with rfl | rfl
    · rfl
    · exact (show ∀ b c : ZMod 2,b+c = 0 → b=c by decide) _ _ (congrFun hz i)
  · rintro ⟨q,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change q (F.coordinateEquiv.symm (F.coordinateEquiv (i,0))).1 + q (F.coordinateEquiv.symm (F.coordinateEquiv (i,1))).1 = 0
    rw [F.coordinateEquiv.symm_apply_apply,F.coordinateEquiv.symm_apply_apply]
    exact (show ∀ b : ZMod 2,b+b = 0 by decide) _

def pairSumLayer (M : Submodule (ZMod 2) (X → ZMod 2)) : Submodule (ZMod 2) (I → ZMod 2) :=
  M.map F.pairSum

def pairConstantLayer (M : Submodule (ZMod 2) (X → ZMod 2)) : Submodule (ZMod 2) (I → ZMod 2) :=
  M.comap F.pairConstant

theorem pairSumLayer_stable {M : Submodule (ZMod 2) (X → ZMod 2)} (hM : Stable U M) :
    Stable F.blockPerm.range (F.pairSumLayer M) := by
  intro g v hv
  obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
  obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hv
  exact Submodule.mem_map.mpr ⟨shift u w,hM u w hw,F.pairSum_shift u w⟩

theorem pairConstantLayer_stable {M : Submodule (ZMod 2) (X → ZMod 2)} (hM : Stable U M) :
    Stable F.blockPerm.range (F.pairConstantLayer M) := by
  intro g v hv
  obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
  change F.pairConstant (shift (F.blockPerm.rangeRestrict u) v) ∈ M
  rw [F.pairConstant_shift]
  exact hM u _ hv

theorem generated_of_pair_layers
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) {a b : ℕ}
    (ha : Generated F.blockPerm.range (F.pairSumLayer M) a)
    (hb : Generated F.blockPerm.range (F.pairConstantLayer M) b) :
    Generated U M (a+b) := by
  classical
  obtain ⟨v,hv⟩ := ha
  obtain ⟨w,hw⟩ := hb
  have hlift (i : Fin a) : ∃ x : M,F.pairSum x.val = (v i).val := by
    obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp (v i).property
    exact ⟨⟨x,hx⟩,he⟩
  choose lift hlift using hlift
  let constant (j : Fin b) : M := ⟨F.pairConstant (w j).val,(w j).property⟩
  let seeds : Fin (a+b) → M := Fin.addCases lift constant
  let S := Submodule.span (ZMod 2) (Set.range fun gi : U × Fin (a+b) =>
    shift gi.1 (seeds gi.2).val)
  have hSM : S ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,i⟩,rfl⟩
    exact hM u _ (seeds i).property
  have hleft (u : U) (i : Fin a) : shift u (lift i).val ∈ S := by
    have h : shift u (seeds (Fin.castAdd b i)).val ∈ S :=
      Submodule.subset_span ⟨(u,Fin.castAdd b i),rfl⟩
    simpa only [seeds,Fin.addCases_left] using h
  have hright (u : U) (j : Fin b) : shift u (constant j).val ∈ S := by
    have h : shift u (seeds (Fin.natAdd a j)).val ∈ S :=
      Submodule.subset_span ⟨(u,Fin.natAdd a j),rfl⟩
    simpa only [seeds,Fin.addCases_right] using h
  have hsum : F.pairSumLayer M ≤ S.map F.pairSum := by
    apply hv.ge.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,i⟩,rfl⟩
    obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
    refine Submodule.mem_map.mpr ⟨shift u (lift i).val,hleft u i,?_⟩
    rw [F.pairSum_shift,hlift]
  have hconstant : F.pairConstantLayer M ≤ S.comap F.pairConstant := by
    apply hw.ge.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,j⟩,rfl⟩
    obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
    change F.pairConstant (shift (F.blockPerm.rangeRestrict u) (w j).val) ∈ S
    rw [F.pairConstant_shift]
    exact hright u j
  refine ⟨seeds,le_antisymm hSM ?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp
    (hsum (Submodule.mem_map.mpr ⟨x,hx,rfl⟩))
  have hk : x-y ∈ F.pairSum.ker := LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self])
  rw [F.pairSum_ker_eq_range_pairConstant] at hk
  obtain ⟨q,hq⟩ := hk
  have hqM : q ∈ F.pairConstantLayer M := by
    change F.pairConstant q ∈ M
    rw [hq]
    exact M.sub_mem hx (hSM hy)
  have hqS : F.pairConstant q ∈ S := hconstant hqM
  rw [hq] at hqS
  simpa only [sub_add_cancel] using S.add_mem hqS hy

theorem generated_of_top_width
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) (m : ℕ)
    (hcap : ∀ L : Submodule (ZMod 2) (I → ZMod 2),
      Stable F.blockPerm.range L → Generated F.blockPerm.range L m) :
    Generated U M (2*m) := by
  simpa only [two_mul] using F.generated_of_pair_layers M hM
    (hcap _ (F.pairSumLayer_stable hM)) (hcap _ (F.pairConstantLayer_stable hM))

end Erdos1162.CyclicBlockCoordinates
end M318

section M347
open Equiv

namespace Erdos1162

def eightPairPointIndex : (Fin 8 × ZMod 2) ≃ Fin 16 :=
  (Equiv.prodComm (Fin 8) (ZMod 2)).trans
    ((Equiv.prodCongr (ZMod.finEquiv 2).symm.toEquiv (Equiv.refl (Fin 8))).trans
      finProdFinEquiv)

namespace CyclicBlockCoordinates

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

def octetPointLabels : X ≃ Fin 16 :=
  Equiv.trans F.coordinateEquiv.symm eightPairPointIndex

@[simp] theorem octetPointLabels_frame (j : Fin 8) (c : ZMod 2) :
    F.octetPointLabels (F.coordinateEquiv (j, c)) = eightPairPointIndex (j, c) := by
  simp [octetPointLabels]

@[simp] theorem octetPointLabels_symm_eightPairPointIndex (j : Fin 8) (c : ZMod 2) :
    F.octetPointLabels.symm (eightPairPointIndex (j, c)) = F.coordinateEquiv (j, c) := by
  rw [Equiv.symm_apply_eq, octetPointLabels_frame]

abbrev octetPointCoordinates : (X → ZMod 2) ≃ₗ[ZMod 2] (Fin 16 → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.symm F.octetPointLabels)

theorem octetPointCoordinates_shift_eightPairPointIndex (u : U) (w : X → ZMod 2) (j : Fin 8)
    (c : ZMod 2) :
    F.octetPointCoordinates (BinaryPermutationGeneration.shift u w) (eightPairPointIndex (j, c)) =
      F.octetPointCoordinates w (eightPairPointIndex (F.blockPerm u⁻¹ j, c + F.displacement u⁻¹ j)) := by
  simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    octetPointLabels_symm_eightPairPointIndex, BinaryPermutationGeneration.shift_apply]
  congr 1
  exact F.apply_coordinateEquiv u⁻¹ j c

end CyclicBlockCoordinates

end Erdos1162
end M347

section M350
open Equiv

namespace Erdos1162.CyclicBlockCoordinates

open ExtraspecialOuterCarry

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))

private theorem outerOffset_inv (u : U) (q : Fin 16) :
    F.displacement u⁻¹ q = F.displacement u (F.blockPerm u⁻¹ q) := by
  have h := F.displacement_mul u u⁻¹ q
  rw [mul_inv_cancel,F.displacement_one] at h
  exact (show ∀ a b : ZMod 2, 0 = a + b → a = b by decide +kernel) _ _ h

variable (u : Fin 6 → U) (hu : ∀ j, F.blockPerm (u j) = generators j)

include hu in

theorem outerCarrySquare_mem_ker (j : Fin 6) : (u j)^2 ∈ F.blockKernel := by
  rw [MonoidHom.mem_ker,map_pow,hu]
  exact generators_square j

include hu in
private theorem outerTop_inv_lift (j : Fin 6) : F.blockPerm (u j)⁻¹ = F.blockPerm (u j) := by
  rw [map_inv]
  have h : F.blockPerm (u j) * F.blockPerm (u j) = 1 := by
    rw [← pow_two,hu]
    exact generators_square j
  exact (eq_inv_of_mul_eq_one_right h).symm

include hu in
private theorem outerTop_signed_letter (a : Letter) :
    F.blockPerm (if a.2 then u a.1 else (u a.1)⁻¹) = generators a.1 := by
  obtain ⟨j,s⟩ := a
  cases s
  · change F.blockPerm (u j)⁻¹ = _
    rw [F.outerTop_inv_lift u hu j,hu]
  · exact hu j

include hu in
private theorem outerOffset_signed_letter (a : Letter) (q : Fin 16) :
    F.displacement (if a.2 then u a.1 else (u a.1)⁻¹) q = F.displacement (u a.1) (letterPoint a q) := by
  obtain ⟨j,s⟩ := a
  cases s
  · change F.displacement (u j)⁻¹ q = F.displacement (u j) (generatorImages j q)
    rw [F.outerOffset_inv,F.outerTop_inv_lift u hu j,hu]
    rfl
  · rfl

include hu in

theorem outerTop_evalSignedWord (l : List Letter) (q : Fin 16) :
    F.blockPerm (evalSignedWord u l) q = wordPoint l q := by
  induction l with
  | nil =>
    change F.blockPerm 1 q = q
    rw [map_one]
    rfl
  | cons a t ih =>
    obtain ⟨j,s⟩ := a
    rw [evalSignedWord,map_mul,Perm.mul_apply,F.outerTop_signed_letter u hu (j,s),ih]
    rfl

include hu in

theorem outerOffset_evalSignedWord (l : List Letter) (q : Fin 16) :
    F.displacement (evalSignedWord u l) q = signedOffset l (fun j => F.displacement (u j)) q := by
  induction l with
  | nil => exact congrFun F.displacement_one q
  | cons a t ih =>
    rw [evalSignedWord,F.displacement_mul,ih,F.outerOffset_signed_letter u hu a,
      F.outerTop_evalSignedWord u hu]
    rfl

include hu in

theorem outerCarryRelator_mem_ker (r : Fin 55) : evalSignedWord u (relatorLetters r) ∈ F.blockKernel := by
  rw [MonoidHom.mem_ker]
  ext q
  rw [F.outerTop_evalSignedWord u hu,wordPoint_relatorLetters]
  rfl

include hu in
theorem bits_outerCarryRelator (r : Fin 55) :
    F.displacement (⟨evalSignedWord u (relatorLetters r), F.outerCarryRelator_mem_ker u hu r⟩ :
      F.blockKernel) =
      signedOffset (relatorLetters r) (fun j => F.displacement (u j)) :=
  funext (F.outerOffset_evalSignedWord u hu (relatorLetters r))

include hu in
theorem bits_outerCarrySquare (j : Fin 6) :
    F.displacement (⟨(u j)^2, F.outerCarrySquare_mem_ker u hu j⟩ : F.blockKernel) =
      signedOffset (squareWord j) (fun i => F.displacement (u i)) := by
  funext q
  have h := F.outerOffset_evalSignedWord u hu (squareWord j) q
  rwa [show evalSignedWord u (squareWord j) = (u j)^2 by
    rw [pow_two]; simp [squareWord,evalSignedWord]] at h

end Erdos1162.CyclicBlockCoordinates
end M350

section M372
namespace Erdos1162.AlgebraicNormalForm

section Positions

namespace TwoLayerMonomial

theorem val_position_lower (a : Fin 16) : (position (.lower, a)).val = a.val :=
  rfl

theorem val_position_upper (a : Fin 16) : (position (.upper, a)).val = 16 + a.val :=
  rfl

def positionEquiv : TwoLayerMonomial ≃ Fin (16 + 16) where
  toFun := position
  invFun := Fin.addCases (motive := fun _ => TwoLayerMonomial) (fun a => (.lower, a))
    (fun a => (.upper, a))
  left_inv m := by
    obtain ⟨ℓ, a⟩ := m
    cases ℓ
    · simp only [position_lower, Fin.addCases_left]
    · simp only [position_upper, Fin.addCases_right]
  right_inv p := by
    induction p using Fin.addCases with
    | left a => simp only [Fin.addCases_left, position_lower]
    | right a => simp only [Fin.addCases_right, position_upper]

@[simp]
theorem coe_positionEquiv : ⇑positionEquiv = position :=
  rfl

@[simp]
theorem positionEquiv_symm_castAdd (a : Fin 16) :
    positionEquiv.symm (Fin.castAdd 16 a) = (.lower, a) :=
  Fin.addCases_left (motive := fun _ => TwoLayerMonomial) a

@[simp]
theorem positionEquiv_symm_natAdd (a : Fin 16) :
    positionEquiv.symm (Fin.natAdd 16 a) = (.upper, a) :=
  Fin.addCases_right (motive := fun _ => TwoLayerMonomial) a

theorem position_injective : Function.Injective position :=
  positionEquiv.injective

theorem position_surjective : Function.Surjective position :=
  positionEquiv.surjective

end TwoLayerMonomial

end Positions

section Families

def commonShearFamily : Finset (Finset (Fin 4)) :=
  insert {0} (Finset.univ.filter fun T => 0 ∉ T ∧ T.card ≤ 2)

theorem mem_commonShearFamily {T : Finset (Fin 4)} :
    T ∈ commonShearFamily ↔ T = {0} ∨ 0 ∉ T ∧ T.card ≤ 2 := by
  simp [commonShearFamily]

theorem card_commonShearFamily : commonShearFamily.card = 8 := by
  decide +kernel

theorem isLowerSet_commonShearFamily : IsLowerSet (commonShearFamily : Set (Finset (Fin 4))) := by
  intro U T h hU
  rw [Finset.mem_coe] at hU ⊢
  revert U T
  decide +kernel

def quadraticShearFamily (Q : Finset (Fin 4)) : Finset (Finset (Fin 4)) :=
  Finset.univ.filter fun T => T.card ≤ 1 ∨ T.card = 2 ∧ T ≠ Q

theorem mem_quadraticShearFamily {Q T : Finset (Fin 4)} :
    T ∈ quadraticShearFamily Q ↔ T.card ≤ 1 ∨ T.card = 2 ∧ T ≠ Q := by
  simp [quadraticShearFamily]

theorem card_quadraticShearFamily {Q : Finset (Fin 4)} (hQ : Q.card = 2) :
    (quadraticShearFamily Q).card = 10 := by
  revert Q
  decide +kernel

theorem isLowerSet_quadraticShearFamily (Q : Finset (Fin 4)) :
    IsLowerSet (quadraticShearFamily Q : Set (Finset (Fin 4))) := by
  intro U T h hU
  rw [Finset.mem_coe, mem_quadraticShearFamily] at hU ⊢
  have hle := Finset.card_le_card h
  rcases hU with hU | ⟨hU, hUQ⟩
  · exact Or.inl (hle.trans hU)
  · rcases Nat.lt_or_ge T.card 2 with hT | hT
    · exact Or.inl (Nat.lt_succ_iff.mp hT)
    · have hTU : T = U := Finset.eq_of_subset_of_card_le h (by omega)
      exact Or.inr ⟨by omega, hTU ▸ hUQ⟩

end Families

section Raising

open TwoLayerMonomial

def RaisingRelation (A : Finset (Finset (Fin 4))) : TwoLayerMonomial → TwoLayerMonomial → Prop
  | (.upper, a), (.upper, b) => digitSet b ⊆ digitSet a
  | (.lower, a), (.lower, b) => digitSet b ⊆ digitSet a
  | (.upper, a), (.lower, b) => digitSet b \ digitSet a ∈ A
  | (.lower, _), (.upper, _) => False

instance RaisingRelation.instDecidableRel (A : Finset (Finset (Fin 4))) :
    DecidableRel (RaisingRelation A)
  | (.upper, a), (.upper, b) => inferInstanceAs (Decidable (digitSet b ⊆ digitSet a))
  | (.lower, a), (.lower, b) => inferInstanceAs (Decidable (digitSet b ⊆ digitSet a))
  | (.upper, a), (.lower, b) => inferInstanceAs (Decidable (digitSet b \ digitSet a ∈ A))
  | (.lower, _), (.upper, _) => inferInstanceAs (Decidable False)

variable {A : Finset (Finset (Fin 4))}

@[simp]
theorem raisingRelation_upper_upper {a b : Fin 16} :
    RaisingRelation A (.upper, a) (.upper, b) ↔ digitSet b ⊆ digitSet a :=
  Iff.rfl

@[simp]
theorem raisingRelation_lower_lower {a b : Fin 16} :
    RaisingRelation A (.lower, a) (.lower, b) ↔ digitSet b ⊆ digitSet a :=
  Iff.rfl

@[simp]
theorem raisingRelation_upper_lower {a b : Fin 16} :
    RaisingRelation A (.upper, a) (.lower, b) ↔ digitSet b \ digitSet a ∈ A :=
  Iff.rfl

@[simp]
theorem not_raisingRelation_lower_upper {a b : Fin 16} :
    ¬RaisingRelation A (.lower, a) (.upper, b) :=
  id

theorem raisingRelation_refl (A : Finset (Finset (Fin 4))) : ∀ m, RaisingRelation A m m
  | (.upper, _) => Finset.Subset.refl _
  | (.lower, _) => Finset.Subset.refl _

private theorem le_of_digitSet_subset : ∀ a b : Fin 16, digitSet b ⊆ digitSet a → b ≤ a := by
  decide +kernel

theorem RaisingRelation.position_le :
    ∀ {m m' : TwoLayerMonomial}, RaisingRelation A m m' → position m' ≤ position m
  | (.upper, a), (.upper, b), h => by
    rw [Fin.le_def, val_position_upper, val_position_upper]
    exact Nat.add_le_add_left (Fin.le_def.mp (le_of_digitSet_subset a b h)) 16
  | (.lower, a), (.lower, b), h => by
    rw [Fin.le_def, val_position_lower, val_position_lower]
    exact Fin.le_def.mp (le_of_digitSet_subset a b h)
  | (.upper, a), (.lower, b), _ => (position_lower_lt_position_upper b a).le
  | (.lower, _), (.upper, _), h => h.elim

theorem RaisingRelation.antisymm {m m' : TwoLayerMonomial} (h : RaisingRelation A m m')
    (h' : RaisingRelation A m' m) : m = m' :=
  position_injective (le_antisymm h'.position_le h.position_le)

theorem raisingRelation_of_position_le {m m' : TwoLayerMonomial}
    (h : RaisingRelation A m m' ∨ RaisingRelation A m' m) (hp : position m' ≤ position m) :
    RaisingRelation A m m' := by
  rcases h with h | h
  · exact h
  · rw [position_injective (le_antisymm hp h.position_le)]
    exact raisingRelation_refl A m

end Raising

section Moves

def digitSDiff (b a : Fin 16) : Fin 16 :=
  ⟨b.val &&& (15 ^^^ a.val), lt_of_le_of_lt Nat.and_le_left b.isLt⟩

@[simp]
theorem digitSet_digitSDiff (b a : Fin 16) :
    digitSet (digitSDiff b a) = digitSet b \ digitSet a := by
  revert b a
  decide +kernel

inductive TwoLayerMove where

  | deletion (i : Fin 4)

  | shear (q : Fin 16)
  deriving DecidableEq

namespace TwoLayerMove

def result (A : Finset (Finset (Fin 4))) : TwoLayerMove → TwoLayerMonomial → Option TwoLayerMonomial
  | deletion i, (ℓ, a) => if i ∈ digitSet a then some (ℓ, digitErase a i) else none
  | shear q, (ℓ, a) =>
    if ℓ = .upper ∧ digitSet q ∈ A ∧ Disjoint (digitSet q) (digitSet a) then
      some (.lower, digitUnion a q)
    else none

variable {A : Finset (Finset (Fin 4))}

theorem result_deletion (i : Fin 4) (ℓ : Layer) (a : Fin 16) :
    (deletion i).result A (ℓ, a) = if i ∈ digitSet a then some (ℓ, digitErase a i) else none :=
  rfl

theorem result_shear (q : Fin 16) (ℓ : Layer) (a : Fin 16) :
    (shear q).result A (ℓ, a) =
      if ℓ = .upper ∧ digitSet q ∈ A ∧ Disjoint (digitSet q) (digitSet a) then
        some (.lower, digitUnion a q)
      else none :=
  rfl

def runWord (A : Finset (Finset (Fin 4))) :
    List TwoLayerMove → TwoLayerMonomial → Option TwoLayerMonomial
  | [], m => some m
  | μ :: w, m => (μ.result A m).bind (runWord A w)

@[simp]
theorem runWord_nil (m : TwoLayerMonomial) : runWord A [] m = some m :=
  rfl

@[simp]
theorem runWord_cons (μ : TwoLayerMove) (w : List TwoLayerMove) (m : TwoLayerMonomial) :
    runWord A (μ :: w) m = (μ.result A m).bind (runWord A w) :=
  rfl

theorem runWord_append (w w' : List TwoLayerMove) (m : TwoLayerMonomial) :
    runWord A (w ++ w') m = (runWord A w m).bind (runWord A w') := by
  induction w generalizing m with
  | nil => rfl
  | cons μ w ih =>
    rw [List.cons_append, runWord_cons, runWord_cons, Option.bind_assoc]
    exact congrArg _ (funext ih)

def raisingWord (m m' : TwoLayerMonomial) : List TwoLayerMove :=
  (if m.1 = .upper ∧ m'.1 = .lower then [shear (digitSDiff m'.2 m.2)] else []) ++
    ((List.finRange 4).filter fun j => j ∈ digitSet m.2 ∧ j ∉ digitSet m'.2).map deletion

private theorem runWord_map_deletion (ℓ : Layer) :
    ∀ (L : List (Fin 4)) (a : Fin 16), L.Nodup → (∀ j ∈ L, j ∈ digitSet a) →
      runWord A (L.map deletion) (ℓ, a) = some (ℓ, ofDigitSet (digitSet a \ L.toFinset))
  | [], a, _, _ => by
    rw [List.map_nil, runWord_nil, List.toFinset_nil, Finset.sdiff_empty, ofDigitSet_digitSet]
  | j :: L, a, hnd, hmem => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, runWord_cons, result_deletion, ite_eq_left (hmem j List.mem_cons_self),
      Option.bind_some, runWord_map_deletion ℓ L (digitErase a j) hnd.2 fun j' hj' => ?_]
    · congr 3
      ext x
      simp only [digitSet_digitErase, Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons,
        Finset.mem_insert, List.mem_toFinset]
      tauto
    · rw [digitSet_digitErase, Finset.mem_erase]
      exact ⟨fun h => hnd.1 (h ▸ hj'), hmem j' (List.mem_cons_of_mem j hj')⟩

private theorem runWord_map_deletion_filter (ℓ : Layer) {a : Fin 16} {T : Finset (Fin 4)}
    (U : Finset (Fin 4)) (hT : T ⊆ digitSet a) :
    runWord A (((List.finRange 4).filter fun j => j ∈ T ∧ j ∉ U).map deletion) (ℓ, a) =
      some (ℓ, ofDigitSet (digitSet a \ (T \ U))) := by
  have hL : ((List.finRange 4).filter fun j => j ∈ T ∧ j ∉ U).toFinset = T \ U := by
    ext j
    simp
  rw [runWord_map_deletion ℓ _ a ((List.nodup_finRange 4).filter _) fun j hj => ?_, hL]
  rw [List.mem_filter, decide_eq_true_iff] at hj
  exact hT hj.2.1

end TwoLayerMove

open TwoLayerMove

theorem RaisingRelation.runWord_raisingWord {A : Finset (Finset (Fin 4))} :
    ∀ {m m' : TwoLayerMonomial}, RaisingRelation A m m' → runWord A (raisingWord m m') m = some m'
  | (.upper, a), (.upper, b), h => by
    rw [raisingWord, ite_eq_right (by simp), List.nil_append,
      runWord_map_deletion_filter _ _ subset_rfl, Finset.sdiff_sdiff_eq_self h, ofDigitSet_digitSet]
  | (.lower, a), (.lower, b), h => by
    rw [raisingWord, ite_eq_right (by simp), List.nil_append,
      runWord_map_deletion_filter _ _ subset_rfl, Finset.sdiff_sdiff_eq_self h, ofDigitSet_digitSet]
  | (.upper, a), (.lower, b), h => by
    have hshear : (shear (digitSDiff b a)).result A (.upper, a) =
        some (.lower, digitUnion a (digitSDiff b a)) := by
      rw [result_shear, ite_eq_left ⟨rfl, by rwa [digitSet_digitSDiff], by
        rw [digitSet_digitSDiff]; exact Finset.sdiff_disjoint⟩]
    rw [raisingWord, ite_eq_left ⟨rfl, rfl⟩, List.singleton_append, runWord_cons, hshear,
      Option.bind_some, runWord_map_deletion_filter _ _ (by
        rw [digitSet_digitUnion]; exact Finset.subset_union_left)]
    congr 2
    apply digitSet_injective
    ext x
    simp only [digitSet_ofDigitSet, digitSet_digitUnion, digitSet_digitSDiff, Finset.mem_sdiff,
      Finset.mem_union]
    tauto
  | (.lower, _), (.upper, _), h => h.elim

end Moves

end Erdos1162.AlgebraicNormalForm
end M372

noncomputable section M374
namespace Erdos1162

open AlgebraicNormalForm
open BinaryPermutationGeneration

namespace CyclicBlockCoordinates

variable {X I : Type} {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)

theorem apply_coordinateEquiv_eq_add_mul (f : X → ZMod 2) (i : I) (β : ZMod 2) :
    f (F.coordinateEquiv (i, β)) = f (F.coordinateEquiv (i, 0)) +
      β * (f (F.coordinateEquiv (i, 0)) + f (F.coordinateEquiv (i, 1))) := by
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) β with rfl | rfl
  · rw [zero_mul, add_zero]
  · rw [one_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

def pairValueCoordinates (e : I ≃ Fin 16) :
    (X → ZMod 2) ≃ₗ[ZMod 2] ((Fin 16 → ZMod 2) × (Fin 16 → ZMod 2)) where
  toFun f := (fun j => f (F.coordinateEquiv (e.symm j, 0)),
    fun j => f (F.coordinateEquiv (e.symm j, 0)) + f (F.coordinateEquiv (e.symm j, 1)))
  invFun v x := v.1 (e (F.coordinateEquiv.symm x).1) + (F.coordinateEquiv.symm x).2 * v.2 (e (F.coordinateEquiv.symm x).1)
  left_inv f := by
    funext x
    obtain ⟨⟨i,b⟩, rfl⟩ := F.coordinateEquiv.surjective x
    simpa only [Equiv.symm_apply_apply] using (F.apply_coordinateEquiv_eq_add_mul f i b).symm
  right_inv v := by
    apply Prod.ext
    · funext j
      simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, zero_mul, add_zero]
    · funext j
      simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, zero_mul, add_zero, one_mul]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  map_add' f g := by
    apply Prod.ext <;> funext j
    · rfl
    · exact add_add_add_comm _ _ _ _
  map_smul' c f := by
    apply Prod.ext <;> funext j
    · rfl
    · exact (mul_add _ _ _).symm

def pairPolynomialCoordinates (e : I ≃ Fin 16) :
    (X → ZMod 2) ≃ₗ[ZMod 2] ((Fin 16 → ZMod 2) × (Fin 16 → ZMod 2)) :=
  (F.pairValueCoordinates e).trans (moebiusEquiv.prodCongr moebiusEquiv)

theorem pairValueCoordinates_shift (e : I ≃ Fin 16) (u : U) (f : X → ZMod 2) :
    F.pairValueCoordinates e (shift u f) =
      (fun j => f (F.coordinateEquiv (F.blockPerm u⁻¹ (e.symm j), 0)) +
        F.displacement u⁻¹ (e.symm j) *
          (f (F.coordinateEquiv (F.blockPerm u⁻¹ (e.symm j), 0)) + f (F.coordinateEquiv (F.blockPerm u⁻¹ (e.symm j), 1))),
       fun j => f (F.coordinateEquiv (F.blockPerm u⁻¹ (e.symm j), 0)) + f (F.coordinateEquiv (F.blockPerm u⁻¹ (e.symm j), 1))) := by
  apply Prod.ext
  · funext j
    change f (u⁻¹.val (F.coordinateEquiv (e.symm j, 0))) = _
    rw [F.apply_coordinateEquiv, zero_add]
    exact F.apply_coordinateEquiv_eq_add_mul f _ _
  · funext j
    change f (u⁻¹.val (F.coordinateEquiv (e.symm j, 0))) + f (u⁻¹.val (F.coordinateEquiv (e.symm j, 1))) = _
    rw [F.apply_coordinateEquiv, F.apply_coordinateEquiv, zero_add,
      F.apply_coordinateEquiv_eq_add_mul f _ (F.displacement u⁻¹ (e.symm j)),
      F.apply_coordinateEquiv_eq_add_mul f _ (1 + F.displacement u⁻¹ (e.symm j)), add_add_add_comm,
      CharTwo.add_self_eq_zero, zero_add, ← add_mul, add_left_comm, CharTwo.add_self_eq_zero, add_zero, one_mul]

theorem pairPolynomialCoordinates_shift_sub_translation
    (e : I ≃ Fin 16) (u : U) (i : Fin 4)
    (hu : ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i))
    (f : X → ZMod 2) :
    ∃ A : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2),
      F.pairPolynomialCoordinates e (shift u f - f) =
        (derivative i (F.pairPolynomialCoordinates e f).1 + A (F.pairPolynomialCoordinates e f).2,
          derivative i (F.pairPolynomialCoordinates e f).2) := by
  let a : Fin 16 → ZMod 2 := fun j => F.displacement u⁻¹ (e.symm j)
  let z := (F.pairValueCoordinates e f).1
  let s := (F.pairValueCoordinates e f).2
  have h : F.pairValueCoordinates e (shift u f) = (AlgebraicNormalForm.translation i z + a * AlgebraicNormalForm.translation i s, AlgebraicNormalForm.translation i s) := by
    rw [F.pairValueCoordinates_shift]
    apply Prod.ext <;> funext j <;> dsimp only <;> rw [hu] <;> rfl

  let C : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) :=
    moebiusTransform ∘ₗ LinearMap.mulLeft (ZMod 2) a ∘ₗ AlgebraicNormalForm.translation i ∘ₗ
      moebiusTransform
  refine ⟨C, ?_⟩
  apply Prod.ext
  · change moebiusTransform ((F.pairValueCoordinates e (shift u f - f)).1) =
      derivative i (moebiusTransform z) + C (moebiusTransform s)
    rw [map_sub, h]
    change moebiusTransform (AlgebraicNormalForm.translation i z + a * AlgebraicNormalForm.translation i s - z) =
      moebiusTransform (AlgebraicNormalForm.translation i (moebiusTransform (moebiusTransform z)) - moebiusTransform (moebiusTransform z)) +
        moebiusTransform (a * AlgebraicNormalForm.translation i (moebiusTransform (moebiusTransform s)))
    rw [moebiusTransform_involutive, moebiusTransform_involutive, map_sub, map_add, map_sub]
    abel
  · change moebiusTransform ((F.pairValueCoordinates e (shift u f - f)).2) = derivative i (moebiusTransform s)
    rw [map_sub, h]
    change moebiusTransform (AlgebraicNormalForm.translation i s - s) =
      moebiusTransform (AlgebraicNormalForm.translation i (moebiusTransform (moebiusTransform s)) - moebiusTransform (moebiusTransform s))
    rw [moebiusTransform_involutive]

theorem pairPolynomialCoordinates_shift_sub_kernel_function
    (e : I ≃ Fin 16) (k : F.blockKernel) (f : X → ZMod 2) :
    F.pairPolynomialCoordinates e (shift (k.val⁻¹) f - f) =
      (moebiusTransform ((fun j => F.displacement k (e.symm j)) * moebiusTransform (F.pairPolynomialCoordinates e f).2), 0) := by
  let z := (F.pairValueCoordinates e f).1
  let s := (F.pairValueCoordinates e f).2
  let a : Fin 16 → ZMod 2 := fun j => F.displacement k (e.symm j)
  have h : F.pairValueCoordinates e (shift (k.val⁻¹) f) = (z + a * s, s) := by
    rw [F.pairValueCoordinates_shift, inv_inv]
    have hk : F.blockPerm k.val = 1 := k.property
    simp only [hk, Equiv.Perm.one_apply]
    rfl
  apply Prod.ext
  · change moebiusTransform ((F.pairValueCoordinates e (shift (k.val⁻¹) f - f)).1) =
      moebiusTransform (a * moebiusTransform (moebiusTransform s))
    rw [map_sub, h]
    change moebiusTransform (z + a * s - z) = moebiusTransform (a * moebiusTransform (moebiusTransform s))
    rw [moebiusTransform_involutive]
    exact congrArg (fun v : Fin 16 → ZMod 2 => moebiusTransform v) (add_sub_cancel_left z _)
  · change moebiusTransform ((F.pairValueCoordinates e (shift (k.val⁻¹) f - f)).2) = 0
    rw [map_sub, h]
    change moebiusTransform (s-s) = 0
    simp

theorem pairPolynomialCoordinates_shift_sub_kernel_monomial
    (e : I ≃ Fin 16) (k : F.blockKernel) (b : Fin 16)
    (hk : ∀ j, F.displacement k (e.symm j) = monomialFunction (digitSet b) j)
    (f : X → ZMod 2) :
    F.pairPolynomialCoordinates e (shift (k.val⁻¹) f - f) =
      (monomialMul b (F.pairPolynomialCoordinates e f).2, 0) := by
  rw [F.pairPolynomialCoordinates_shift_sub_kernel_function, funext hk, monomialMul_apply]

end CyclicBlockCoordinates
end Erdos1162
end M374

noncomputable section M402
open scoped BigOperators

namespace Erdos1162

open AlgebraicNormalForm

private def fourBitVector : Fin 16 ≃ (Fin 4 → ZMod 2) where
  toFun x := fun j => if x.val.testBit j.val then 1 else 0
  invFun v := ⟨(∑ j : Fin 4, (v j).val * 2^j.val) % 16, Nat.mod_lt _ (by decide)⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem fourBitVector_flip : ∀ i : Fin 4, ∀ j : Fin 16,
    fourBitVector (translate j i) = Pi.single i 1 + fourBitVector j := by decide +kernel

theorem CyclicBlockCoordinates.exists_elementary_sixteen_translations
    {X I : Type} [Finite I] {U : Subgroup (Equiv.Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [MulAction.IsPretransitive F.blockPerm.range I]
    (h16 : Nat.card I = 16) (hpow : ∀ u : U, (F.blockPerm u)^2 = 1) :
    ∃ e : I ≃ Fin 16, ∀ i : Fin 4, ∃ u : U,
      ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i) := by
  let x : I := Classical.choice (Nat.card_pos_iff.mp (by omega : 0 < Nat.card I)).1
  have hsq (g : F.blockPerm.range) : g^2 = 1 := by
    obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
    exact Subtype.ext (hpow u)
  obtain ⟨e,c,hc⟩ := elementaryBinary_action_chart x 4 (show Nat.card I = 2^4 from h16) hsq
  let d := e.trans fourBitVector.symm
  refine ⟨d, ?_⟩
  intro i
  obtain ⟨g,hg⟩ := c.surjective (Multiplicative.ofAdd (Pi.single i 1))
  obtain ⟨u,hu⟩ := F.blockPerm.rangeRestrict_surjective g
  refine ⟨u⁻¹, ?_⟩
  intro j
  rw [inv_inv]
  apply e.injective
  have he (j : Fin 16) : e (d.symm j) = fourBitVector j := e.apply_symm_apply _
  have hh : F.blockPerm u (d.symm j) = g • d.symm j :=
    congrArg (fun t : F.blockPerm.range => t.val (d.symm j)) hu
  rw [hh, hc, hg, he, he, fourBitVector_flip]
  rfl

end Erdos1162
end M402

section M403
namespace Erdos1162.BinaryQuadraticRigidity

open AlgebraicNormalForm (digitSet)

def gradedMask : Fin 16 ≃ Fin 16 where
  toFun := ![0,1,2,4,8,3,5,6,9,10,12,7,11,13,14,15]
  invFun := ![0,1,2,5,3,6,7,11,4,8,9,12,10,13,14,15]
  left_inv := by decide
  right_inv := by decide

def Below (a b : Fin 16) : Prop := digitSet (gradedMask a) ⊆ digitSet (gradedMask b)

instance (a b : Fin 16) : Decidable (Below a b) := by
  unfold Below
  infer_instance

theorem le_of_below : ∀ a b : Fin 16, Below a b → a ≤ b := by decide +kernel

private theorem below_trans {a b c : Fin 16} (h₁ : Below a b) (h₂ : Below b c) : Below a c :=
  h₁.trans h₂

private def middle : Finset (Fin 16) := Finset.univ.filter (fun a => 5 ≤ a.val ∧ a.val < 11)

private def threeChains : Fin 8 → Fin 3 := ![0,0,1,0,2,2,1,0]

private def p403_eraseBit (i n : ℕ) : Fin 8 :=
  Fin.ofNat 8 (n % (2^i) + (n / 2^(i+1)) * 2^i)

private def offMiddleChain (a b : Fin 16) : Fin 3 :=
  threeChains (if a.val < 5 then p403_eraseBit (a.val-1) (gradedMask b).val
    else p403_eraseBit (14-a.val) (15-(gradedMask b).val))

private theorem off_middle_comparable : ∀ a b c : Fin 16,
    a ∉ middle → ¬ Below a b → ¬ Below b a → ¬ Below a c → ¬ Below c a →
    offMiddleChain a b = offMiddleChain a c → Below b c ∨ Below c b := by
  decide +kernel

private theorem middle_card : middle.card = 6 := by decide +kernel

private theorem exists_middle_above : ∀ a : Fin 16, a.val < 11 → ∃ b ∈ middle, Below a b := by
  decide +kernel

private theorem card_le_four_of_off_middle (s : Finset (Fin 16))
    (hs : IsAntichain Below (s : Set (Fin 16))) {a : Fin 16} (ha : a ∈ s) (hm : a ∉ middle) :
    s.card ≤ 4 := by
  have hinj : Set.InjOn (offMiddleChain a) (s.erase a : Set (Fin 16)) := by
    intro b hb c hc hcolour
    by_contra hne
    have hb' : b ≠ a ∧ b ∈ s := Finset.mem_erase.mp hb
    have hc' : c ≠ a ∧ c ∈ s := Finset.mem_erase.mp hc
    rcases off_middle_comparable a b c hm (hs ha hb'.2 hb'.1.symm) (hs hb'.2 ha hb'.1)
      (hs ha hc'.2 hc'.1.symm) (hs hc'.2 ha hc'.1) hcolour with hbc | hcb
    · exact hs hb'.2 hc'.2 hne hbc
    · exact hs hc'.2 hb'.2 (Ne.symm (show b ≠ c from hne)) hcb
  have hcard : (s.erase a).card ≤ 3 := by
    calc
      (s.erase a).card = ((s.erase a).image (offMiddleChain a)).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ 3 := by simpa only [Fintype.card_fin] using
        Finset.card_le_univ ((s.erase a).image (offMiddleChain a))
  rw [Finset.card_erase_of_mem ha] at hcard
  omega

private theorem degree_two_of_large_antichain (s : Finset (Fin 16))
    (hs : IsAntichain Below (s : Set (Fin 16))) (hcard : 6 ≤ s.card) : s = middle := by
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    by_contra hbad
    have h := card_le_four_of_off_middle s hs ha hbad
    omega
  · simpa only [middle_card] using hcard

def maximalLabels (s : Finset (Fin 16)) : Finset (Fin 16) :=
  s.filter fun a => ∀ b ∈ s, Below a b → b = a

theorem maximalLabels_antichain (s : Finset (Fin 16)) :
    IsAntichain Below (maximalLabels s : Set (Fin 16)) := by
  intro a ha b hb hne hab
  exact hne.symm ((Finset.mem_filter.mp ha).2 b (Finset.mem_filter.mp hb).1 hab)

theorem exists_maximal_above (s : Finset (Fin 16)) {a : Fin 16} (ha : a ∈ s) :
    ∃ b ∈ maximalLabels s, Below a b := by
  let t := s.filter (Below a)
  have ht : t.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, Finset.Subset.rfl⟩⟩
  let b := t.max' ht
  have hb : b ∈ s ∧ Below a b := Finset.mem_filter.mp (Finset.max'_mem t ht)
  refine ⟨b, Finset.mem_filter.mpr ⟨hb.1, ?_⟩, hb.2⟩
  intro c hc hbc
  have hct : c ∈ t := Finset.mem_filter.mpr ⟨hc, below_trans hb.2 hbc⟩
  exact le_antisymm (t.le_max' c hct) (le_of_below b c hbc)

theorem quadratic_labels_of_large_maxima (s : Finset (Fin 16))
    (hdown : ∀ a ∈ s, ∀ b, Below b a → b ∈ s) (hcard : 6 ≤ (maximalLabels s).card) :
    s = Finset.univ.filter (fun a => a.val < 11) := by
  have hm := degree_two_of_large_antichain _ (maximalLabels_antichain s) hcard
  apply Finset.Subset.antisymm
  · intro a ha
    obtain ⟨b, hb, hab⟩ := exists_maximal_above s ha
    have hbl : b.val < 11 := (Finset.mem_filter.mp (show b ∈ middle from hm ▸ hb)).2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (le_of_below a b hab) hbl⟩
  · intro a ha
    obtain ⟨b, hb, hab⟩ := exists_middle_above a (Finset.mem_filter.mp ha).2
    have hbs := (Finset.mem_filter.mp (show b ∈ maximalLabels s from hm.symm ▸ hb)).1
    exact hdown b hbs a hab

def quadraticRows : Submodule (ZMod 2) (Fin 16 → ZMod 2) where
  carrier := {v | ∀ a : Fin 16, 11 ≤ a.val → v a = 0}
  zero_mem' := by simp
  toAddSubmonoid.add_mem' := by
    intro u v hu hv a ha
    change u a + v a = 0
    rw [hu a ha, hv a ha, add_zero]
  smul_mem' := by
    intro c v hv a ha
    change c * v a = 0
    rw [hv a ha, mul_zero]

open BinaryPermutationGeneration

theorem quadratic_eq_of_not_generated_five {G I : Type*} [Group G] [MulAction G I]
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M)
    (C : (I → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2)) (hC : Function.Injective C)
    (hstep : ∀ v ∈ M, ∀ a b : Fin 16, Below b a → IsLeadingCoordinate C v a →
      ∃ w ∈ translateSpan G v, IsLeadingCoordinate C w b)
    (hgen : ¬ Generated G M 5) : M = quadraticRows.comap C := by
  classical
  let s := Finset.univ.filter (fun a : Fin 16 => ∃ v : M, IsLeadingCoordinate C v.val a)
  have hs (a : Fin 16) : a ∈ s ↔ ∃ v : M, IsLeadingCoordinate C v.val a := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
  have hdown : ∀ a ∈ s, ∀ b, Below b a → b ∈ s := by
    intro a ha b hab
    obtain ⟨v, hv⟩ := (hs a).mp ha
    obtain ⟨w, hw, hwlead⟩ := hstep v.val v.property a b hab hv
    have hspan : translateSpan G v.val ≤ M := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      exact hM g _ v.property
    exact (hs b).mpr ⟨⟨w, hspan hw⟩, hwlead⟩
  have hcard : 6 ≤ (maximalLabels s).card := by
    by_contra! hlt
    apply hgen
    let e : Fin (maximalLabels s).card ≃ ↥(maximalLabels s) := (Finset.equivFinOfCardEq rfl).symm
    have hex (i : Fin (maximalLabels s).card) : ∃ v : M, IsLeadingCoordinate C v.val (e i).val :=
      (hs (e i).val).mp ((Finset.mem_filter.mp (e i).property).1)
    let seed (i : Fin (maximalLabels s).card) := (hex i).choose
    apply Generated.mono hM (show (maximalLabels s).card ≤ 5 by omega)
    apply generated_of_leading_seeds G M hM C hC seed
    intro v hv a ha
    obtain ⟨b, hb, hab⟩ := exists_maximal_above s ((hs a).mpr ⟨⟨v, hv⟩, ha⟩)
    obtain ⟨i, hi⟩ := e.surjective ⟨b, hb⟩
    have hseed : IsLeadingCoordinate C (seed i).val (e i).val := (hex i).choose_spec
    rw [hi] at hseed
    exact ⟨i, hstep (seed i).val (seed i).property b a hab hseed⟩
  have hquad := quadratic_labels_of_large_maxima s hdown hcard
  have hlow (b : Fin 16) : b ∈ s ↔ b.val < 11 := by
    rw [hquad]
    simp
  have hle : M ≤ quadraticRows.comap C := by
    intro v hv a ha
    by_contra hn
    have hvzero : v ≠ 0 := fun h => hn (by simp [h])
    obtain ⟨b, hb⟩ := (existsUnique_isLeadingCoordinate_of_injective (C := C) hC hvzero).exists
    have hbsmall := (hlow b).mp ((hs b).mpr ⟨⟨v, hv⟩, hb⟩)
    have hab : a.val ≤ b.val := le_of_not_gt (fun h => hn (hb.2 h))
    omega
  refine le_antisymm hle ?_
  have hlift : ∀ n : ℕ, ∀ v ∈ quadraticRows.comap C, ∀ a : Fin 16,
      a.val = n → IsLeadingCoordinate C v a → v ∈ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv a ha hlead
      have hsmall : a.val < 11 := lt_of_not_ge (fun h => hlead.1 (hv a h))
      obtain ⟨u, hu⟩ := (hs a).mp ((hlow a).mpr hsmall)
      let c := C v a / C u.val a
      let z := v - c • u.val
      have hzQ : z ∈ quadraticRows.comap C := (quadraticRows.comap C).sub_mem hv
        ((quadraticRows.comap C).smul_mem c (hle u.property))
      have hzM : z ∈ M := by
        by_cases hz : z = 0
        · rw [hz]
          exact M.zero_mem
        · obtain ⟨b, hb, hblead⟩ := hu.exists_lt_isLeadingCoordinate_sub_smul hC hlead hz
          change b.val < a.val at hb
          exact ih b.val (ha ▸ hb) z hzQ b rfl hblead
      simpa only [z, sub_add_cancel] using M.add_mem hzM (M.smul_mem c u.property)
  intro v hv
  by_cases hz : v = 0
  · rw [hz]
    exact M.zero_mem
  · obtain ⟨a, ha⟩ := (existsUnique_isLeadingCoordinate_of_injective (C := C) hC hz).exists
    exact hlift a.val v hv a rfl ha

end Erdos1162.BinaryQuadraticRigidity
end M403

section M430
namespace Erdos1162

theorem rank_le_normalGen_ker_add_rank_range {G Q : Type*} [Group G] [Finite G] [Group Q]
    (f : G →* Q) [IsMulCommutative f.ker] :
    Group.rank G ≤ normalGenerationNumber f.ker + Group.rank f.range := by
  classical
  obtain ⟨s,hs_mem,hsgen,hs⟩ := exists_finset_card_eq_normalGenerationNumber f.ker
  obtain ⟨t,ht,htgen⟩ := Group.rank_spec f.range
  choose lift hlift using f.rangeRestrict_surjective
  let T : Finset G := t.image lift
  let H : Subgroup G := Subgroup.closure (↑(s ∪ T) : Set G)
  have hT : T.image f.rangeRestrict = t := by
    simp only [T,Finset.image_image,Function.comp_def,hlift,Finset.image_id']
  have himage : H.map f.rangeRestrict = ⊤ := by
    have hmap : (Subgroup.closure (T : Set G)).map f.rangeRestrict = ⊤ := by
      rw [MonoidHom.map_closure, ← Finset.coe_image, hT, htgen]
    apply top_unique
    rw [← hmap]
    exact Subgroup.map_mono (Subgroup.closure_mono (fun _ hx => Finset.mem_union.mpr (Or.inr hx)))
  have hker : f.ker ≤ H := by
    rw [← hsgen]
    apply (Subgroup.closure_le _).mpr
    intro z hz
    obtain ⟨a,ha,hz'⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    obtain ⟨g,rfl⟩ := isConj_iff.mp hz'
    have hmem : f.rangeRestrict g ∈ H.map f.rangeRestrict := by rw [himage]; exact Subgroup.mem_top _
    obtain ⟨l,hl,hfl'⟩ := hmem
    have hfl : f l = f g := congrArg Subtype.val hfl'
    let y : f.ker := ⟨l⁻¹*g,by simp [MonoidHom.mem_ker,hfl]⟩
    have hgy : l*y.val = g := by simp [y]
    let a' : f.ker := ⟨a,hs_mem ha⟩
    have hc : y.val*a = a*y.val :=
      congrArg Subtype.val (IsMulCommutative.is_comm.comm y a')
    have ha' : a ∈ H := Subgroup.subset_closure
      (Finset.mem_union.mpr (Or.inl (show a ∈ s from ha)))
    have he : g*a*g⁻¹ = l*a*l⁻¹ := by
      calc
        _ = l*(y.val*a)*y.val⁻¹*l⁻¹ := by rw [← hgy]; group
        _ = l*a*l⁻¹ := by rw [hc]; group
    rw [he]
    exact H.mul_mem (H.mul_mem hl ha') (H.inv_mem hl)
  have hker' : f.rangeRestrict.ker ≤ H := by rwa [MonoidHom.ker_rangeRestrict]
  have hH : H = ⊤ := by rw [← Subgroup.comap_map_eq_self hker',himage,Subgroup.comap_top]
  calc
    Group.rank G ≤ (s ∪ T).card := Group.rank_le hH
    _ ≤ s.card + T.card := Finset.card_union_le s T
    _ ≤ normalGenerationNumber f.ker + Group.rank f.range := (Nat.add_le_add hs.le (Finset.card_image_le.trans_eq ht))

end Erdos1162
end M430

section M508
namespace Erdos1162

open Subgroup

variable {t : ℕ} (F : Fin t → Type*) [∀ i, Group (F i)]

structure ChainSystem where

  chain : (i : Fin t) → Fin t → Subgroup (F i)

  monotone_chain : ∀ i, Monotone (chain i)

namespace ChainSystem

variable {F}

theorem ext {C D : ChainSystem F} (h : ∀ i j, C.chain i j = D.chain i j) : C = D := by
  obtain ⟨c, hc⟩ := C
  obtain ⟨d, hd⟩ := D
  congr
  exact funext fun i => funext fun j => h i j

instance instFinite [∀ i, Finite (F i)] : Finite (ChainSystem F) :=
  Finite.of_injective (fun C : ChainSystem F => C.chain) fun _ _ h =>
    ext fun i j => congrFun (congrFun h i) j

noncomputable instance instFintype [∀ i, Finite (F i)] : Fintype (ChainSystem F) :=
  Fintype.ofFinite _

def tableauFamily (C : ChainSystem F) (σ : Equiv.Perm (Fin t)) :
    Set (Subgroup (∀ k, F (σ k))) :=
  Erdos1162.tableauFamily (fun k => C.chain (σ k) k) fun k j => C.chain (σ j) k

theorem mem_tableauFamily {C : ChainSystem F} {σ : Equiv.Perm (Fin t)}
    {S : Subgroup (∀ k, F (σ k))} :
    S ∈ C.tableauFamily σ ↔ IsSubdirect S ∧ Group.IsNilpotent S ∧
      (∀ k, leadingImage S k = C.chain (σ k) k) ∧ ∀ k j, tableauEntry S k j = C.chain (σ j) k :=
  Erdos1162.mem_tableauFamily

end ChainSystem

theorem card_subgroup_le_two_pow_card (G : Type*) [Group G] [Finite G] :
    Nat.card (Subgroup G) ≤ 2 ^ Nat.card G := by
  classical
  have := Fintype.ofFinite G
  calc Nat.card (Subgroup G) ≤ Nat.card (Set G) :=
        Nat.card_le_card_of_injective _ SetLike.coe_injective
    _ = 2 ^ Nat.card G := by
        rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]

private theorem eq_of_card_filter_le_eq {Q : Type*} [PartialOrder Q] [DecidableLE Q] {t : ℕ}
    {f g : Fin t → Q} (hf : Monotone f) (hg : Monotone g)
    (hfg : ∀ x, (Finset.univ.filter fun i => f i ≤ x).card =
      (Finset.univ.filter fun i => g i ≤ x).card) :
    f = g := by

  have key : ∀ f g : Fin t → Q, Monotone f → Monotone g →
      (∀ x, (Finset.univ.filter fun i => f i ≤ x).card =
        (Finset.univ.filter fun i => g i ≤ x).card) →
      ∀ j x, f j ≤ x → g j ≤ x := by
    intro f g hf hg hfg j x hfx
    by_contra hgx
    have hg' : (Finset.univ.filter fun i => g i ≤ x) ⊆ Finset.Iio j := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_Iio]
      by_contra hij
      exact hgx ((hg (not_lt.mp hij)).trans hi.2)
    have hf' : Finset.Iic j ⊆ (Finset.univ.filter fun i => f i ≤ x) := by
      intro i hi
      rw [Finset.mem_Iic] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hf hi).trans hfx⟩
    have h₁ := Finset.card_le_card hg'
    have h₂ := Finset.card_le_card hf'
    rw [Fin.card_Iio] at h₁
    rw [Fin.card_Iic] at h₂
    have := hfg x
    omega
  exact funext fun j => le_antisymm (key g f hg hf (fun x => (hfg x).symm) j (g j) le_rfl)
    (key f g hf hg hfg j (f j) le_rfl)

theorem card_monotone_le (Q : Type*) [PartialOrder Q] [Finite Q] (t : ℕ) :
    Nat.card {f : Fin t → Q // Monotone f} ≤ (t + 1) ^ Nat.card Q := by
  classical
  let φ : {f : Fin t → Q // Monotone f} → Q → Fin (t + 1) := fun f x =>
    ⟨(Finset.univ.filter fun i => f.1 i ≤ x).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (Finset.card_fin t).le)⟩
  have hφ : Function.Injective φ := fun f g h =>
    Subtype.ext (eq_of_card_filter_le_eq f.2 g.2 fun x => congrArg Fin.val (congrFun h x))
  calc Nat.card {f : Fin t → Q // Monotone f} ≤ Nat.card (Q → Fin (t + 1)) :=
        Nat.card_le_card_of_injective φ hφ
    _ = (t + 1) ^ Nat.card Q := by rw [Nat.card_fun, Nat.card_fin]

theorem card_chainSystem_le [∀ i, Finite (F i)] {K : ℕ} (hK : ∀ i, Nat.card (F i) ≤ K) :
    Nat.card (ChainSystem F) ≤ (t + 1) ^ (2 ^ K * t) := by
  classical

  let φ : ChainSystem F → (Σ i, Subgroup (F i)) → Fin (t + 1) := fun C p =>
    ⟨(Finset.univ.filter fun j => C.chain p.1 j ≤ p.2).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (Finset.card_fin t).le)⟩
  have hφ : Function.Injective φ := fun C D h => ChainSystem.ext fun i => congrFun
    (eq_of_card_filter_le_eq (C.monotone_chain i) (D.monotone_chain i) fun x =>
      congrArg Fin.val (congrFun h ⟨i, x⟩))

  have hsum : Nat.card (Σ i, Subgroup (F i)) ≤ 2 ^ K * t := by
    rw [Nat.card_sigma]
    calc ∑ i, Nat.card (Subgroup (F i)) ≤ ∑ _i : Fin t, 2 ^ K :=
          Finset.sum_le_sum fun i _ => (card_subgroup_le_two_pow_card (F i)).trans
            (Nat.pow_le_pow_right two_pos (hK i))
      _ = 2 ^ K * t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  calc Nat.card (ChainSystem F) ≤ Nat.card ((Σ i, Subgroup (F i)) → Fin (t + 1)) :=
        Nat.card_le_card_of_injective φ hφ
    _ = (t + 1) ^ Nat.card (Σ i, Subgroup (F i)) := by rw [Nat.card_fun, Nat.card_fin]
    _ ≤ (t + 1) ^ (2 ^ K * t) := Nat.pow_le_pow_right t.succ_pos hsum

theorem card_perm_prod_chainSystem_le [∀ i, Finite (F i)] {K : ℕ}
    (hK : ∀ i, Nat.card (F i) ≤ K) :
    Nat.card (Equiv.Perm (Fin t) × ChainSystem F) ≤ t.factorial * (t + 1) ^ (2 ^ K * t) := by
  rw [Nat.card_prod, Nat.card_perm, Nat.card_fin]
  exact Nat.mul_le_mul_left _ (card_chainSystem_le F hK)

end Erdos1162
end M508

section M535
namespace Erdos1162.BinaryFourQuadraticAntichain

def quadraticMasks : Finset (Fin 16) := Finset.univ.filter (fun a => (AlgebraicNormalForm.digitSet a).card = 2)

theorem quadraticMasks_card : quadraticMasks.card = 6 := by decide +kernel

private def omitCoordinate (a i : ℕ) : ℕ :=
  a % 2^i + (a / 2^(i+1))*2^i

private def incomparableChain (a b : Fin 16) : Fin 3 :=
  let triple := (AlgebraicNormalForm.digitSet a).card = 3
  let u := if triple then 15-a.val else a.val
  let v := if triple then 15-b.val else b.val
  let i := if u = 1 then 0 else if u = 2 then 1 else if u = 4 then 2 else 3
  match omitCoordinate v i with
  | 2 | 6 => 1
  | 4 | 5 => 2
  | _ => 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem incomparableChain_spec : ∀ a b c : Fin 16,
    (AlgebraicNormalForm.digitSet a).card ≠ 2 → ¬AlgebraicNormalForm.digitSet a ⊆ AlgebraicNormalForm.digitSet b → ¬AlgebraicNormalForm.digitSet b ⊆ AlgebraicNormalForm.digitSet a →
    ¬AlgebraicNormalForm.digitSet a ⊆ AlgebraicNormalForm.digitSet c → ¬AlgebraicNormalForm.digitSet c ⊆ AlgebraicNormalForm.digitSet a →
    incomparableChain a b = incomparableChain a c →
    AlgebraicNormalForm.digitSet b ⊆ AlgebraicNormalForm.digitSet c ∨ AlgebraicNormalForm.digitSet c ⊆ AlgebraicNormalForm.digitSet b := by
  decide +kernel

theorem card_le_four_of_nonquadratic_mem (s : Finset (Fin 16))
    (hs : IsAntichain (fun a b => AlgebraicNormalForm.digitSet a ⊆ AlgebraicNormalForm.digitSet b) (s : Set (Fin 16)))
    (a : Fin 16) (ha : a ∈ s) (hA : (AlgebraicNormalForm.digitSet a).card ≠ 2) : s.card ≤ 4 := by
  have hinj : Set.InjOn (incomparableChain a) ((s.erase a : Finset (Fin 16)) : Set (Fin 16)) := by
    intro b hb c hc he
    by_contra hne
    obtain ⟨hba,hbs⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hb)
    obtain ⟨hca,hcs⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hc)
    rcases incomparableChain_spec a b c hA
        (hs ha hbs hba.symm) (hs hbs ha hba)
        (hs ha hcs hca.symm) (hs hcs ha hca) he with hbc | hcb
    · exact hs hbs hcs hne hbc
    · exact hs hcs hbs (Ne.symm hne) hcb
  have hcard := Finset.card_le_card_of_injOn (incomparableChain a)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hinj
  rw [Finset.card_univ,Fintype.card_fin,Finset.card_erase_of_mem ha] at hcard
  omega

theorem quadraticMasks_of_five_le_card (s : Finset (Fin 16))
    (hs : IsAntichain (fun a b => AlgebraicNormalForm.digitSet a ⊆ AlgebraicNormalForm.digitSet b) (s : Set (Fin 16)))
    (hcard : 5 ≤ s.card) : s ⊆ quadraticMasks ∧ (quadraticMasks \ s).card ≤ 1 := by
  have hquad : s ⊆ quadraticMasks := by
    intro a ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra hA
    have h := card_le_four_of_nonquadratic_mem s hs a ha hA
    omega
  exact ⟨hquad,by rw [Finset.card_sdiff_of_subset hquad,quadraticMasks_card]; omega⟩

end Erdos1162.BinaryFourQuadraticAntichain
end M535

section M540
open Equiv

namespace Erdos1162.AlgebraicNormalForm

section PullbackDifference

def pullbackDifference (σ : Perm (Fin 16)) : (Fin 16 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  moebiusTransform ∘ₗ (LinearMap.funLeft (ZMod 2) (ZMod 2) σ - LinearMap.id) ∘ₗ moebiusTransform

theorem pullbackDifference_eq (σ : Perm (Fin 16)) :
    pullbackDifference σ =
      moebiusTransform ∘ₗ (LinearMap.funLeft (ZMod 2) (ZMod 2) σ - LinearMap.id) ∘ₗ
        moebiusTransform :=
  rfl

theorem pullbackDifference_apply (σ : Perm (Fin 16)) (c : Fin 16 → ZMod 2) :
    pullbackDifference σ c =
      moebiusTransform fun y => moebiusTransform c (σ y) - moebiusTransform c y :=
  rfl

theorem moebiusTransform_pullbackDifference (σ : Perm (Fin 16)) (c : Fin 16 → ZMod 2) :
    moebiusTransform (pullbackDifference σ c) =
      fun y => moebiusTransform c (σ y) - moebiusTransform c y := by
  rw [pullbackDifference_apply, moebiusTransform_moebiusTransform]

theorem pullbackDifference_translatePerm (i : Fin 4) :
    pullbackDifference (translatePerm i) = derivative i :=
  rfl

end PullbackDifference

section Lowering

private theorem coordinateFunction_digitErase :
    ∀ (j m : Fin 4) (y : Fin 16),
      coordinateFunction j (digitErase y m) = if j = m then 0 else coordinateFunction j y := by
  decide +kernel

private theorem translate_eq_digitErase :
    ∀ (y : Fin 16) (m : Fin 4), m ∈ digitSet y → translate y m = digitErase y m := by
  decide +kernel

private theorem digitUnion_digitErase_digitErase :
    ∀ (a : Fin 16) (m i : Fin 4), m ∈ digitSet a → m ≠ i →
      Disjoint (digitSet (ofDigitSet {m})) (digitSet (digitErase (digitErase a m) i)) ∧
        digitUnion (digitErase (digitErase a m) i) (ofDigitSet {m}) = digitErase a i := by
  decide +kernel

private theorem eq_coordinateFunction_mul_add (f : Fin 16 → ZMod 2) (m : Fin 4) :
    f = coordinateFunction m * (translation m f - f) + fun y => f (digitErase y m) := by
  funext y
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, translation_apply, coordinateFunction_apply]
  by_cases hm : m ∈ digitSet y
  · rw [ite_eq_left hm, translate_eq_digitErase y m hm]
    generalize f y = s
    generalize f (digitErase y m) = t
    revert s t
    decide +kernel
  · rw [ite_eq_right hm, digitErase_of_notMem hm, zero_mul, zero_add]

private theorem isLeadingPosition_pullbackDifference_of_lt {σ : Perm (Fin 16)} {i : Fin 4}
    (hσ : IsTriangular σ) (hflip : IsLowerFixingFlip σ i) (r : ℕ) :
    ∀ {c : Fin 16 → ZMod 2} {a : Fin 16}, a.val < 2 ^ r → IsLeadingPosition c a →
      i ∈ digitSet a → IsLeadingPosition (pullbackDifference σ c) (digitErase a i) := by
  induction r with
  | zero =>
    intro c a ha _ hi
    exact absurd ((val_lt_two_pow_iff a 0).mp ha i hi) (Nat.not_lt_zero _)
  | succ r ih =>
    intro c a ha hc hi
    by_cases har : a.val < 2 ^ r
    · exact ih har hc hi

    have hr : r < 4 := by
      by_contra h
      have h16 : (16 : ℕ) ≤ 2 ^ r :=
        calc (16 : ℕ) = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (not_lt.mp h)
      exact har (lt_of_lt_of_le a.isLt h16)
    obtain ⟨m, hmr⟩ : ∃ m : Fin 4, m.val = r := ⟨⟨r, hr⟩, rfl⟩
    have hlt : ∀ j ∈ digitSet a, j.val < r + 1 := (val_lt_two_pow_iff a (r + 1)).mp ha
    have hma : m ∈ digitSet a := by
      obtain ⟨j, hj, hjr⟩ : ∃ j ∈ digitSet a, r ≤ j.val := by
        by_contra h
        push Not at h
        exact har ((val_lt_two_pow_iff a r).mpr h)
      have hjm : j = m := Fin.ext (by have := hlt j hj; omega)
      exact hjm ▸ hj

    obtain ⟨f, hf_def⟩ : ∃ f, moebiusTransform c = f := ⟨_, rfl⟩
    obtain ⟨d, hd_def⟩ : ∃ d, derivative m c = d := ⟨_, rfl⟩
    obtain ⟨g, hg_def⟩ : ∃ g, moebiusTransform d = g := ⟨_, rfl⟩
    obtain ⟨h, hh_def⟩ : ∃ h : Fin 16 → ZMod 2, (fun y => f (digitErase y m)) = h := ⟨_, rfl⟩
    have hd : IsLeadingPosition d (digitErase a m) := by
      rw [← hd_def]
      exact isLeadingPosition_derivative hc hma
    have hdr : (digitErase a m).val < 2 ^ r := by
      rw [val_lt_two_pow_iff]
      intro j hj
      rw [digitSet_digitErase, Finset.mem_erase] at hj
      have h₁ := hlt j hj.2
      have h₂ : j.val ≠ m.val := fun h' => hj.1 (Fin.ext h')
      omega
    have hfgh : f = coordinateFunction m * g + h := by
      rw [← hg_def, ← hd_def, moebiusTransform_derivative, hf_def, ← hh_def]
      exact eq_coordinateFunction_mul_add f m

    have hf : DependsOnFirstVariables (r + 1) f := by
      refine dependsOnFirstVariables_iff.mpr fun b hb => ?_
      rw [← hf_def, moebiusTransform_moebiusTransform]
      exact hc.apply_eq_zero_of_lt (Fin.lt_def.mpr (by omega))
    have hg : DependsOnFirstVariables m.val g := by
      refine dependsOnFirstVariables_iff.mpr fun b hb => ?_
      rw [← hg_def, moebiusTransform_moebiusTransform]
      exact hd.apply_eq_zero_of_lt (Fin.lt_def.mpr (by rw [hmr] at hb; omega))
    have hh : DependsOnFirstVariables m.val h := by
      rw [← hh_def]
      intro y y' hyy'
      refine hf _ _ fun j hj => ?_
      rw [coordinateFunction_digitErase, coordinateFunction_digitErase]
      split_ifs with hjm
      · rfl
      · exact hyy' j (by have h' : j.val ≠ m.val := fun h' => hjm (Fin.ext h'); omega)
    by_cases him : m = i
    · 
      subst him
      have hgσ := hflip.comp_eq hg
      have hhσ := hflip.comp_eq hh
      have hfσ : (fun y => f (σ y) - f y) = g := by
        funext y
        have hgy : g (σ y) = g y := congrFun hgσ y
        have hhy : h (σ y) = h y := congrFun hhσ y
        rw [congrFun hfgh (σ y), congrFun hfgh y]
        simp only [Pi.add_apply, Pi.mul_apply, hflip.coordinateFunction_apply_self, hgy, hhy]
        ring
      rw [pullbackDifference_apply, hf_def, hfσ, ← hg_def, moebiusTransform_moebiusTransform]
      exact hd
    · 
      have him' : i ∈ digitSet (digitErase a m) := by
        rw [digitSet_digitErase, Finset.mem_erase]
        exact ⟨Ne.symm him, hi⟩
      have hD := ih hdr hd him'
      have hB : DependsOnFirstVariables m.val fun y =>
          (coordinateFunction m (σ y) - coordinateFunction m y) * g (σ y) + (h (σ y) - h y) :=
        ((hσ m).mul (hσ.dependsOnFirstVariables_comp hg)).add
          ((hσ.dependsOnFirstVariables_comp hh).sub hh)
      have hsplit : pullbackDifference σ c =
          monomialMul (ofDigitSet {m}) (pullbackDifference σ d) + moebiusTransform fun y =>
            (coordinateFunction m (σ y) - coordinateFunction m y) * g (σ y) + (h (σ y) - h y) := by
        rw [pullbackDifference_apply, monomialMul_apply, moebiusTransform_pullbackDifference,
          hf_def, hg_def, digitSet_ofDigitSet, monomialFunction_singleton, ← map_add]
        refine congrArg moebiusTransform (funext fun y => ?_)
        rw [congrFun hfgh (σ y), congrFun hfgh y]
        simp only [Pi.add_apply, Pi.mul_apply]
        ring

      have hμ : IsLeadingPosition (monomialMul (ofDigitSet {m}) (pullbackDifference σ d))
          (digitErase a i) := by
        obtain ⟨hdisj, heq⟩ := digitUnion_digitErase_digitErase a m i hma him
        rw [← heq]
        exact isLeadingPosition_monomialMul hD hdisj
      have hai : 2 ^ m.val ≤ (digitErase a i).val := by
        by_contra h'
        have hm' := (val_lt_two_pow_iff _ m.val).mp (not_le.mp h') m (by
          rw [digitSet_digitErase, Finset.mem_erase]
          exact ⟨him, hma⟩)
        exact lt_irrefl _ hm'
      have hBz := dependsOnFirstVariables_iff.mp hB
      rw [hsplit]
      refine ⟨?_, fun b hb => ?_⟩
      · rw [Pi.add_apply, hBz _ hai, add_zero]
        exact hμ.apply_ne_zero
      · rw [Pi.add_apply, hμ.apply_eq_zero_of_lt hb, hBz b (hai.trans (Fin.lt_def.mp hb).le), add_zero]

theorem isLeadingPosition_pullbackDifference {σ : Perm (Fin 16)} {i : Fin 4}
    (hσ : IsTriangular σ) (hflip : IsLowerFixingFlip σ i) {c : Fin 16 → ZMod 2} {a : Fin 16}
    (hc : IsLeadingPosition c a) (hi : i ∈ digitSet a) :
    IsLeadingPosition (pullbackDifference σ c) (digitErase a i) :=
  isLeadingPosition_pullbackDifference_of_lt hσ hflip 4 a.isLt hc hi

end Lowering

section Shear

def shear : Perm (Fin 16) :=
  Function.Involutive.toPerm (fun y => if 3 ∈ digitSet y then translate y 0 else y)
    (fun y => by revert y; decide +kernel)

theorem shear_apply (y : Fin 16) : shear y = if 3 ∈ digitSet y then translate y 0 else y :=
  rfl

@[simp]
theorem shear_shear (y : Fin 16) : shear (shear y) = y :=
  shear.left_inv y

@[simp]
theorem shear_symm : shear.symm = shear :=
  rfl

def shearTarget (a : Fin 16) : Fin 16 :=
  ofDigitSet ((digitSet a).erase 0 ∪ {3})

@[simp]
theorem digitSet_shearTarget (a : Fin 16) : digitSet (shearTarget a) = (digitSet a).erase 0 ∪ {3} :=
  digitSet_ofDigitSet _

theorem zero_mem_digitSet_and_three_notMem_digitSet_iff {a : Fin 16} :
    0 ∈ digitSet a ∧ 3 ∉ digitSet a ↔ a.val % 2 = 1 ∧ a.val < 8 := by
  revert a
  decide +kernel

theorem val_shearTarget {a : Fin 16} (h0 : 0 ∈ digitSet a) (h3 : 3 ∉ digitSet a) :
    (shearTarget a).val = a.val + 7 := by
  revert h0 h3
  revert a
  decide +kernel

theorem apply_shear_sub (f : Fin 16 → ZMod 2) (y : Fin 16) :
    f (shear y) - f y = coordinateFunction 3 y * (f (translate y 0) - f y) := by
  rw [shear_apply, coordinateFunction_apply]
  by_cases h : (3 : Fin 4) ∈ digitSet y
  · rw [ite_eq_left h, ite_eq_left h, one_mul]
  · rw [ite_eq_right h, ite_eq_right h, sub_self, zero_mul]

theorem pullbackDifference_shear :
    pullbackDifference shear = monomialMul (ofDigitSet {3}) ∘ₗ derivative 0 := by
  refine LinearMap.ext fun c => moebiusTransform_involutive.injective ?_
  rw [moebiusTransform_pullbackDifference, LinearMap.comp_apply, moebiusTransform_monomialMul,
    moebiusTransform_derivative, digitSet_ofDigitSet, monomialFunction_singleton]
  funext y
  rw [apply_shear_sub, Pi.mul_apply, Pi.sub_apply, translation_apply]

private theorem digitUnion_digitErase_eq_shearTarget :
    ∀ a : Fin 16, 0 ∈ digitSet a → 3 ∉ digitSet a →
      Disjoint (digitSet (ofDigitSet {3})) (digitSet (digitErase a 0)) ∧
        digitUnion (digitErase a 0) (ofDigitSet {3}) = shearTarget a := by
  decide +kernel

theorem isLeadingPosition_pullbackDifference_shear {c : Fin 16 → ZMod 2} {a : Fin 16}
    (hc : IsLeadingPosition c a) (h0 : 0 ∈ digitSet a) (h3 : 3 ∉ digitSet a) :
    IsLeadingPosition (pullbackDifference shear c) (shearTarget a) := by
  obtain ⟨hdisj, heq⟩ := digitUnion_digitErase_eq_shearTarget a h0 h3
  rw [pullbackDifference_shear, LinearMap.comp_apply, ← heq]
  exact isLeadingPosition_monomialMul (isLeadingPosition_derivative hc h0) hdisj

end Shear

end Erdos1162.AlgebraicNormalForm
end M540

section M541
open Equiv MulAction

namespace Erdos1162

namespace TriangularCoordinates

variable {X I : Type*} {U : Subgroup (Perm X)} (C : CyclicBlockCoordinates U 2 I) {n : ℕ}
  (Ψ : TriangularCoordinates C.blockPerm.range I n)

private def snocCoordinateEquiv : X ≃ (Fin (n + 1) → ZMod 2) :=
  C.coordinateEquiv.symm.trans ((Equiv.prodComm I (ZMod 2)).trans
    (((Equiv.refl (ZMod 2)).prodCongr Ψ.coordinateEquiv).trans (Fin.snocEquiv fun _ => ZMod 2)))

private theorem snocCoordinateEquiv_castSucc (x : X) (k : Fin n) :
    snocCoordinateEquiv C Ψ x k.castSucc = Ψ.coordinateEquiv (C.coordinateEquiv.symm x).1 k := by
  simp [snocCoordinateEquiv]

private theorem snocCoordinateEquiv_last (x : X) :
    snocCoordinateEquiv C Ψ x (Fin.last n) = (C.coordinateEquiv.symm x).2 := by
  simp [snocCoordinateEquiv]

private theorem coordinateEquiv_symm_smul (u : U) (x : X) :
    C.coordinateEquiv.symm (u • x) =
      (C.blockPerm u (C.coordinateEquiv.symm x).1,
        (C.coordinateEquiv.symm x).2 + C.displacement u (C.coordinateEquiv.symm x).1) :=
  C.coordinateEquiv_symm_apply u x

private def p541_snoc (hc : C.cyclicSymmetry ∈ U) : TriangularCoordinates U X (n + 1) where
  coordinateEquiv := snocCoordinateEquiv C Ψ
  coordinateEquiv_smul_sub g k x x' h := by
    induction k using Fin.lastCases with
    | last =>

      have hi : (C.coordinateEquiv.symm x).1 = (C.coordinateEquiv.symm x').1 := by
        refine Ψ.coordinateEquiv.injective (funext fun l => ?_)
        have hl := h l.castSucc (Fin.castSucc_lt_last l)
        rwa [snocCoordinateEquiv_castSucc, snocCoordinateEquiv_castSucc] at hl
      rw [snocCoordinateEquiv_last, snocCoordinateEquiv_last, snocCoordinateEquiv_last,
        snocCoordinateEquiv_last, coordinateEquiv_symm_smul, coordinateEquiv_symm_smul, add_sub_cancel_left, add_sub_cancel_left, hi]
    | cast k =>
      rw [snocCoordinateEquiv_castSucc, snocCoordinateEquiv_castSucc, snocCoordinateEquiv_castSucc,
        snocCoordinateEquiv_castSucc, coordinateEquiv_symm_smul, coordinateEquiv_symm_smul]
      refine Ψ.coordinateEquiv_smul_sub ⟨C.blockPerm g, MonoidHom.mem_range.mpr ⟨g, rfl⟩⟩ k
        fun l hl => ?_
      have hl' := h l.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hl)
      rwa [snocCoordinateEquiv_castSucc, snocCoordinateEquiv_castSucc] at hl'
  exists_flip k := by
    induction k using Fin.lastCases with
    | last =>

      refine ⟨⟨C.cyclicSymmetry, hc⟩, fun x => ?_⟩
      have hcx : C.coordinateEquiv.symm (C.cyclicSymmetry x) =
          ((C.coordinateEquiv.symm x).1, (C.coordinateEquiv.symm x).2 + 1) := by
        rw [Equiv.symm_apply_eq, ← C.cyclicSymmetry_coordinateEquiv, Prod.mk.eta,
          Equiv.apply_symm_apply]
      refine ⟨fun l hl => ?_, ?_⟩
      · induction l using Fin.lastCases with
        | last => exact absurd hl (lt_irrefl _)
        | cast l =>
          change snocCoordinateEquiv C Ψ (C.cyclicSymmetry x) l.castSucc = _
          rw [snocCoordinateEquiv_castSucc, snocCoordinateEquiv_castSucc, hcx]
      · change snocCoordinateEquiv C Ψ (C.cyclicSymmetry x) (Fin.last n) = _
        rw [snocCoordinateEquiv_last, snocCoordinateEquiv_last, hcx]
    | cast k =>

      obtain ⟨⟨σ, hσ⟩, hg⟩ := Ψ.exists_flip k
      obtain ⟨u, rfl⟩ := MonoidHom.mem_range.mp hσ
      refine ⟨u, fun x => ⟨fun l hl => ?_, ?_⟩⟩
      · induction l using Fin.lastCases with
        | last => exact absurd hl (not_lt.mpr (Fin.castSucc_lt_last k).le)
        | cast l =>
          rw [snocCoordinateEquiv_castSucc, snocCoordinateEquiv_castSucc, coordinateEquiv_symm_smul]
          exact (hg _).1 l (Fin.castSucc_lt_castSucc_iff.mp hl)
      · rw [snocCoordinateEquiv_castSucc, snocCoordinateEquiv_castSucc, coordinateEquiv_symm_smul]
        exact (hg _).2

end TriangularCoordinates

theorem nonempty_triangularCoordinates {X : Type*} {U : Subgroup (Perm X)} {n : ℕ}
    (hX : Nat.card X = 2 ^ n) (hU : IsPretransitive U X) (hUp : IsPGroup 2 U) :
    Nonempty (TriangularCoordinates U X n) := by
  induction n generalizing X with
  | zero =>

    obtain ⟨_, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.mp hX
    have : Unique X := uniqueOfSubsingleton x
    exact ⟨⟨Equiv.ofUnique X (Fin 0 → ZMod 2), fun _ k => k.elim0, fun k => k.elim0⟩⟩
  | succ n ih =>
    have : Finite X := Nat.finite_of_card_ne_zero (by rw [hX]; positivity)
    obtain ⟨z, hz, hzp⟩ := exists_central_orderOf_eq_of_isPGroup (p := 2)
      (by rw [hX]; exact Nat.one_lt_two_pow (Nat.succ_ne_zero n)) hU hUp
    let C := CyclicBlockCoordinates.ofCenter hU hz hzp Quotient.out Quotient.out_eq'

    have hI : Nat.card (orbitRel.Quotient (Subgroup.zpowers (z : Perm X)) X) = 2 ^ n := by
      have h := C.card_eq
      rw [hX, pow_succ] at h
      omega
    obtain ⟨Ψ⟩ := ih hI (C.isPretransitive_range_blockPerm hU)
      (hUp.of_surjective _ C.blockPerm.rangeRestrict_surjective)
    exact ⟨TriangularCoordinates.p541_snoc C Ψ
      (by rw [CyclicBlockCoordinates.ofCenter_cyclicSymmetry]; exact z.2)⟩

end Erdos1162
end M541

section M550
namespace Erdos1162.BinaryHeadThreeTopPaths

open AlgebraicNormalForm

def extraTarget (a : Fin 16) : Fin 16 :=
  ⟨(a.val+7) % 16,Nat.mod_lt _ (by decide)⟩

inductive HeadMove
  | deletion (i : Fin 4)
  | target
  | shear (k : Fin 3)
  deriving DecidableEq

def headStep : HeadMove → Fin 16 → Option (Fin 16)
  | .deletion i, a => if i ∈ digitSet a then some (digitErase a i) else none
  | .target, a => if 0 ∈ digitSet a ∧ 3 ∉ digitSet a then some (extraTarget a) else none
  | .shear _, _ => none

@[simp] theorem headStep_deletion (i : Fin 4) (a : Fin 16) :
    headStep (.deletion i) a = if i ∈ digitSet a then some (digitErase a i) else none := rfl

@[simp] theorem headStep_target (a : Fin 16) :
    headStep .target a = if 0 ∈ digitSet a ∧ 3 ∉ digitSet a then some (extraTarget a) else none :=
  rfl

@[simp] theorem headStep_shear (k : Fin 3) (a : Fin 16) : headStep (.shear k) a = none := rfl

def runMoves {Z : Type*} (step : HeadMove → Z → Option Z) : List HeadMove → Z → Option Z
  | [], x => some x
  | o :: w, x => (step o x).bind (runMoves step w)

@[simp] theorem runMoves_nil {Z : Type*} (step : HeadMove → Z → Option Z) (x : Z) :
    runMoves step [] x = some x := rfl

@[simp] theorem runMoves_cons {Z : Type*} (step : HeadMove → Z → Option Z) (o : HeadMove)
    (w : List HeadMove) (x : Z) :
    runMoves step (o :: w) x = (step o x).bind (runMoves step w) := rfl

theorem run_append {A : Type} (step : HeadMove → A → Option A)
    (p q : List HeadMove) (a : A) :
    runMoves step (p ++ q) a = (runMoves step p a).bind (runMoves step q) := by
  induction p generalizing a with
  | nil => rfl
  | cons op p ih => cases h : step op a <;> simp [runMoves,h,ih]

def HeadRaises (a b : Fin 16) : Prop :=
  digitSet b ⊆ digitSet a ∨
    3 ∈ digitSet b ∧ 0 ∉ digitSet b ∧ insert 0 ((digitSet b).erase 3) ⊆ digitSet a

instance : DecidableRel HeadRaises := fun a b =>
  inferInstanceAs (Decidable (digitSet b ⊆ digitSet a ∨
    3 ∈ digitSet b ∧ 0 ∉ digitSet b ∧ insert 0 ((digitSet b).erase 3) ⊆ digitSet a))

def deletionWord (a b : Fin 16) : List HeadMove :=
  ((List.finRange 4).filter fun i => decide (i ∈ digitSet a ∧ i ∉ digitSet b)).map
    HeadMove.deletion

def topPath (a b : Fin 16) : List HeadMove :=
  if digitSet b ⊆ digitSet a then deletionWord a b
  else deletionWord a ⟨b.val-7,lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩ ++ [.target]

theorem runMoves_topPath :
    ∀ a b : Fin 16, HeadRaises a b → runMoves headStep (topPath a b) a = some b := by
  decide +kernel

theorem topRel_refl : ∀ a : Fin 16, HeadRaises a a := by decide +kernel

theorem topRel_trans : ∀ a b c : Fin 16, HeadRaises a b → HeadRaises b c → HeadRaises a c := by
  decide +kernel

def topWeight (a : Fin 16) : ℕ := (digitSet a).card + if a.val % 2 = 1 then 1 else 0

theorem topRel_weight_lt :
    ∀ a b : Fin 16, HeadRaises a b → b ≠ a → topWeight b < topWeight a := by
  decide +kernel

end Erdos1162.BinaryHeadThreeTopPaths
end M550

noncomputable section M556
namespace Erdos1162.BinaryPermutationGeneration

variable (G : Type*) {I : Type*} [Group G] [MulAction G I]

theorem generated_of_ranked_leading_chains {d k : ℕ}
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M)
    (C : (I → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) (hC : Function.Injective C)
    (chain : Fin d → Fin k) (rank : Fin d → ℕ)
    (hraise : ∀ (v : I → ZMod 2), v ∈ M → ∀ a b : Fin d,
      rank a ≤ rank b → chain a = chain b → IsLeadingCoordinate C v a →
      ∃ w ∈ translateSpan G v, IsLeadingCoordinate C w b) :
    Generated G M k := by
  classical
  let leads (j : Fin k) := Finset.univ.filter fun a => chain a = j ∧ ∃ v : M, IsLeadingCoordinate C v.val a
  have hchoose (j : Fin k) (hn : (leads j).Nonempty) :
      ∃ a ∈ leads j, ∀ b ∈ leads j, rank a ≤ rank b :=
    Finset.exists_min_image (leads j) rank hn
  have hseed (j : Fin k) (hn : (leads j).Nonempty) :
      ∃ v : M, IsLeadingCoordinate C v.val (hchoose j hn).choose :=
    (Finset.mem_filter.mp (hchoose j hn).choose_spec.1).2.2
  let seed (j : Fin k) : M := if hn : (leads j).Nonempty then (hseed j hn).choose else 0
  apply generated_of_leading_seeds G M hM C hC seed
  intro v hv b hb
  let j := chain b
  have hbmem : b ∈ leads j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ⟨⟨v, hv⟩, hb⟩⟩
  let hn : (leads j).Nonempty := ⟨b, hbmem⟩
  let a := (hchoose j hn).choose
  have ha : a ∈ leads j := (hchoose j hn).choose_spec.1
  have hrank : rank a ≤ rank b := (hchoose j hn).choose_spec.2 b hbmem
  have hchain : chain a = chain b := (Finset.mem_filter.mp ha).2.1
  have hlead : IsLeadingCoordinate C (seed j).val a := by
    dsimp only [seed, a]
    rw [dite_eq_left hn]
    exact (hseed j hn).choose_spec
  exact ⟨j, hraise (seed j).val (seed j).property a b hrank hchain hlead⟩

end Erdos1162.BinaryPermutationGeneration
end M556

section M568
namespace Erdos1162.CoprimeTransitiveFactors

abbrev OrbitGridIndex (P O X : Type) [Group P] [Group O] [MulAction (P × O) X] :=
  MulAction.orbitRel.Quotient (P × O) X

variable {P O X : Type} [Group P] [Group O] [MulAction (P × O) X]

abbrev OrbitGridLeft (i : OrbitGridIndex P O X) :=
  P ⧸ ((MulAction.stabilizer (P × O) i.out).map (MonoidHom.fst P O))

abbrev OrbitGridRight (i : OrbitGridIndex P O X) :=
  O ⧸ ((MulAction.stabilizer (P × O) i.out).map (MonoidHom.snd P O))

noncomputable def orbitSigmaGrid (hcop : Nat.Coprime (Nat.card P) (Nat.card O)) :
    X ≃ Σ i : OrbitGridIndex P O X, OrbitGridLeft i × OrbitGridRight i :=
  (MulAction.selfEquivSigmaOrbits (P × O) X).trans
    (Equiv.sigmaCongrRight fun i =>
      Equiv.ofBijective (cosetPairMap P O i.out) (cosetPairMap_bijective hcop i.out))

theorem orbitSigmaGrid_equivariant (hcop : Nat.Coprime (Nat.card P) (Nat.card O))
    (g : P × O) (x : X) :
    orbitSigmaGrid hcop (g • x) =
      ⟨(orbitSigmaGrid hcop x).1,
        (g.1 • (orbitSigmaGrid hcop x).2.1, g.2 • (orbitSigmaGrid hcop x).2.2)⟩ := by
  let e := MulAction.selfEquivSigmaOrbits (P × O) X
  let y := e x
  have hindex : (e (g • x)).1 = y.1 :=
    MulAction.orbitRel.Quotient.quotient_smul_eq
  have hsnd {i j : OrbitGridIndex P O X} (hij : i = j)
      {a : MulAction.orbit (P × O) i.out} {b : MulAction.orbit (P × O) j.out}
      (hval : (a : X) = (b : X)) : HEq a b := by
    subst j
    exact heq_of_eq (Subtype.ext hval)
  have horbit : e (g • x) = ⟨y.1, g • y.2⟩ :=
    Sigma.ext hindex (hsnd hindex rfl)
  unfold orbitSigmaGrid
  change (Equiv.sigmaCongrRight fun i : OrbitGridIndex P O X =>
    Equiv.ofBijective (cosetPairMap P O i.out) (cosetPairMap_bijective hcop i.out)) (e (g • x)) = _
  rw [horbit]
  change (⟨y.1, cosetPairMap P O y.1.out (g • y.2)⟩ :
    Σ i : OrbitGridIndex P O X, OrbitGridLeft i × OrbitGridRight i) =
      ⟨y.1, (g.1 • (cosetPairMap P O y.1.out y.2).1,
        g.2 • (cosetPairMap P O y.1.out y.2).2)⟩
  rw [cosetPairMap_smul]

theorem orbitSigmaGrid_fibre_card (hcop : Nat.Coprime (Nat.card P) (Nat.card O))
    (i : OrbitGridIndex P O X) :
    Nat.card (OrbitGridLeft i × OrbitGridRight i) = Nat.card (MulAction.orbit (P × O) i.out) := by
  rw [Nat.card_prod]
  exact (card_orbit_eq_index_mul_index_of_coprime hcop i.out).symm

end Erdos1162.CoprimeTransitiveFactors
end M568

section M586
open scoped IsMulCommutative

universe u v

namespace Erdos1162

section Representation

variable {G H V W : Type*} [Group G] [Group H] [AddCommGroup V] [AddCommGroup W]

private def asModuleCompSemilinearMap (ρ : Representation ℤ H V) (f : G →* H) :
    Representation.asModule (ρ.comp f) →ₛₗ[MonoidAlgebra.mapDomainRingHom ℤ f] ρ.asModule where
  toFun v := v
  map_add' _ _ := rfl
  map_smul' r v := by
    induction r using MonoidAlgebra.induction_linear with
    | zero =>
      exact (zero_smul _ v).trans ((zero_smul _ (show ρ.asModule from v)).symm.trans
        (congrArg (fun s => s • (show ρ.asModule from v)) (map_zero _).symm))
    | add a b ha hb =>
      exact (add_smul a b v).trans ((congrArg₂ (· + ·) ha hb).trans
        ((add_smul _ _ (show ρ.asModule from v)).symm.trans
          (congrArg (fun s => s • (show ρ.asModule from v)) (map_add _ a b).symm)))
    | single g a =>
      exact (Representation.single_smul (ρ.comp f) a g v).trans
        ((Representation.single_smul ρ a (f g) v).symm.trans
          (congrArg (fun s => s • (show ρ.asModule from v))
            (MonoidAlgebra.mapDomain_single (f := f) (a := g) (r := a)).symm))

private theorem isSemisimpleModule_asModule_comp (ρ : Representation ℤ H V) (f : G →* H)
    (hf : Function.Surjective f) (hρ : IsSemisimpleModule (MonoidAlgebra ℤ H) ρ.asModule) :
    IsSemisimpleModule (MonoidAlgebra ℤ G) (Representation.asModule (ρ.comp f)) := by
  have : RingHomSurjective (MonoidAlgebra.mapDomainRingHom ℤ f) := ⟨fun y => by
    induction y using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨x + y, map_add _ x y⟩
    | single h a =>
      obtain ⟨g, rfl⟩ := hf h
      exact ⟨MonoidAlgebra.single g a, MonoidAlgebra.mapDomain_single⟩⟩
  exact (LinearMap.isSemisimpleModule_iff_of_bijective (asModuleCompSemilinearMap ρ f)
    Function.bijective_id).mpr hρ

private def asModuleLinearMap (ρ : Representation ℤ G V) (σ : Representation ℤ G W) (f : V →+ W)
    (hf : ∀ g v, f (ρ g v) = σ g (f v)) : ρ.asModule →ₗ[MonoidAlgebra ℤ G] σ.asModule where
  toFun := f
  map_add' := f.map_add
  map_smul' r v := by
    induction r using MonoidAlgebra.induction_linear with
    | zero =>
      exact (congrArg f (zero_smul _ v)).trans
        (f.map_zero.trans (zero_smul (A := σ.asModule) _ (f v)).symm)
    | add a b ha hb =>
      exact (congrArg f (add_smul a b v)).trans ((f.map_add _ _).trans
        ((congrArg₂ (· + ·) ha hb).trans (add_smul (M := σ.asModule) a b (f v)).symm))
    | single g a =>
      exact (congrArg f (Representation.single_smul ρ a g v)).trans ((map_zsmul f a _).trans
        ((congrArg (a • ·) (hf g _)).trans (Representation.single_smul σ a g (f v)).symm))

end Representation

section Subdirect

variable {G : Type*} [Group G] {ι : Type*} [Finite ι] {F : ι → Type*} [∀ i, Group (F i)]
  [∀ i, Group.IsSolvable (F i)]

theorem socle_eq_comap_pi (φ : G →* ∀ i, F i) (hφ : Function.Injective φ)
    (hφi : ∀ i, Function.Surjective fun g => φ g i) :
    socle G = (Subgroup.pi Set.univ fun i => socle (F i)).comap φ := by
  set X := (Subgroup.pi Set.univ fun i => socle (F i)).comap φ
  have hmem {g : G} : g ∈ X ↔ ∀ i, φ g i ∈ socle (F i) := by
    simp [X, Subgroup.mem_pi]
  let φi (i : ι) : G →* F i := (Pi.evalMonoidHom F i).comp φ
  have hφi' (i : ι) : Function.Surjective (φi i) := hφi i
  refine le_antisymm (socle_le fun M hM g hg => hmem.mpr fun i => ?_) ?_
  · exact map_socle_le_socle (hφi' i) ⟨g, hM.le_socle hg, rfl⟩
  have : X.Normal := ⟨fun g hg x => hmem.mpr fun i => by
    simpa using (normal_socle (F i)).conj_mem _ (hmem.mp hg i) (φ x i)⟩
  have : IsMulCommutative X := by
    refine isMulCommutative_iff.mpr fun a b => Subtype.ext (hφ (funext fun i => ?_))
    have h := congrArg Subtype.val
      (mul_comm' (⟨φ a i, hmem.mp a.2 i⟩ : socle (F i)) ⟨φ b i, hmem.mp b.2 i⟩)
    simpa using h
  let ρ (i : ι) : Representation ℤ G (Additive (socle (F i))) :=
    (conjugationRepresentation (socle (F i))).comp (φi i)
  have hρ (i : ι) : IsSemisimpleModule (MonoidAlgebra ℤ G) (ρ i).asModule :=
    isSemisimpleModule_asModule_comp _ _ (hφi' i)
      (isSemisimpleModule_conjugationModule_socle (F i))
  let c (i : ι) : X →* socle (F i) :=
    ((φi i).comp X.subtype).codRestrict (socle (F i)) fun x => hmem.mp x.2 i
  have hc (i : ι) (g : G) (v : Additive X) :
      (c i).toAdditive (conjugationRepresentation X g v) = ρ i g ((c i).toAdditive v) := by
    refine Additive.toMul.injective (Subtype.ext ?_)
    change φ ((((conjugationRepresentation X) g v).toMul : X) : G) i =
      ((((conjugationRepresentation (socle (F i))) (φ g i) ((c i).toAdditive v)).toMul :
        socle (F i)) : F i)
    rw [coe_toMul_conjugationRepresentation_apply, coe_toMul_conjugationRepresentation_apply,
      map_mul, map_mul, map_inv]
    rfl
  let L : (conjugationRepresentation X).asModule →ₗ[MonoidAlgebra ℤ G] ∀ i, (ρ i).asModule :=
    LinearMap.pi fun i => asModuleLinearMap _ _ (c i).toAdditive (hc i)
  have hL : Function.Injective L := by
    intro x y hxy
    refine ConjugationModule.of.symm.injective (Subtype.ext (hφ (funext fun i => ?_)))
    exact congrArg (fun w : Additive (socle (F i)) => ((w.toMul : socle (F i)) : F i))
      (congrFun hxy i)
  have : IsSemisimpleModule (MonoidAlgebra ℤ G) (ConjugationModule X) :=
    IsSemisimpleModule.of_injective L hL
  exact ConjugationModule.le_socle X

theorem mem_socle_iff_of_subdirect (φ : G →* ∀ i, F i) (hφ : Function.Injective φ)
    (hφi : ∀ i, Function.Surjective fun g => φ g i) {g : G} :
    g ∈ socle G ↔ ∀ i, φ g i ∈ socle (F i) := by
  rw [socle_eq_comap_pi φ hφ hφi]
  simp [Subgroup.mem_pi]

end Subdirect

theorem HasSocleLengthAtMost.of_subdirect {G : Type u} [Group G] {ι : Type*} [Finite ι]
    {F : ι → Type v} [∀ i, Group (F i)] [∀ i, Group.IsSolvable (F i)] (φ : G →* ∀ i, F i)
    (hφ : Function.Injective φ) (hφi : ∀ i, Function.Surjective fun g => φ g i) {L : ℕ}
    (h : ∀ i, HasSocleLengthAtMost (F i) L) : HasSocleLengthAtMost G L := by
  induction L generalizing G F with
  | zero =>
    have (i : ι) : Subsingleton (F i) := h i
    exact ⟨fun a b => hφ (Subsingleton.elim _ _)⟩
  | succ L ih =>
    let ψ : G →* ∀ i, F i ⧸ socle (F i) :=
      MonoidHom.pi fun i => (QuotientGroup.mk' (socle (F i))).comp ((Pi.evalMonoidHom F i).comp φ)
    have hψ {g : G} : ψ g = 1 ↔ g ∈ socle G := by
      rw [mem_socle_iff_of_subdirect φ hφ hφi, funext_iff]
      simp [ψ, QuotientGroup.eq_one_iff]
    let φ' : G ⧸ socle G →* ∀ i, F i ⧸ socle (F i) :=
      QuotientGroup.lift (socle G) ψ fun g hg => hψ.mpr hg
    refine hasSocleLengthAtMost_succ_iff.mpr
      (ih φ' ?_ ?_ fun i => hasSocleLengthAtMost_succ_iff.mp (h i))
    · refine (injective_iff_map_eq_one φ').mpr fun q hq => ?_
      induction q using QuotientGroup.induction_on with
      | H g => exact (QuotientGroup.eq_one_iff g).mpr (hψ.mp hq)
    · intro i y
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨g, rfl⟩ := hφi i z
      exact ⟨g, rfl⟩

end Erdos1162
end M586

section M594
universe u

namespace Erdos1162

variable {G : Type u} [Group G] [Finite G] [Group.IsSolvable G]

theorem subgroupOf_socle_le_socle (N : Subgroup G) [N.Normal] :
    (socle G).subgroupOf N ≤ socle N := by
  suffices h : socle G ⊓ N ≤ (socle N).map N.subtype from fun x hx =>
    (Subgroup.mem_map_iff_mem N.subtype_injective).mp (h ⟨hx, x.2⟩)
  rw [← sSup_isMinimalNormal_le_of_le_socle (socle G ⊓ N) inf_le_left]
  refine sSup_le fun E ⟨hE, hEH⟩ => ?_
  have := hE.normal
  have hEN : E ≤ N := hEH.trans inf_le_right
  have hE₀ : E.subgroupOf N ≠ ⊥ := by
    rw [Ne, Subgroup.subgroupOf_eq_bot]
    exact fun hd => hE.ne_bot (disjoint_self.mp (Disjoint.mono_right hEN hd))
  obtain ⟨K, hK, hKE⟩ :=
    exists_isMinimalNormal_le_of_ne_bot (Subgroup.Normal.subgroupOf inferInstance N) hE₀
  have hKS : K.map N.subtype ≤ E ⊓ (socle N).map N.subtype := by
    refine le_inf ((Subgroup.map_mono hKE).trans ?_) (Subgroup.map_mono hK.le_socle)
    rw [Subgroup.subgroupOf_map_subtype]
    exact inf_le_left
  have hne : E ⊓ (socle N).map N.subtype ≠ ⊥ := fun h =>
    hK.ne_bot ((Subgroup.map_eq_bot_iff_of_injective K N.subtype_injective).mp
      (le_bot_iff.mp (hKS.trans h.le)))
  exact inf_eq_left.mp (hE.eq_of_le inferInstance hne inf_le_left)

theorem HasSocleLengthAtMost.subgroup {n : ℕ} (N : Subgroup G) [N.Normal]
    (h : HasSocleLengthAtMost G n) : HasSocleLengthAtMost N n := by
  induction n generalizing G with
  | zero =>
    have : Subsingleton G := h
    exact (hasSocleLengthAtMost_zero_iff (G := N)).mpr inferInstance
  | succ n ih =>
    let f : N →* G ⧸ socle G := (QuotientGroup.mk' (socle G)).comp N.subtype
    have : f.range.Normal := by
      rw [MonoidHom.range_comp, Subgroup.range_subtype]
      exact Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)
    refine HasSocleLengthAtMost.succ_of_surjective f.rangeRestrict f.rangeRestrict_surjective
      (fun x hx => subgroupOf_socle_le_socle N ?_)
      (ih f.range (hasSocleLengthAtMost_succ_iff.mp h))
    have hx' : ((x : G) : G ⧸ socle G) = 1 := congrArg Subtype.val hx
    exact Subgroup.mem_subgroupOf.mpr ((QuotientGroup.eq_one_iff _).mp hx')

end Erdos1162
end M594

section M597
namespace Erdos1162

open Subgroup

structure ChiefSeries (G : Type*) [Group G] where

  series : RelSeries {p : {H : Subgroup G // H.Normal} × {H : Subgroup G // H.Normal} | p.1 ⋖ p.2}

  head_eq_bot : series.head.1 = ⊥

  last_eq_top : series.last.1 = ⊤

theorem nonempty_chiefSeries (G : Type*) [Group G] [Finite G] : Nonempty (ChiefSeries G) := by

  suffices h : ∀ (N : Subgroup G) (hN : N.Normal),
      ∃ s : RelSeries {p : {H : Subgroup G // H.Normal} × {H : Subgroup G // H.Normal} |
        p.1 ⋖ p.2}, s.head.1 = ⊥ ∧ s.last = ⟨N, hN⟩ by
    obtain ⟨s, h0, h1⟩ := h ⊤ inferInstance
    exact ⟨⟨s, h0, by rw [h1]⟩⟩
  intro N
  induction N using WellFoundedLT.induction with
  | ind N ih =>
    intro hN
    by_cases hbot : N = ⊥
    · subst hbot
      exact ⟨RelSeries.singleton _ ⟨⊥, hN⟩, rfl, rfl⟩

    obtain ⟨K, ⟨hKn, hKN⟩, hKmax⟩ := (wellFounded_gt (α := Subgroup G)).has_min
      {K | K.Normal ∧ K < N} ⟨⊥, inferInstance, bot_lt_iff_ne_bot.mpr hbot⟩
    obtain ⟨s, h0, h1⟩ := ih K hKN hKn
    refine ⟨s.snoc ⟨N, hN⟩ ?_, by rw [RelSeries.head_snoc]; exact h0, RelSeries.last_snoc _ _ _⟩
    rw [h1]
    change (⟨K, hKn⟩ : {H : Subgroup G // H.Normal}) ⋖ ⟨N, hN⟩
    exact ⟨hKN, fun C hKC hCN => hKmax C.1 ⟨C.2, hCN⟩ hKC⟩

noncomputable def chiefSeries (G : Type*) [Group G] [Finite G] : ChiefSeries G :=
  (nonempty_chiefSeries G).some

namespace ChiefSeries

variable {G : Type*} [Group G]

abbrev length (s : ChiefSeries G) : ℕ :=
  s.series.length

def level (s : ChiefSeries G) (d : ℕ) : Subgroup G :=
  (s.series ⟨min d s.length, Nat.lt_succ_of_le (min_le_right d s.length)⟩).1

instance level_normal (s : ChiefSeries G) (d : ℕ) : (s.level d).Normal :=
  (s.series _).2

theorem level_zero (s : ChiefSeries G) : s.level 0 = ⊥ := by
  rw [← s.head_eq_bot]
  change (s.series _).1 = (s.series 0).1
  congr 2

theorem level_eq_top_of_length_le (s : ChiefSeries G) {d : ℕ} (h : s.length ≤ d) :
    s.level d = ⊤ := by
  rw [← s.last_eq_top]
  change (s.series _).1 = (s.series (Fin.last _)).1
  congr 2
  exact Fin.ext (min_eq_right h)

private theorem covBy_level (s : ChiefSeries G) {d : ℕ} (h : d < s.length) :
    (⟨s.level d, inferInstance⟩ : {H : Subgroup G // H.Normal}) ⋖
      ⟨s.level (d + 1), inferInstance⟩ := by
  have h1 : (⟨min d s.length, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (s.length + 1)) =
      Fin.castSucc ⟨d, h⟩ := Fin.ext (min_eq_left h.le)
  have h2 : (⟨min (d + 1) s.length, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
      Fin (s.length + 1)) = Fin.succ ⟨d, h⟩ := Fin.ext (min_eq_left h)
  change s.series ⟨min d s.length, Nat.lt_succ_of_le (min_le_right _ _)⟩ ⋖
    s.series ⟨min (d + 1) s.length, Nat.lt_succ_of_le (min_le_right _ _)⟩
  rw [h1, h2]
  exact s.series.step ⟨d, h⟩

private theorem level_lt_level_succ (s : ChiefSeries G) {d : ℕ} (h : d < s.length) :
    s.level d < s.level (d + 1) :=
  (covBy_level s h).1

private theorem eq_level_or_eq_level_succ (s : ChiefSeries G) {d : ℕ} (h : d < s.length)
    {K : Subgroup G} [hK : K.Normal] (h1 : s.level d ≤ K) (h2 : K ≤ s.level (d + 1)) :
    K = s.level d ∨ K = s.level (d + 1) := by
  rcases h1.lt_or_eq with h1 | h1
  · exact Or.inr (h2.lt_or_eq.resolve_left fun h2 => (covBy_level s h).2 (c := ⟨K, hK⟩) h1 h2)
  · exact Or.inl h1.symm

private theorem level_le_level_succ (s : ChiefSeries G) (d : ℕ) : s.level d ≤ s.level (d + 1) := by
  by_cases h : d < s.length
  · exact (level_lt_level_succ s h).le
  · rw [level_eq_top_of_length_le s (by omega), level_eq_top_of_length_le s (by omega)]

theorem two_pow_length_le_natCard [Finite G] (s : ChiefSeries G) : 2 ^ s.length ≤ Nat.card G := by

  have key (d : ℕ) (hd : d ≤ s.length) : 2 ^ d ≤ Nat.card (s.level d) := by
    induction d with
    | zero => rw [level_zero, card_bot, pow_zero]
    | succ d ih =>
      have hlt := level_lt_level_succ s (by omega : d < s.length)
      obtain ⟨m, hm⟩ := card_dvd_of_le hlt.le
      have hm2 : 2 ≤ m := by
        have h1 := card_lt_of_lt hlt
        have h0 : 0 < Nat.card (s.level (d + 1)) := Nat.card_pos
        by_contra hm2
        interval_cases m <;> simp_all
      rw [hm, pow_succ]
      exact Nat.mul_le_mul (ih (by omega)) hm2
  have := key s.length le_rfl
  rwa [level_eq_top_of_length_le s le_rfl, card_top] at this

theorem level_eq_top_of_log_le [Finite G] (s : ChiefSeries G) {d : ℕ}
    (hd : Nat.log 2 (Nat.card G) ≤ d) : s.level d = ⊤ :=
  s.level_eq_top_of_length_le
    ((Nat.le_log_of_pow_le one_lt_two (two_pow_length_le_natCard s)).trans hd)

theorem level_eq_top_of_logb_le [Finite G] (s : ChiefSeries G) {d : ℕ}
    (hd : Real.logb 2 (Nat.card G) ≤ d) : s.level d = ⊤ := by
  refine s.level_eq_top_of_length_le ?_
  have h : (s.length : ℝ) ≤ Real.logb 2 (Nat.card G) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by exact_mod_cast Nat.card_pos),
      Real.rpow_natCast]
    exact_mod_cast two_pow_length_le_natCard s
  exact_mod_cast h.trans hd

theorem level_eq_top_of_card_le [Finite G] (s : ChiefSeries G) {B : ℕ} (hB : Nat.card G ≤ B) :
    s.level B = ⊤ :=
  s.level_eq_top_of_length_le
    (s.length.lt_two_pow_self.le.trans ((two_pow_length_le_natCard s).trans hB))

open scoped Classical in

noncomputable def splitLevel (s : ChiefSeries G) (d : ℕ) : Subgroup G :=
  if IsMulCommutative ((s.level (d + 1)).map (QuotientGroup.mk' (s.level d))) then
    s.level (d + 1)
  else
    s.level d

instance splitLevel_normal (s : ChiefSeries G) (d : ℕ) : (s.splitLevel d).Normal := by
  unfold splitLevel
  split_ifs <;> infer_instance

private theorem splitLevel_of_isMulCommutative (s : ChiefSeries G) {d : ℕ}
    (h : IsMulCommutative ((s.level (d + 1)).map (QuotientGroup.mk' (s.level d)))) :
    s.splitLevel d = s.level (d + 1) :=
  ite_eq_left h

private theorem splitLevel_of_not_isMulCommutative (s : ChiefSeries G) {d : ℕ}
    (h : ¬IsMulCommutative ((s.level (d + 1)).map (QuotientGroup.mk' (s.level d)))) :
    s.splitLevel d = s.level d :=
  ite_eq_right h

theorem level_le_splitLevel (s : ChiefSeries G) (d : ℕ) : s.level d ≤ s.splitLevel d := by
  unfold splitLevel
  split_ifs
  exacts [level_le_level_succ s d, le_rfl]

theorem splitLevel_le_level_succ (s : ChiefSeries G) (d : ℕ) :
    s.splitLevel d ≤ s.level (d + 1) := by
  unfold splitLevel
  split_ifs
  exacts [le_rfl, level_le_level_succ s d]

theorem isMulCommutative_map_splitLevel (s : ChiefSeries G) (d : ℕ) :
    IsMulCommutative ((s.splitLevel d).map (QuotientGroup.mk' (s.level d))) := by
  by_cases hab : IsMulCommutative ((s.level (d + 1)).map (QuotientGroup.mk' (s.level d)))
  · rwa [splitLevel_of_isMulCommutative s hab]
  · rw [splitLevel_of_not_isMulCommutative s hab, QuotientGroup.map_mk'_self]
    exact ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩

theorem isTrivialOrPowerOfSimple_map_splitLevel [Finite G] (s : ChiefSeries G) (d : ℕ) :
    IsTrivialOrPowerOfSimple ((s.level (d + 1)).map (QuotientGroup.mk' (s.splitLevel d))) := by

  suffices h : ∀ (B : Subgroup G) [B.Normal], s.splitLevel d = B →
      IsTrivialOrPowerOfSimple ((s.level (d + 1)).map (QuotientGroup.mk' B)) from h _ rfl
  intro B _ hB
  by_cases hab : IsMulCommutative ((s.level (d + 1)).map (QuotientGroup.mk' (s.level d)))
  · rw [splitLevel_of_isMulCommutative s hab] at hB
    subst hB
    exact Or.inl (QuotientGroup.map_mk'_self _)
  rw [splitLevel_of_not_isMulCommutative s hab] at hB
  subst hB

  have hd : d < s.length := by
    by_contra hd
    have he : s.level (d + 1) = s.level d := by
      rw [level_eq_top_of_length_le s (by omega), level_eq_top_of_length_le s (by omega)]
    rw [he, QuotientGroup.map_mk'_self] at hab
    exact hab ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩

  refine Or.inr (nonempty_directPowerDecomposition_of_minimal _ hab fun K hK hKE => ?_)
  have h1 := QuotientGroup.le_comap_mk' (s.level d) K
  have h2 : K.comap (QuotientGroup.mk' (s.level d)) ≤ s.level (d + 1) := by
    have := comap_mono (f := QuotientGroup.mk' (s.level d)) hKE
    rwa [QuotientGroup.comap_map_mk', sup_of_le_right (level_le_level_succ s d)] at this
  rw [← map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) K]
  rcases eq_level_or_eq_level_succ s hd h1 h2 with h | h
  · exact Or.inl (by rw [h, QuotientGroup.map_mk'_self])
  · exact Or.inr (by rw [h])

end ChiefSeries

end Erdos1162
end M597

section M607
open scoped IsMulCommutative MonoidAlgebra

namespace Erdos1162

theorem normalGen_le_of_elementary_group_algebra_span {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] {p : ℕ} [NeZero p]
    (hpow : ∀ x : N, x^p = 1) {t : ℕ} (v : (letI := zmodModule hpow
      Fin t → (conjRepresentation N p).asModule))
    (hgen : letI := zmodModule hpow
      Submodule.span (ZMod p)[G] (Set.range v) = ⊤) : normalGenerationNumber N ≤ t := by
  let := zmodModule hpow
  let ρ := conjRepresentation N p
  let u (i : Fin t) := ρ.asModuleEquiv (v i)
  let W := Submodule.span (ZMod p) (Set.range (fun a : G × Fin t => ρ a.1 (u a.2)))
  have hStable (g : G) {x : Additive N} (hx : x ∈ W) : ρ g x ∈ W := by
    refine Submodule.span_induction (p := fun x _ => ρ g x ∈ W) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨a,i⟩,rfl⟩
      exact Submodule.subset_span ⟨(g*a,i), by simp only [map_mul,Module.End.mul_apply]⟩
    · rw [map_zero]
      exact W.zero_mem
    · intro a b _ _ ha hb
      simpa only [map_add] using W.add_mem ha hb
    · intro r a _ ha
      simpa only [map_smul] using W.smul_mem r ha
  let S : Subrepresentation ρ := ⟨W,hStable⟩
  have hSpan : Submodule.span (ZMod p)[G] (Set.range v) ≤ S.asSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change u i ∈ W
    exact Submodule.subset_span ⟨(1,i), by simp [ρ]⟩
  have hTop : W = ⊤ := by
    apply top_unique
    intro x _
    have hx : ρ.asModuleEquiv.symm x ∈ S.asSubmodule := hSpan (by rw [hgen]; exact Submodule.mem_top)
    change ρ.asModuleEquiv (ρ.asModuleEquiv.symm x) ∈ W at hx
    simpa only [LinearEquiv.apply_symm_apply] using hx
  exact normalGenerationNumber_le_of_span_eq_top N p u hTop

end Erdos1162
end M607

noncomputable section M650
open scoped MonoidAlgebra

namespace Erdos1162

section Generation

variable {k : Type*} {G : Type*} {L : Type*} {W : Type*} [Field k] [Group G] [Group L]
variable [AddCommGroup W] [Module k W] [Module.Finite k W]

theorem GeneratedByAtMost.ind (φ : L →* G) (σ : Representation k L W) :
    GeneratedByAtMost (Representation.ind φ σ) (Module.finrank k W) := by
  let b := Module.finBasis k W
  refine GeneratedByAtMost.iff_forall_subrepresentation.mpr
    ⟨fun i => Representation.IndV.mk φ σ 1 (b i), fun T hT x => ?_⟩

  have hmk (g : G) (w : W) : Representation.IndV.mk φ σ g w ∈ T := by
    have h1 : Representation.IndV.mk φ σ 1 w ∈ T := by
      rw [← b.sum_repr w, map_sum]
      exact T.toSubmodule.sum_mem fun i _ => by
        rw [map_smul]
        exact T.toSubmodule.smul_mem _ (hT i)
    have hg := T.apply_mem_toSubmodule g⁻¹ h1
    rwa [Representation.ind_mk, inv_inv, one_mul] at hg
  have hq : T.toSubmodule.mkQ = 0 :=
    Representation.IndV.hom_ext _ _ fun g =>
      LinearMap.ext fun w => (Submodule.Quotient.mk_eq_zero _).mpr (hmk g w)
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun hq x)

theorem GeneratedByAtMost.coind (S : Subgroup G) [S.FiniteIndex] (σ : Representation k S W) :
    GeneratedByAtMost (Representation.coind S.subtype σ) (Module.finrank k W) := by
  classical

  let f : (Representation.ind S.subtype σ).IntertwiningMap (Representation.coind S.subtype σ) :=
    ⟨Rep.indToCoind (Rep.of σ), fun g => by
      ext x w y
      simp only [Representation.ind_apply, LinearMap.coe_comp, Function.comp_apply,
        MonoidAlgebra.lsingle_apply, TensorProduct.AlgebraTensorModule.curry_apply,
        LinearMap.restrictScalars_self, TensorProduct.curry_apply,
        Representation.Coinvariants.map_mk, Representation.IntertwiningMap.coe_mk,
        LinearMap.rTensor_tmul, MonoidAlgebra.mapDomainLinearMap_single,
        Representation.Coinvariants.lift_mk, TensorProduct.lift.tmul, LinearEquiv.coe_coe,
        MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
        Finsupp.linearCombination_single, one_smul, Representation.coind_apply]
      exact Rep.indToCoindAux_fst_mul_inv (A := Rep.of σ) x g y w⟩
  exact (GeneratedByAtMost.ind S.subtype σ).of_surjective_intertwining f fun y =>
    ⟨Rep.coindToInd (Rep.of σ) y, LinearMap.congr_fun (Rep.coindToInd_indToCoind (Rep.of σ)) y⟩

end Generation

section Sylow

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {G : Type*} [Group G] [Finite G]
variable {W : Type*} [AddCommGroup W] [Module (ZMod p) W] [Module.Finite (ZMod p) W]

theorem SubrepresentationsGeneratedByAtMost.coind_comp_sylow (hpq : p ≠ q) (H : Subgroup G)
    (σ : Representation (ZMod p) H W) (Q : Sylow q G) :
    SubrepresentationsGeneratedByAtMost
      ((Representation.coind H.subtype σ).comp (Q : Subgroup G).subtype)
      (Module.finrank (ZMod p) W *
        Nat.card (DoubleCoset.Quotient (H : Set G) ((Q : Subgroup G) : Set G))) := by
  have := finite_doubleCoset_quotient H (Q : Subgroup G)
  let := Fintype.ofFinite (DoubleCoset.Quotient (H : Set G) ((Q : Subgroup G) : Set G))

  have : NeZero (Nat.card (Q : Subgroup G) : ZMod p) := by
    obtain ⟨n, hn⟩ := Q.isPGroup'.exists_card_eq
    refine ⟨?_⟩
    rw [hn, Nat.cast_pow]
    refine pow_ne_zero n fun hq => hpq ?_
    exact (Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp
      ((ZMod.natCast_eq_zero_iff q p).mp hq)

  have hb (Δ : DoubleCoset.Quotient (H : Set G) ((Q : Subgroup G) : Set G)) :
      SubrepresentationsGeneratedByAtMost
        (Representation.coind (intersectionSubgroup H Q Δ.out).subtype
          (twistedFibre H Q Δ.out σ)) (Module.finrank (ZMod p) W) :=
    GeneratedByAtMost.subrepresentations_of_natCard_ne_zero _ (GeneratedByAtMost.coind _ _)

  let μ : ∀ Δ : DoubleCoset.Quotient (H : Set G) ((Q : Subgroup G) : Set G),
      Representation.IntertwiningMap
        ((Representation.coind H.subtype σ).comp (Q : Subgroup G).subtype)
        (Representation.coind (intersectionSubgroup H Q Δ.out).subtype
          (twistedFibre H Q Δ.out σ)) :=
    fun Δ => mackeyCoordinate H Q Δ.out σ
  have h := SubrepresentationsGeneratedByAtMost.of_jointEmbedding μ
    (eq_zero_of_forall_mackeyCoordinate_eq_zero H Q σ fun Δ => DoubleCoset.out_eq' Δ) hb
  rwa [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, ← Nat.card_eq_fintype_card] at h

theorem SubrepresentationsGeneratedByAtMost.ind_finrank_mul_index_div_pow (hpq : p ≠ q)
    (H : Subgroup G) (σ : Representation (ZMod p) H W) {e : ℕ} (he : q ^ e ∣ H.index) :
    SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype σ)
      (Module.finrank (ZMod p) W * H.index / q ^ e) := by
  classical
  obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance

  have hcoind := SubrepresentationsGeneratedByAtMost.of_precomp (Q : Subgroup G).subtype
    (SubrepresentationsGeneratedByAtMost.coind_comp_sylow hpq H σ Q)
  let iso := Rep.indCoindIso (Rep.of σ)
  refine (hcoind.of_surjective_intertwining iso.inv.hom
    fun y => ⟨iso.hom.hom y, iso.hom_inv_id_apply y⟩).mono ?_

  rw [Nat.le_div_iff_mul_le (pow_pos (Fact.out : q.Prime).pos e), mul_assoc]
  exact Nat.mul_le_mul_left _ (natCard_doubleCoset_mul_pow_le_index H Q he)

theorem exists_subrepresentationsGeneratedByAtMost_ind (hpq : p ≠ q) (H : Subgroup G)
    (σ : Representation (ZMod p) H W) {e : ℕ} (he : q ^ e ∣ H.index) :
    ∃ B, B * q ^ e ≤ Module.finrank (ZMod p) W * H.index ∧
      SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype σ) B :=
  ⟨_, Nat.div_mul_le_self _ _,
    SubrepresentationsGeneratedByAtMost.ind_finrank_mul_index_div_pow hpq H σ he⟩

end Sylow

end Erdos1162
end M650

section M691
namespace Erdos1162

open Module

section PullbackMultiplicity

variable {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod 2) (V i)]

def PullbackMultiplicityAtMost (q : ∀ i, QuadraticForm (ZMod 2) (V i)) (M : ℕ)
    (E : Type*) [AddCommGroup E] [Module (ZMod 2) E] : Prop :=
  ∀ (i : ι) (Φ : QuadraticForm (ZMod 2) E),
    Nat.card {s : E →ₗ[ZMod 2] V i // Function.Surjective s ∧ (q i).comp s = Φ} ≤ M

end PullbackMultiplicity

variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod 2) (V i)] {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]

def surjectionTuples (E : Type*) [AddCommGroup E] [Module (ZMod 2) E]
    (B : Submodule (ZMod 2) (ι → ZMod 2)) (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (v : B → QuadraticForm (ZMod 2) E) : Set (∀ i, E →ₗ[ZMod 2] V i) :=
  {s | (∀ i, Function.Surjective (s i)) ∧
    ∀ b : B, ∑ i, (b : ι → ZMod 2) i • (q i).comp (s i) = v b}

theorem mem_surjectionTuples {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {q : ∀ i, QuadraticForm (ZMod 2) (V i)} {v : B → QuadraticForm (ZMod 2) E}
    {s : ∀ i, E →ₗ[ZMod 2] V i} :
    s ∈ surjectionTuples E B q v ↔ (∀ i, Function.Surjective (s i)) ∧
      ∀ b : B, ∑ i, (b : ι → ZMod 2) i • (q i).comp (s i) = v b :=
  Iff.rfl

instance finite_surjectionTuples [FiniteDimensional (ZMod 2) E]
    [∀ i, FiniteDimensional (ZMod 2) (V i)] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) (v : B → QuadraticForm (ZMod 2) E) :
    Finite (surjectionTuples E B q v) :=
  have (i : ι) : Finite (E →ₗ[ZMod 2] V i) := Module.finite_of_finite (ZMod 2)
  Subtype.finite

theorem two_mul_finrank_relation_le_sum_finrank (B : Submodule (ZMod 2) (ι → ZMod 2))
    (hV : ∀ i, 2 ≤ finrank (ZMod 2) (V i)) :
    2 * finrank (ZMod 2) B ≤ ∑ i, finrank (ZMod 2) (V i) := by
  have hpos (i : ι) : 0 < finrank (ZMod 2) (V i) := by have := hV i; omega
  have (i : ι) : FiniteDimensional (ZMod 2) (V i) := Module.finite_of_finrank_pos (hpos i)

  have hpair (i : ι) : ∃ x y : V i, LinearIndependent (ZMod 2) ![x, y] := by
    have : Nontrivial (V i) := Module.nontrivial_of_finrank_pos (hpos i)
    obtain ⟨x, hx⟩ := exists_ne (0 : V i)
    obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ZMod 2)
      (by have := hV i; omega) hx
    exact ⟨x, y, hy⟩
  choose x y hxy using hpair
  let f : (B × B) →ₗ[ZMod 2] ((i : ι) → V i) :=
    { toFun := fun p i => (p.1 : ι → ZMod 2) i • x i + (p.2 : ι → ZMod 2) i • y i
      map_add' := fun p p' => by
        funext i
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, add_smul]
        abel
      map_smul' := fun c p => by
        funext i
        simp [smul_add, mul_smul] }
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have h (i : ι) := LinearIndependent.pair_iff.mp (hxy i) _ _ (congrFun hp i)
    exact Prod.ext (Subtype.ext (funext fun i => (h i).1)) (Subtype.ext (funext fun i => (h i).2))
  calc
    2 * finrank (ZMod 2) B = finrank (ZMod 2) (B × B) := by rw [Module.finrank_prod, two_mul]
    _ ≤ finrank (ZMod 2) ((i : ι) → V i) := LinearMap.finrank_le_finrank_of_injective hf
    _ = ∑ i, finrank (ZMod 2) (V i) := Module.finrank_pi_fintype (ZMod 2)

private theorem exists_pivot_finset [DecidableEq ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∃ P : Finset ι, P.card = finrank (ZMod 2) B ∧
      ∀ j ∈ P, ∃ b ∈ B, ∀ i ∈ P, b i = if i = j then 1 else 0 := by
  classical

  let Spans (P : Finset ι) : Prop := ∀ x : ι → ZMod 2, ∃ b ∈ B, ∀ i ∈ P, b i = x i
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image (Finset.univ.filter Spans) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => ⟨0, B.zero_mem, by simp⟩⟩⟩
  have hPs : Spans P := (Finset.mem_filter.mp hP).2

  have hsep (b : ι → ZMod 2) (hb : b ∈ B) (hbP : ∀ i ∈ P, b i = 0) : b = 0 := by
    by_contra hne
    obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
      by_contra h
      exact hne (funext fun j => not_not.mp (not_exists.mp h j))
    have hjP : j ∉ P := fun h => hj (hbP j h)
    have hbj : b j = 1 := by
      revert hj
      generalize b j = a
      revert a
      decide
    have hins : Spans (insert j P) := by
      intro x
      obtain ⟨b', hb', hb'P⟩ := hPs x
      refine ⟨b' + (x j - b' j) • b, B.add_mem hb' (B.smul_mem _ hb), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp [hbj]
      · simp [hb'P i hi, hbP i hi]
    have h := hmax (insert j P) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins⟩)
    rw [Finset.card_insert_of_notMem hjP] at h
    omega
  let π (b : B) (i : P) : ZMod 2 := (b : ι → ZMod 2) i
  have hπ : Function.Bijective π := by
    constructor
    · intro b b' h
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply hsep _ (B.sub_mem b.2 b'.2)
      intro i hi
      simpa [π, sub_eq_zero] using congrFun h ⟨i, hi⟩
    · intro y
      obtain ⟨b, hb, hbP⟩ := hPs fun i => if h : i ∈ P then y ⟨i, h⟩ else 0
      exact ⟨⟨b, hb⟩, funext fun i => by simp [π, hbP i i.2]⟩
  have hcard := Nat.card_congr (Equiv.ofBijective π hπ)
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
  refine ⟨P, (Nat.pow_right_injective le_rfl hcard).symm, fun j _ => ?_⟩
  obtain ⟨b, hb, hbP⟩ := hPs fun i => if i = j then 1 else 0
  exact ⟨b, hb, hbP⟩

theorem natCard_surjectionTuples_le [FiniteDimensional (ZMod 2) E]
    [∀ i, FiniteDimensional (ZMod 2) (V i)] (hV : ∀ i, 2 ≤ finrank (ZMod 2) (V i))
    (B : Submodule (ZMod 2) (ι → ZMod 2)) (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (v : B → QuadraticForm (ZMod 2) E) {M : ℕ} (hM : PullbackMultiplicityAtMost q M E) :
    Nat.card (surjectionTuples E B q v) ≤
      M ^ finrank (ZMod 2) B *
        2 ^ (finrank (ZMod 2) E * (∑ i, finrank (ZMod 2) (V i) - 2 * finrank (ZMod 2) B)) := by
  classical
  obtain ⟨P, hPcard, hpivot⟩ := exists_pivot_finset B
  choose! β hβB hβ using hpivot
  have (i : ι) : Finite (E →ₗ[ZMod 2] V i) := Module.finite_of_finite (ZMod 2)

  let Off := ∀ i : {i // i ∉ P}, E →ₗ[ZMod 2] V i
  let : Fintype Off := Fintype.ofFinite Off

  let Φ (t : Off) (j : {j // j ∈ P}) : QuadraticForm (ZMod 2) E :=
    v ⟨β j, hβB j j.2⟩ - ∑ i : {i // i ∉ P}, β j i • (q i).comp (t i)
  let S (t : Off) (j : {j // j ∈ P}) :=
    {σ : E →ₗ[ZMod 2] V j // Function.Surjective σ ∧ (q j).comp σ = Φ t j}
  have hpullback (s : surjectionTuples E B q v) (j : {j // j ∈ P}) :
      (q j).comp (s.1 j) = Φ (fun i => s.1 i) j := by
    have hrel := s.2.2 ⟨β j, hβB j j.2⟩
    dsimp only at hrel
    rw [← Finset.sum_add_sum_compl P,
      Finset.sum_eq_single_of_mem (j : ι) j.2 fun i hi hij => by
        rw [hβ j j.2 i hi, ite_eq_right hij, zero_smul],
      hβ j j.2 j j.2, ite_eq_left rfl, one_smul,
      Finset.sum_subtype Pᶜ (p := (· ∉ P)) (fun i => Finset.mem_compl)] at hrel
    exact eq_sub_of_add_eq hrel
  let split (s : surjectionTuples E B q v) : Σ t : Off, ∀ j, S t j :=
    ⟨fun i => s.1 i, fun j => ⟨s.1 j, s.2.1 j, hpullback s j⟩⟩
  have hsplit : Function.Injective split := by
    let join (p : Σ t : Off, ∀ j, S t j) : ∀ i, E →ₗ[ZMod 2] V i :=
      fun i => if h : i ∈ P then (p.2 ⟨i, h⟩).1 else p.1 ⟨i, h⟩
    have hjoin (s : surjectionTuples E B q v) : join (split s) = s.1 := by
      funext i
      by_cases h : i ∈ P <;> simp [join, split, h]
    intro s s' h
    exact Subtype.ext (by rw [← hjoin s, ← hjoin s', h])
  have hoff : ∑ i : {i // i ∉ P}, finrank (ZMod 2) (V i) ≤
      ∑ i, finrank (ZMod 2) (V i) - 2 * finrank (ZMod 2) B := by
    have hsum : ∑ i ∈ P, finrank (ZMod 2) (V i) + ∑ i : {i // i ∉ P}, finrank (ZMod 2) (V i) =
        ∑ i, finrank (ZMod 2) (V i) := by
      rw [← Finset.sum_add_sum_compl P,
        Finset.sum_subtype Pᶜ (p := (· ∉ P)) (fun i => Finset.mem_compl)]
    have hpiv : 2 * finrank (ZMod 2) B ≤ ∑ i ∈ P, finrank (ZMod 2) (V i) := by
      calc
        2 * finrank (ZMod 2) B = ∑ _i ∈ P, 2 := by
          rw [Finset.sum_const, hPcard, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun i _ => hV i
    omega
  calc
    Nat.card (surjectionTuples E B q v) ≤ Nat.card (Σ t : Off, ∀ j, S t j) :=
      Nat.card_le_card_of_injective split hsplit
    _ = ∑ t : Off, ∏ j, Nat.card (S t j) := by
      rw [Nat.card_sigma]
      simp only [Nat.card_pi]
    _ ≤ ∑ _t : Off, M ^ P.card := by
      apply Finset.sum_le_sum
      intro t _
      calc
        ∏ j, Nat.card (S t j) ≤ M ^ (Finset.univ : Finset {j // j ∈ P}).card :=
          Finset.prod_le_pow_card _ _ _ fun j _ => hM j (Φ t j)
        _ = M ^ P.card := by rw [Finset.card_univ, Fintype.card_coe]
    _ = Nat.card Off * M ^ P.card := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    _ = 2 ^ (finrank (ZMod 2) E * ∑ i : {i // i ∉ P}, finrank (ZMod 2) (V i)) * M ^ P.card := by
      rw [Nat.card_pi]
      simp only [natCard_linearMap, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    _ ≤ _ := by
      rw [hPcard, mul_comm]
      exact Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hoff))

end Erdos1162
end M691

section M697
namespace Erdos1162

def dihedralBlockQuadratic : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2) :=
  QuadraticMap.proj 0 1

def extraspecialBlockQuadratic : QuadraticForm (ZMod 2) (Fin 4 → ZMod 2) :=
  QuadraticMap.proj 0 2 + QuadraticMap.proj 1 3

@[simp] theorem dihedralBlockQuadratic_apply (x : Fin 2 → ZMod 2) :
    dihedralBlockQuadratic x = x 0 * x 1 := rfl

@[simp] theorem extraspecialBlockQuadratic_apply (x : Fin 4 → ZMod 2) :
    extraspecialBlockQuadratic x = x 0 * x 2 + x 1 * x 3 := rfl

theorem dihedralBlockQuadratic_polar (x y : Fin 2 → ZMod 2) :
    dihedralBlockQuadratic.polarBilin x y = x 0*y 1+x 1*y 0 := by
  simp only [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar,
    dihedralBlockQuadratic_apply,Pi.add_apply]
  ring

theorem extraspecialBlockQuadratic_polar (x y : Fin 4 → ZMod 2) :
    extraspecialBlockQuadratic.polarBilin x y = x 0*y 2+x 2*y 0+x 1*y 3+x 3*y 1 := by
  simp only [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar,
    extraspecialBlockQuadratic_apply,Pi.add_apply]
  ring

theorem dihedralBlockQuadratic_nonsingular : dihedralBlockQuadratic.polarBilin.SeparatingLeft := by
  intro x hx
  simp only [dihedralBlockQuadratic_polar] at hx
  funext i
  fin_cases i
  · simpa using hx ![0,1]
  · simpa using hx ![1,0]

theorem extraspecialBlockQuadratic_nonsingular : extraspecialBlockQuadratic.polarBilin.SeparatingLeft := by
  intro x hx
  simp only [extraspecialBlockQuadratic_polar] at hx
  have h₀₂ : x 0+x 2 = 0 := by simpa using hx ![1,0,1,0]
  have h₂₃ : x 2+x 3 = 0 := by simpa using hx ![1,1,0,0]
  have h₁₃ : x 1+x 3 = 0 := by simpa using hx ![0,1,0,1]
  have h₃ : x 3 = 0 := by simpa [h₀₂] using hx ![1,1,1,0]
  have h₂ : x 2 = 0 := by simpa [h₃] using h₂₃
  have h₁ : x 1 = 0 := by simpa [h₃] using h₁₃
  have h₀ : x 0 = 0 := by simpa [h₂] using h₀₂
  funext i
  fin_cases i <;> assumption

def dihedralBlockFlip : dihedralBlock := ⟨squareFlip,Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩

section DihedralFiniteChecks

local instance (g : Equiv.Perm (Fin 4)) : Decidable (g ∈ dihedralBlock) :=
  decidable_of_iff (g * squareFlip = squareFlip * g) Subgroup.mem_centralizer_singleton_iff.symm

local instance : Fintype (Equiv.Perm (Fin 4)) := fintypePerm

local instance : Fintype dihedralBlock :=
  inferInstanceAs (Fintype {g : Equiv.Perm (Fin 4) // g ∈ dihedralBlock})

theorem dihedralBlockFlip_mem_ker : dihedralBlockFlip ∈ dihedralBlockQuotient.ker := by
  change dihedralPairBits squareFlip = 1
  decide +kernel

theorem dihedralBlockFlip_ne_one : dihedralBlockFlip ≠ 1 := by
  intro h
  exact (by decide +kernel : squareFlip ≠ 1) (congrArg Subtype.val h)

theorem dihedralBlockFlip_sq : dihedralBlockFlip^2 = 1 := by
  apply Subtype.ext
  change squareFlip^2 = 1
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem dihedralBlockQuotient_mem_ker (g : dihedralBlock) :
    g ∈ dihedralBlockQuotient.ker ↔ g = 1 ∨ g = dihedralBlockFlip := by
  revert g
  change ∀ g : dihedralBlock, dihedralPairBits g.val = 1 ↔ g = 1 ∨ g = dihedralBlockFlip
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in

theorem dihedralBlock_square (g : dihedralBlock) :
    g^2 = dihedralBlockFlip^(dihedralBlockQuadratic (dihedralBlockQuotient g).toAdd).val := by
  apply Subtype.ext
  revert g
  change ∀ g : dihedralBlock, g.val^2 = squareFlip^
    (((dihedralPairBits g.val).toAdd 0)*((dihedralPairBits g.val).toAdd 1)).val
  decide +kernel

end DihedralFiniteChecks

theorem dihedralBlockQuotient_ker_central : dihedralBlockQuotient.ker ≤ Subgroup.center dihedralBlock := by
  intro g hg
  rcases (dihedralBlockQuotient_mem_ker g).mp hg with rfl | rfl
  · exact Subgroup.one_mem _
  · rw [Subgroup.mem_center_iff]
    intro h
    apply Subtype.ext
    exact Subgroup.mem_centralizer_singleton_iff.mp h.property

def extraspecialBlockFlip : ExtraspecialBlock.finBlock :=
  ExtraspecialBlock.relabel (ExtraspecialBlock.element 0 1)

private theorem extraspecialElement_zero_zero : ExtraspecialBlock.element 0 0 = 1 :=
  Subtype.ext ExtraspecialBlock.perm_zero

private theorem extraspecialElement_zero_pow (a : ZMod 2) :
    ExtraspecialBlock.element 0 a = (ExtraspecialBlock.element 0 1)^a.val := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h a with rfl | rfl
  · rw [show (0:ZMod 2).val = 0 by decide,pow_zero]
    exact extraspecialElement_zero_zero
  · rw [show (1:ZMod 2).val = 1 by decide,pow_one]

@[simp] theorem extraspecialBlockQuotient_element (a : ExtraspecialBlock.Q) (w : ZMod 2) :
    (ExtraspecialBlock.finQuotient (ExtraspecialBlock.relabel (ExtraspecialBlock.element a w))).toAdd =
      ExtraspecialBlock.vector a := by
  change (ExtraspecialBlock.quotient (ExtraspecialBlock.relabel.symm
    (ExtraspecialBlock.relabel (ExtraspecialBlock.element a w)))).toAdd = _
  rw [ExtraspecialBlock.relabel.symm_apply_apply,ExtraspecialBlock.quotient_element]
  rfl

theorem extraspecialBlockFlip_mem_ker : extraspecialBlockFlip ∈ ExtraspecialBlock.finQuotient.ker := by
  apply MonoidHom.mem_ker.mpr
  apply Multiplicative.toAdd.injective
  rw [extraspecialBlockFlip,extraspecialBlockQuotient_element]
  funext i
  fin_cases i <;> rfl

theorem extraspecialBlockFlip_ne_one : extraspecialBlockFlip ≠ 1 := by
  intro h
  have h' : ExtraspecialBlock.element 0 1 = 1 :=
    ExtraspecialBlock.relabel.injective (h.trans (map_one ExtraspecialBlock.relabel).symm)
  exact ExtraspecialBlock.flip_ne_one (congrArg Subtype.val h')

theorem extraspecialBlockQuotient_ker_central :
    ExtraspecialBlock.finQuotient.ker ≤ Subgroup.center ExtraspecialBlock.finBlock := by
  intro x hx
  have hc : ExtraspecialBlock.relabel.symm x ∈ ExtraspecialBlock.quotient.ker := hx
  rw [ExtraspecialBlock.quotient_ker_eq_center,Subgroup.mem_center_iff] at hc
  rw [Subgroup.mem_center_iff]
  intro y
  apply ExtraspecialBlock.relabel.symm.injective
  simpa only [map_mul] using hc (ExtraspecialBlock.relabel.symm y)

theorem extraspecialBlock_square (g : ExtraspecialBlock.finBlock) :
    g^2 = extraspecialBlockFlip^(extraspecialBlockQuadratic (ExtraspecialBlock.finQuotient g).toAdd).val := by
  obtain ⟨h,rfl⟩ := ExtraspecialBlock.relabel.surjective g
  obtain ⟨⟨a,w⟩,rfl⟩ := ExtraspecialBlock.coordinates.surjective h
  change ExtraspecialBlock.relabel (ExtraspecialBlock.element a w)^2 =
    extraspecialBlockFlip^(extraspecialBlockQuadratic
      (ExtraspecialBlock.finQuotient (ExtraspecialBlock.relabel (ExtraspecialBlock.element a w))).toAdd).val
  rw [extraspecialBlockQuotient_element,extraspecialBlockQuadratic_apply]
  have hdot : ExtraspecialBlock.dot a.2 a.1 =
      ExtraspecialBlock.vector a 0 * ExtraspecialBlock.vector a 2 +
      ExtraspecialBlock.vector a 1 * ExtraspecialBlock.vector a 3 := by
    change a.2.1*a.1.1+a.2.2*a.1.2 = a.1.1*a.2.1+a.1.2*a.2.2
    ring
  rw [← hdot,extraspecialBlockFlip,← map_pow,← map_pow]
  apply congrArg ExtraspecialBlock.relabel
  have ha : a+a = 0 := ZModModule.add_self a
  have hw : w+w = 0 := ZModModule.add_self w
  rw [pow_two,ExtraspecialBlock.element_mul,ha,hw,zero_add]
  exact extraspecialElement_zero_pow _

theorem extraspecialBlockFlip_sq : extraspecialBlockFlip^2 = 1 := by
  have hq : ExtraspecialBlock.finQuotient extraspecialBlockFlip = 1 :=
    MonoidHom.mem_ker.mp extraspecialBlockFlip_mem_ker
  have hone : (1 : Multiplicative (Fin 4 → ZMod 2)).toAdd = 0 := rfl
  simpa only [hq,hone,map_zero,ZMod.val_zero,pow_zero] using
    extraspecialBlock_square extraspecialBlockFlip

end Erdos1162
end M697
