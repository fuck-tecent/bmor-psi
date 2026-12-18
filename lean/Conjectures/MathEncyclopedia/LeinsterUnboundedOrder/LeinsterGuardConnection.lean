import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.HatGuard
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterKernelTransport
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterPaperSelectorSize
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterPaperRealization

namespace SelectionLeinster

open LeinsterSelector LeinsterGuard LeinsterFinite LeinsterGamma
open scoped Matrix Classical

abbrev PaperParameter (n : ℕ) :=
  FamilyParameters (paperK n) (paperB n) (paperI n) (paperT n) (blankCount n)

abbrev PaperDigits (n : ℕ) := Digits (paperK n) (paperB n) (paperI n) (paperT n)

abbrev PaperGuardIndex (n : ℕ) :=
  CoreIndex (PaperZI n) (paperNodeBudget n) ⊕ (Fin (gammaHalf n) ⊕ Fin (gammaHalf n))

noncomputable def paperCore (n : ℕ) (d : PaperDigits n) (η : Fin 2) :=
  selectorMatrixUniform (U := blankCount n) d ((ZMod.finEquiv 2) η)

noncomputable def paperGuard (n : ℕ) (hn : 1000 ≤ n) (d : PaperDigits n) (η : Fin 2) :
    PaperParameter n →ₗ[F₂] Matrix (PaperGuardIndex n) (PaperGuardIndex n) F₂ :=
  (selectorGuard (paperCore n d η) (paperEmbedding n hn)).comp splitCoords.symm.toLinearMap

theorem paperGuardIndex_card (n : ℕ) : Fintype.card (PaperGuardIndex n) = paperFinalW n := by
  change Fintype.card (CoreIndex (PaperZI n) (paperNodeBudget n) ⊕
    (Fin (gammaHalf n) ⊕ Fin (gammaHalf n))) = _
  rw [selectorGuard_card]
  simp only [paperFinalW, paperGuardH, Fintype.card_sum, Fintype.card_unit]

noncomputable def paperGuardFin (n : ℕ) (hn : 1000 ≤ n) (d : PaperDigits n) (η : Fin 2) :
    PaperParameter n →ₗ[F₂] Matrix (Fin (paperFinalW n)) (Fin (paperFinalW n)) F₂ :=
  resizeLinear (paperGuardIndex_card n) (toFin (paperGuard n hn d η))

theorem paperGuardFin_injective (n : ℕ) (hn : 1000 ≤ n) (d : PaperDigits n) (η : Fin 2) :
    Function.Injective (paperGuardFin n hn d η) :=
  resize_injective _ (toFin_injective _
    ((selectorGuard_injective _ _ (gammaHalf_pos n hn)).comp splitCoords.symm.injective))

section GenericGuard

variable {Z V : Type*} [Fintype Z] [Fintype V] [DecidableEq Z]
variable {a g W : ℕ}

abbrev GuardVertex (Z : Type*) [Fintype Z] (a g : ℕ) :=
  CoreIndex Z a ⊕ (Fin g ⊕ Fin g)

noncomputable def guardOnSplit
    (D : (F₂ × (Z → F₂)) →ₗ[F₂] Matrix (Fin a) (Fin a) F₂)
    (e : (Z ⊕ V) ↪ (Fin g × Fin g)) :=
  (selectorGuard D e).comp splitCoords.symm.toLinearMap

omit [Fintype Z] [Fintype V] [DecidableEq Z] in
lemma splitCoords_slice (z : Z → F₂) (L : NonemptyAffineSubspaces (V := V → F₂))
    (p : SliceIndex L) : splitCoords.symm (slicePoint z p) = LeinsterActual.point z p.1 := by
  funext i
  rcases i with ⟨⟩ | ⟨i | i⟩ <;> rfl

set_option maxHeartbeats 800000 in
theorem guardOnSplit_right
    (hW : Fintype.card (GuardVertex Z a g) = W)
    (D : (F₂ × (Z → F₂)) →ₗ[F₂] Matrix (Fin a) (Fin a) F₂)
    (e : (Z ⊕ V) ↪ (Fin g × Fin g)) (z : Z → F₂)
    (L : NonemptyAffineSubspaces (V := V → F₂)) :
    Module.finrank F₂ (familyRight (resizeLinear hW (toFin (guardOnSplit D e)))
      (affineLineSubspace z L)) = Module.finrank F₂ (LinearMap.ker (Matrix.mulVecLin (D (1,z)))) := by
  obtain ⟨f,hf⟩ := L.2
  let instSlice : Nonempty (SliceIndex L) := ⟨⟨f,hf⟩⟩
  rw [familyRight_affineLine_eq_slice, resize_rightFamily_finrank, toFin_right_finrank]
  let u : SliceIndex L → Matrix (GuardVertex Z a g) (GuardVertex Z a g) F₂ :=
    fun p => selectorGuard D e (splitCoords.symm (slicePoint z p))
  let v : SliceIndex L → Matrix (GuardVertex Z a g) (GuardVertex Z a g) F₂ :=
    fun p => selectorGuard D e (LeinsterActual.point z p.1)
  have huv : u = v := funext (fun p => congrArg (fun w => selectorGuard D e w)
    (splitCoords_slice z L p))
  calc
    _ = Module.finrank F₂ (rightFamily u) := rfl
    _ = Module.finrank F₂ (rightFamily v) := congrArg (fun m => Module.finrank F₂ (rightFamily m)) huv
    _ = _ := selectorGuard_right_finrank D e z (fun p : SliceIndex L => p.1)

set_option maxHeartbeats 800000 in
theorem guardOnSplit_left
    (hW : Fintype.card (GuardVertex Z a g) = W)
    (D : (F₂ × (Z → F₂)) →ₗ[F₂] Matrix (Fin a) (Fin a) F₂)
    (e : (Z ⊕ V) ↪ (Fin g × Fin g)) (z : Z → F₂)
    (L : NonemptyAffineSubspaces (V := V → F₂)) :
    Module.finrank F₂ (familyLeft (resizeLinear hW (toFin (guardOnSplit D e)))
      (affineLineSubspace z L)) = Module.finrank F₂ (LinearMap.ker (Matrix.mulVecLin (D (1,z))ᵀ)) := by
  obtain ⟨f,hf⟩ := L.2
  let instSlice : Nonempty (SliceIndex L) := ⟨⟨f,hf⟩⟩
  rw [familyLeft_affineLine_eq_slice, resize_leftFamily_finrank, toFin_left_finrank]
  let u : SliceIndex L → Matrix (GuardVertex Z a g) (GuardVertex Z a g) F₂ :=
    fun p => (selectorGuard D e (splitCoords.symm (slicePoint z p)))ᵀ
  let v : SliceIndex L → Matrix (GuardVertex Z a g) (GuardVertex Z a g) F₂ :=
    fun p => (selectorGuard D e (LeinsterActual.point z p.1))ᵀ
  have huv : u = v := funext (fun p => congrArg (fun w => (selectorGuard D e w)ᵀ)
    (splitCoords_slice z L p))
  calc
    _ = Module.finrank F₂ (rightFamily u) := rfl
    _ = Module.finrank F₂ (rightFamily v) := congrArg (fun m => Module.finrank F₂ (rightFamily m)) huv
    _ = _ := selectorGuard_left_finrank D e z (fun p : SliceIndex L => p.1)

end GenericGuard

set_option maxHeartbeats 800000 in
theorem paperGuardFin_right (n : ℕ) (hn : 1000 ≤ n) (d : PaperDigits n) (η : Fin 2)
    (z : PaperZI n → F₂) (L : NonemptyAffineSubspaces (V := PaperVI n → F₂)) :
    Module.finrank F₂ (familyRight (paperGuardFin n hn d η) (affineLineSubspace z L)) =
      if tau d ((ZMod.finEquiv 2) η) z = 1 then 1 else 0 :=
  (guardOnSplit_right (paperGuardIndex_card n) (paperCore n d η) (paperEmbedding n hn) z L).trans
    ((selectorMatrixUniform_right_finrank d _ z).trans (zmod_two_val_eq_indicator _))

set_option maxHeartbeats 800000 in
theorem paperGuardFin_left (n : ℕ) (hn : 1000 ≤ n) (d : PaperDigits n) (η : Fin 2)
    (z : PaperZI n → F₂) (L : NonemptyAffineSubspaces (V := PaperVI n → F₂)) :
    Module.finrank F₂ (familyLeft (paperGuardFin n hn d η) (affineLineSubspace z L)) =
      if tau d ((ZMod.finEquiv 2) η) z = 1 then 1 else 0 :=
  (guardOnSplit_left (paperGuardIndex_card n) (paperCore n d η) (paperEmbedding n hn) z L).trans
    ((selectorMatrixUniform_left_finrank d _ z).trans (zmod_two_val_eq_indicator _))

end SelectionLeinster
