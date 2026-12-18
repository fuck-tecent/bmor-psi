import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterGuardConnection
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.HatGuardAdvanced

namespace SelectionLeinster

open LeinsterSelector LeinsterGuard LeinsterFinite LeinsterGamma
open scoped Matrix Classical

variable {n : ℕ}

abbrev PaperSubspace (n : ℕ) := Submodule F₂ (PaperParameter n)

def paperParameterOn (A : PaperSubspace n) (p : A) :
    LeinsterActual.Parameter (PaperZI n) (PaperVI n) := splitCoords.symm p.1

lemma paperParameterOn_head (A : PaperSubspace n) (p : A) :
    paperParameterOn A p (Sum.inl ()) = p.1.1.1 := rfl

lemma paperParameterOn_z (A : PaperSubspace n) (p : A) :
    LeinsterActual.zPart (paperParameterOn A p) = p.1.1 := rfl

set_option maxHeartbeats 1500000 in
theorem paperGuardFin_families (hn : 1000 ≤ n) (d d' : PaperDigits n) (η : Fin 2)
    (A : PaperSubspace n)
    (hr : familyRight (paperGuard n hn d η) A = familyRight (paperGuard n hn d' η) A)
    (hl : familyLeft (paperGuard n hn d η) A = familyLeft (paperGuard n hn d' η) A) :
    familyRight (paperGuardFin n hn d η) A = familyRight (paperGuardFin n hn d' η) A ∧
    familyLeft (paperGuardFin n hn d η) A = familyLeft (paperGuardFin n hn d' η) A := by
  exact ⟨resize_rightFamily_eq _ (fun p : A => p.1) (toFin_rightFamily_eq _ hr),
    resize_leftFamily_eq _ (fun p : A => p.1) (toFin_leftFamily_eq _ hl)⟩

set_option maxHeartbeats 1500000 in
theorem paperGuardFin_stableZero (hn : 1000 ≤ n) (d d' : PaperDigits n) (η : Fin 2)
    (A : PaperSubspace n) (hA : FirstCoordinateZero A) :
    familyRight (paperGuardFin n hn d η) A = familyRight (paperGuardFin n hn d' η) A ∧
    familyLeft (paperGuardFin n hn d η) A = familyLeft (paperGuardFin n hn d' η) A := by
  have hξ (p : A) : paperParameterOn A p (Sum.inl ()) = 0 :=
    (paperParameterOn_head A p).trans (hA p.1 p.2)
  apply paperGuardFin_families hn d d' η A
  · exact selectorGuard_zero_right_independent (paperCore n d η) (paperCore n d' η)
      (paperEmbedding n hn) (paperParameterOn A) hξ
  · exact selectorGuard_zero_left_independent (paperCore n d η) (paperCore n d' η)
      (paperEmbedding n hn) (paperParameterOn A) hξ

set_option maxHeartbeats 1500000 in
theorem paperGuardFin_stableTwo (hn : 1000 ≤ n) (d d' : PaperDigits n) (η : Fin 2)
    (A : PaperSubspace n) (hA : TwoLineCoordinates A) :
    familyRight (paperGuardFin n hn d η) A = familyRight (paperGuardFin n hn d' η) A ∧
    familyLeft (paperGuardFin n hn d η) A = familyLeft (paperGuardFin n hn d' η) A := by
  obtain ⟨z,z',v,w,hv,hw,hdiff⟩ := hA
  let p : A := ⟨((1,z),v),hv⟩
  let q : A := ⟨((1,z'),w),hw⟩
  have hp : paperParameterOn A p (Sum.inl ()) = 1 := rfl
  have hq : paperParameterOn A q (Sum.inl ()) = 1 := rfl
  have hz : LeinsterActual.zPart (paperParameterOn A p) ≠
      LeinsterActual.zPart (paperParameterOn A q) := by
    intro h
    exact hdiff (congrArg Prod.snd h)
  have hr (e : PaperDigits n) : familyRight (paperGuard n hn e η) A = ⊥ :=
    selectorGuard_mixed_right (paperCore n e η) (paperEmbedding n hn) (paperParameterOn A) p q hp hq hz
  have hl (e : PaperDigits n) : familyLeft (paperGuard n hn e η) A = ⊥ :=
    selectorGuard_mixed_left (paperCore n e η) (paperEmbedding n hn) (paperParameterOn A) p q hp hq hz
  exact paperGuardFin_families hn d d' η A ((hr d).trans (hr d').symm) ((hl d).trans (hl d').symm)

set_option maxHeartbeats 1500000 in
noncomputable def paperReadySelector (n : ℕ) (hn : 1000 ≤ n) :
    ReadySelector (paperK n) (paperB n) (paperI n) (paperT n) (blankCount n) (paperFinalW n) where
  matrix := paperGuardFin n hn
  injective := paperGuardFin_injective n hn
  sliceRight := paperGuardFin_right n hn
  sliceLeft := paperGuardFin_left n hn
  stableZero := paperGuardFin_stableZero hn
  stableTwo := paperGuardFin_stableTwo hn

end SelectionLeinster
