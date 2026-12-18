import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterActualFamily
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.SelectorMatrixFixed

namespace SelectionLeinster

open scoped Matrix
open LeinsterGamma LeinsterFinite

variable {Y κ P : Type*} [AddCommGroup Y] [Module F₂ Y] [Fintype κ] [DecidableEq κ]

theorem toFin_rightFamily_eq {D D' : Y →ₗ[F₂] Matrix κ κ F₂}
    (x : P → Y) (h : rightFamily (fun p => D (x p)) = rightFamily (fun p => D' (x p))) :
    rightFamily (fun p => toFin D (x p)) = rightFamily (fun p => toFin D' (x p)) := by
  ext v
  change v ∈ rightFamily (fun p => Matrix.reindex (Fintype.equivFin κ)
    (Fintype.equivFin κ) (D (x p))) ↔
    v ∈ rightFamily (fun p => Matrix.reindex (Fintype.equivFin κ)
    (Fintype.equivFin κ) (D' (x p)))
  rw [reindex_mem_rightFamily,reindex_mem_rightFamily,h]

theorem toFin_leftFamily_eq {D D' : Y →ₗ[F₂] Matrix κ κ F₂}
    (x : P → Y) (h : rightFamily (fun p => (D (x p))ᵀ) = rightFamily (fun p => (D' (x p))ᵀ)) :
    rightFamily (fun p => (toFin D (x p))ᵀ) = rightFamily (fun p => (toFin D' (x p))ᵀ) := by
  have he (D : Y →ₗ[F₂] Matrix κ κ F₂) :
      (fun p => (toFin D (x p))ᵀ) =
        fun p => Matrix.reindex (Fintype.equivFin κ) (Fintype.equivFin κ) (D (x p))ᵀ := by
    funext p
    ext i j
    rfl
  rw [he,he]
  ext v
  rw [reindex_mem_rightFamily,reindex_mem_rightFamily,h]

theorem resize_rightFamily_finrank {N M : ℕ} (h : N=M)
    (D : Y →ₗ[F₂] Matrix (Fin N) (Fin N) F₂) (x : P → Y) :
    Module.finrank F₂ (rightFamily (fun p => LeinsterSelector.resizeLinear h D (x p))) =
      Module.finrank F₂ (rightFamily (fun p => D (x p))) := by
  subst M
  rfl

theorem resize_leftFamily_finrank {N M : ℕ} (h : N=M)
    (D : Y →ₗ[F₂] Matrix (Fin N) (Fin N) F₂) (x : P → Y) :
    Module.finrank F₂ (rightFamily (fun p => (LeinsterSelector.resizeLinear h D (x p))ᵀ)) =
      Module.finrank F₂ (rightFamily (fun p => (D (x p))ᵀ)) := by
  subst M
  rfl

theorem resize_rightFamily_eq {N M : ℕ} (hne : N=M)
    {D D' : Y →ₗ[F₂] Matrix (Fin N) (Fin N) F₂}
    (x : P → Y) (h : rightFamily (fun p => D (x p)) = rightFamily (fun p => D' (x p))) :
    rightFamily (fun p => LeinsterSelector.resizeLinear hne D (x p)) =
      rightFamily (fun p => LeinsterSelector.resizeLinear hne D' (x p)) := by
  subst M
  exact h

theorem resize_leftFamily_eq {N M : ℕ} (hne : N=M)
    {D D' : Y →ₗ[F₂] Matrix (Fin N) (Fin N) F₂}
    (x : P → Y) (h : rightFamily (fun p => (D (x p))ᵀ) = rightFamily (fun p => (D' (x p))ᵀ)) :
    rightFamily (fun p => (LeinsterSelector.resizeLinear hne D (x p))ᵀ) =
      rightFamily (fun p => (LeinsterSelector.resizeLinear hne D' (x p))ᵀ) := by
  subst M
  exact h

theorem resize_injective {N M : ℕ} (hne : N=M)
    {D : Y →ₗ[F₂] Matrix (Fin N) (Fin N) F₂}
    (h : Function.Injective D) : Function.Injective (LeinsterSelector.resizeLinear hne D) := by
  subst M
  exact h

lemma zmod_two_val_eq_indicator (x : ZMod 2) :
    x.val = if x=1 then 1 else 0 := by
  fin_cases x <;> decide

end SelectionLeinster
