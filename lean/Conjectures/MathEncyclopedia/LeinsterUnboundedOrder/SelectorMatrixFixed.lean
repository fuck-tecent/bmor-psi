import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.SelectorDAG

namespace LeinsterSelector
open scoped Matrix
variable {V : Type*} [AddCommGroup V] [Module F₂ V] {N M : ℕ}

noncomputable def resizeLinear (h : N=M)
    (D : V →ₗ[F₂] Matrix (Fin N) (Fin N) F₂) :
    V →ₗ[F₂] Matrix (Fin M) (Fin M) F₂ := by
  subst M
  exact D

theorem resizeLinear_right_finrank (h : N=M)
    (D : V →ₗ[F₂] Matrix (Fin N) (Fin N) F₂) (x : V) :
    Module.finrank F₂ (LinearMap.ker (Matrix.mulVecLin (resizeLinear h D x)))=
      Module.finrank F₂ (LinearMap.ker (Matrix.mulVecLin (D x))) := by
  subst M
  rfl

theorem resizeLinear_left_finrank (h : N=M)
    (D : V →ₗ[F₂] Matrix (Fin N) (Fin N) F₂) (x : V) :
    Module.finrank F₂ (LinearMap.ker (Matrix.mulVecLin (resizeLinear h D x)ᵀ))=
      Module.finrank F₂ (LinearMap.ker (Matrix.mulVecLin (D x)ᵀ)) := by
  subst M
  rfl

variable {k b I T U : ℕ}

noncomputable def selectorMatrixUniform (e : Digits k b I T) (η : F₂) :
    (F₂ × Input k b I T U) →ₗ[F₂]
      Matrix (Fin (nodeBudget k b I T U)) (Fin (nodeBudget k b I T U)) F₂ :=
  resizeLinear (selectorBundle_size e η) (selectorMatrix e η)

theorem selectorMatrixUniform_right_finrank (e : Digits k b I T) (η : F₂) (z : Input k b I T U) :
    Module.finrank F₂ (LinearMap.ker (Matrix.mulVecLin (selectorMatrixUniform e η (1,z))))=
      (tau e η z).val := by
  rw [selectorMatrixUniform,resizeLinear_right_finrank]
  exact selectorMatrix_right_finrank e η z

theorem selectorMatrixUniform_left_finrank (e : Digits k b I T) (η : F₂) (z : Input k b I T U) :
    Module.finrank F₂ (LinearMap.ker (Matrix.mulVecLin (selectorMatrixUniform e η (1,z))ᵀ))=
      (tau e η z).val := by
  rw [selectorMatrixUniform,resizeLinear_left_finrank]
  exact selectorMatrix_left_finrank e η z

noncomputable def selectorMatrixFin (e : Digits k b I T) (η : Fin 2) :
    (F₂ × Input k b I T U) →ₗ[F₂]
      Matrix (Fin (nodeBudget k b I T U)) (Fin (nodeBudget k b I T U)) F₂ :=
  selectorMatrixUniform e (η.val:F₂)

theorem selectorMatrixFin_right_finrank (e : Digits k b I T) (η : Fin 2) (z : Input k b I T U) :
    Module.finrank F₂ (LinearMap.ker (Matrix.mulVecLin (selectorMatrixFin e η (1,z))))=
      (tau e (η.val:F₂) z).val := selectorMatrixUniform_right_finrank e _ z

theorem selectorMatrixFin_left_finrank (e : Digits k b I T) (η : Fin 2) (z : Input k b I T U) :
    Module.finrank F₂ (LinearMap.ker (Matrix.mulVecLin (selectorMatrixFin e η (1,z))ᵀ))=
      (tau e (η.val:F₂) z).val := selectorMatrixUniform_left_finrank e _ z

end LeinsterSelector
