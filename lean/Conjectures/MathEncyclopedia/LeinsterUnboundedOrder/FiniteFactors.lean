import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.GammaInjection

open scoped Matrix

namespace LeinsterFinite

abbrev F := LeinsterGamma.F

 
noncomputable def toFin {Y κ : Type*} [AddCommGroup Y] [Module F Y] [Fintype κ]
    (L : Y →ₗ[F] Matrix κ κ F) :
    Y →ₗ[F] Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) F :=
  (Matrix.reindexLinearEquiv F F (Fintype.equivFin κ) (Fintype.equivFin κ)).toLinearMap.comp L

theorem toFin_injective {Y κ : Type*} [AddCommGroup Y] [Module F Y] [Fintype κ]
    (L : Y →ₗ[F] Matrix κ κ F) (hL : Function.Injective L) :
    Function.Injective (toFin L) :=
  (Matrix.reindexLinearEquiv F F (Fintype.equivFin κ) (Fintype.equivFin κ)).injective.comp hL

@[simp] theorem toFin_apply {Y κ : Type*} [AddCommGroup Y] [Module F Y] [Fintype κ]
    (L : Y →ₗ[F] Matrix κ κ F) (y : Y) :
    toFin L y = Matrix.reindex (Fintype.equivFin κ) (Fintype.equivFin κ) (L y) := rfl

theorem reindex_left_finrank {P κ σ : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    (D : P → Matrix κ κ F) (e : κ ≃ σ) :
    Module.finrank F (LeinsterGamma.rightFamily (fun p => (Matrix.reindex e e (D p))ᵀ)) =
      Module.finrank F (LeinsterGamma.rightFamily (fun p => (D p)ᵀ)) := by
  have heq : (fun p => (Matrix.reindex e e (D p))ᵀ) =
      (fun p => Matrix.reindex e e (D p)ᵀ) := by
    funext p
    ext i j
    rfl
  have hK := congrArg LeinsterGamma.rightFamily heq
  exact (congrArg (fun U : Submodule F (σ → F) => Module.finrank F U) hK).trans
    (LeinsterGamma.reindex_right_finrank (fun p => (D p)ᵀ) e)

 
theorem toFin_right_finrank {P Y κ : Type*} [AddCommGroup Y] [Module F Y]
    [Fintype κ] [DecidableEq κ] (L : Y →ₗ[F] Matrix κ κ F) (u : P → Y) :
    Module.finrank F (LeinsterGamma.rightFamily (fun p => toFin L (u p))) =
      Module.finrank F (LeinsterGamma.rightFamily (fun p => L (u p))) :=
  LeinsterGamma.reindex_right_finrank (fun p => L (u p)) (Fintype.equivFin κ)

 
theorem toFin_left_finrank {P Y κ : Type*} [AddCommGroup Y] [Module F Y]
    [Fintype κ] [DecidableEq κ] (L : Y →ₗ[F] Matrix κ κ F) (u : P → Y) :
    Module.finrank F (LeinsterGamma.rightFamily (fun p => (toFin L (u p))ᵀ)) =
      Module.finrank F (LeinsterGamma.rightFamily (fun p => (L (u p))ᵀ)) :=
  reindex_left_finrank (fun p => L (u p)) (Fintype.equivFin κ)


end LeinsterFinite
