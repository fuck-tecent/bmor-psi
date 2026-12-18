import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterCountFormula

namespace SelectionLeinster

open BigOperators Polynomial LeinsterLattice

variable {γ κ : Type*} [Fintype γ] [DecidableEq γ]

noncomputable def dualCoords :
    Module.Dual (ZMod 2) (γ → ZMod 2) ≃ₗ[ZMod 2] (γ → ZMod 2) :=
  (Pi.basisFun (ZMod 2) γ).dualBasis.equivFun

@[simp] theorem dualCoords_apply
    (f : Module.Dual (ZMod 2) (γ → ZMod 2)) (i : γ) : dualCoords f i = f (Pi.single i 1) := by
  simp [dualCoords, Pi.basisFun_apply]

theorem dualCoords_as_function (f : Module.Dual (ZMod 2) (γ → ZMod 2)) :
    dualCoords f = fun i => f (Pi.single i 1) := by
  funext i
  exact dualCoords_apply f i

noncomputable def dualSubspaceCoordinates :
    Submodule (ZMod 2) (γ → ZMod 2) ≃ Submodule (ZMod 2) (γ → ZMod 2) :=
  (Equiv.mk Submodule.dualAnnihilator Submodule.dualCoannihilator
    (fun _ => Subspace.dualAnnihilator_dualCoannihilator_eq)
    (fun _ => Subspace.dualCoannihilator_dualAnnihilator_eq)).trans
      (Submodule.orderIsoMapComap (dualCoords (γ := γ))).toEquiv

@[simp] theorem dualSubspaceCoordinates_apply (Z : Submodule (ZMod 2) (γ → ZMod 2)) :
    dualSubspaceCoordinates Z = Z.dualAnnihilator.map (dualCoords (γ := γ)).toLinearMap := rfl

@[simp] theorem dualSubspaceCoordinates_top :
    dualSubspaceCoordinates (⊤ : Submodule (ZMod 2) (γ → ZMod 2)) = ⊥ := by simp

theorem finrank_dualSubspaceCoordinates (Z : Submodule (ZMod 2) (γ → ZMod 2)) :
    Module.finrank (ZMod 2) (dualSubspaceCoordinates Z) =
      Module.finrank (ZMod 2) Z.dualAnnihilator :=
    (Submodule.equivMapOfInjective (dualCoords (γ := γ)).toLinearMap
      (dualCoords (γ := γ)).injective Z.dualAnnihilator).finrank_eq.symm

variable [Fintype κ] (M : γ → Matrix κ κ (ZMod 2))

theorem commonRightKernel_coordinate_mem (Z : Submodule (ZMod 2) (γ → ZMod 2))
    (v : κ → ZMod 2) :
    v ∈ commonRightKernel M Z ↔
      ∀ y ∈ dualSubspaceCoordinates Z, (matrixCombination M y).mulVec v = 0 := by
  refine ⟨?_,?_⟩
  · rintro h y ⟨f,hf,rfl⟩
    funext a
    have he := h f hf a
    rw [functionalMatrix_eq_combination] at he
    simpa [Matrix.mulVec,dotProduct,dualCoords_as_function] using he
  · intro h f hf a
    have he := congrFun (h (dualCoords f) ⟨f,hf,rfl⟩) a
    rw [functionalMatrix_eq_combination]
    simpa [Matrix.mulVec,dotProduct,dualCoords_as_function] using he

theorem commonLeftKernel_coordinate_mem (Z : Submodule (ZMod 2) (γ → ZMod 2))
    (v : κ → ZMod 2) :
    v ∈ commonLeftKernel M Z ↔
      ∀ y ∈ dualSubspaceCoordinates Z, (Matrix.transpose (matrixCombination M y)).mulVec v = 0 := by
  refine ⟨?_,?_⟩
  · rintro h y ⟨f,hf,rfl⟩
    funext a
    have he := h f hf a
    rw [functionalMatrix_eq_combination] at he
    simpa [Matrix.mulVec,dotProduct,dualCoords_as_function] using he
  · intro h f hf a
    have he := congrFun (h (dualCoords f) ⟨f,hf,rfl⟩) a
    rw [functionalMatrix_eq_combination]
    simpa [Matrix.mulVec,dotProduct,dualCoords_as_function] using he

end SelectionLeinster
