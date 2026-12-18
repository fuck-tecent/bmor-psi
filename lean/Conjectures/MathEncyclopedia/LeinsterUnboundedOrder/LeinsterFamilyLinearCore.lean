import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterDualCoordinates
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterAffineReindex
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.GammaInjection
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterMultipliers

namespace SelectionLeinster

open BigOperators Polynomial LeinsterLattice
open scoped Matrix

set_option maxHeartbeats 1200000 in
abbrev F₂ := ZMod 2

variable {γ Y : Type*} [Fintype γ] [DecidableEq γ]
  [AddCommGroup Y] [Module F₂ Y] (coord : (γ → F₂) ≃ₗ[F₂] Y)

set_option maxHeartbeats 1200000 in
def coordinateMatrix {κ : Type*} (D : Y →ₗ[F₂] Matrix κ κ F₂) (e : γ) :
    Matrix κ κ F₂ := D (coord (Pi.single e 1))

set_option maxHeartbeats 1200000 in
lemma coordinateMatrix_combination {κ : Type*}
    (D : Y →ₗ[F₂] Matrix κ κ F₂) (x : γ → F₂) :
    matrixCombination (coordinateMatrix coord D) x = D (coord x) :=
  LeinsterGamma.linearMap_eq_matrixCombination (D.comp coord.toLinearMap) x

set_option maxHeartbeats 1200000 in
noncomputable def parameterSubspace : Submodule F₂ (γ → F₂) ≃ Submodule F₂ Y :=
  dualSubspaceCoordinates.trans (Submodule.orderIsoMapComap coord).toEquiv

set_option maxHeartbeats 1200000 in
@[simp] lemma parameterSubspace_top : parameterSubspace coord ⊤ = ⊥ := by
  change (dualSubspaceCoordinates (⊤ : Submodule F₂ (γ → F₂))).map coord.toLinearMap=⊥
  rw [dualSubspaceCoordinates_top, Submodule.map_bot]

set_option maxHeartbeats 1200000 in
lemma finrank_parameterSubspace (Z : Submodule F₂ (γ → F₂)) :
    Module.finrank F₂ (parameterSubspace coord Z) = Module.finrank F₂ Z.dualAnnihilator :=
  ((Submodule.equivMapOfInjective coord.toLinearMap coord.injective _).finrank_eq.symm).trans
    (finrank_dualSubspaceCoordinates Z)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

set_option maxHeartbeats 1200000 in
def familyRight (D : Y →ₗ[F₂] Matrix κ κ F₂) (A : Submodule F₂ Y) :=
  LeinsterGamma.rightFamily (fun a : A => D a.1)

set_option maxHeartbeats 1200000 in
def familyLeft (D : Y →ₗ[F₂] Matrix κ κ F₂) (A : Submodule F₂ Y) :=
  LeinsterGamma.rightFamily (fun a : A => (D a.1)ᵀ)

set_option maxHeartbeats 1200000 in
theorem familyRight_eq_commonRightKernel (D : Y →ₗ[F₂] Matrix κ κ F₂)
    (Z : Submodule F₂ (γ → F₂)) :
    commonRightKernel (coordinateMatrix coord D) Z = familyRight D (parameterSubspace coord Z) := by
  ext x
  rw [commonRightKernel_coordinate_mem]
  simp only [familyRight,LeinsterGamma.rightFamily,Submodule.mem_iInf,
    LinearMap.mem_ker,Matrix.coe_mulVecLin,coordinateMatrix_combination]
  constructor
  · intro h a
    obtain ⟨y,hy,he⟩ : ∃ y ∈ dualSubspaceCoordinates Z, coord y = a.1 := a.2
    rw [← he]
    exact h y hy
  · intro h y hy
    exact h ⟨coord y,⟨y,hy,rfl⟩⟩

set_option maxHeartbeats 1200000 in
theorem familyLeft_eq_commonLeftKernel (D : Y →ₗ[F₂] Matrix κ κ F₂)
    (Z : Submodule F₂ (γ → F₂)) :
    commonLeftKernel (coordinateMatrix coord D) Z = familyLeft D (parameterSubspace coord Z) := by
  ext x
  rw [commonLeftKernel_coordinate_mem]
  simp only [familyLeft,LeinsterGamma.rightFamily,Submodule.mem_iInf,
    LinearMap.mem_ker,Matrix.coe_mulVecLin,coordinateMatrix_combination]
  constructor
  · intro h a
    obtain ⟨y,hy,he⟩ : ∃ y ∈ dualSubspaceCoordinates Z, coord y = a.1 := a.2
    rw [← he]
    exact h y hy
  · intro h y hy
    exact h ⟨coord y,⟨y,hy,rfl⟩⟩

variable {S : Type*} [Fintype S] [DecidableEq S]
  (d l : S → ℕ) (D : ∀ s, Y →ₗ[F₂] Matrix (Fin (l s)) (Fin (l s)) F₂)

set_option maxHeartbeats 1200000 in
noncomputable def linearWeight (A : Submodule F₂ Y) : ℚ :=
  ∏ s, (phi (Module.finrank F₂ (familyRight (D s) A)) (2^(d s)) : ℚ) *
    (phi (Module.finrank F₂ (familyLeft (D s) A)) (2^(d s)) : ℚ)

set_option maxHeartbeats 1200000 in
lemma weight_for_common_bit (d r : ℕ) (hd : 1 ≤ d) {P : Prop} [Decidable P]
    (hr : r = if P then 1 else 0) :
    (phi r (2^d) : ℚ) * (phi r (2^d) : ℚ) =
      1 + (termMultiplier d : ℚ) * (if P then 1 else 0) := by
  by_cases h : P
  · have h' := termMultiplier_weight_eq d hd
    rw [hr,if_pos h,if_pos h,phi_one,mul_one]
    exact_mod_cast (pow_two (1+2^d)).symm.trans h'
  · simp [hr,h]


end SelectionLeinster
