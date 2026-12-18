import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.ActualFactors
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.FiniteFactors
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterSliceKernels
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterSwitchForms
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.SelectorParity
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterValidInputs

namespace SelectionLeinster

open LeinsterSelector BigOperators Polynomial LeinsterLattice
open scoped Matrix Classical

set_option maxHeartbeats 650000 in
abbrev CoordinatesZ (k b I T U : ℕ) := Coord k b I T U
set_option maxHeartbeats 650000 in
abbrev CoordinatesV (k b : ℕ) := Fin k × Fin b
set_option maxHeartbeats 650000 in
abbrev FamilyParameters (k b I T U : ℕ) :=
  ((ZMod 2 × Input k b I T U) × Blocks k b)
set_option maxHeartbeats 650000 in
abbrev FamilyIndices (k b I T U : ℕ) :=
  Unit ⊕ (CoordinatesZ k b I T U ⊕ CoordinatesV k b)

set_option maxHeartbeats 650000 in
structure ReadySelector (k b I T U W : ℕ) where
  matrix : Digits k b I T → Fin 2 →
      FamilyParameters k b I T U →ₗ[ZMod 2] Matrix (Fin W) (Fin W) (ZMod 2)
  injective (e : Digits k b I T) (η : Fin 2) : Function.Injective (matrix e η)
  sliceRight (e : Digits k b I T) (η : Fin 2) (z : Input k b I T U)
      (L : NonemptyAffineSubspaces (V := Blocks k b)) :
    Module.finrank (ZMod 2) (familyRight (matrix e η) (affineLineSubspace z L)) =
      if tau e ((ZMod.finEquiv 2) η) z = 1 then 1 else 0
  sliceLeft (e : Digits k b I T) (η : Fin 2) (z : Input k b I T U)
      (L : NonemptyAffineSubspaces (V := Blocks k b)) :
    Module.finrank (ZMod 2) (familyLeft (matrix e η) (affineLineSubspace z L)) =
      if tau e ((ZMod.finEquiv 2) η) z = 1 then 1 else 0
  stableZero (e e' : Digits k b I T) (η : Fin 2)
      (A : CoordinateSubspace (Z := Input k b I T U) (V := Blocks k b))
      (hA : FirstCoordinateZero A) :
    familyRight (matrix e η) A = familyRight (matrix e' η) A ∧
    familyLeft (matrix e η) A = familyLeft (matrix e' η) A
  stableTwo (e e' : Digits k b I T) (η : Fin 2)
      (A : CoordinateSubspace (Z := Input k b I T U) (V := Blocks k b))
      (hA : TwoLineCoordinates A) :
    familyRight (matrix e η) A = familyRight (matrix e' η) A ∧
    familyLeft (matrix e η) A = familyLeft (matrix e' η) A

set_option maxHeartbeats 650000 in
abbrev FactorIndex (k I : ℕ) := Unit ⊕ (Fin I ⊕ (Fin 2 × (Fin k ⊕ Unit)))

set_option maxHeartbeats 650000 in
def abstractDegrees {k I : ℕ} (d₀ b d : ℕ) : FactorIndex k I → ℕ
  | .inl _ => d₀
  | .inr (.inl _) => b
  | .inr (.inr (η,_)) => d+(η:ℕ)

variable {k b I T U g W : ℕ}
set_option maxHeartbeats 650000 in
abbrev CoordinateEmbedding (k b I T U g : ℕ) :=
  (CoordinatesZ k b I T U ⊕ CoordinatesV k b) ↪ (Fin g × Fin g)

set_option maxHeartbeats 650000 in
def abstractSizes (b g W : ℕ) {k I : ℕ} : FactorIndex k I → ℕ
  | .inl _ => Fintype.card (Fin g ⊕ Fin g)
  | .inr (.inl _) => Fintype.card (Fin 1 ⊕ (Fin g ⊕ Fin g))
  | .inr (.inr (_, .inl _)) =>
      Fintype.card (LeinsterCoordinates.Vertex (2*b) ⊕ (Fin g ⊕ Fin g))
  | .inr (.inr (_, .inr _)) => W

set_option maxHeartbeats 650000 in
noncomputable def gammaMatrix (e : CoordinateEmbedding k b I T U g) :=
  (LeinsterFinite.toFin (LeinsterActual.gammaFactor e)).comp splitCoords.symm.toLinearMap

set_option maxHeartbeats 650000 in
noncomputable def scalarMatrix (e : CoordinateEmbedding k b I T U g) (s : Fin I) :=
  (LeinsterFinite.toFin (LeinsterActual.scalarFactor e (scalarForm s))).comp
    splitCoords.symm.toLinearMap

set_option maxHeartbeats 650000 in
noncomputable def blockMatrix (e : CoordinateEmbedding k b I T U g) (η : Fin 2) (a : Fin k) :=
  (LeinsterFinite.toFin (LeinsterActual.coordinateFactor e
    (gammaForm (k := k) (b := b) (I := I) (T := T) (U := U) η)
    (zForm (lamCoord a)) (blockFormsLeft a) blockFormsRight
    (blockSelectorCoordinate (b := b) a))).comp splitCoords.symm.toLinearMap

set_option maxHeartbeats 650000 in
noncomputable def actualFamily (e : CoordinateEmbedding k b I T U g)
    (sel : ReadySelector k b I T U W) (digits : Digits k b I T) :
    ∀ s : FactorIndex k I, FamilyParameters k b I T U →ₗ[ZMod 2]
       Matrix (Fin (abstractSizes b g W s)) (Fin (abstractSizes b g W s)) (ZMod 2)
  | .inl _ => gammaMatrix e
  | .inr (.inl i) => scalarMatrix e i
  | .inr (.inr (η,.inl a)) => blockMatrix e η a
  | .inr (.inr (η,.inr _)) => sel.matrix digits η

set_option maxHeartbeats 650000 in
theorem actualFamily_injective (e : CoordinateEmbedding k b I T U g) (hg : 0 < g)
    (sel : ReadySelector k b I T U W) (digits : Digits k b I T)
    (s : FactorIndex k I) : Function.Injective (actualFamily e sel digits s) := by
  rcases s with ⟨⟩ | s
  · exact (LeinsterFinite.toFin_injective _ (LeinsterActual.gammaFactor_injective hg e)).comp
      splitCoords.symm.injective
  rcases s with s | ⟨η,a | a⟩
  · exact (LeinsterFinite.toFin_injective _ (LeinsterActual.scalarFactor_injective hg e _)).comp
      splitCoords.symm.injective
  · exact (LeinsterFinite.toFin_injective _
      (LeinsterActual.coordinateFactor_injective hg e _ _ _ _ _)).comp splitCoords.symm.injective
  · exact sel.injective digits η

set_option maxHeartbeats 650000 in
private lemma split_slice_eq (z : Input k b I T U)
    (L : NonemptyAffineSubspaces (V := Blocks k b)) (f : SliceIndex L) :
    splitCoords.symm (slicePoint z f) = LeinsterActual.point z f.1 := by
  funext c
  rcases c with ⟨⟩ | zc | fc <;> rfl

set_option maxHeartbeats 650000 in
theorem familyRight_ofFin_affine (D : ((Unit ⊕ (CoordinatesZ k b I T U ⊕
    CoordinatesV k b)) → ZMod 2) →ₗ[ZMod 2] Matrix (Fin g) (Fin g) (ZMod 2))
    (z : Input k b I T U) (L : NonemptyAffineSubspaces (V := Blocks k b)) :
    familyRight (D.comp splitCoords.symm.toLinearMap) (affineLineSubspace z L) =
      LeinsterGamma.rightFamily (fun f : SliceIndex L => D (LeinsterActual.point z f.1)) := by
  rw [familyRight_affineLine_eq_slice]
  congr 1
  funext f
  exact congrArg D (split_slice_eq z L f)

set_option maxHeartbeats 650000 in
theorem familyLeft_ofFin_affine (D : ((Unit ⊕ (CoordinatesZ k b I T U ⊕
    CoordinatesV k b)) → ZMod 2) →ₗ[ZMod 2] Matrix (Fin g) (Fin g) (ZMod 2))
    (z : Input k b I T U) (L : NonemptyAffineSubspaces (V := Blocks k b)) :
    familyLeft (D.comp splitCoords.symm.toLinearMap) (affineLineSubspace z L) =
      LeinsterGamma.rightFamily (fun f : SliceIndex L => (D (LeinsterActual.point z f.1))ᵀ) := by
  rw [familyLeft_affineLine_eq_slice]
  congr 1
  funext f
  exact congrArg (fun y => (D y)ᵀ) (split_slice_eq z L f)

set_option maxHeartbeats 650000 in
theorem gammaMatrix_ranks (e : CoordinateEmbedding k b I T U g)
    (z : Input k b I T U) (L : NonemptyAffineSubspaces (V := Blocks k b)) :
    Module.finrank (ZMod 2) (familyRight (gammaMatrix e) (affineLineSubspace z L)) = 0 ∧
    Module.finrank (ZMod 2) (familyLeft (gammaMatrix e) (affineLineSubspace z L)) = 0 := by
  obtain ⟨p,hp⟩ := L.2
  letI : Nonempty (SliceIndex L) := ⟨⟨p,hp⟩⟩
  constructor
  · rw [gammaMatrix,familyRight_ofFin_affine,LeinsterFinite.toFin_right_finrank]
    exact LeinsterActual.gammaFactor_right_finrank e z Subtype.val
  · rw [gammaMatrix,familyLeft_ofFin_affine,LeinsterFinite.toFin_left_finrank]
    exact LeinsterActual.gammaFactor_left_finrank e z Subtype.val

set_option maxHeartbeats 650000 in
theorem scalarMatrix_ranks (e : CoordinateEmbedding k b I T U g) (s : Fin I)
    (z : Input k b I T U) (L : NonemptyAffineSubspaces (V := Blocks k b)) :
    Module.finrank (ZMod 2) (familyRight (scalarMatrix e s) (affineLineSubspace z L)) =
      (if scalarForm s (1,z)=0 then 1 else 0) ∧
    Module.finrank (ZMod 2) (familyLeft (scalarMatrix e s) (affineLineSubspace z L)) =
      (if scalarForm s (1,z)=0 then 1 else 0) := by
  obtain ⟨p,hp⟩ := L.2
  letI : Nonempty (SliceIndex L) := ⟨⟨p,hp⟩⟩
  constructor
  · rw [scalarMatrix,familyRight_ofFin_affine,LeinsterFinite.toFin_right_finrank]
    exact LeinsterActual.scalarFactor_right_finrank e (scalarForm s) z Subtype.val
  · rw [scalarMatrix,familyLeft_ofFin_affine,LeinsterFinite.toFin_left_finrank]
    exact LeinsterActual.scalarFactor_left_finrank e (scalarForm s) z Subtype.val

set_option maxHeartbeats 650000 in
def BlockMatrixCondition (η : Fin 2) (a : Fin k) (z : Input k b I T U)
    (L : NonemptyAffineSubspaces (V := Blocks k b)) : Prop :=
  LeinsterActual.CoordinateConditions (gammaForm η) (zForm (lamCoord a))
    (blockFormsLeft a) blockFormsRight (blockSelectorCoordinate a) z
    (fun f : SliceIndex L => f.1)

set_option maxHeartbeats 650000 in
theorem blockMatrix_ranks (e : CoordinateEmbedding k b I T U g) (η : Fin 2) (a : Fin k)
    (z : Input k b I T U) (L : NonemptyAffineSubspaces (V := Blocks k b)) :
    Module.finrank (ZMod 2) (familyRight (blockMatrix e η a) (affineLineSubspace z L)) =
      (if BlockMatrixCondition η a z L then 1 else 0) ∧
    Module.finrank (ZMod 2) (familyLeft (blockMatrix e η a) (affineLineSubspace z L)) =
      (if BlockMatrixCondition η a z L then 1 else 0) := by
  obtain ⟨p,hp⟩ := L.2
  letI : Nonempty (SliceIndex L) := ⟨⟨p,hp⟩⟩
  constructor
  · rw [blockMatrix,familyRight_ofFin_affine,LeinsterFinite.toFin_right_finrank]
    exact LeinsterActual.coordinateFactor_right_finrank e _ _ _ _ _ z Subtype.val
  · rw [blockMatrix,familyLeft_ofFin_affine,LeinsterFinite.toFin_left_finrank]
    exact LeinsterActual.coordinateFactor_left_finrank e _ _ _ _ _ z Subtype.val

end SelectionLeinster
