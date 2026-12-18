import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterActualFamily
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterRealizationAggregation

namespace SelectionLeinster

open LeinsterSelector BigOperators Polynomial LeinsterLattice
open scoped Matrix Classical

variable {k b I T U g W : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def weightAt (d : ℕ) {κ Y : Type*} [Fintype κ] [DecidableEq κ]
    [AddCommGroup Y] [Module (ZMod 2) Y]
    (D : Y →ₗ[ZMod 2] Matrix κ κ (ZMod 2)) (A : Submodule (ZMod 2) Y) : ℚ :=
  (phi (Module.finrank (ZMod 2) (familyRight D A)) (2^d) : ℚ) *
    (phi (Module.finrank (ZMod 2) (familyLeft D A)) (2^d) : ℚ)

set_option maxHeartbeats 850000 in
theorem weightAt_bit (d : ℕ) {κ Y : Type*} [Fintype κ] [DecidableEq κ]
    [AddCommGroup Y] [Module (ZMod 2) Y]
    (D : Y →ₗ[ZMod 2] Matrix κ κ (ZMod 2)) (A : Submodule (ZMod 2) Y) (P : Prop) [Decidable P]
    (hR : Module.finrank (ZMod 2) (familyRight D A) = if P then 1 else 0)
    (hL : Module.finrank (ZMod 2) (familyLeft D A) = if P then 1 else 0) :
    weightAt d D A = if P then ((1+2^d:ℕ)^2 : ℚ) else 1 := by
  by_cases h : P
  · simp [weightAt,hR,hL,h,phi_one,pow_two]
  · simp [weightAt,hR,hL,h]

set_option maxHeartbeats 850000 in
noncomputable def fullWeight (d₀ d : ℕ) (e : CoordinateEmbedding k b I T U g)
    (sel : ReadySelector k b I T U W) (digits : Digits k b I T)
    (A : CoordinateSubspace (Z := Input k b I T U) (V := Blocks k b)) : ℚ :=
  linearWeight (abstractDegrees (k := k) (I := I) d₀ b d) (abstractSizes b g W)
    (actualFamily e sel digits) A

set_option maxHeartbeats 850000 in
theorem fullWeight_product (d₀ d : ℕ) (e : CoordinateEmbedding k b I T U g)
    (sel : ReadySelector k b I T U W) (digits : Digits k b I T)
    (A : CoordinateSubspace (Z := Input k b I T U) (V := Blocks k b)) :
    fullWeight d₀ d e sel digits A =
      weightAt d₀ (gammaMatrix e) A * ((∏ s : Fin I, weightAt b (scalarMatrix e s) A) *
        ∏ η : Fin 2, ((∏ a : Fin k, weightAt (d+(η:ℕ)) (blockMatrix e η a) A) *
          weightAt (d+(η:ℕ)) (sel.matrix digits η) A)) := by
  change (∏ s : FactorIndex k I, weightAt (abstractDegrees d₀ b d s)
    (actualFamily e sel digits s) A) = _
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp_rw [Fintype.prod_sum_type]
  simp [abstractDegrees,actualFamily] <;> rfl

set_option maxHeartbeats 850000 in
lemma digitWeight_congr (e : CoordinateEmbedding k b I T U g)
    (sel : ReadySelector k b I T U W) (digits digits' : Digits k b I T)
    (d₀ d : ℕ) (A : CoordinateSubspace (Z := Input k b I T U) (V := Blocks k b))
    (h : ∀ η : Fin 2, weightAt (d+(η:ℕ)) (sel.matrix digits η) A =
      weightAt (d+(η:ℕ)) (sel.matrix digits' η) A) :
    fullWeight d₀ d e sel digits A = fullWeight d₀ d e sel digits' A := by
  rw [fullWeight_product,fullWeight_product]
  congr 2
  apply Finset.prod_congr rfl
  intro η _
  rw [h η]

set_option maxHeartbeats 850000 in
lemma digitWeight_stable_zero (e : CoordinateEmbedding k b I T U g)
    (sel : ReadySelector k b I T U W) (digits digits' : Digits k b I T)
    (d₀ d : ℕ) (A : CoordinateSubspace (Z := Input k b I T U) (V := Blocks k b))
    (hA : FirstCoordinateZero A) :
    fullWeight d₀ d e sel digits A = fullWeight d₀ d e sel digits' A := by
  apply digitWeight_congr
  intro η
  obtain ⟨hr,hl⟩ := sel.stableZero digits digits' η A hA
  unfold weightAt
  rw [hr,hl]

set_option maxHeartbeats 850000 in
lemma digitWeight_stable_two (e : CoordinateEmbedding k b I T U g)
    (sel : ReadySelector k b I T U W) (digits digits' : Digits k b I T)
    (d₀ d : ℕ) (A : CoordinateSubspace (Z := Input k b I T U) (V := Blocks k b))
    (hA : TwoLineCoordinates A) :
    fullWeight d₀ d e sel digits A = fullWeight d₀ d e sel digits' A := by
  apply digitWeight_congr
  intro η
  obtain ⟨hr,hl⟩ := sel.stableTwo digits digits' η A hA
  unfold weightAt
  rw [hr,hl]

set_option maxHeartbeats 850000 in
lemma digitWeight_stable_invalid (e : CoordinateEmbedding k b I T U g)
    (sel : ReadySelector k b I T U W) (digits digits' : Digits k b I T)
    (d₀ d : ℕ) (z : Input k b I T U) (L : NonemptyAffineSubspaces (V := Blocks k b))
    (hz : ¬Valid z) :
    fullWeight d₀ d e sel digits (affineLineSubspace z L) =
      fullWeight d₀ d e sel digits' (affineLineSubspace z L) := by
  apply digitWeight_congr
  intro η
  unfold weightAt
  rw [sel.sliceRight digits η,sel.sliceLeft digits η,sel.sliceRight digits' η,sel.sliceLeft digits' η]
  rw [tau_zero_invalid digits _ z hz,tau_zero_invalid digits' _ z hz]

set_option maxHeartbeats 850000 in
def arrayDigits (R H : ℕ) (a : CoefficientArray (k*b)) : Digits k b I T :=
  fun η α δ i t =>
    if h : (α:ℕ)*b+(δ:ℕ) ≤ k*b then
      booleanValue (binaryDigit (positionDigit R (signedOffset H
        (a ((ZMod.finEquiv 2).symm η) ⟨k*b-((α:ℕ)*b+(δ:ℕ)),by omega⟩)) i) t)
    else 0

set_option maxHeartbeats 850000 in
def referenceDigits (R H : ℕ) : Digits k b I T :=
  fun _ _ _ i t => booleanValue (binaryDigit (positionDigit R H i) t)

set_option maxHeartbeats 850000 in
theorem eta_ofFin (η : Fin 2) : ((η:ℕ):ZMod 2) = (ZMod.finEquiv 2) η := by
  fin_cases η <;> decide

set_option maxHeartbeats 850000 in
theorem boolFieldEquiv_apply (b : Bool) : boolFieldEquiv b = booleanValue b := rfl

set_option maxHeartbeats 850000 in
theorem binaryValue_cast (v : ZMod 2) :
    (binaryValue v : ℚ) = if v=1 then 1 else 0 := by
  fin_cases v <;> decide

set_option maxHeartbeats 850000 in
theorem weight_selector (d : ℕ) (hd : 1 ≤ d) (sel : ReadySelector k b I T U W)
    (digits : Digits k b I T) (η : Fin 2)
    (z : Input k b I T U) (L : NonemptyAffineSubspaces (V := Blocks k b)) :
    weightAt d (sel.matrix digits η) (affineLineSubspace z L) =
      1+(termMultiplier d : ℚ)*(binaryValue (tau digits ((ZMod.finEquiv 2) η) z):ℚ) := by
  unfold weightAt
  rw [sel.sliceRight,sel.sliceLeft,binaryValue_cast]
  exact weight_for_common_bit d _ hd rfl

set_option maxHeartbeats 850000 in
theorem gammaMatrix_weight (e : CoordinateEmbedding k b I T U g)
    (d₀ : ℕ) (z : Input k b I T U) (L : NonemptyAffineSubspaces (V := Blocks k b)) :
    weightAt d₀ (gammaMatrix e) (affineLineSubspace z L)=1 := by
  rw [weightAt,(gammaMatrix_ranks e z L).1,(gammaMatrix_ranks e z L).2]
  simp

set_option maxHeartbeats 850000 in
theorem scalarMatrix_weight (e : CoordinateEmbedding k b I T U g)
    (i : Fin (I+1)) (z : Input k b I T U) (hv : v z = basis i)
    (L : NonemptyAffineSubspaces (V := Blocks k b)) :
    (∏ s : Fin I, weightAt b (scalarMatrix e s) (affineLineSubspace z L)) =
      ((((1+2^b)^2 : ℕ) : ℚ)^(i:ℕ)) := by
  simp_rw [weightAt_bit _ _ _ _
    (scalarMatrix_ranks e _ z L).1 (scalarMatrix_ranks e _ z L).2, scalarForm_zero_iff _ i z hv]
  exact scalar_weight_product I i _

end SelectionLeinster
