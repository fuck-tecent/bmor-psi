import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterActualPoint
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamilyLinear
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamilyStats
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterPaperDimensions

namespace SelectionLeinster

open LeinsterSelector BigOperators Polynomial LeinsterLattice LeinsterSplice
open scoped Classical Matrix

variable {k b I T U g W : ℕ}

set_option maxHeartbeats 1600000 in
noncomputable def groupMatrices (e : CoordinateEmbedding k b I T U g)
    (sel : ReadySelector k b I T U W) (digits : Digits k b I T) :
    ∀ s : FactorIndex k I, FamilyIndices k b I T U →
      Matrix (Fin (abstractSizes b g W s)) (Fin (abstractSizes b g W s)) (ZMod 2) := by
  letI : DecidableEq (FamilyIndices k b I T U) := Classical.decEq _
  exact fun s => coordinateMatrix splitCoords (actualFamily e sel digits s)

set_option maxHeartbeats 1600000 in
theorem groupMatrices_injective (e : CoordinateEmbedding k b I T U g) (hg : 0 < g)
    (sel : ReadySelector k b I T U W) (digits : Digits k b I T) (s : FactorIndex k I) :
    Function.Injective (matrixCombination (groupMatrices e sel digits s)) := by
  letI : DecidableEq (FamilyIndices k b I T U) := Classical.decEq _
  intro x y h
  change matrixCombination (coordinateMatrix splitCoords (actualFamily e sel digits s)) x =
      matrixCombination (coordinateMatrix splitCoords (actualFamily e sel digits s)) y at h
  rw [coordinateMatrix_combination,coordinateMatrix_combination] at h
  exact splitCoords.injective (actualFamily_injective e hg sel digits s h)

set_option maxHeartbeats 1600000 in
theorem familyPolynomial_realization (e : CoordinateEmbedding k b I T U g) (hg : 0 < g)
    (sel : ReadySelector k b I T U W) (H d₀ d : ℕ)
    (hd₀ : 3 ≤ d₀) (hb : 3 ≤ b) (hd : 3 ≤ d)
    (a : CoefficientArray (k*b)) (ha : ∀ η j, |a η j| ≤ H)
    (hB : ((1+2^b)^2 : ℕ) ≤ 2^T) (hH : 2*H < ((1+2^b)^2 : ℕ)^(I+1)) :
    let R : ℕ := (1+2^b)^2
    let dd := abstractDegrees (k := k) (I := I) d₀ b d
    let l := abstractSizes b g W (k := k) (I := I)
    familyPolynomial dd l (groupMatrices e sel (arrayDigits R H a)) -
      familyPolynomial dd l (groupMatrices e sel (referenceDigits R H)) =
      deltaPolynomial d k (k*b) a := by
  letI : DecidableEq (FamilyIndices k b I T U) := Classical.decEq _
  let R : ℕ := (1+2^b)^2
  let da := arrayDigits (I := I) (T := T) R H a
  let ref := referenceDigits (k := k) (b := b) (I := I) (T := T) R H
  let dd := abstractDegrees (k := k) (I := I) d₀ b d
  let l := abstractSizes b g W (k := k) (I := I)
  have hd' : ∀ s, 3 ≤ dd s := by
    rintro (⟨⟩ | s | ⟨η, s⟩)
    · exact hd₀
    · exact hb
    · change 3 ≤ d+(η:ℕ); omega
  let w := fun A : CoordinateSubspace (Z := Input k b I T U) (V := Blocks k b) =>
    C (fullWeight d₀ d e sel da A-fullWeight d₀ d e sel ref A)
  have he := familyPolynomial_linear_difference
    (splitCoords (ZI := Coord k b I T U) (VI := Fin k × Fin b)) dd l
    (actualFamily e sel da) (actualFamily e sel ref) hd'
    (actualFamily_injective e hg sel da) (actualFamily_injective e hg sel ref)
  change familyPolynomial dd l (groupMatrices e sel da) -
    familyPolynomial dd l (groupMatrices e sel ref) = _
  have hW : (∑ A : {A : CoordinateSubspace (Z := Input k b I T U) (V := Blocks k b) // A≠⊥},
      w A.1 * X^(Module.finrank (ZMod 2) A.1)) =
      ∑ z : Input k b I T U, ∑ L : NonemptyAffineSubspaces (V := Blocks k b),
        w (affineLineSubspace z L)*X^(Module.finrank (ZMod 2) L.1.direction+1) :=
    affine_line_weighted_reindex w
      (fun A hA => by simp only [w,digitWeight_stable_zero e sel da ref d₀ d A hA,sub_self,map_zero])
      (fun A hA => by simp only [w,digitWeight_stable_two e sel da ref d₀ d A hA,sub_self,map_zero])
  let wp := fun z : Input k b I T U => fun L : NonemptyAffineSubspaces (V := Blocks k b) =>
    w (affineLineSubspace z L)*X^(Module.finrank (ZMod 2) L.1.direction+1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hpt : ∀ x L, wp (encodedValidInput (U := U) (by omega : 0<b) x) L = digitAffinePoint R H d a x L :=
    fun x L => fullWeight_difference_encoded e sel H d₀ d (by omega) (by omega) a x L
  have hInvalid : ∀ z, ¬ Valid z → ∀ L, wp z L=0 := by
    intro z hz L
    simp only [wp,w,digitWeight_stable_invalid e sel da ref d₀ d z L hz,
      sub_self,map_zero,zero_mul]
  exact he.trans (hW.trans (sum_valid_input_point_changes (by omega) R H d a ha hR hB hH wp hpt hInvalid))

set_option maxHeartbeats 1600000 in
theorem actual_realization_group_polynomial
    (e : CoordinateEmbedding k b I T U g) (hg : 0 < g)
    (sel : ReadySelector k b I T U W) (H d₀ d : ℕ)
    (hd₀ : 3 ≤ d₀) (hb : 3 ≤ b) (hd : 3 ≤ d)
    (a : CoefficientArray (k*b)) (ha : ∀ η j, |a η j| ≤ H)
    (hB : ((1+2^b)^2 : ℕ) ≤ 2^T) (hH : 2*H < ((1+2^b)^2 : ℕ)^(I+1)) :
    let R : ℕ := (1+2^b)^2
    let dd := abstractDegrees (k := k) (I := I) d₀ b d
    let l := abstractSizes b g W (k := k) (I := I)
    let P := familyPolynomial dd l (groupMatrices e sel (referenceDigits R H))
    let m := Fintype.card (FamilyIndices k b I T U)
    HasPolynomialSums (2^m*familyFactorCard dd l) m (P+deltaPolynomial d k (k*b) a) := by
  dsimp only
  let R : ℕ := (1+2^b)^2
  let dd := abstractDegrees (k := k) (I := I) d₀ b d
  let l := abstractSizes b g W (k := k) (I := I)
  have hd' : ∀ s, 3 ≤ dd s := by
    rintro (⟨⟩ | s | ⟨η,s⟩)
    · exact hd₀
    · exact hb
    · change 3 ≤ d+(η:ℕ); omega
  have hh := sub_eq_iff_eq_add.mp
    (familyPolynomial_realization e hg sel H d₀ d hd₀ hb hd a ha hB hH)
  have hp := family_hasPolynomialSums dd l (groupMatrices e sel (arrayDigits R H a)) hd'
  rw [hh,add_comm (deltaPolynomial d k (k*b) a)] at hp
  exact hp

end SelectionLeinster
