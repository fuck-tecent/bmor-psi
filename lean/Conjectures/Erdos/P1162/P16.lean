import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P03
import Conjectures.Erdos.P1162.P04
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P07
import Conjectures.Erdos.P1162.P08
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P10
import Conjectures.Erdos.P1162.P11
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P13
import Conjectures.Erdos.P1162.P14
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.SetLike.Fintype
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.Pointwise
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Order.Comparable
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M373
namespace Erdos1162.AlgebraicNormalForm

open TwoLayerMonomial

private theorem card_le_six_of_chainColouring {r : TwoLayerMonomial → TwoLayerMonomial → Prop}
    (χ : TwoLayerMonomial → Fin 6) (hχ : ∀ m m', χ m = χ m' → r m m' ∨ r m' m)
    {s : Finset TwoLayerMonomial} (hs : IsAntichain r (s : Set TwoLayerMonomial)) : s.card ≤ 6 := by
  have h := Finset.card_le_card_of_injOn χ (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) fun m hm m' hm' hmm' => by
      by_contra hne
      rcases hχ m m' hmm' with h' | h'
      · exact hs hm hm' hne h'
      · exact hs hm' hm (Ne.symm hne) h'
  rwa [Finset.card_univ, Fintype.card_fin] at h

section Common

def commonChain (m : TwoLayerMonomial) : Fin 6 :=
  ![0, 0, 2, 0, 3, 3, 2, 0, 5, 5, 4, 5, 1, 3, 1, 0,
    4, 5, 4, 0, 1, 5, 1, 5, 2, 2, 4, 4, 3, 2, 1, 0] (position m)

theorem raisingRelation_or_raisingRelation_of_commonChain_eq {m m' : TwoLayerMonomial}
    (h : commonChain m = commonChain m') :
    RaisingRelation commonShearFamily m m' ∨ RaisingRelation commonShearFamily m' m := by
  revert m m'
  decide +kernel

theorem raisingRelation_of_commonChain_eq {m m' : TwoLayerMonomial}
    (h : commonChain m = commonChain m') (hp : position m' ≤ position m) :
    RaisingRelation commonShearFamily m m' :=
  raisingRelation_of_position_le (raisingRelation_or_raisingRelation_of_commonChain_eq h) hp

theorem card_le_six_of_isAntichain_commonShearFamily {s : Finset TwoLayerMonomial}
    (hs : IsAntichain (RaisingRelation commonShearFamily) (s : Set TwoLayerMonomial)) :
    s.card ≤ 6 :=
  card_le_six_of_chainColouring commonChain
    (fun _ _ => raisingRelation_or_raisingRelation_of_commonChain_eq) hs

end Common

section Quadratic

def quadraticChain (Q : Finset (Fin 4)) (m : TwoLayerMonomial) : Fin 6 :=
  (match (ofDigitSet Q).val with
    | 3 =>
      ![0, 5, 2, 1, 4, 3, 4, 1, 0, 5, 2, 5, 0, 3, 0, 1,
        2, 4, 5, 5, 0, 4, 3, 3, 2, 1, 2, 2, 0, 1, 0, 0]
    | 5 =>
      ![0, 5, 1, 2, 4, 3, 4, 4, 0, 5, 1, 5, 0, 3, 0, 3,
        1, 1, 5, 5, 4, 4, 3, 3, 0, 1, 2, 2, 0, 1, 0, 0]
    | 6 =>
      ![2, 5, 0, 1, 3, 4, 3, 3, 2, 5, 0, 5, 2, 4, 0, 4,
        1, 5, 3, 5, 0, 4, 3, 3, 2, 1, 2, 2, 0, 1, 0, 0]
    | 9 =>
      ![4, 0, 5, 2, 1, 3, 1, 3, 4, 0, 5, 2, 4, 0, 4, 0,
        1, 1, 5, 5, 4, 4, 3, 3, 2, 1, 2, 2, 0, 1, 0, 0]
    | 10 =>
      ![0, 1, 5, 2, 4, 3, 4, 4, 0, 1, 5, 2, 0, 3, 0, 2,
        1, 1, 5, 5, 3, 4, 3, 3, 0, 1, 2, 2, 0, 1, 0, 0]
    | 12 =>
      ![3, 5, 1, 2, 4, 0, 4, 2, 3, 5, 1, 5, 3, 0, 1, 1,
        4, 5, 2, 5, 3, 4, 3, 3, 0, 1, 2, 2, 0, 1, 0, 0]
    | _ => fun _ => 0 : Fin (16 + 16) → Fin 6) (position m)

theorem raisingRelation_or_raisingRelation_of_quadraticChain_eq {Q : Finset (Fin 4)}
    (hQ : Q.card = 2) {m m' : TwoLayerMonomial} (h : quadraticChain Q m = quadraticChain Q m') :
    RaisingRelation (quadraticShearFamily Q) m m' ∨
      RaisingRelation (quadraticShearFamily Q) m' m := by
  revert m m'
  revert Q
  decide +kernel

theorem raisingRelation_of_quadraticChain_eq {Q : Finset (Fin 4)} (hQ : Q.card = 2)
    {m m' : TwoLayerMonomial} (h : quadraticChain Q m = quadraticChain Q m')
    (hp : position m' ≤ position m) : RaisingRelation (quadraticShearFamily Q) m m' :=
  raisingRelation_of_position_le (raisingRelation_or_raisingRelation_of_quadraticChain_eq hQ h) hp

theorem card_le_six_of_isAntichain_quadraticShearFamily {Q : Finset (Fin 4)} (hQ : Q.card = 2)
    {s : Finset TwoLayerMonomial}
    (hs : IsAntichain (RaisingRelation (quadraticShearFamily Q)) (s : Set TwoLayerMonomial)) :
    s.card ≤ 6 :=
  card_le_six_of_chainColouring (quadraticChain Q)
    (fun _ _ => raisingRelation_or_raisingRelation_of_quadraticChain_eq hQ) hs

end Quadratic

end Erdos1162.AlgebraicNormalForm
end M373

section M375
open Equiv

namespace Erdos1162

namespace AlgebraicNormalForm

open TwoLayerMonomial

def stackingEquiv : ((Fin 16 → ZMod 2) × (Fin 16 → ZMod 2)) ≃ₗ[ZMod 2] Fin (16 + 16) → ZMod 2 where
  toFun w := Fin.append w.1 w.2
  invFun v := (fun a => v (Fin.castAdd 16 a), fun a => v (Fin.natAdd 16 a))
  map_add' w w' := by
    funext x
    induction x using Fin.addCases with
    | left a => simp only [Prod.fst_add, Prod.snd_add, Fin.append_left, Pi.add_apply]
    | right a => simp only [Prod.fst_add, Prod.snd_add, Fin.append_right, Pi.add_apply]
  map_smul' r w := by
    funext x
    induction x using Fin.addCases with
    | left a => simp only [Prod.smul_fst, Prod.smul_snd, Fin.append_left, Pi.smul_apply,
        RingHom.id_apply]
    | right a => simp only [Prod.smul_fst, Prod.smul_snd, Fin.append_right, Pi.smul_apply,
        RingHom.id_apply]
  left_inv w := by
    simp only [Fin.append_left, Fin.append_right]
  right_inv v := by
    funext x
    induction x using Fin.addCases with
    | left a => simp only [Fin.append_left]
    | right a => simp only [Fin.append_right]

theorem stackingEquiv_apply (z s : Fin 16 → ZMod 2) : stackingEquiv (z, s) = Fin.append z s := by
  simp only [stackingEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]

@[simp]
theorem stackingEquiv_apply_position_lower (w : (Fin 16 → ZMod 2) × (Fin 16 → ZMod 2))
    (a : Fin 16) : stackingEquiv w (position (.lower, a)) = w.1 a := by
  obtain ⟨z, s⟩ := w
  rw [stackingEquiv_apply, position_lower, Fin.append_left]

@[simp]
theorem stackingEquiv_apply_position_upper (w : (Fin 16 → ZMod 2) × (Fin 16 → ZMod 2))
    (a : Fin 16) : stackingEquiv w (position (.upper, a)) = w.2 a := by
  obtain ⟨z, s⟩ := w
  rw [stackingEquiv_apply, position_upper, Fin.append_right]

theorem stackingEquiv_symm_apply (v : Fin (16 + 16) → ZMod 2) :
    stackingEquiv.symm v =
      (fun a => v (position (.lower, a)), fun a => v (position (.upper, a))) := by
  simp only [stackingEquiv, LinearEquiv.coe_symm_mk, position_lower, position_upper]

end AlgebraicNormalForm

namespace CyclicBlockCoordinates

open AlgebraicNormalForm TwoLayerMonomial BinaryPermutationGeneration

variable {X I : Type} {U : Subgroup (Perm X)} (C : CyclicBlockCoordinates U 2 I) (e : I ≃ Fin 16)

def twoLayerCoordinateVector : (X → ZMod 2) ≃ₗ[ZMod 2] Fin (16 + 16) → ZMod 2 :=
  (C.pairPolynomialCoordinates e).trans stackingEquiv

theorem twoLayerCoordinateVector_apply (f : X → ZMod 2) :
    C.twoLayerCoordinateVector e f = stackingEquiv (C.pairPolynomialCoordinates e f) :=
  LinearEquiv.trans_apply f

private theorem pairPolynomialCoordinates_eq (f : X → ZMod 2) :
    C.pairPolynomialCoordinates e f =
      (moebiusTransform fun j => f (C.coordinateEquiv (e.symm j, 0)),
        moebiusTransform fun j =>
          f (C.coordinateEquiv (e.symm j, 0)) + f (C.coordinateEquiv (e.symm j, 1))) := by
  simp only [pairPolynomialCoordinates, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    coe_moebiusEquiv, pairValueCoordinates, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]

theorem twoLayerCoordinateVector_apply_position_lower (f : X → ZMod 2) (a : Fin 16) :
    C.twoLayerCoordinateVector e f (position (.lower, a)) =
      moebiusTransform (fun j => f (C.coordinateEquiv (e.symm j, 0))) a := by
  rw [twoLayerCoordinateVector_apply, stackingEquiv_apply_position_lower,
    pairPolynomialCoordinates_eq]

theorem twoLayerCoordinateVector_apply_position_upper (f : X → ZMod 2) (a : Fin 16) :
    C.twoLayerCoordinateVector e f (position (.upper, a)) =
      moebiusTransform (fun j =>
        f (C.coordinateEquiv (e.symm j, 0)) + f (C.coordinateEquiv (e.symm j, 1))) a := by
  rw [twoLayerCoordinateVector_apply, stackingEquiv_apply_position_upper,
    pairPolynomialCoordinates_eq]

theorem isLeadingCoordinate_shift_sub {i : Fin 4} {u : U}
    (hu : ∀ j, C.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i)) {f : X → ZMod 2}
    {ℓ : Layer} {a : Fin 16} (hi : i ∈ digitSet a)
    (hf : IsLeadingCoordinate (C.twoLayerCoordinateVector e).toLinearMap f (position (ℓ, a))) :
    IsLeadingCoordinate (C.twoLayerCoordinateVector e).toLinearMap (shift u f - f)
      (position (ℓ, digitErase a i)) := by
  obtain ⟨A, hA⟩ := C.pairPolynomialCoordinates_shift_sub_translation e u i hu f
  rw [isLeadingCoordinate_iff_isLeadingPosition, LinearEquiv.coe_toLinearMap,
    twoLayerCoordinateVector_apply] at hf ⊢
  rw [← Prod.eta (C.pairPolynomialCoordinates e f), stackingEquiv_apply] at hf
  rw [hA, stackingEquiv_apply]
  cases ℓ with
  | lower => exact isLeadingPosition_append_derivative_of_lower A hi hf
  | upper => exact isLeadingPosition_append_derivative_of_upper A hi hf

end CyclicBlockCoordinates

end Erdos1162
end M375

noncomputable section M404
namespace Erdos1162.BinaryQuadraticRigidity

open AlgebraicNormalForm (digitSet)
open AlgebraicNormalForm
open BinaryPermutationGeneration

private def derivativeValues (i : Fin 4) : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) where
  toFun v b := if i ∈ digitSet b then 0 else v (translate b i)
  map_add' := by
    intro v w
    funext b
    by_cases hi : i ∈ digitSet b <;> simp [hi]
  map_smul' := by
    intro r v
    funext b
    by_cases hi : i ∈ digitSet b <;> simp [hi]

private theorem derivative_column : ∀ (i : Fin 4) (a b : Fin 16),
    ((if i ∈ digitSet a then Pi.single (digitErase a i) (1 : ZMod 2) else 0) : Fin 16 → ZMod 2) b =
      derivativeValues i (Pi.single a 1) b := by decide +kernel

private theorem p404_derivative_apply (i : Fin 4) (v : Fin 16 → ZMod 2) (b : Fin 16) :
    derivative i v b = if i ∈ digitSet b then 0 else v (translate b i) := by
  let f := moebiusTransform v
  have hshift :
      (∑ a : Fin 16, f (translate a i) * monomialFunction (digitSet a) b) =
        ∑ a : Fin 16, f a * monomialFunction (digitSet (translate a i)) b := by
    exact Fintype.sum_bijective (fun a => translate a i) (translate_bijective i) _ _
      (fun a => by rw [translate_translate])
  have hentry : ∀ (j : Fin 4) (a c : Fin 16),
      monomialFunction (digitSet (translate a j)) c - monomialFunction (digitSet a) c =
        if j ∈ digitSet c then 0 else monomialFunction (digitSet a) (translate c j) := by
    decide +kernel
  change moebiusTransform (translation i f - f) b = _
  rw [map_sub, Pi.sub_apply, moebiusTransform_apply, moebiusTransform_apply]
  simp only [translation_apply]
  rw [hshift, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, hentry i]
  split_ifs
  · simp
  · change moebiusTransform (moebiusTransform v) (translate b i) = v (translate b i)
    rw [moebiusTransform_moebiusTransform]

private def removeGraded (i : Fin 4) (a : Fin 16) : Fin 16 :=
  gradedMask.symm (digitErase (gradedMask a) i)

private def insertGraded (i : Fin 4) (a : Fin 16) : Fin 16 :=
  gradedMask.symm (translate (gradedMask a) i)

private theorem insert_remove_graded : ∀ (i : Fin 4) (a : Fin 16),
    i ∈ digitSet (gradedMask a) →
    i ∉ digitSet (gradedMask (removeGraded i a)) ∧ insertGraded i (removeGraded i a) = a := by
  decide +kernel

private theorem lt_insert_graded : ∀ (i : Fin 4) (a b : Fin 16),
    i ∈ digitSet (gradedMask a) → removeGraded i a < b → i ∉ digitSet (gradedMask b) →
    a < insertGraded i b := by decide +kernel

private theorem p404_exists_removal_between : ∀ a b : Fin 16,
    Below b a → b ≠ a → ∃ i : Fin 4,
      i ∈ digitSet (gradedMask a) ∧ removeGraded i a < a ∧ Below b (removeGraded i a) := by
  decide +kernel

def gradedOrder : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) where
  toFun v a := v (gradedMask a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem derivative_has_graded_leading (i : Fin 4) (v : Fin 16 → ZMod 2) (a : Fin 16)
    (hv : IsLeadingCoordinate gradedOrder v a) (hi : i ∈ digitSet (gradedMask a)) :
    IsLeadingCoordinate gradedOrder (derivative i v) (removeGraded i a) := by
  have hd (b : Fin 16) : gradedOrder (derivative i v) b =
      if i ∈ digitSet (gradedMask b) then 0 else gradedOrder v (insertGraded i b) := by
    change derivative i v (gradedMask b) =
      if i ∈ digitSet (gradedMask b) then 0 else v (gradedMask (insertGraded i b))
    rw [p404_derivative_apply]
    simp only [insertGraded, Equiv.apply_symm_apply]
  constructor
  · obtain ⟨hno, he⟩ := insert_remove_graded i a hi
    rw [hd, ite_eq_right hno, he]
    exact hv.1
  · intro b hb
    rw [hd]
    split_ifs with hbit
    · rfl
    · exact hv.2 (lt_insert_graded i a b hi hb hbit)

def labelledRow {I : Type*} (e : I ≃ Fin 16) : (I → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) where
  toFun v x := v (e.symm x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gradedCoordinates {I : Type*} (e : I ≃ Fin 16) : (I → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) :=
  gradedOrder.comp (moebiusTransform.comp (labelledRow e))

theorem gradedCoordinates_injective {I : Type*} (e : I ≃ Fin 16) :
    Function.Injective (gradedCoordinates e) := by
  intro u v huv
  have hvalue : moebiusTransform (labelledRow e u) = moebiusTransform (labelledRow e v) := by
    funext x
    obtain ⟨a, rfl⟩ := gradedMask.surjective x
    simpa only [gradedCoordinates, LinearMap.comp_apply, gradedOrder, LinearMap.coe_mk,
      AddHom.coe_mk] using congrFun huv a
  have hrow := moebiusTransform_involutive.injective hvalue
  funext x
  have hx := congrFun hrow (e x)
  change u (e.symm (e x)) = v (e.symm (e x)) at hx
  simpa only [Equiv.symm_apply_apply] using hx

private theorem coordinates_shift_sub {G I : Type*} [Group G] [MulAction G I]
    (e : I ≃ Fin 16) (i : Fin 4) (g : G)
    (hg : ∀ j : Fin 16, g⁻¹ • e.symm j = e.symm (translate j i)) (v : I → ZMod 2) :
    gradedCoordinates e (shift g v - v) = gradedOrder (derivative i (moebiusTransform (labelledRow e v))) := by
  have hrow : labelledRow e (shift g v - v) = translation i (labelledRow e v) - labelledRow e v := by
    funext j
    change v (g⁻¹ • e.symm j) - v (e.symm j) = v (e.symm (translate j i)) - v (e.symm j)
    rw [hg]
  have hEE : moebiusTransform (moebiusTransform (labelledRow e v)) = labelledRow e v := moebiusTransform_involutive _
  simp only [gradedCoordinates, derivative, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, hEE, hrow]

theorem exists_leading_translate_of_below {G I : Type*} [Group G] [MulAction G I]
    (e : I ≃ Fin 16)
    (htranslations : ∀ i : Fin 4, ∃ u : G, ∀ j : Fin 16,
      u⁻¹ • e.symm j = e.symm (translate j i))
    (v : I → ZMod 2) (a b : Fin 16) (hab : Below b a)
    (ha : IsLeadingCoordinate (gradedCoordinates e) v a) :
    ∃ w ∈ translateSpan G v, IsLeadingCoordinate (gradedCoordinates e) w b := by
  suffices h : ∀ n : ℕ, ∀ c : Fin 16, c.val = n → ∀ w ∈ translateSpan G v,
      IsLeadingCoordinate (gradedCoordinates e) w c → Below b c →
      ∃ w' ∈ translateSpan G v, IsLeadingCoordinate (gradedCoordinates e) w' b from
    h a.val a rfl v (mem_translateSpan_self G v) ha hab
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c hc w hw hcLead hbc
    by_cases hEq : b = c
    · exact ⟨w, hw, by simpa only [hEq] using hcLead⟩
    · obtain ⟨i, hi, hlt, hbelow⟩ := p404_exists_removal_between c b hbc hEq
      obtain ⟨g, hg⟩ := htranslations i
      have hlead : IsLeadingCoordinate gradedOrder (moebiusTransform (labelledRow e w)) c := by
        simpa only [IsLeadingCoordinate, gradedCoordinates, LinearMap.comp_apply] using hcLead
      have hder := derivative_has_graded_leading i _ c hlead hi
      have hnew : IsLeadingCoordinate (gradedCoordinates e) (shift g w - w) (removeGraded i c) := by
        simpa only [IsLeadingCoordinate, coordinates_shift_sub e i g hg w] using hder
      exact ih (removeGraded i c).val (by omega) (removeGraded i c) rfl
        (shift g w - w) (shift_sub_mem_translateSpan G v g hw) hnew hbelow

end Erdos1162.BinaryQuadraticRigidity
end M404

section M466
open MulAction

namespace Erdos1162

variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

abbrev transitiveConstituent (O : orbitRel.Quotient G X) : Subgroup (Equiv.Perm O.orbit) :=
  inducedGroup G O.orbit

abbrev toTransitiveConstituent (O : orbitRel.Quotient G X) : G →* transitiveConstituent G O :=
  toInducedGroup G O.orbit

variable (X) in

def simultaneousRestriction : G →* ∀ O : orbitRel.Quotient G X, transitiveConstituent G O :=
  MonoidHom.pi (toTransitiveConstituent G)

variable {G}

@[simp]
theorem simultaneousRestriction_apply (g : G) (O : orbitRel.Quotient G X) :
    simultaneousRestriction G X g O = toTransitiveConstituent G O g :=
  rfl

@[simp]
theorem val_toTransitiveConstituent_apply (O : orbitRel.Quotient G X) (g : G) (y : O.orbit) :
    (((toTransitiveConstituent G O g : Equiv.Perm O.orbit) y : O.orbit) : X) = g • (y : X) :=
  rfl

theorem toTransitiveConstituent_surjective (O : orbitRel.Quotient G X) :
    Function.Surjective (toTransitiveConstituent G O) :=
  toInducedGroup_surjective

theorem isPretransitive_transitiveConstituent (O : orbitRel.Quotient G X) :
    IsPretransitive (transitiveConstituent G O) O.orbit :=
  inferInstance

theorem simultaneousRestriction_injective [FaithfulSMul G X] :
    Function.Injective (simultaneousRestriction G X) := by
  intro g₁ g₂ h
  refine FaithfulSMul.eq_of_smul_eq_smul fun x : X => ?_
  have hx : x ∈ orbitRel.Quotient.orbit (Quotient.mk'' x : orbitRel.Quotient G X) :=
    orbitRel.Quotient.mem_orbit.mpr rfl
  have h' := congrFun h (Quotient.mk'' x)
  simp only [simultaneousRestriction_apply] at h'
  exact congrArg Subtype.val (congrArg (fun p : transitiveConstituent G _ => (p : Equiv.Perm _)
    ⟨x, hx⟩) h')

theorem card_transitiveConstituent_le [Finite X] (O : orbitRel.Quotient G X) :
    Nat.card (transitiveConstituent G O) ≤ (Nat.card O.orbit).factorial := by
  rw [← Nat.card_perm]
  exact Subgroup.card_le_card_group _

theorem card_orbitRel_quotient_le {n : ℕ} [MulAction G (Fin n)] :
    Nat.card (orbitRel.Quotient G (Fin n)) ≤ n := by
  simpa using Nat.card_le_card_of_surjective (Quotient.mk'' : Fin n → orbitRel.Quotient G (Fin n))
    Quotient.mk''_surjective

section Cutoff

variable {n T : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}

theorem card_orbit_lt_of_hasOrbitCutoff (hT : HasOrbitCutoff T H)
    (O : orbitRel.Quotient H (Fin n)) : Nat.card O.orbit < T := by
  induction O using Quotient.inductionOn' with
  | h x => exact hT x

theorem card_transitiveConstituent_le_factorial (hT : HasOrbitCutoff T H)
    (O : orbitRel.Quotient H (Fin n)) : Nat.card (transitiveConstituent H O) ≤ T.factorial :=
  (card_transitiveConstituent_le O).trans
    (Nat.factorial_le (card_orbit_lt_of_hasOrbitCutoff hT O).le)

end Cutoff

end Erdos1162
end M466

section M468
open Equiv

namespace Erdos1162

abbrev BoundedNilpotentFamily (T b : ℕ) :=
  {K : Subgroup (Perm (Fin b)) // Group.IsNilpotent K ∧ HasOrbitCutoff T K}

abbrev BoundedBinaryFamily (T b : ℕ) :=
  {K : Subgroup (Perm (Fin b)) // IsPGroup 2 K ∧ HasOrbitCutoff T K}

abbrev BoundedOddNilpotentFamily (T b : ℕ) :=
  {K : Subgroup (Perm (Fin b)) // Group.IsNilpotent K ∧ ¬ 2 ∣ Nat.card K ∧ HasOrbitCutoff T K}

end Erdos1162
end M468

section M487
namespace Erdos1162

open MulAction

universe u v

def PrimePowerHypothesis : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ (P : Type u) [Group P] [Finite P], IsPGroup p P →
    ∀ (Z : Type v) [MulAction P Z] [Finite Z] [Nonempty Z] [FaithfulSMul P Z]
      [IsPretransitive P Z] (N : Subgroup P) [N.Normal],
      (normalGenerationNumber N : ℝ) ≤ Nat.card Z / p

def TernaryHypothesis : Prop :=
  ∀ (P : Type u) [Group P] [Finite P], IsPGroup 3 P →
    ∀ (Z : Type v) [MulAction P Z] [Finite Z] [Nonempty Z] [FaithfulSMul P Z]
      [IsPretransitive P Z], Nat.card Z ≠ 3 → ∀ (N : Subgroup P) [N.Normal],
      (normalGenerationNumber N : ℝ) ≤ 2 * Nat.card Z / 9

private theorem normalGenerationNumber_le_card_div_nine_of_mulEquiv_prod {G Y : Type*}
    [Group G] [Finite G] [MulAction G Y] [Nonempty Y] [FaithfulSMul G Y] [IsPretransitive G Y]
    {P O : Subgroup G} [Nontrivial P] [Nontrivial O] (hPO : (Nat.card P).Coprime (Nat.card O))
    (e : G ≃* P × O) (hPodd : Odd (Nat.card P)) (hOodd : Odd (Nat.card O))
    (hP : ∀ (K : Subgroup P) [FaithfulSMul P (P ⧸ K)] (M : Subgroup P) [M.Normal],
      (normalGenerationNumber M : ℝ) ≤ Nat.card (P ⧸ K) / 3)
    (hO : ∀ (K : Subgroup O) [FaithfulSMul O (O ⧸ K)] (M : Subgroup O) [M.Normal],
      (normalGenerationNumber M : ℝ) ≤ Nat.card (O ⧸ K) / 3)
    (N : Subgroup G) [N.Normal] : (normalGenerationNumber N : ℝ) ≤ Nat.card Y / 9 := by
  obtain ⟨HP, HO, _, _, hcard⟩ := exists_faithfulSMul_quotient_of_mulEquiv_prod (Y := Y) e hPO
  have ha : (3 : ℝ) ≤ Nat.card (P ⧸ HP) := by exact_mod_cast three_le_card_of_odd hPodd
  have hb : (3 : ℝ) ≤ Nat.card (O ⧸ HO) := by exact_mod_cast three_le_card_of_odd hOodd

  have : (N.map (e : G →* P × O)).Normal := Subgroup.Normal.map inferInstance _ e.surjective
  have hd : normalGenerationNumber N ≤
      max (normalGenerationNumber ((N.map (e : G →* P × O)).map (MonoidHom.fst P O)))
        (normalGenerationNumber ((N.map (e : G →* P × O)).map (MonoidHom.snd P O))) := by
    rw [← normalGenerationNumber_map_equiv e N]
    exact normalGenerationNumber_le_max_of_coprime hPO _
  have hdP := hP HP ((N.map (e : G →* P × O)).map (MonoidHom.fst P O))
  have hdO := hO HO ((N.map (e : G →* P × O)).map (MonoidHom.snd P O))

  rw [← hcard, Nat.cast_mul]
  calc (normalGenerationNumber N : ℝ)
      ≤ max (normalGenerationNumber ((N.map (e : G →* P × O)).map (MonoidHom.fst P O)) : ℝ)
          (normalGenerationNumber ((N.map (e : G →* P × O)).map (MonoidHom.snd P O))) := by
        exact_mod_cast hd
    _ ≤ Nat.card (P ⧸ HP) * Nat.card (O ⧸ HO) / 9 := by
        refine max_le (hdP.trans ?_) (hdO.trans ?_) <;>
          rw [div_le_div_iff₀ (by norm_num) (by norm_num)] <;> nlinarith

private theorem normalGenerationNumber_le_card_quotient_div_three
    (hD1 : PrimePowerHypothesis.{u, u}) (n : ℕ) :
    ∀ (G : Type u) [Group G] [Finite G] [Group.IsNilpotent G], Nat.card G = n → Odd n →
      ∀ (H : Subgroup G) [FaithfulSMul G (G ⧸ H)] (N : Subgroup G) [N.Normal],
        (normalGenerationNumber N : ℝ) ≤ Nat.card (G ⧸ H) / 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ _ hn hodd H _ N _
  subst hn
  rcases subsingleton_or_nontrivial G with _ | _
  · rw [(Subgroup.eq_bot_iff_forall N).mpr fun x _ => Subsingleton.elim x 1,
      normalGenerationNumber_bot, Nat.cast_zero]
    positivity
  rcases isPGroup_or_exists_mulEquiv_prod G with ⟨p, hp, hpG, hpg⟩ | ⟨P, O, _, _, hPO, ⟨e⟩⟩
  · 
    obtain ⟨k, hk⟩ : Odd p := hodd.of_dvd_nat hpG
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    calc (normalGenerationNumber N : ℝ) ≤ Nat.card (G ⧸ H) / p := hD1 p hp hp3 G hpg (G ⧸ H) N
      _ ≤ Nat.card (G ⧸ H) / 3 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by exact_mod_cast hp3)
  · 
    have hGPO : Nat.card G = Nat.card P * Nat.card O := by
      rw [Nat.card_congr e.toEquiv, Nat.card_prod]
    rw [hGPO] at hodd
    obtain ⟨hPodd, hOodd⟩ := Nat.odd_mul.mp hodd
    have hP1 : 1 < Nat.card P := Finite.one_lt_card
    have hO1 : 1 < Nat.card O := Finite.one_lt_card
    have hY : (0 : ℝ) ≤ Nat.card (G ⧸ H) := Nat.cast_nonneg _
    refine (normalGenerationNumber_le_card_div_nine_of_mulEquiv_prod (Y := G ⧸ H) hPO e hPodd
      hOodd (fun K _ M _ => ih (Nat.card P) (by rw [hGPO]; nlinarith) P rfl hPodd K M)
      (fun K _ M _ => ih (Nat.card O) (by rw [hGPO]; nlinarith) O rfl hOodd K M) N).trans ?_
    linarith

theorem normalGenerationNumber_le_card_div_three (hD1 : PrimePowerHypothesis.{u, u})
    {G : Type u} {Y : Type*} [Group G] [Finite G] [Group.IsNilpotent G] [MulAction G Y]
    [Nonempty Y] [FaithfulSMul G Y] [IsPretransitive G Y] (hG : Odd (Nat.card G))
    (N : Subgroup G) [N.Normal] : (normalGenerationNumber N : ℝ) ≤ Nat.card Y / 3 := by
  obtain ⟨H, _, hH⟩ := exists_faithfulSMul_quotient_card_eq (G := G) (Y := Y)
  rw [← hH]
  exact normalGenerationNumber_le_card_quotient_div_three hD1 _ G rfl hG H N

theorem normalGenerationNumber_le_two_mul_card_div_nine (hD1 : PrimePowerHypothesis.{u, u})
    (hD2 : TernaryHypothesis.{u, u}) {G : Type u} {Y : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] [MulAction G Y] [Nonempty Y] [FaithfulSMul G Y] [IsPretransitive G Y]
    (hG : Odd (Nat.card G)) (N : Subgroup G) [N.Normal] (hN : Nat.card Y ≠ 3 ∨ N = ⊥) :
    (normalGenerationNumber N : ℝ) ≤ 2 * Nat.card Y / 9 := by
  obtain ⟨H, _, hH⟩ := exists_faithfulSMul_quotient_card_eq (G := G) (Y := Y)
  rw [← hH] at hN ⊢
  have hY : (0 : ℝ) ≤ Nat.card (G ⧸ H) := Nat.cast_nonneg _
  rcases hN with hn | rfl
  swap
  · rw [normalGenerationNumber_bot, Nat.cast_zero]
    positivity
  rcases subsingleton_or_nontrivial G with _ | _
  · rw [(Subgroup.eq_bot_iff_forall N).mpr fun x _ => Subsingleton.elim x 1,
      normalGenerationNumber_bot, Nat.cast_zero]
    positivity
  rcases isPGroup_or_exists_mulEquiv_prod G with ⟨p, hp, hpG, hpg⟩ | ⟨P, O, _, _, hPO, ⟨e⟩⟩
  · 
    obtain ⟨k, hk⟩ : Odd p := hG.of_dvd_nat hpG
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    rcases hp3.eq_or_lt with rfl | hp5
    · exact hD2 G hpg (G ⧸ H) hn N
    · have hp5' : (5 : ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
      calc (normalGenerationNumber N : ℝ) ≤ Nat.card (G ⧸ H) / p :=
            hD1 p hp hp3 G hpg (G ⧸ H) N
        _ ≤ Nat.card (G ⧸ H) / 5 := div_le_div_of_nonneg_left hY (by norm_num) hp5'
        _ ≤ 2 * Nat.card (G ⧸ H) / 9 := by linarith
  · 
    have hGPO : Nat.card G = Nat.card P * Nat.card O := by
      rw [Nat.card_congr e.toEquiv, Nat.card_prod]
    obtain ⟨hPodd, hOodd⟩ := Nat.odd_mul.mp (hGPO ▸ hG)
    refine (normalGenerationNumber_le_card_div_nine_of_mulEquiv_prod (Y := G ⧸ H) hPO e hPodd
      hOodd (fun K _ M _ => normalGenerationNumber_le_card_div_three hD1 hPodd M (Y := P ⧸ K))
      (fun K _ M _ => normalGenerationNumber_le_card_div_three hD1 hOodd M (Y := O ⧸ K))
      N).trans ?_
    linarith

open scoped Classical in

theorem normalGenerationNumber_le_two_mul_card_div_nine_add (hD1 : PrimePowerHypothesis.{u, u})
    (hD2 : TernaryHypothesis.{u, u}) {G : Type u} {Y : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] [MulAction G Y] [Nonempty Y] [FaithfulSMul G Y] [IsPretransitive G Y]
    (hG : Odd (Nat.card G)) (N : Subgroup G) [N.Normal] :
    (normalGenerationNumber N : ℝ) ≤
      2 * Nat.card Y / 9 + if Nat.card Y = 3 ∧ N ≠ ⊥ then (Nat.card Y : ℝ) / 9 else 0 := by
  split_ifs with h
  · have := normalGenerationNumber_le_card_div_three hD1 hG N (Y := Y)
    linarith
  · rw [add_zero]
    exact normalGenerationNumber_le_two_mul_card_div_nine hD1 hD2 hG N
      ((not_and_or.mp h).imp id not_not.mp)

end Erdos1162
end M487

section M510
namespace Erdos1162

open Subgroup

variable {t : ℕ} {F : Fin t → Type*} [∀ i, Group (F i)]

def imageChainSystem (H : Subgroup (∀ i, F i)) (σ : Equiv.Perm (Fin t)) : ChainSystem F where
  chain i j := imageOver H i (σ '' {k | (k : ℕ) < j + 1})
  monotone_chain i _ _ hj := imageOver_mono H i (Set.image_mono fun k (hk : (k : ℕ) < _ + 1) =>
    show (k : ℕ) < _ + 1 from lt_of_lt_of_le hk (Nat.succ_le_succ (Fin.le_def.mp hj)))

@[simp]
theorem imageChainSystem_chain (H : Subgroup (∀ i, F i)) (σ : Equiv.Perm (Fin t)) (i j : Fin t) :
    (imageChainSystem H σ).chain i j = imageOver H i (σ '' {k | (k : ℕ) < j + 1}) :=
  rfl

theorem imageChainSystem_chain_normal {H : Subgroup (∀ i, F i)} (hH : IsSubdirect H)
    (σ : Equiv.Perm (Fin t)) (i j : Fin t) : ((imageChainSystem H σ).chain i j).Normal :=
  imageOver_normal (hH i) _

theorem reorderedCopy_mem_tableauFamily {H : Subgroup (∀ i, F i)} (hsub : IsSubdirect H)
    (hnil : Group.IsNilpotent H) (σ : Equiv.Perm (Fin t)) :
    reorderedCopy σ H ∈ (imageChainSystem H σ).tableauFamily σ :=
  ChainSystem.mem_tableauFamily.mpr ⟨isSubdirect_reorderedCopy hsub σ,
    isNilpotent_reorderedCopy hnil σ, fun k => tableauEntry_reorderedCopy σ H k k,
    fun k j => tableauEntry_reorderedCopy σ H k j⟩

noncomputable def densityOrder (H : Subgroup (∀ i, F i)) (w : Fin t → ℕ) : Equiv.Perm (Fin t) :=
  (exists_isDensityOrder H w).choose

theorem isDensityOrder_densityOrder (H : Subgroup (∀ i, F i)) (w : Fin t → ℕ) :
    IsDensityOrder H w (densityOrder H w) :=
  (exists_isDensityOrder H w).choose_spec

noncomputable def signature (H : Subgroup (∀ i, F i)) (w : Fin t → ℕ) :
    Equiv.Perm (Fin t) × ChainSystem F :=
  (densityOrder H w, imageChainSystem H (densityOrder H w))

@[simp]
theorem signature_fst (H : Subgroup (∀ i, F i)) (w : Fin t → ℕ) :
    (signature H w).1 = densityOrder H w :=
  rfl

@[simp]
theorem signature_snd (H : Subgroup (∀ i, F i)) (w : Fin t → ℕ) :
    (signature H w).2 = imageChainSystem H (densityOrder H w) :=
  rfl

theorem reorderedCopy_mem_signature_tableauFamily (H : OddSubdirectFamily F) (w : Fin t → ℕ) :
    reorderedCopy (signature H.1 w).1 H.1 ∈ (signature H.1 w).2.tableauFamily (signature H.1 w).1 :=
  reorderedCopy_mem_tableauFamily H.2.1 H.2.2 _

theorem signature_chain_normal {H : Subgroup (∀ i, F i)} (hH : IsSubdirect H) (w : Fin t → ℕ)
    (i j : Fin t) : ((signature H w).2.chain i j).Normal :=
  imageChainSystem_chain_normal hH _ i j

theorem logb_card_signature_chain_le_densitySequence_mul (H : Subgroup (∀ i, F i))
    {w : Fin t → ℕ} (hw : ∀ i, 0 < w i) {j k : Fin t} (hjk : j ≤ k) :
    Real.logb 2 (Nat.card ((signature H w).2.chain ((signature H w).1 j) k)) ≤
      densitySequence H w (signature H w).1 k * w ((signature H w).1 j) :=
  (isDensityOrder_densityOrder H w).logb_card_imageOver_le_densitySequence_mul hw hjk

theorem logb_card_signature_chain_eq_densitySequence_mul (H : Subgroup (∀ i, F i))
    {w : Fin t → ℕ} (hw : ∀ i, 0 < w i) (k : Fin t) :
    Real.logb 2 (Nat.card ((signature H w).2.chain ((signature H w).1 k) k)) =
      densitySequence H w (signature H w).1 k * w ((signature H w).1 k) :=
  logb_card_imageOver_eq_densitySequence_mul H hw _ k

theorem card_oddSubdirectFamily_le_of_card_tableauFamily_le [∀ i, Finite (F i)] {K : ℕ}
    (hK : ∀ i, Nat.card (F i) ≤ K) (w : Fin t → ℕ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ H : OddSubdirectFamily F,
      (Nat.card ((signature H.1 w).2.tableauFamily (signature H.1 w).1) : ℝ) ≤ B) :
    (Nat.card (OddSubdirectFamily F) : ℝ) ≤ t.factorial * (t + 1) ^ (2 ^ K * t) * B := by
  let sig : OddSubdirectFamily F → Equiv.Perm (Fin t) × ChainSystem F := fun H =>
    signature H.1 w

  have hclass : ∀ q, (Nat.card {H // sig H = q} : ℝ) ≤ B := by
    intro q
    rcases isEmpty_or_nonempty {H // sig H = q} with hq | ⟨⟨H₀, rfl⟩⟩
    · rw [Nat.card_of_isEmpty, Nat.cast_zero]
      exact hB0
    have hmem : ∀ H : {H // sig H = sig H₀},
        reorderedCopy (sig H₀).1 H.1.1 ∈ (sig H₀).2.tableauFamily (sig H₀).1 := by
      rintro ⟨H, hH⟩
      have h : reorderedCopy (sig H).1 H.1 ∈ (sig H).2.tableauFamily (sig H).1 :=
        reorderedCopy_mem_signature_tableauFamily H w
      rw [hH] at h
      exact h
    have hinj : Function.Injective fun H : {H // sig H = sig H₀} =>
        (⟨reorderedCopy (sig H₀).1 H.1.1, hmem H⟩ : (sig H₀).2.tableauFamily (sig H₀).1) :=
      fun H H' h => Subtype.ext (Subtype.ext
        (reorderedCopy_injective (sig H₀).1 (congrArg Subtype.val h)))
    exact (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ hinj)).trans (hB H₀)

  calc (Nat.card (OddSubdirectFamily F) : ℝ)
      = ∑ q, (Nat.card {H // sig H = q} : ℝ) := by
        rw [← Nat.card_congr (Equiv.sigmaFiberEquiv sig), Nat.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _q : Equiv.Perm (Fin t) × ChainSystem F, B := Finset.sum_le_sum fun q _ => hclass q
    _ = Nat.card (Equiv.Perm (Fin t) × ChainSystem F) * B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ t.factorial * (t + 1) ^ (2 ^ K * t) * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB0
        exact_mod_cast card_perm_prod_chainSystem_le F hK

end Erdos1162
end M510

section M536
namespace Erdos1162.AlgebraicNormalForm

section Families

def triangleShearFamily (k : Fin 4) : Finset (Finset (Fin 4)) :=
  insert {k} (Finset.univ.filter fun T => k ∉ T ∧ T.card ≤ 2)

theorem mem_triangleShearFamily {k : Fin 4} {T : Finset (Fin 4)} :
    T ∈ triangleShearFamily k ↔ T = {k} ∨ k ∉ T ∧ T.card ≤ 2 := by
  simp [triangleShearFamily]

theorem card_triangleShearFamily (k : Fin 4) : (triangleShearFamily k).card = 8 := by
  revert k
  decide +kernel

theorem triangleShearFamily_zero : triangleShearFamily 0 = commonShearFamily :=
  rfl

def quadraticShearFamilyOfLabels (P : Finset (Fin 16)) : Finset (Finset (Fin 4)) :=
  Finset.univ.filter fun T => T.card ≤ 1 ∨ ∃ q ∈ P, digitSet q = T

theorem mem_quadraticShearFamilyOfLabels {P : Finset (Fin 16)} {T : Finset (Fin 4)} :
    T ∈ quadraticShearFamilyOfLabels P ↔ T.card ≤ 1 ∨ ∃ q ∈ P, digitSet q = T := by
  simp [quadraticShearFamilyOfLabels]

end Families

section Antichains

private def pairsBelow (a b c d : Fin 16) : Finset (Fin 16) :=
  Finset.univ.filter fun q => (digitSet q).card = 2 ∧
    (digitSet q ⊆ digitSet a ∨ digitSet q ⊆ digitSet b ∨ digitSet q ⊆ digitSet c ∨
      digitSet q ⊆ digitSet d)

set_option synthInstance.maxSize 1024 in

private theorem shearFamily_cases_of_four :
    ∀ a b c d : Fin 16,
      (¬digitSet a ⊆ digitSet b ∧ ¬digitSet b ⊆ digitSet a) →
      (¬digitSet a ⊆ digitSet c ∧ ¬digitSet c ⊆ digitSet a) →
      (¬digitSet a ⊆ digitSet d ∧ ¬digitSet d ⊆ digitSet a) →
      (¬digitSet b ⊆ digitSet c ∧ ¬digitSet c ⊆ digitSet b) →
      (¬digitSet b ⊆ digitSet d ∧ ¬digitSet d ⊆ digitSet b) →
      (¬digitSet c ⊆ digitSet d ∧ ¬digitSet d ⊆ digitSet c) →
      (digitSet a).card ≠ 1 →
      (4 ≤ (pairsBelow a b c d).card ∧
        ∀ x : Fin 16, (digitSet x).card ≤ 1 →
          digitSet x ⊆ digitSet a ∨ digitSet x ⊆ digitSet b ∨ digitSet x ⊆ digitSet c ∨
            digitSet x ⊆ digitSet d) ∨
      ∃ k : Fin 4, ∀ x : Fin 16, (digitSet x = {k} ∨ k ∉ digitSet x ∧ (digitSet x).card ≤ 2) →
        digitSet x ⊆ digitSet a ∨ digitSet x ⊆ digitSet b ∨ digitSet x ⊆ digitSet c ∨
          digitSet x ⊆ digitSet d := by
  decide +kernel

theorem shearFamily_cases_of_isAntichain {G : Set (Fin 16)}
    (hG : ∀ a ∈ G, ∀ b, digitSet b ⊆ digitSet a → b ∈ G) {Y : Finset (Fin 16)}
    (hYG : (Y : Set (Fin 16)) ⊆ G) (hY : 4 ≤ Y.card)
    (hYanti : IsAntichain (fun a b => digitSet a ⊆ digitSet b) (Y : Set (Fin 16))) :
    (∀ y ∈ Y, (digitSet y).card = 1) ∨
      (∃ P : Finset (Fin 16), 4 ≤ P.card ∧ (∀ q ∈ P, (digitSet q).card = 2) ∧
        ∀ b, digitSet b ∈ quadraticShearFamilyOfLabels P → b ∈ G) ∨
      ∃ k : Fin 4, ∀ b, digitSet b ∈ triangleShearFamily k → b ∈ G := by
  by_cases hall : ∀ y ∈ Y, (digitSet y).card = 1
  · exact Or.inl hall
  push Not at hall
  obtain ⟨a, haY, ha⟩ := hall
  have h3 : 2 < (Y.erase a).card := by
    rw [Finset.card_erase_of_mem haY]
    omega
  obtain ⟨b, c, d, hb, hc, hd, hbc, hbd, hcd⟩ := Finset.two_lt_card_iff.mp h3
  rw [Finset.mem_erase] at hb hc hd

  have hinc {x y : Fin 16} (hx : x ∈ Y) (hy : y ∈ Y) (hxy : x ≠ y) :
      ¬digitSet x ⊆ digitSet y ∧ ¬digitSet y ⊆ digitSet x :=
    ⟨hYanti (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy,
      hYanti (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hx) (Ne.symm hxy)⟩

  have hbelow (x : Fin 16) (hx : digitSet x ⊆ digitSet a ∨ digitSet x ⊆ digitSet b ∨
      digitSet x ⊆ digitSet c ∨ digitSet x ⊆ digitSet d) : x ∈ G := by
    rcases hx with hx | hx | hx | hx
    · exact hG a (hYG (Finset.mem_coe.mpr haY)) x hx
    · exact hG b (hYG (Finset.mem_coe.mpr hb.2)) x hx
    · exact hG c (hYG (Finset.mem_coe.mpr hc.2)) x hx
    · exact hG d (hYG (Finset.mem_coe.mpr hd.2)) x hx
  rcases shearFamily_cases_of_four a b c d (hinc haY hb.2 (Ne.symm hb.1))
      (hinc haY hc.2 (Ne.symm hc.1)) (hinc haY hd.2 (Ne.symm hd.1)) (hinc hb.2 hc.2 hbc)
      (hinc hb.2 hd.2 hbd) (hinc hc.2 hd.2 hcd) ha with ⟨hcard, hsmall⟩ | ⟨k, hk⟩
  · refine Or.inr (Or.inl ⟨pairsBelow a b c d, hcard, fun q hq => ?_, fun x hx => ?_⟩)
    · exact (Finset.mem_filter.mp hq).2.1
    · rcases mem_quadraticShearFamilyOfLabels.mp hx with hx | ⟨q, hq, hqx⟩
      · exact hbelow x (hsmall x hx)
      · rw [digitSet_inj.mp hqx] at hq
        exact hbelow x (Finset.mem_filter.mp hq).2.2
  · exact Or.inr (Or.inr ⟨k, fun x hx => hbelow x (hk x (mem_triangleShearFamily.mp hx))⟩)

end Antichains

end Erdos1162.AlgebraicNormalForm
end M536

section M551
namespace Erdos1162.AlgebraicNormalForm

open TwoLayerMonomial BinaryHeadThreeTopPaths

def labelStep (labels : Fin 3 → Fin 16) : HeadMove → TwoLayerMonomial → Option TwoLayerMonomial
  | .deletion i, (ℓ, a) => (headStep (.deletion i) a).map fun b => (ℓ, b)
  | .target, (ℓ, a) => (headStep .target a).map fun b => (ℓ, b)
  | .shear k, (ℓ, a) =>
    if ℓ = .upper ∧ Disjoint (digitSet (labels k)) (digitSet a) then
      some (.lower, digitUnion a (labels k))
    else none

variable {labels : Fin 3 → Fin 16}

theorem labelStep_deletion (i : Fin 4) (ℓ : Layer) (a : Fin 16) :
    labelStep labels (.deletion i) (ℓ, a) =
      if i ∈ digitSet a then some (ℓ, digitErase a i) else none := by
  simp only [labelStep, headStep_deletion]
  split_ifs <;> rfl

private theorem extraTarget_eq_shearTarget :
    ∀ a : Fin 16, 0 ∈ digitSet a → 3 ∉ digitSet a → extraTarget a = shearTarget a := by
  decide +kernel

theorem labelStep_target (ℓ : Layer) (a : Fin 16) :
    labelStep labels .target (ℓ, a) =
      if 0 ∈ digitSet a ∧ 3 ∉ digitSet a then some (ℓ, shearTarget a) else none := by
  simp only [labelStep, headStep_target]
  split_ifs with h
  · rw [extraTarget_eq_shearTarget a h.1 h.2]
    rfl
  · rfl

theorem labelStep_shear (k : Fin 3) (ℓ : Layer) (a : Fin 16) :
    labelStep labels (.shear k) (ℓ, a) =
      if ℓ = .upper ∧ Disjoint (digitSet (labels k)) (digitSet a) then
        some (.lower, digitUnion a (labels k))
      else none :=
  rfl

def labelPositionStep (labels : Fin 3 → Fin 16) (o : HeadMove) (x : Fin (16 + 16)) :
    Option (Fin (16 + 16)) :=
  (labelStep labels o (positionEquiv.symm x)).map position

theorem labelPositionStep_position (o : HeadMove) (m : TwoLayerMonomial) :
    labelPositionStep labels o (position m) = (labelStep labels o m).map position := by
  rw [labelPositionStep, ← coe_positionEquiv, Equiv.symm_apply_apply]

end Erdos1162.AlgebraicNormalForm
end M551

section M552
namespace Erdos1162.AlgebraicNormalForm

open BinaryHeadThreeTopPaths

def unrelatedTriple : Fin 36 → Fin 3 → Fin 16 :=
  ![![1, 2, 4], ![1, 2, 12], ![1, 4, 10], ![1, 6, 10], ![1, 6, 12], ![1, 10, 12], ![2, 4, 8],
    ![2, 4, 9], ![2, 5, 9], ![2, 9, 12], ![3, 4, 9], ![3, 5, 6], ![3, 5, 9], ![3, 5, 14],
    ![3, 6, 9], ![3, 6, 12], ![3, 6, 13], ![3, 9, 12], ![3, 9, 14], ![3, 13, 14], ![4, 9, 10],
    ![5, 6, 9], ![5, 6, 10], ![5, 6, 11], ![5, 9, 10], ![5, 9, 14], ![5, 11, 14], ![6, 9, 10],
    ![6, 9, 12], ![6, 10, 12], ![6, 10, 13], ![6, 11, 12], ![6, 11, 13], ![7, 11, 13],
    ![9, 10, 12], ![11, 13, 14]]

private theorem unrelatedTriple_spec :
    ∀ c : Fin 36, unrelatedTriple c 0 < unrelatedTriple c 1 ∧
      unrelatedTriple c 1 < unrelatedTriple c 2 ∧
      IncompRel HeadRaises (unrelatedTriple c 0) (unrelatedTriple c 1) ∧
      IncompRel HeadRaises (unrelatedTriple c 0) (unrelatedTriple c 2) ∧
      IncompRel HeadRaises (unrelatedTriple c 1) (unrelatedTriple c 2) := by
  decide +kernel

private theorem exists_unrelatedTriple_eq_of_lt :
    ∀ x y z : Fin 16, x < y → y < z → IncompRel HeadRaises x y →
      IncompRel HeadRaises x z → IncompRel HeadRaises y z →
      ∃ c : Fin 36,
        unrelatedTriple c 0 = x ∧ unrelatedTriple c 1 = y ∧ unrelatedTriple c 2 = z := by
  decide +kernel

theorem exists_unrelatedTriple_eq_iff {x y z : Fin 16} :
    (∃ c : Fin 36, unrelatedTriple c 0 = x ∧ unrelatedTriple c 1 = y ∧ unrelatedTriple c 2 = z) ↔
      x < y ∧ y < z ∧ IncompRel HeadRaises x y ∧ IncompRel HeadRaises x z ∧
        IncompRel HeadRaises y z := by
  constructor
  · rintro ⟨c, rfl, rfl, rfl⟩
    exact unrelatedTriple_spec c
  · rintro ⟨hxy, hyz, h₁, h₂, h₃⟩
    exact exists_unrelatedTriple_eq_of_lt x y z hxy hyz h₁ h₂ h₃

theorem strictMono_unrelatedTriple :
    StrictMono fun c =>
      toLex (unrelatedTriple c 0, toLex (unrelatedTriple c 1, unrelatedTriple c 2)) := by
  rw [Fin.strictMono_iff_lt_succ]
  decide +kernel

private theorem exists_unrelatedTriple_subset_of_incompRel :
    ∀ x y z : Fin 16, IncompRel HeadRaises x y → IncompRel HeadRaises x z →
      IncompRel HeadRaises y z →
      ∃ c : Fin 36, ∀ k,
        unrelatedTriple c k = x ∨ unrelatedTriple c k = y ∨ unrelatedTriple c k = z := by
  decide +kernel

theorem exists_unrelatedTriple_mem {Y : Finset (Fin 16)} (hY : 3 ≤ Y.card)
    (hYanti : IsAntichain HeadRaises (Y : Set (Fin 16))) :
    ∃ c : Fin 36, ∀ k, unrelatedTriple c k ∈ Y := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hY
  have hinc {a b : Fin 16} (ha : a ∈ Y) (hb : b ∈ Y) (hab : a ≠ b) :
      IncompRel HeadRaises a b :=
    ⟨hYanti (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab,
      hYanti (Finset.mem_coe.mpr hb) (Finset.mem_coe.mpr ha) (Ne.symm hab)⟩
  obtain ⟨c, hc⟩ := exists_unrelatedTriple_subset_of_incompRel x y z (hinc hx hy hxy)
    (hinc hx hz hxz) (hinc hy hz hyz)
  refine ⟨c, fun k => ?_⟩
  rcases hc k with h | h | h <;> rw [h]
  exacts [hx, hy, hz]

end Erdos1162.AlgebraicNormalForm
end M552

section M570
open Equiv MulAction

namespace Erdos1162

private theorem orbit_card_le_of_coordinate_lifts {G H X Y Z : Type*} [Group G] [Group H]
    [MulAction G X] [MulAction H Y] [Finite X] (x : X) (y : Y)
    (label : X → Z) (embed : Y ↪ Z)
    (lift : ∀ h : H, ∃ g : G, label (g • x) = embed (h • y)) :
    Nat.card (orbit H y) ≤ Nat.card (orbit G x) := by
  classical
  have hl (z : orbit H y) : ∃ w : orbit G x, label w.val = embed z.val := by
    obtain ⟨h,hh⟩ := z.property
    obtain ⟨g,hg⟩ := lift h
    exact ⟨⟨g • x,mem_orbit x g⟩,hg.trans (congrArg embed hh)⟩
  choose f hf using hl
  refine Nat.card_le_card_of_injective f fun z w h => Subtype.ext (embed.injective ?_)
  rw [← hf z,← hf w,h]

namespace FactorLabelChart

variable {b a d : ℕ} {K : Subgroup (Perm (Fin b))} {B : Subgroup (Perm (Fin a))}
    {O : Subgroup (Perm (Fin d))} {h : a+d ≤ b}

theorem binary_orbit_card_le (C : FactorLabelChart K B O h) {x : Fin b} {i : Fin a}
    (hx : (C.labels x).2.1 = factorLabelEmbedding (by omega : a ≤ b) i) :
    Nat.card (orbit B i) ≤ Nat.card (orbit K x) := by
  refine orbit_card_le_of_coordinate_lifts x i (fun x => (C.labels x).2.1)
    (factorLabelEmbedding (by omega : a ≤ b)) ?_
  intro p
  obtain ⟨g,hg⟩ := C.pair_surjective (p,1)
  refine ⟨g,?_⟩
  have he := congrArg (fun z : Fin (b+1) × Fin (b+1) × Fin (b+1) => z.2.1)
    (C.equivariant g x)
  change (C.labels (g.val x)).2.1 = _ at he
  change (C.labels (g.val x)).2.1 =
    factorLabelEmbedding (by omega : a ≤ b) (p.val i)
  simpa only [moveFactorLabel,hg,hx,Perm.viaEmbedding_apply] using he

theorem odd_orbit_card_le (C : FactorLabelChart K B O h) {x : Fin b} {i : Fin d}
    (hx : (C.labels x).2.2 = factorLabelEmbedding (by omega : d ≤ b) i) :
    Nat.card (orbit O i) ≤ Nat.card (orbit K x) := by
  refine orbit_card_le_of_coordinate_lifts x i (fun x => (C.labels x).2.2)
    (factorLabelEmbedding (by omega : d ≤ b)) ?_
  intro o
  obtain ⟨g,hg⟩ := C.pair_surjective (1,o)
  refine ⟨g,?_⟩
  have he := congrArg (fun z : Fin (b+1) × Fin (b+1) × Fin (b+1) => z.2.2)
    (C.equivariant g x)
  change (C.labels (g.val x)).2.2 = _ at he
  change (C.labels (g.val x)).2.2 =
    factorLabelEmbedding (by omega : d ≤ b) (o.val i)
  simpa only [moveFactorLabel,hg,hx,Perm.viaEmbedding_apply] using he

theorem cutoff_factors {T : ℕ} (C : FactorLabelChart K B O h) (hK : HasOrbitCutoff T K)
    (hB : ∀ i : Fin a, ∃ x, (C.labels x).2.1 = factorLabelEmbedding (by omega : a ≤ b) i)
    (hO : ∀ i : Fin d, ∃ x, (C.labels x).2.2 = factorLabelEmbedding (by omega : d ≤ b) i) :
    HasOrbitCutoff T B ∧ HasOrbitCutoff T O := by
  constructor
  · intro i
    obtain ⟨x,hx⟩ := hB i
    exact (C.binary_orbit_card_le hx).trans_lt (hK x)
  · intro i
    obtain ⟨x,hx⟩ := hO i
    exact (C.odd_orbit_card_le hx).trans_lt (hK x)

end FactorLabelChart

end Erdos1162
end M570

section M573
namespace Erdos1162

open MulAction

universe u

private lemma sq_le_three_pow_sub_one {p : ℕ} (hp : 3 ≤ p) : p ^ 2 ≤ 3 ^ (p - 1) := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [show m + 1 - 1 = m - 1 + 1 by omega, pow_succ 3 (m - 1)]
    nlinarith

theorem card_sq_le_three_pow_of_isPGroup {G Y : Type*} [Group G] [Finite G] [MulAction G Y]
    [Finite Y] [FaithfulSMul G Y] {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hG : IsPGroup p G) :
    Nat.card G ^ 2 ≤ 3 ^ Nat.card Y := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hG

  have hinj : Function.Injective (toPermHom G Y) := by
    rw [coe_toPermHom]
    exact toPerm_injective
  have hdvd := Subgroup.card_dvd_of_injective (toPermHom G Y) hinj
  rw [Nat.card_perm, hk] at hdvd

  have hkY : k * (p - 1) ≤ Nat.card Y := by
    rw [← Nat.le_div_iff_mul_le (by omega)]
    exact ((hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hdvd).trans
      (Nat.factorization_factorial_le_div_pred hp _)
  calc Nat.card G ^ 2 = (p ^ 2) ^ k := by rw [hk, ← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (3 ^ (p - 1)) ^ k := Nat.pow_le_pow_left (sq_le_three_pow_sub_one hp3) k
    _ = 3 ^ (k * (p - 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 3 ^ Nat.card Y := Nat.pow_le_pow_right (by norm_num) hkY

private theorem card_sq_le_three_pow_card_quotient (n : ℕ) :
    ∀ (G : Type u) [Group G] [Finite G] [Group.IsNilpotent G], Nat.card G = n → Odd n →
      ∀ (H : Subgroup G) [FaithfulSMul G (G ⧸ H)], Nat.card G ^ 2 ≤ 3 ^ Nat.card (G ⧸ H) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ _ hn hodd H _
  subst hn
  rcases subsingleton_or_nontrivial G with _ | _
  · rw [Nat.card_of_subsingleton (1 : G), one_pow]
    exact Nat.one_le_pow _ _ (by norm_num)
  rcases isPGroup_or_exists_mulEquiv_prod G with ⟨p, hp, hpG, hpg⟩ | ⟨P, O, _, _, hPO, ⟨e⟩⟩
  · 
    obtain ⟨k, hk⟩ : Odd p := hodd.of_dvd_nat hpG
    exact card_sq_le_three_pow_of_isPGroup hp (by have := hp.two_le; omega) hpg
  · 
    obtain ⟨HP, HO, _, _, hcard⟩ := exists_faithfulSMul_quotient_of_mulEquiv_prod (Y := G ⧸ H) e hPO
    have hGPO : Nat.card G = Nat.card P * Nat.card O := by
      rw [Nat.card_congr e.toEquiv, Nat.card_prod]
    rw [hGPO] at hodd
    obtain ⟨hPodd, hOodd⟩ := Nat.odd_mul.mp hodd
    have hP1 : 1 < Nat.card P := Finite.one_lt_card
    have hO1 : 1 < Nat.card O := Finite.one_lt_card
    have ha : 3 ≤ Nat.card (P ⧸ HP) := three_le_card_of_odd hPodd
    have hb : 3 ≤ Nat.card (O ⧸ HO) := three_le_card_of_odd hOodd
    have hPb := ih (Nat.card P) (by rw [hGPO]; nlinarith) P rfl hPodd HP
    have hOb := ih (Nat.card O) (by rw [hGPO]; nlinarith) O rfl hOodd HO
    calc Nat.card G ^ 2 = Nat.card P ^ 2 * Nat.card O ^ 2 := by rw [hGPO, mul_pow]
      _ ≤ 3 ^ Nat.card (P ⧸ HP) * 3 ^ Nat.card (O ⧸ HO) := Nat.mul_le_mul hPb hOb
      _ ≤ 3 ^ (Nat.card (P ⧸ HP) * Nat.card (O ⧸ HO)) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      _ = 3 ^ Nat.card (G ⧸ H) := by rw [hcard]

theorem card_sq_le_three_pow {G : Type u} {Y : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] [MulAction G Y] [Nonempty Y] [FaithfulSMul G Y] [IsPretransitive G Y]
    (hG : Odd (Nat.card G)) : Nat.card G ^ 2 ≤ 3 ^ Nat.card Y := by
  obtain ⟨H, _, hH⟩ := exists_faithfulSMul_quotient_card_eq (G := G) (Y := Y)
  rw [← hH]
  exact card_sq_le_three_pow_card_quotient _ G rfl hG H

theorem logb_card_le_logb_three_div_two_mul_card {G : Type u} {Y : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] [MulAction G Y] [Nonempty Y] [FaithfulSMul G Y] [IsPretransitive G Y]
    (hG : Odd (Nat.card G)) :
    Real.logb 2 (Nat.card G) ≤ Real.logb 2 3 / 2 * Nat.card Y := by
  have h : (Nat.card G : ℝ) ^ 2 ≤ (3 : ℝ) ^ Nat.card Y := by
    exact_mod_cast card_sq_le_three_pow (Y := Y) hG
  have hG0 : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos hG0 2) h
  rw [Real.logb_pow, Real.logb_pow] at hlog
  push_cast at hlog
  linarith

end Erdos1162
end M573

section M578
open Equiv Filter MulAction
namespace Erdos1162

theorem HasOrbitCutoff.mono {n T : ℕ} {G H : Subgroup (Perm (Fin n))} (hH : HasOrbitCutoff T H)
    (hGH : G ≤ H) : HasOrbitCutoff T G := by
  intro x
  have hsub : orbit G x ⊆ orbit H x := by
    rintro _ ⟨g, rfl⟩
    exact ⟨⟨g.val, hGH g.property⟩, rfl⟩
  exact (Nat.card_mono (Set.toFinite _) hsub).trans_lt (hH x)

namespace BoundedOrbitCount

abbrev Family (C b : ℕ) := {G : Subgroup (Perm (Fin b)) // HasOrbitCutoff C G}

abbrev SolubleOrbitFamily (C b : ℕ) :=
  {G : Subgroup (Perm (Fin b)) // Group.IsSolvable G ∧ HasOrbitCutoff C G}

abbrev NilpotentOrbitFamily (C b : ℕ) :=
  {G : Subgroup (Perm (Fin b)) // Group.IsNilpotent G ∧ HasOrbitCutoff C G}

def NilpotentGeneration (C K : ℕ) : Prop :=
  ∀ (b : ℕ) (G : Subgroup (Perm (Fin b))), Group.IsSolvable G → HasOrbitCutoff C G →
    ∃ (N : Subgroup G) (S : Finset G), Group.IsNilpotent N ∧ S.card ≤ K*Nat.sqrt (2*b) ∧
      Subgroup.closure ((S : Set G) ∪ N) = ⊤

def SolubleGeneration (C D : ℕ) : Prop :=
  ∀ (b : ℕ) (G : Subgroup (Perm (Fin b))), HasOrbitCutoff C G →
    ∃ (K : Subgroup G) (S : Finset G), Group.IsSolvable K ∧ S.card ≤ D*(Nat.log 2 (b+2)+1) ∧
      Subgroup.closure ((S : Set G) ∪ K) = ⊤

private theorem exists_eq_closure_of_closure_eq_top {G : Type*} [Group G] {H : Subgroup G}
    {K : Subgroup H} {S : Finset H} {l : ℕ} (hS : S.card ≤ l)
    (hgen : Subgroup.closure ((S : Set H) ∪ K) = ⊤) :
    ∃ T : Set G, T.ncard ≤ l ∧ H = Subgroup.closure ((K.map H.subtype : Set G) ∪ T) := by
  have h := congrArg (Subgroup.map H.subtype) hgen
  rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.range_subtype,
    Set.image_union] at h
  refine ⟨H.subtype '' S, (Set.ncard_image_le S.finite_toSet).trans
    ((Set.ncard_coe_finset S).trans_le hS), ?_⟩
  rw [Subgroup.coe_map, Set.union_comm, h]

theorem finite_count (C D K b : ℕ) (hg : SolubleGeneration C D) (hn : NilpotentGeneration C K) :
    Nat.card (Family C b) ≤ Nat.card (NilpotentOrbitFamily C b) *
      b.factorial^(D*(Nat.log 2 (b+2)+1) + K*Nat.sqrt (2*b)) := by
  have ha : Nat.card (Family C b) ≤ Nat.card (SolubleOrbitFamily C b) *
      b.factorial^(D*(Nat.log 2 (b+2)+1)) := by
    have h := card_le_card_mul_card_pow_of_eq_closure (⊤ : Subgroup (Perm (Fin b)))
      {J | Group.IsSolvable J ∧ HasOrbitCutoff C J} (D*(Nat.log 2 (b+2)+1))
      (H := fun x : Family C b => x.val) Subtype.val_injective (fun _ => le_top)
    rw [Subgroup.card_top,Nat.card_perm,Nat.card_fin] at h
    apply h
    intro x
    obtain ⟨K,S,hK,hS,hgen⟩ := hg b x.val x.property
    let : Group.IsSolvable K := hK
    refine ⟨K.map x.val.subtype,⟨?_,x.property.mono (Subgroup.map_subtype_le _)⟩,
      exists_eq_closure_of_closure_eq_top hS hgen⟩
    exact Group.isSolvable_of_isSolvable_injective
      (f := (K.equivMapOfInjective x.val.subtype Subtype.val_injective).symm.toMonoidHom)
      (K.equivMapOfInjective x.val.subtype Subtype.val_injective).symm.injective
  have hb : Nat.card (SolubleOrbitFamily C b) ≤ Nat.card (NilpotentOrbitFamily C b) *
      b.factorial^(K*Nat.sqrt (2*b)) := by
    have h := card_le_card_mul_card_pow_of_eq_closure (⊤ : Subgroup (Perm (Fin b)))
      {J | Group.IsNilpotent J ∧ HasOrbitCutoff C J} (K*Nat.sqrt (2*b))
      (H := fun x : SolubleOrbitFamily C b => x.val) Subtype.val_injective (fun _ => le_top)
    rw [Subgroup.card_top,Nat.card_perm,Nat.card_fin] at h
    apply h
    intro x
    obtain ⟨K,S,hK,hS,hgen⟩ := hn b x.val x.property.1 x.property.2
    let : Group.IsNilpotent K := hK
    refine ⟨K.map x.val.subtype,⟨?_,x.property.2.mono (Subgroup.map_subtype_le _)⟩,
      exists_eq_closure_of_closure_eq_top hS hgen⟩
    exact Group.nilpotent_of_mulEquiv (K.equivMapOfInjective x.val.subtype Subtype.val_injective)
  apply ha.trans ((Nat.mul_le_mul_right _ hb).trans_eq ?_)
  rw [pow_add]
  ring

private theorem eventually_log_square (D : ℕ) :
    ∀ᶠ w : ℕ in atTop, D * (Nat.log 2 w + 1)^2 ≤ w := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp ((tendsto_pow_const_div_const_pow_of_one_lt 2
    (by norm_num : (1:ℝ) < 2)).eventually_lt_const (show (0:ℝ) < 1/(4*(D+1)) by positivity))
  filter_upwards [eventually_ge_atTop (2^(j+1) : ℕ)] with w hw
  have hwpos : 0 < w := lt_of_lt_of_le (Nat.two_pow_pos _) hw
  let l := Nat.log 2 w
  have hl : j+1 ≤ l := (Nat.le_log_iff_pow_le (by decide) hwpos.ne').mpr hw
  have h := hj l (by omega)
  change (l:ℝ)^2 / 2^l < 1 / (4*((D:ℝ)+1)) at h
  have he := (div_lt_div_iff₀ (by positivity : (0:ℝ)<2^l) (by positivity)).mp h
  have hnat : 4*(D+1)*l^2 ≤ 2^l := by exact_mod_cast (by linarith : (4*((D:ℝ)+1))*(l:ℝ)^2 ≤ 2^l)
  apply le_trans _ (Nat.pow_log_le_self 2 hwpos.ne')
  change D * (l+1)^2 ≤ 2^l
  apply le_trans _ hnat
  have hsq : (l+1)^2 ≤ 4*l^2 := by nlinarith only [hl, Nat.mul_le_mul hl hl, Nat.zero_le j, Nat.zero_le (j*j)]
  nlinarith only [Nat.mul_le_mul_left D hsq, Nat.zero_le (l*l)]

private theorem log_le_scaled_sqrt (u : ℝ) (hu : 0 < u) :
    ∀ᶠ b : ℕ in atTop, ((Nat.log 2 (b+2)+1:ℕ):ℝ) ≤ u*Real.sqrt b := by
  let T := ⌈2/u^2⌉₊
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_log_square T)
  filter_upwards [eventually_ge_atTop (max N 2)] with b hb
  let L := Nat.log 2 (b+2)+1
  have hn : T*L^2 ≤ b+2 := hN _ (by omega)
  have hcast : (T:ℝ)*(L:ℝ)^2 ≤ (b:ℝ)+2 := by exact_mod_cast hn
  have ht := (div_le_iff₀ (sq_pos_of_pos hu)).mp (Nat.le_ceil (2/u^2))
  have hb₂ : (2:ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
  have hs := Real.sq_sqrt (Nat.cast_nonneg b : (0:ℝ) ≤ b)
  change (L:ℝ) ≤ u*Real.sqrt b
  have hmul := mul_le_mul_of_nonneg_right hcast (sq_nonneg u)
  have ht' := mul_le_mul_of_nonneg_right ht (sq_nonneg (L:ℝ))
  have hh := mul_le_mul_of_nonneg_right hb₂ (sq_nonneg u)
  have hsq : (L:ℝ)^2 ≤ (u*Real.sqrt b)^2 := by
    rw [mul_pow,hs]
    dsimp only [T] at hmul
    nlinarith only [hmul,ht',hh]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq

theorem coarse_of_nilpotent (C D K : ℕ) (hg : SolubleGeneration C D) (hn : NilpotentGeneration C K) (A : ℝ) (hA : 0 ≤ A)
    (hnil : ∀ b : ℕ, (Nat.card (NilpotentOrbitFamily C b):ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16 + A*b*Real.logb 2 (b+2))) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ b : ℕ in atTop, (Nat.card (Family C b):ℝ) ≤ (2:ℝ)^((1/16+δ)*(b:ℝ)^2) := by
  let V : ℝ := A + D + 2*K + 1
  have hv : 0 < V := by dsimp [V]; positivity
  let u := min 1 (δ/V)
  have hu : 0 < u := lt_min zero_lt_one (div_pos hδ hv)
  have hu₁ : u ≤ 1 := min_le_left ..
  have huδ : u*V ≤ δ := (le_div_iff₀ hv).mp (min_le_right ..)
  filter_upwards [log_le_scaled_sqrt u hu,eventually_ge_atTop 2] with b hL hb
  let L := Nat.log 2 (b+2)+1
  have hb₂ : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hnat : b+2 ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide) _).le
  have hlb : Real.logb 2 ((b:ℝ)+2) ≤ L := by
    apply (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast hnat
  have hfact : b.factorial ≤ 2^(b*L) := by
    apply b.factorial_le_pow.trans
    rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (by omega : b ≤ 2^L) b
  let t := D*L+K*Nat.sqrt (2*b)
  have h := (finite_count C D K b hg hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfact t))
  have h' : (Nat.card (Family C b):ℝ) ≤ (Nat.card (NilpotentOrbitFamily C b):ℝ)*
      (2:ℝ)^((b*L)*t : ℕ) := by
    rw [pow_mul]
    exact_mod_cast h
  apply h'.trans ((mul_le_mul_of_nonneg_right (hnil b) (by positivity)).trans ?_)
  rw [← Real.rpow_natCast (2:ℝ) (b*L*t),← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hs := Real.sq_sqrt (Nat.cast_nonneg b : (0:ℝ) ≤ b)
  have hs₂ : ((Nat.sqrt (2*b):ℕ):ℝ) ≤ 2*Real.sqrt b := by
    have hq : ((Nat.sqrt (2*b):ℕ):ℝ)^2 ≤ 2*(b:ℝ) := by
      rw [pow_two]
      exact_mod_cast Nat.sqrt_le (2*b)
    nlinarith [Real.sqrt_nonneg (b:ℝ)]
  have hsb : Real.sqrt (b:ℝ) ≤ b := by nlinarith [sq_nonneg ((b:ℝ)-1),Real.sqrt_nonneg (b:ℝ)]
  change (L:ℝ) ≤ u*Real.sqrt b at hL
  have hLs : (L:ℝ) ≤ Real.sqrt b := hL.trans (by simpa using mul_le_mul_of_nonneg_right hu₁ (Real.sqrt_nonneg _))
  have ht : (t:ℝ) ≤ ((D:ℝ)+2*K)*Real.sqrt b := by
    dsimp only [t]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hLs (Nat.cast_nonneg D),
      mul_le_mul_of_nonneg_left hs₂ (Nat.cast_nonneg K)]
  have htL := mul_le_mul hL ht (Nat.cast_nonneg t) (by positivity)
  have hlog := hlb.trans (hL.trans (mul_le_mul_of_nonneg_left hsb hu.le))
  have hh : A*Real.logb 2 ((b:ℝ)+2) + (L:ℝ)*t ≤ δ*b := by
    dsimp only [V] at huδ
    nlinarith only [mul_le_mul_of_nonneg_left hlog hA,htL,
      congrArg (fun z : ℝ => u*((D:ℝ)+2*K)*z) hs,
      mul_le_mul_of_nonneg_right huδ (Nat.cast_nonneg b),mul_nonneg hu.le (Nat.cast_nonneg b)]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg b)]

end BoundedOrbitCount
end Erdos1162
end M578

noncomputable section M612
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

namespace WreathProduct

private theorem symm_smul_of_equivariant {Q Q' I I' : Type*} [Group Q] [Group Q']
    [MulAction Q I] [MulAction Q' I'] (eQ : Q ≃* Q') (eI : I ≃ I')
    (hQ : ∀ q i, eI (q • i) = eQ q • eI i) (q : Q) (j : I') :
    eI.symm (eQ q • j) = q • eI.symm j :=
  eI.injective (by rw [Equiv.apply_symm_apply, hQ, Equiv.apply_symm_apply])

variable {D D' Q Q' I I' : Type*} [Group D] [Group D'] [Group Q] [Group Q']
variable [MulAction Q I] [MulAction Q' I'] (eD : D ≃* D') (eQ : Q ≃* Q') (eI : I ≃ I')
variable (hQ : ∀ q i, eI (q • i) = eQ q • eI i)

def relabelEquiv : WreathProduct D Q I ≃* WreathProduct D' Q' I' where
  toFun w := ⟨fun j ↦ eD (w.left (eI.symm j)), eQ w.right⟩
  invFun w := ⟨fun i ↦ eD.symm (w.left (eI i)), eQ.symm w.right⟩
  left_inv w := SemidirectProduct.ext (funext fun i ↦ by simp) (eQ.symm_apply_apply w.right)
  right_inv w := SemidirectProduct.ext (funext fun j ↦ by simp) (eQ.apply_symm_apply w.right)
  map_mul' v w := by
    refine SemidirectProduct.ext (funext fun j ↦ ?_) (map_mul eQ v.right w.right)
    simp only [WreathProduct.mul_left_apply, map_mul, ← map_inv eQ,
      symm_smul_of_equivariant eQ eI hQ]

theorem prodCongr_smul_relabelEquiv {Y Y' : Type*} [MulAction D Y] [MulAction D' Y']
    (eY : Y ≃ Y') (hD : ∀ d y, eY (d • y) = eD d • eY y)
    (w : WreathProduct D Q I) (q : Y × I) :
    Equiv.prodCongr eY eI (w • q) = relabelEquiv eD eQ eI hQ w • Equiv.prodCongr eY eI q := by
  obtain ⟨y, i⟩ := q
  refine Prod.ext ?_ (hQ w.right i)
  simp [relabelEquiv, ← hQ, hD]

end WreathProduct

def numberedWreathPermHom {r s w : ℕ} (B : Subgroup (Perm (Fin r))) (T : Subgroup (Perm (Fin s)))
    (ε : Fin w ≃ Fin r × Fin s) : WreathProduct B T (Fin s) →* Perm (Fin w) :=
  ε.symm.permCongrHom.toMonoidHom.comp (WreathProduct.toPerm B T (Fin s) (Fin r))

namespace IsMinimalBlock

variable {w : ℕ} {U : Subgroup (Perm (Fin w))} [IsPretransitive U (Fin w)] {x : Fin w}
variable {B : Set (Fin w)} (hB : IsMinimalBlock U x B)

abbrev finBaseGroup (_ : IsMinimalBlock U x B) : Subgroup (Perm (Fin (Nat.card B))) :=
  numberedGroup (inducedGroup (stabilizer U B) B) (Finite.equivFin B)

abbrev finTopGroup (_ : IsMinimalBlock U x B) :
    Subgroup (Perm (Fin (Nat.card (blockSystem U B)))) :=
  numberedGroup (inducedGroup U (blockSystem U B)) (Finite.equivFin (blockSystem U B))

omit [IsPretransitive U (Fin w)] in
theorem card_finBaseGroup :
    Nat.card hB.finBaseGroup = Nat.card (inducedGroup (stabilizer U B) B) :=
  card_numberedGroup

omit [IsPretransitive U (Fin w)] in
theorem finTopGroup_pretransitive :
    IsPretransitive hB.finTopGroup (Fin (Nat.card (blockSystem U B))) :=
  inferInstance

theorem exists_locallyFull_fin_wreath_chart :
    ∃ L : Subgroup (WreathProduct hB.finBaseGroup hB.finTopGroup
        (Fin (Nat.card (blockSystem U B)))),
      L.map WreathProduct.rightHom = ⊤ ∧
        WreathProduct.SurjectiveOnBlockStabilizers L.subtype ∧
        ∃ e : Fin w ≃ Fin (Nat.card B) × Fin (Nat.card (blockSystem U B)),
          L.map (numberedWreathPermHom _ _ e) = U ∧ Group.rank L = Group.rank U := by
  let S := hB.canonicalLabelling
  obtain ⟨g⟩ : Nonempty (Transversal U S.baseLabel) := inferInstance
  let eF := Finite.equivFin B
  let eB := Finite.equivFin (blockSystem U B)
  let eD := numberedGroupEquiv (inducedGroup (stabilizer U B) B) eF
  let eQ := numberedGroupEquiv (inducedGroup U (blockSystem U B)) eB
  have hQ : ∀ (q : inducedGroup U (blockSystem U B)) (b : blockSystem U B),
      eB (q • b) = eQ q • eB b := fun q b ↦ (toNumberedGroup_smul q b).symm
  have hD : ∀ (d : inducedGroup (stabilizer U B) B) (y : B), eF (d • y) = eD d • eF y :=
    fun d y ↦ (toNumberedGroup_smul d y).symm
  let ρ := S.imprimitiveEmbedding g
  let ψ := (WreathProduct.relabelEquiv eD eQ eB hQ).toMonoidHom.comp ρ
  let E := S.pointEquiv g
  let e : Fin w ≃ Fin (Nat.card B) × Fin (Nat.card (blockSystem U B)) :=
    E.symm.trans (eF.prodCongr eB)
  have hdecode : (numberedWreathPermHom _ _ e).comp ψ = U.subtype := by
    refine MonoidHom.ext fun u ↦ Equiv.ext fun ω ↦ ?_
    have hmove : ψ u • e ω = (eF.prodCongr eB) (ρ u • E.symm ω) :=
      (WreathProduct.prodCongr_smul_relabelEquiv eD eQ eB hQ eF hD (ρ u) (E.symm ω)).symm
    show e.symm (ψ u • e ω) = u • ω
    rw [hmove]
    calc E ((eF.prodCongr eB).symm ((eF.prodCongr eB) (ρ u • E.symm ω)))
        = E (ρ u • E.symm ω) := congrArg E ((eF.prodCongr eB).symm_apply_apply _)
      _ = u • E (E.symm ω) := S.pointEquiv_imprimitiveEmbedding_smul g u (E.symm ω)
      _ = u • ω := by rw [Equiv.apply_symm_apply]
  have hinj : Function.Injective ψ :=
    (WreathProduct.relabelEquiv eD eQ eB hQ).injective.comp (S.imprimitiveEmbedding_injective g)
  refine ⟨ψ.range, ?_, ?_, e, ?_, (Group.rank_congr (MonoidHom.ofInjective hinj)).symm⟩
  · refine eq_top_iff.mpr fun q _ ↦ ?_
    obtain ⟨q₀, rfl⟩ := eQ.surjective q
    obtain ⟨u, rfl⟩ := toInducedGroup_surjective q₀
    exact ⟨ψ u, ⟨u, rfl⟩, rfl⟩
  · intro i d
    obtain ⟨⟨u, hu⟩, hud⟩ := S.surjectiveOnBlockStabilizers_imprimitiveEmbedding g
      (eB.symm i) (eD.symm d)
    have hu' : (ρ u).right • eB.symm i = eB.symm i := hu
    have hud' : (ρ u).left (eB.symm i) = eD.symm d := hud
    refine ⟨⟨⟨ψ u, u, rfl⟩, ?_⟩, ?_⟩
    · show eQ (ρ u).right • i = i
      calc eQ (ρ u).right • i = eQ (ρ u).right • eB (eB.symm i) := by rw [eB.apply_symm_apply]
        _ = eB ((ρ u).right • eB.symm i) := (hQ _ _).symm
        _ = i := by rw [hu', eB.apply_symm_apply]
    · show eD ((ρ u).left (eB.symm i)) = d
      rw [hud', MulEquiv.apply_symm_apply]
  · rw [MonoidHom.map_range, hdecode, Subgroup.range_subtype]

theorem exists_fin_wreath_chart :
    ∃ L : Subgroup (WreathProduct hB.finBaseGroup hB.finTopGroup
        (Fin (Nat.card (blockSystem U B)))),
      L.map WreathProduct.rightHom = ⊤ ∧
        ∃ e : Fin w ≃ Fin (Nat.card B) × Fin (Nat.card (blockSystem U B)),
          L.map (numberedWreathPermHom _ _ e) = U ∧ Group.rank L = Group.rank U := by
  obtain ⟨L, htop, -, hrest⟩ := hB.exists_locallyFull_fin_wreath_chart
  exact ⟨L, htop, hrest⟩

end IsMinimalBlock

end Erdos1162
end M612

section M648
namespace Erdos1162

open Finset

universe u

variable {α β : Type*} {Z : Type u}

section Count

variable [Fintype α] [Fintype β] [Fintype Z]

private theorem card_filter_prod_add (f : α → ℕ) (g : Z → ℕ) (m : ℕ) :
    #{x : α × Z | f x.1 + g x.2 = m} = ∑ a, #{z | f a + g z = m} := by
  rw [card_filter, Fintype.sum_prod_type]
  simp only [card_filter]

private theorem card_filter_prod_comm (f : α → ℕ) (g : β → ℕ) (rk : Z → ℕ) (m : ℕ) :
    #{x : α × (β × Z) | f x.1 + (g x.2.1 + rk x.2.2) = m} =
      #{x : β × (α × Z) | g x.1 + (f x.2.1 + rk x.2.2) = m} := by
  refine card_nbij' (fun x => (x.2.1, x.1, x.2.2)) (fun x => (x.2.1, x.1, x.2.2))
    (fun x hx => ?_) (fun x hx => ?_) (fun _ _ => rfl) fun _ _ => rfl
  · simp only [mem_coe, mem_filter_univ] at hx ⊢
    omega
  · simp only [mem_coe, mem_filter_univ] at hx ⊢
    omega

private theorem card_filter_prod_fin_one (f : α → ℕ) (m : ℕ) :
    #{x : α × Fin 1 | f x.1 + (x.2 : ℕ) = m} = #{a | f a = m} := by
  refine card_nbij' Prod.fst (fun a => (a, 0)) (fun x hx => ?_) (fun a ha => ?_)
    (fun x _ => Prod.ext rfl (Subsingleton.elim _ _)) fun _ _ => rfl
  · rw [mem_coe, mem_filter_univ] at hx ⊢
    rwa [Fin.val_eq_zero, add_zero] at hx
  · rw [mem_coe, mem_filter_univ] at ha ⊢
    rwa [Fin.val_zero, add_zero]

private theorem card_filter_pi_fin_succ {r : ℕ} (ℓ : Fin (r + 1) → ℕ) (rk : Z → ℕ) (m : ℕ) :
    #{x : ((i : Fin (r + 1)) → Fin (ℓ i)) × Z | ∑ i, (x.1 i : ℕ) + rk x.2 = m} =
      #{x : ((i : Fin r) → Fin (ℓ i.succ)) × (Fin (ℓ 0) × Z) |
        ∑ i, (x.1 i : ℕ) + ((x.2.1 : ℕ) + rk x.2.2) = m} := by
  refine card_nbij' (fun x => (Fin.tail x.1, x.1 0, x.2))
    (fun x => (Fin.cons (α := fun i => Fin (ℓ i)) x.2.1 x.1, x.2.2)) (fun x hx => ?_)
    (fun x hx => ?_) (fun x _ => by simp) fun x _ => by simp
  · rw [mem_coe, mem_filter_univ, Fin.sum_univ_succ] at hx
    rw [mem_coe, mem_filter_univ]
    simp only [Fin.tail]
    omega
  · rw [mem_coe, mem_filter_univ] at hx
    rw [mem_coe, mem_filter_univ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega

private theorem card_filter_pi_fin_zero (ℓ : Fin 0 → ℕ) (rk : Z → ℕ) (m : ℕ) :
    #{x : ((i : Fin 0) → Fin (ℓ i)) × Z | ∑ i, (x.1 i : ℕ) + rk x.2 = m} =
      #{x : Grid 2 0 × Z | Grid.digitSum x.1 + rk x.2 = m} := by
  rw [card_filter_prod_add (fun x : (i : Fin 0) → Fin (ℓ i) => ∑ i, (x i : ℕ)) rk m,
    card_filter_prod_add Grid.digitSum rk m]
  simp

private theorem card_filter_grid_prod_fin {p : ℕ} (k : ℕ) (rk : Z → ℕ) (m : ℕ) :
    #{x : Grid p k × (Fin p × Z) | Grid.digitSum x.1 + ((x.2.1 : ℕ) + rk x.2.2) = m} =
      #{x : Grid p (k + 1) × Z | Grid.digitSum x.1 + rk x.2 = m} := by
  refine card_nbij' (fun x => (Fin.cons x.2.1 x.1, x.2.2)) (fun x => (Fin.tail x.1, x.1 0, x.2))
    (fun x hx => ?_) (fun x hx => ?_) (fun x _ => by simp) fun x _ => by simp
  · simp only [mem_coe, mem_filter_univ] at hx ⊢
    rw [Grid.digitSum_cons]
    omega
  · simp only [mem_coe, mem_filter_univ] at hx ⊢
    rw [Grid.digitSum_eq_add_digitSum_tail] at hx
    omega

private theorem card_filter_grid_append {p a b n : ℕ} (hn : a + b = n) (rk : Z → ℕ) (m : ℕ) :
    #{x : Grid p a × (Grid p b × Z) | Grid.digitSum x.1 + (Grid.digitSum x.2.1 + rk x.2.2) = m} =
      #{x : Grid p n × Z | Grid.digitSum x.1 + rk x.2 = m} := by
  subst hn
  have hsum (u : Grid p a) (v : Grid p b) :
      Grid.digitSum (Fin.append u v) = Grid.digitSum u + Grid.digitSum v := by
    simp [Grid.digitSum_def, Fin.sum_univ_add]
  refine card_nbij' (fun x => (Fin.append x.1 x.2.1, x.2.2))
    (fun x => (fun i => x.1 (Fin.castAdd b i), fun j => x.1 (Fin.natAdd a j), x.2))
    (fun x hx => ?_) (fun x hx => ?_) (fun x _ => by simp)
    fun x _ => by simp [Fin.append_castAdd_natAdd]
  · simp only [mem_coe, mem_filter_univ] at hx ⊢
    rw [hsum]
    omega
  · simp only [mem_coe, mem_filter_univ] at hx ⊢
    have := hsum (fun i => x.1 (Fin.castAdd b i)) fun j => x.1 (Fin.natAdd a j)
    rw [Fin.append_castAdd_natAdd] at this
    omega

private theorem card_filter_fin_one_prod_eq_grid_zero (rk : Z → ℕ) (m : ℕ) :
    #{x : Fin 1 × Z | (x.1 : ℕ) + rk x.2 = m} =
      #{x : Grid 2 0 × Z | Grid.digitSum x.1 + rk x.2 = m} := by
  rw [card_filter_prod_add (fun a : Fin 1 => (a : ℕ)) rk m, card_filter_prod_add Grid.digitSum rk m]
  simp

private theorem card_filter_fin_two_prod_eq_grid_one (rk : Z → ℕ) (m : ℕ) :
    #{x : Fin 2 × Z | (x.1 : ℕ) + rk x.2 = m} =
      #{x : Grid 2 1 × Z | Grid.digitSum x.1 + rk x.2 = m} := by
  refine card_nbij' (fun x => (fun _ => x.1, x.2)) (fun x => (x.1 0, x.2)) (fun x hx => ?_)
    (fun x hx => ?_) (fun _ _ => rfl) fun x _ => ?_
  · rw [mem_coe, mem_filter_univ] at hx ⊢
    simpa [Grid.digitSum_def] using hx
  · rw [mem_coe, mem_filter_univ] at hx ⊢
    simpa [Grid.digitSum_def] using hx
  · exact Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]) rfl

end Count

private theorem mul_mul_le_mul_mul {a b c d x y z : ℕ} (h₁ : a * x ≤ b * y)
    (h₂ : c * y ≤ d * z) : c * a * x ≤ d * b * z :=
  calc
    c * a * x = c * (a * x) := mul_assoc c a x
    _ ≤ c * (b * y) := Nat.mul_le_mul_left c h₁
    _ = b * (c * y) := by ring
    _ ≤ b * (d * z) := Nat.mul_le_mul_left b h₂
    _ = d * b * z := by ring

section Replacement

variable [PartialOrder Z] [Fintype Z] {rk : Z → ℕ} {M : ℕ}

private theorem two_mul_card_filter_fin_prod_le (h : HasSymmetricChainDecomposition rk M)
    (K : ℕ) :
    2 * K * #{x : Fin (K + 1) × Z | (x.1 : ℕ) + rk x.2 = (K + M) / 2} ≤
      (K + 1) *
        #{x : Fin K × (Fin 2 × Z) | (x.1 : ℕ) + ((x.2.1 : ℕ) + rk x.2.2) = (K + M) / 2} := by
  obtain ⟨k, chain, start, h⟩ := h
  set m := (K + M) / 2 with hm

  set w : ℕ → ℕ := fun i => #{z : Z | i + rk z = m} with hw
  have hA : #{x : Fin (K + 1) × Z | (x.1 : ℕ) + rk x.2 = m} = ∑ i ∈ range (K + 1), w i := by
    rw [card_filter_prod_add (fun a : Fin (K + 1) => (a : ℕ)) rk m]
    exact Fin.sum_univ_eq_sum_range w (K + 1)
  have hB : #{x : Fin K × (Fin 2 × Z) | (x.1 : ℕ) + ((x.2.1 : ℕ) + rk x.2.2) = m} =
      ∑ i ∈ range K, (w i + w (i + 1)) := by
    rw [card_filter_prod_add (fun a : Fin K => (a : ℕ)) (fun y : Fin 2 × Z => (y.1 : ℕ) + rk y.2) m,
      ← Fin.sum_univ_eq_sum_range (fun i => w i + w (i + 1)) K]
    refine sum_congr rfl fun a _ => ?_
    simp only [← add_assoc]
    rw [card_filter_prod_add (fun b : Fin 2 => (a : ℕ) + b) rk m, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, add_zero]
    rfl

  have hwc (i : ℕ) : w i = #{c | start c + i ≤ m ∧ m ≤ M - start c + i} := by
    by_cases hi : i ≤ m
    · calc
        w i = #{z : Z | rk z = m - i} := by
          change #{z : Z | i + rk z = m} = _
          congr 1
          exact filter_congr fun z _ => by omega
        _ = #{c | start c ≤ m - i ∧ m - i ≤ M - start c} := h.card_filter_rank_eq _
        _ = #{c | start c + i ≤ m ∧ m ≤ M - start c + i} := by
          congr 1
          exact filter_congr fun c _ => by omega
    · have hw₀ : w i = 0 := by
        change #{z : Z | i + rk z = m} = 0
        rw [card_eq_zero, filter_eq_empty_iff]
        intro z _ hz
        omega
      rw [hw₀, eq_comm, card_eq_zero, filter_eq_empty_iff]
      intro c _ hc
      omega

  have hpair (i : ℕ) (hi : i ≤ K) : w 0 + w K ≤ w i + w (K - i) := by
    rw [hwc 0, hwc K, hwc i, hwc (K - i), card_filter, card_filter, card_filter, card_filter,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    have := h.two_mul_start_le c
    split_ifs <;> omega
  have hrefl : ∑ i ∈ range (K + 1), w (K - i) = ∑ i ∈ range (K + 1), w i :=
    (sum_congr rfl fun i _ => by rw [show K - i = K + 1 - 1 - i by omega]).trans
      (sum_range_reflect w (K + 1))
  have hsum : (K + 1) * (w 0 + w K) ≤ 2 * ∑ i ∈ range (K + 1), w i := by
    calc
      (K + 1) * (w 0 + w K) = ∑ _i ∈ range (K + 1), (w 0 + w K) := by
        rw [sum_const, card_range, smul_eq_mul]
      _ ≤ ∑ i ∈ range (K + 1), (w i + w (K - i)) :=
        sum_le_sum fun i hi => hpair i (Nat.lt_succ_iff.mp (mem_range.mp hi))
      _ = 2 * ∑ i ∈ range (K + 1), w i := by rw [sum_add_distrib, hrefl, two_mul]
  have hsplit : ∑ i ∈ range K, (w i + w (i + 1)) + (w 0 + w K) =
      2 * ∑ i ∈ range (K + 1), w i := by
    rw [sum_add_distrib, two_mul]
    nth_rewrite 1 [sum_range_succ]
    rw [sum_range_succ']
    ring
  rw [hA, hB]
  generalize ∑ i ∈ range (K + 1), w i = S at hsum hsplit ⊢
  generalize ∑ i ∈ range K, (w i + w (i + 1)) = T at hsplit ⊢
  generalize w 0 + w K = e at hsum hsplit
  have h₃ : K * (T + e) = K * (2 * S) := by rw [hsplit]
  nlinarith

private theorem two_pow_mul_card_filter_fin_succ_prod_le (k : ℕ)
    (h : HasSymmetricChainDecomposition rk M) :
    2 ^ k * #{x : Fin (k + 1) × Z | (x.1 : ℕ) + rk x.2 = (k + M) / 2} ≤
      (k + 1) * #{x : Grid 2 k × Z | Grid.digitSum x.1 + rk x.2 = (k + M) / 2} := by
  induction k generalizing Z M with
  | zero =>
    rw [card_filter_fin_one_prod_eq_grid_zero]
    simp
  | succ k ih =>
    have hih := ih ((hasSymmetricChainDecomposition_fin (by norm_num : 1 ≤ 2)).prod h)
    rw [show k + (2 - 1 + M) = k + 1 + M by omega, card_filter_grid_prod_fin] at hih
    have := mul_mul_le_mul_mul (two_mul_card_filter_fin_prod_le h (k + 1)) hih
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < k + 1)
    convert this using 1 <;> ring

private theorem two_pow_mul_card_filter_fin_prod_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (h : HasSymmetricChainDecomposition rk M) :
    2 ^ (ℓ - 1) * #{x : Fin ℓ × Z | (x.1 : ℕ) + rk x.2 = (ℓ - 1 + M) / 2} ≤
      ℓ * #{x : Grid 2 (ℓ - 1) × Z | Grid.digitSum x.1 + rk x.2 = (ℓ - 1 + M) / 2} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [Nat.add_sub_cancel]
  exact two_pow_mul_card_filter_fin_succ_prod_le k h

private theorem two_pow_mul_card_filter_pi_fin_prod_le {r : ℕ} (ℓ : Fin r → ℕ)
    (hℓ : ∀ i, 1 ≤ ℓ i) (N : ℕ) (hN : ∑ i, (ℓ i - 1) = N)
    (h : HasSymmetricChainDecomposition rk M) :
    2 ^ N * #{x : ((i : Fin r) → Fin (ℓ i)) × Z | ∑ i, (x.1 i : ℕ) + rk x.2 = (N + M) / 2} ≤
      (∏ i, ℓ i) * #{x : Grid 2 N × Z | Grid.digitSum x.1 + rk x.2 = (N + M) / 2} := by
  induction r generalizing N Z M with
  | zero =>
    rw [Fin.sum_univ_zero] at hN
    subst hN
    rw [card_filter_pi_fin_zero]
    simp
  | succ r ih =>
    set N' := ∑ i : Fin r, (ℓ i.succ - 1)
    have hN₀ : ℓ 0 - 1 + N' = N := by rw [← hN, Fin.sum_univ_succ]
    have hih := ih (fun i => ℓ i.succ) (fun i => hℓ i.succ) N' rfl
      ((hasSymmetricChainDecomposition_fin (hℓ 0)).prod h)
    rw [show N' + (ℓ 0 - 1 + M) = N + M by omega,
      card_filter_prod_comm Grid.digitSum (fun a : Fin (ℓ 0) => (a : ℕ)) rk] at hih
    have hG := (Grid.hasSymmetricChainDecomposition (p := 2) (by norm_num) N').prod h
    rw [show N' * (2 - 1) = N' by simp] at hG
    have hF := two_pow_mul_card_filter_fin_prod_le (hℓ 0) hG
    rw [show ℓ 0 - 1 + (N' + M) = N + M by omega] at hF
    have h2N : 2 ^ N = 2 ^ (ℓ 0 - 1) * 2 ^ N' := by rw [← hN₀, pow_add]
    rw [card_filter_pi_fin_succ ℓ rk, ← card_filter_grid_append hN₀ rk, Fin.prod_univ_succ, h2N]
    exact mul_mul_le_mul_mul hih hF

end Replacement

private theorem card_filter_pi_fin_prod_eq [Fintype Z] {r : ℕ} (ℓ : Fin r → ℕ)
    (hℓ : ∀ i, ℓ i = 1 ∨ ℓ i = 2) (N : ℕ) (hN : ∑ i, (ℓ i - 1) = N) (rk : Z → ℕ) (m : ℕ) :
    #{x : ((i : Fin r) → Fin (ℓ i)) × Z | ∑ i, (x.1 i : ℕ) + rk x.2 = m} =
      #{x : Grid 2 N × Z | Grid.digitSum x.1 + rk x.2 = m} := by
  induction r generalizing N Z with
  | zero =>
    rw [Fin.sum_univ_zero] at hN
    subst hN
    exact card_filter_pi_fin_zero ℓ rk m
  | succ r ih =>
    set N' := ∑ i : Fin r, (ℓ i.succ - 1)
    have hN₀ : ℓ 0 - 1 + N' = N := by rw [← hN, Fin.sum_univ_succ]
    rw [card_filter_pi_fin_succ ℓ rk,
      ih (fun i => ℓ i.succ) (fun i => hℓ i.succ) N' rfl
        fun y : Fin (ℓ 0) × Z => (y.1 : ℕ) + rk y.2,
      card_filter_prod_comm Grid.digitSum (fun a : Fin (ℓ 0) => (a : ℕ)) rk]
    rcases hℓ 0 with h₀ | h₀
    · rw [← card_filter_grid_append (a := 0) (by omega : 0 + N' = N) rk, h₀,
        card_filter_fin_one_prod_eq_grid_zero
          fun y : Grid 2 N' × Z => Grid.digitSum y.1 + rk y.2]
    · rw [← card_filter_grid_append (a := 1) (by omega : 1 + N' = N) rk, h₀,
        card_filter_fin_two_prod_eq_grid_one
          fun y : Grid 2 N' × Z => Grid.digitSum y.1 + rk y.2]

theorem two_pow_mul_card_filter_rank_half_le_pi_fin {r : ℕ} (ℓ : Fin r → ℕ)
    (hℓ : ∀ i, 1 ≤ ℓ i) :
    2 ^ (∑ i, (ℓ i - 1)) *
        #{x : (i : Fin r) → Fin (ℓ i) | ∑ i, (x i : ℕ) = (∑ i, (ℓ i - 1)) / 2} ≤
      (∏ i, ℓ i) * (∑ i, (ℓ i - 1)).choose ((∑ i, (ℓ i - 1)) / 2) := by
  have h := two_pow_mul_card_filter_pi_fin_prod_le ℓ hℓ _ rfl
    (hasSymmetricChainDecomposition_fin le_rfl)
  rwa [Nat.sub_self, add_zero,
    card_filter_prod_fin_one (fun x : (i : Fin r) → Fin (ℓ i) => ∑ i, (x i : ℕ)),
    card_filter_prod_fin_one Grid.digitSum, Grid.card_filter_digitSum_eq_choose] at h

theorem two_pow_mul_card_filter_rank_half_eq_pi_fin {r : ℕ} (ℓ : Fin r → ℕ)
    (hℓ : ∀ i, ℓ i = 1 ∨ ℓ i = 2) :
    2 ^ (∑ i, (ℓ i - 1)) *
        #{x : (i : Fin r) → Fin (ℓ i) | ∑ i, (x i : ℕ) = (∑ i, (ℓ i - 1)) / 2} =
      (∏ i, ℓ i) * (∑ i, (ℓ i - 1)).choose ((∑ i, (ℓ i - 1)) / 2) := by
  have h := card_filter_pi_fin_prod_eq ℓ hℓ _ rfl (fun i : Fin 1 => (i : ℕ))
    ((∑ i, (ℓ i - 1)) / 2)
  rw [card_filter_prod_fin_one (fun x : (i : Fin r) → Fin (ℓ i) => ∑ i, (x i : ℕ)),
    card_filter_prod_fin_one Grid.digitSum, Grid.card_filter_digitSum_eq_choose] at h
  have hprod : ∏ i, ℓ i = 2 ^ ∑ i, (ℓ i - 1) := by
    rw [← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun i _ => ?_
    rcases hℓ i with h | h <;> simp [h]
  rw [h, hprod]

theorem Grid.two_pow_mul_middleLevelNumber_le {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    2 ^ (n * (p - 1)) * Grid.middleLevelNumber p n ≤
      p ^ n * (n * (p - 1)).choose (n * (p - 1) / 2) := by
  have h := two_pow_mul_card_filter_rank_half_le_pi_fin (fun _ : Fin n => p) fun _ => hp
  simp only [sum_const, prod_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact h

end Erdos1162
end M648

section M652
open Filter

namespace Erdos1162

theorem induced_uniform_eventually_small_of_primary
    (hPrimarySmall : ∀ (δ : ℝ), 0 < δ → ∃ e : ℕ, 1 ≤ e ∧ ∀ {p : ℕ} [Fact p.Prime]
      {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod p) V]
      [FiniteDimensional (ZMod p) V] (H : Subgroup G) (ρ : Representation (ZMod p) H V),
      e ≤ H.index.factorization p →
      ∃ B : ℕ, SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype ρ) B ∧
        (B : ℝ) ≤ (Module.finrank (ZMod p) V : ℝ) * H.index * δ)
    (R : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime], p ≤ R →
      ∀ {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod p) V]
      [FiniteDimensional (ZMod p) V] (H : Subgroup G) (ρ : Representation (ZMod p) H V),
      H.index = s → Module.finrank (ZMod p) V ≤ R →
      ∃ B : ℕ, SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype ρ) B ∧
        (B : ℝ) ≤ ε * s := by
  let δ := ε / ((R : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hRδ : (R : ℝ) * δ ≤ ε := by
    calc
      (R : ℝ) * δ ≤ ((R : ℝ) + 1) * δ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = ε := by rw [show δ = ε / ((R : ℝ) + 1) from rfl, ← mul_div_assoc,
        mul_div_cancel_left₀ ε (by positivity)]
  obtain ⟨e, _, he⟩ := hPrimarySmall δ hδ
  let M := ⌈((R : ℝ) + 1) / ε⌉₊
  have hceil : ((R : ℝ) + 1) / ε ≤ (M : ℝ) := Nat.le_ceil _
  have hMpos : 0 < (M : ℝ) := (by positivity : 0 < ((R : ℝ) + 1) / ε).trans_le hceil
  have hM : (R : ℝ) ≤ ε * (M : ℝ) := by
    rw [mul_comm]
    exact (le_add_of_nonneg_right zero_le_one).trans ((div_le_iff₀ hε).mp hceil)
  filter_upwards [eventually_large_valuation_or_other_prime_power R e M] with s hs
  intro p _ hp G V _ _ _ _ _ H ρ hindex hdim
  rcases hs p hp with hv | ⟨q, hq, hqp, hlarge⟩
  · have hv' : e ≤ H.index.factorization p := hindex ▸ hv
    obtain ⟨B, hgen, hB⟩ := he H ρ hv'
    refine ⟨B, hgen, ?_⟩
    rw [hindex] at hB
    calc
      (B : ℝ) ≤ (Module.finrank (ZMod p) V : ℝ) * s * δ := hB
      _ = ((Module.finrank (ZMod p) V : ℝ) * δ) * s := by rw [mul_right_comm]
      _ ≤ ((R : ℝ) * δ) * s := by gcongr
      _ ≤ ε * s := mul_le_mul_of_nonneg_right hRδ (Nat.cast_nonneg s)
  · let : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
    obtain ⟨B, hgen, hB⟩ := (exists_subrepresentationsGeneratedByAtMost_ind hqp.symm H ρ
      (Nat.ordProj_dvd H.index q)).imp fun _ h => h.symm
    rw [hindex] at hB
    have hcost : B * M ≤ R * s :=
      (Nat.mul_le_mul_left B hlarge).trans (hB.trans (Nat.mul_le_mul_right s hdim))
    refine ⟨B, hgen, le_of_mul_le_mul_right ?_ hMpos⟩
    calc
      (B : ℝ) * M ≤ (R : ℝ) * s := by exact_mod_cast hcost
      _ ≤ (ε * M) * s := mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg s)
      _ = (ε * s) * M := by rw [mul_right_comm]

end Erdos1162
end M652

section M692
namespace Erdos1162

open Module

variable {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod 2) (V i)]

def factorComponent {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [AddCommGroup X]
    [Module (ZMod 2) X] (f : E →ₗ[ZMod 2] X × ((i : ι) → V i)) (i : ι) :
    E →ₗ[ZMod 2] V i :=
  (LinearMap.proj i).comp ((LinearMap.snd (ZMod 2) X ((i : ι) → V i)).comp f)

@[simp]
theorem factorComponent_apply {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddCommGroup X] [Module (ZMod 2) X] (f : E →ₗ[ZMod 2] X × ((i : ι) → V i)) (i : ι)
    (y : E) : factorComponent f i y = (f y).2 i :=
  rfl

variable [Fintype ι] {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

structure IsIncident {R : ℕ} (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] W × ((i : ι) → V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) (B : Submodule (ZMod 2) (ι → ZMod 2))
    (U : Submodule (ZMod 2) (Fin R → ZMod 2)) : Prop where

  full : ∀ i, Function.Surjective fun u : U => (e u).2 i

  vanishes : ∀ r ∈ B, ∀ u ∈ U, ∑ i, r i * q i ((e u).2 i) = 0

open Classical in

noncomputable def weightedIncidenceSum {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] W × ((i : ι) → V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) : ℝ :=
  ∑ B : Submodule (ZMod 2) (ι → ZMod 2) with B ≠ ⊥, ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
    if IsIncident e q B U then (2 : ℝ) ^ (finrank (ZMod 2) U * finrank (ZMod 2) B) else 0

theorem weightedIncidenceSum_eq {R : ℕ} (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] W × ((i : ι) → V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) [Fintype (Submodule (ZMod 2) (ι → ZMod 2))]
    [Fintype (Submodule (ZMod 2) (Fin R → ZMod 2))]
    [DecidablePred fun B : Submodule (ZMod 2) (ι → ZMod 2) => B ≠ ⊥]
    [∀ B U, Decidable (IsIncident e q B U)] :
    weightedIncidenceSum e q =
      ∑ B : Submodule (ZMod 2) (ι → ZMod 2) with B ≠ ⊥,
        ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
          if IsIncident e q B U then (2 : ℝ) ^ (finrank (ZMod 2) U * finrank (ZMod 2) B)
          else 0 := by
  unfold weightedIncidenceSum
  congr!

private theorem natCard_injective_incident_le [FiniteDimensional (ZMod 2) W]
    [∀ i, FiniteDimensional (ZMod 2) (V i)] {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] W × ((i : ι) → V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) (hV : ∀ i, 2 ≤ finrank (ZMod 2) (V i)) {M : ℕ}
    (hM : ∀ k, PullbackMultiplicityAtMost q M (Fin k → ZMod 2))
    (hR : finrank (ZMod 2) W + ∑ i, finrank (ZMod 2) (V i) = R)
    (B : Submodule (ZMod 2) (ι → ZMod 2)) (k : ℕ) :
    Nat.card {φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2) //
      Function.Injective φ ∧ IsIncident e q B (LinearMap.range φ)} ≤
        M ^ finrank (ZMod 2) B * 2 ^ (k * (R - 2 * finrank (ZMod 2) B)) := by
  let T := surjectionTuples (Fin k → ZMod 2) B q fun _ => 0
  let encode (φ : {φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2) //
      Function.Injective φ ∧ IsIncident e q B (LinearMap.range φ)}) :
      ((Fin k → ZMod 2) →ₗ[ZMod 2] W) × T :=
    ((LinearMap.fst (ZMod 2) W ((i : ι) → V i)).comp (e.toLinearMap.comp φ.1),
      ⟨factorComponent (e.toLinearMap.comp φ.1), fun i y => by
        obtain ⟨⟨u, hu⟩, hu'⟩ := φ.2.2.full i y
        obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hu
        exact ⟨x, by simpa using hu'⟩,
      fun b => by
        ext x
        simpa using φ.2.2.vanishes b b.2 (φ.1 x) (LinearMap.mem_range_self φ.1 x)⟩)
  have hencode : Function.Injective encode := by
    intro φ ψ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun p => p.2.1) h
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply e.injective
    apply Prod.ext
    · simpa [encode] using LinearMap.congr_fun h₁ x
    · funext i
      simpa [encode] using LinearMap.congr_fun (congrFun h₂ i) x
  have : Finite ((Fin k → ZMod 2) →ₗ[ZMod 2] W) := Module.finite_of_finite (ZMod 2)
  have h2l : 2 * finrank (ZMod 2) B ≤ ∑ i, finrank (ZMod 2) (V i) :=
    two_mul_finrank_relation_le_sum_finrank B hV
  have hT := natCard_surjectionTuples_le hV B q (fun _ => 0) (hM k)
  rw [finrank_fin_fun] at hT
  calc
    _ ≤ Nat.card (((Fin k → ZMod 2) →ₗ[ZMod 2] W) × T) :=
      Nat.card_le_card_of_injective encode hencode
    _ = 2 ^ (k * finrank (ZMod 2) W) * Nat.card T := by
      rw [Nat.card_prod, natCard_linearMap, finrank_fin_fun]
    _ ≤ 2 ^ (k * finrank (ZMod 2) W) * (M ^ finrank (ZMod 2) B *
        2 ^ (k * (∑ i, finrank (ZMod 2) (V i) - 2 * finrank (ZMod 2) B))) :=
      Nat.mul_le_mul_left _ hT
    _ = M ^ finrank (ZMod 2) B * 2 ^ (k * (R - 2 * finrank (ZMod 2) B)) := by
      rw [← hR, Nat.add_sub_assoc h2l, mul_add, pow_add]
      ring

private theorem sum_incident_le [FiniteDimensional (ZMod 2) W]
    [∀ i, FiniteDimensional (ZMod 2) (V i)] {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] W × ((i : ι) → V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) (hV : ∀ i, 2 ≤ finrank (ZMod 2) (V i)) {M : ℕ}
    (hM : ∀ k, PullbackMultiplicityAtMost q M (Fin k → ZMod 2))
    (hR : finrank (ZMod 2) W + ∑ i, finrank (ZMod 2) (V i) = R)
    (B : Submodule (ZMod 2) (ι → ZMod 2)) [Fintype (Submodule (ZMod 2) (Fin R → ZMod 2))]
    [∀ U, Decidable (IsIncident e q B U)] :
    ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
        (if IsIncident e q B U then (2 : ℝ) ^ (finrank (ZMod 2) U * finrank (ZMod 2) B)
        else 0) ≤
      ∑ k ∈ Finset.range (R + 1), 4 * (binaryRankCount R k : ℝ) *
        (M : ℝ) ^ finrank (ZMod 2) B / 2 ^ (k * finrank (ZMod 2) B) := by
  set l := finrank (ZMod 2) B
  obtain ⟨m, hm⟩ : ∃ m, R = 2 * l + m := by
    have := two_mul_finrank_relation_le_sum_finrank B hV
    exact ⟨R - 2 * l, by omega⟩
  rw [sum_ite_finrank_eq_sum_range (IsIncident e q B) fun d => (2 : ℝ) ^ (d * l)]
  apply Finset.sum_le_sum
  intro k hk
  have hkR : k ≤ R := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hX : (Nat.card {φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2) //
      Function.Injective φ ∧ IsIncident e q B (LinearMap.range φ)} : ℝ) ≤
        (M : ℝ) ^ l * 2 ^ (k * m) := by
    have h := natCard_injective_incident_le e q hV hM hR B k
    rw [show R - 2 * l = m by omega] at h
    exact_mod_cast h
  have hY := natCard_finrank_le_of_natCard_injective_le hkR (IsIncident e q B) _ hX
  have hpow : (2 : ℝ) ^ (R * k) = 2 ^ (k * m) * 2 ^ (k * l) * 2 ^ (k * l) := by
    rw [← pow_add, ← pow_add, hm]
    ring_nf
  calc
    _ ≤ 4 * binaryRankCount R k * ((M : ℝ) ^ l * 2 ^ (k * m)) / 2 ^ (R * k) * 2 ^ (k * l) :=
      mul_le_mul_of_nonneg_right hY (by positivity)
    _ = 4 * (binaryRankCount R k : ℝ) * (M : ℝ) ^ l / 2 ^ (k * l) := by
      rw [hpow]
      field_simp

theorem weightedIncidenceSum_le [FiniteDimensional (ZMod 2) W]
    [∀ i, FiniteDimensional (ZMod 2) (V i)] {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] W × ((i : ι) → V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) (hV : ∀ i, 2 ≤ finrank (ZMod 2) (V i)) {M : ℕ}
    (hM : ∀ k, PullbackMultiplicityAtMost q M (Fin k → ZMod 2)) :
    weightedIncidenceSum e q ≤
      4 * ∑ k ∈ Finset.range (R + 1), (binaryRankCount R k : ℝ) *
        ∑ l ∈ Finset.Icc 1 (Fintype.card ι),
          (binaryRankCount (Fintype.card ι) l : ℝ) * (M : ℝ) ^ l / (2 : ℝ) ^ (k * l) := by
  classical
  have hR : finrank (ZMod 2) W + ∑ i, finrank (ZMod 2) (V i) = R := by
    rw [← Module.finrank_pi_fintype, ← Module.finrank_prod, ← e.finrank_eq, finrank_fin_fun]
  let f (l : ℕ) : ℝ := ∑ k ∈ Finset.range (R + 1),
    4 * (binaryRankCount R k : ℝ) * (M : ℝ) ^ l / 2 ^ (k * l)

  have hzero :
      Nat.card {B : Submodule (ZMod 2) (ι → ZMod 2) // finrank (ZMod 2) B = 0 ∧ B ≠ ⊥} = 0 :=
    have : IsEmpty {B : Submodule (ZMod 2) (ι → ZMod 2) // finrank (ZMod 2) B = 0 ∧ B ≠ ⊥} :=
      ⟨fun B => B.2.2 (Submodule.finrank_eq_zero.mp B.2.1)⟩
    Nat.card_of_isEmpty
  have hcard (l : ℕ) :
      Nat.card {B : Submodule (ZMod 2) (ι → ZMod 2) // finrank (ZMod 2) B = l + 1 ∧ B ≠ ⊥} =
        binaryRankCount (Fintype.card ι) (l + 1) := by
    rw [← natCard_finrank_eq_binaryRankCount]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun B =>
      and_iff_left_of_imp fun hB hbot => by rw [hbot, finrank_bot] at hB; omega)
  calc
    weightedIncidenceSum e q = ∑ B : Submodule (ZMod 2) (ι → ZMod 2) with B ≠ ⊥,
        ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
          if IsIncident e q B U then (2 : ℝ) ^ (finrank (ZMod 2) U * finrank (ZMod 2) B)
          else 0 := weightedIncidenceSum_eq e q
    _ ≤ ∑ B : Submodule (ZMod 2) (ι → ZMod 2) with B ≠ ⊥, f (finrank (ZMod 2) B) :=
      Finset.sum_le_sum fun B _ => sum_incident_le e q hV hM hR B
    _ = ∑ l ∈ Finset.range (Fintype.card ι + 1),
        (Nat.card {B : Submodule (ZMod 2) (ι → ZMod 2) //
          finrank (ZMod 2) B = l ∧ B ≠ ⊥} : ℝ) * f l := by
      rw [Finset.sum_filter]
      exact sum_ite_finrank_eq_sum_range_of_finrank_le
        (fun B => (Submodule.finrank_le B).trans (finrank_fintype_fun_eq_card (ZMod 2)).le) _ f
    _ = ∑ l ∈ Finset.Icc 1 (Fintype.card ι), (binaryRankCount (Fintype.card ι) l : ℝ) * f l := by
      rw [Finset.sum_range_succ', hzero, Nat.cast_zero, zero_mul, add_zero,
        ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      apply Finset.sum_congr rfl
      intro l _
      rw [hcard, Nat.add_comm 1 l]
    _ = _ := by
      simp only [f, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring

theorem weightedIncidenceSum_le_exceptionalIncidenceSum [FiniteDimensional (ZMod 2) W]
    [∀ i, FiniteDimensional (ZMod 2) (V i)] {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] W × ((i : ι) → V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) (hV : ∀ i, 2 ≤ finrank (ZMod 2) (V i))
    (hM : ∀ k, PullbackMultiplicityAtMost q (2 ^ 16) (Fin k → ZMod 2)) :
    weightedIncidenceSum e q ≤ 4 * exceptionalIncidenceSum R (Fintype.card ι) := by
  have h := weightedIncidenceSum_le e q hV hM
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h
  unfold exceptionalIncidenceSum
  exact h

end Erdos1162
end M692

section M696
namespace Erdos1162

variable {R : ℕ}

abbrev EvenQuadraticBlock (p : ↥(profileFiber R false)) :=
  {i : ProfileBlock false p.val // i.1 = 0 ∨ i.1 = 3}

abbrev EvenFreeBlock (p : ↥(profileFiber R false)) :=
  {i : ProfileBlock false p.val // ¬ (i.1 = 0 ∨ i.1 = 3)}

theorem card_evenQuadraticBlock (p : ↥(profileFiber R false)) :
    Nat.card (EvenQuadraticBlock p) = p.val.1.1.1.1 + p.val.1.2 := by
  classical
  let S := Finset.univ.filter (fun i : Fin 6 => i = 0 ∨ i = 3)
  have hS : S = {0, 3} := by
    ext i
    simp [S]
  calc
    _ = ∑ i : {i : Fin 6 // i = 0 ∨ i = 3}, profileMultiplicity false p.val i.val := by
      rw [Nat.card_congr (Equiv.subtypeSigmaEquiv
        (fun i : Fin 6 => Fin (profileMultiplicity false p.val i))
        (fun i => i = 0 ∨ i = 3)), Nat.card_sigma]
      simp only [Nat.card_fin]
    _ = ∑ i ∈ S, profileMultiplicity false p.val i :=
      (Finset.sum_subtype S (fun i => by simp [S]) (profileMultiplicity false p.val)).symm
    _ = _ := by
      rw [hS, Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({3} : Finset (Fin 6))),
        Finset.sum_singleton]
      rfl

theorem evenProfile_marker_eq_false (p : ↥(profileFiber R false)) : p.val.2 = false := by
  have hp := (mem_profileFiber.mp p.property).1
  cases hs : p.val.2 <;> simp_all

@[simp] theorem profileMultiplicity_even_four (p : ↥(profileFiber R false)) :
    profileMultiplicity false p.val 4 = 0 := by
  change p.val.2.toNat = 0
  simp only [evenProfile_marker_eq_false p, Bool.toNat_false]

theorem evenProfileBlock_ne_four (p : ↥(profileFiber R false))
    (i : ProfileBlock false p.val) : i.1 ≠ 4 := by
  rintro h
  obtain ⟨a, j⟩ := i
  change a = 4 at h
  subst a
  exact Fin.elim0 (Fin.cast (profileMultiplicity_even_four p) j)

noncomputable def evenCriticalQuotientChart (p : ↥(profileFiber R false)) :
    (Fin R → ZMod 2) ≃ₗ[ZMod 2]
      ((∀ i : EvenFreeBlock p, Fin (profileOrbitRank i.val.1) → ZMod 2) ×
        (∀ i : EvenQuadraticBlock p, Fin (profileOrbitRank i.val.1) → ZMod 2)) :=
  (configurationCoordinates p).trans
    { toEquiv := (Equiv.piEquivPiSubtypeProd
        (fun i : ProfileBlock false p.val => i.1 = 0 ∨ i.1 = 3)
        (fun i => Fin (profileOrbitRank i.1) → ZMod 2)).trans (Equiv.prodComm _ _)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] theorem evenCriticalQuotientChart_fst_apply (p : ↥(profileFiber R false))
    (x : Fin R → ZMod 2) (i : EvenFreeBlock p) :
    (evenCriticalQuotientChart p x).1 i = configurationCoordinates p x i.val := rfl

@[simp] theorem evenCriticalQuotientChart_snd_apply (p : ↥(profileFiber R false))
    (x : Fin R → ZMod 2) (i : EvenQuadraticBlock p) :
    (evenCriticalQuotientChart p x).2 i = configurationCoordinates p x i.val := rfl

end Erdos1162
end M696

section M711
open Equiv

namespace Erdos1162

abbrev PacketPoints (c t : ℕ) :=
  (Fin c × Multiplicative (ZMod 3)) ⊕ (Fin t × Fin 4)

noncomputable def packetPerm (c t : ℕ) : MixedTernaryPacket c t →* Perm (Fin (3*c+4*t)) := by
  classical
  let e : PacketPoints c t ≃ Fin (3*c+4*t) := Fintype.equivFinOfCardEq (by
    change Fintype.card ((Fin c × ZMod 3) ⊕ (Fin t × Fin 4)) = _
    simp [Nat.mul_comm])
  let act : MixedTernaryPacket c t →* Perm (PacketPoints c t) := {
    toFun x := Equiv.sumCongr
      (Equiv.prodCongrRight fun i => MulAction.toPerm (x.1 i))
      (Equiv.prodCongrRight fun i => (x.2 i).val)
    map_one' := by ext z; rcases z with ⟨i,x⟩ | ⟨i,x⟩ <;> simp [MulAction.toPerm_apply]
    map_mul' x y := by ext z; rcases z with ⟨i,z⟩ | ⟨i,z⟩ <;> simp [MulAction.toPerm_apply,mul_assoc] }
  exact e.permCongrHom.toMonoidHom.comp act

noncomputable def placePacket {b c t : ℕ} (u : Fin (3*c+4*t) ↪ Fin (b+(3*c+4*t)))
    (J : Subgroup (Perm (Fin b))) : J × MixedTernaryPacket c t →* Perm (Fin (b+(3*c+4*t))) :=
  (supportChart u).permCongrHom.toMonoidHom.comp <| (Perm.sumCongrHom _ _).comp <|
    ((packetPerm c t).prodMap J.subtype).comp MulEquiv.prodComm.toMonoidHom

def HasMixedPacketOver (b c t : ℕ) (P : Subgroup (Perm (Fin b)) → Prop)
    (H : Subgroup (Perm (Fin (b+(3*c+4*t))))) : Prop :=
  ∃ (u : Fin (3*c+4*t) ↪ Fin (b+(3*c+4*t))) (J : Subgroup (Perm (Fin b))), P J ∧
    ∃ S : Subgroup (J × MixedTernaryPacket c t), Function.Surjective (fun h : S => h.val.1) ∧
      (∀ i : Fin c, Function.Surjective (fun h : S => h.val.2.1 i)) ∧
      (∀ i : Fin t, Function.Surjective (fun h : S => h.val.2.2 i)) ∧ S.map (placePacket u J) = H

abbrev HasMixedPacket (b c t : ℕ) := HasMixedPacketOver b c t (fun J => BinaryTripleExterior J)

theorem card_hasMixedPacketOver_le (b c t : ℕ) (P : Subgroup (Perm (Fin b)) → Prop)
    (hP : ∀ J, P J → BinaryTripleExterior J) :
    Nat.card {H // HasMixedPacketOver b c t P H} ≤ (b+(3*c+4*t)).descFactorial (3*c+4*t) *
      Nat.card {J // P J} *
        mixedPacketBound c t := by
  classical
  let X := {H // HasMixedPacketOver b c t P H}
  let Y := {K : Subgroup (MixedTernaryPacket c t) // ∀ i : Fin t, Function.Surjective (fun h : K => h.val.2 i)}
  let Code := ((Fin (3*c+4*t) ↪ Fin (b+(3*c+4*t))) × {J // P J}) × Y
  let build (z : Code) := (((⊤ : Subgroup z.1.2.val).prod z.2.val).map (placePacket z.1.1 z.1.2.val))
  have cover (H : X) : ∃ z : Code, build z = H.val := by
    obtain ⟨u,J,hJ,S,hfirst,_,hloc,he⟩ := H.property
    let K := S.map (MonoidHom.snd ..)
    have hk (i : Fin t) : Function.Surjective (fun h : K => h.val.2 i) := by
      intro v
      obtain ⟨s,h⟩ := hloc i v
      exact ⟨(MonoidHom.snd ..).subgroupMap S s,h⟩
    refine ⟨((u,⟨J,hJ⟩),⟨K,hk⟩),?_⟩
    exact (congrArg (Subgroup.map (placePacket u J)) (mixed_packet_splits (hP J hJ) S hfirst hloc).symm).trans he
  have hi : Function.Injective (fun H : X => (cover H).choose) := fun H U e => Subtype.ext
    ((cover H).choose_spec.symm.trans ((congrArg build e).trans (cover U).choose_spec))
  apply (Nat.card_le_card_of_injective _ hi).trans
  change Nat.card (((Fin _ ↪ Fin _) × {J // P J}) × Y) ≤ _
  rw [Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card (α := Fin _ ↪ Fin _),Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (card_mixed_ternary_packet_le c t)

theorem card_hasMixedPacket_le (b c t : ℕ) :
    Nat.card {H // HasMixedPacket b c t H} ≤ (b+(3*c+4*t)).descFactorial (3*c+4*t) *
      Nat.card (Subgroup (Perm (Fin b))) * mixedPacketBound c t := by
  apply (card_hasMixedPacketOver_le b c t _ (fun _ h => h)).trans
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ Subtype.val_injective))

end Erdos1162
end M711

section M714
namespace Erdos1162

variable {R : ℕ} {ε : Bool}

noncomputable def configurationSelectedProjection (p : ↥(profileFiber R ε))
    (t : Finset (ProfileBlock ε p.val)) :
    (Fin R → ZMod 2) →ₗ[ZMod 2] ((i : ↥t) → Fin (profileOrbitRank i.val.1) → ZMod 2) :=
  LinearMap.pi (fun i : ↥t => configurationProjection p i.val)

theorem configurationSelectedProjection_surjective (p : ↥(profileFiber R ε))
    (t : Finset (ProfileBlock ε p.val)) :
    Function.Surjective (configurationSelectedProjection p t) := by
  classical
  intro y
  let f (i : ProfileBlock ε p.val) : Fin (profileOrbitRank i.1) → ZMod 2 :=
    if hi : i ∈ t then y ⟨i,hi⟩ else 0
  refine ⟨(configurationCoordinates p).symm f,?_⟩
  funext i
  simp [configurationSelectedProjection,configurationProjection,f,i.property]

def ConfigurationJointFull (w : ℕ) (x : LabelledConfiguration R ε) : Prop :=
  ∀ (t : Finset (ProfileBlock ε x.1.val)), t.card ≤ w →
    x.2.2.map (configurationSelectedProjection x.1 t) = ⊤

private abbrev SelectedCoordinates (p : ↥(profileFiber R ε))
    (t : Finset (ProfileBlock ε p.val)) := Σ i : ↥t, Fin (profileOrbitRank i.val.1)

private theorem card_selectedCoordinates_le (p : ↥(profileFiber R ε))
    (t : Finset (ProfileBlock ε p.val)) :
    Fintype.card (SelectedCoordinates p t) ≤ 4*t.card := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _ : ↥t, 4 := Finset.sum_le_sum fun i _ => profileOrbitRank_le_four i.val.1
    _ = _ := by simp [Nat.mul_comm]

private noncomputable def flattenSelectedCoordinates (p : ↥(profileFiber R ε))
    (t : Finset (ProfileBlock ε p.val)) :
    ((i : ↥t) → Fin (profileOrbitRank i.val.1) → ZMod 2) ≃ₗ[ZMod 2]
      (Fin (Fintype.card (SelectedCoordinates p t)) → ZMod 2) :=
  (LinearEquiv.piCurry (ZMod 2)
    (fun (i : ↥t) (_ : Fin (profileOrbitRank i.val.1)) => ZMod 2)).symm.trans
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
        (Fintype.equivFin (SelectedCoordinates p t)).symm)

open scoped Classical in
private theorem bounded_finset_count_le {B : Type*} [Finite B]
    (w N : ℕ) (hN : Nat.card B ≤ N) (hN₁ : 1 ≤ N) :
    Nat.card {t : Finset B // t.card ≤ w} ≤ (w+1)*N^w := by
  let : Fintype B := Fintype.ofFinite B
  let A := {t : Finset B // t.card ≤ w}
  let T := Σ k : Fin (w+1), {t : Finset B // t.card = k.val}
  let f (t : A) : T :=
    ⟨⟨t.val.card,Nat.lt_succ_of_le t.property⟩,t.val,rfl⟩
  have hf : Function.Injective f := by
    intro t u h
    exact Subtype.ext (congrArg (fun j : T => j.2.val) h)
  apply (Nat.card_le_card_of_injective f hf).trans
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Fin (w+1), N^w := by
      apply Finset.sum_le_sum
      intro k _
      rw [Nat.card_eq_fintype_card,Fintype.card_finset_len,Fintype.card_eq_nat_card]
      exact (Nat.choose_le_pow _ _).trans
        ((Nat.pow_le_pow_left hN _).trans
          (Nat.pow_le_pow_right hN₁ (Nat.le_of_lt_succ k.isLt)))
    _ = _ := by simp

private instance (d : ℕ) : Finite (Module.Dual (ZMod 2) (Fin d → ZMod 2)) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

private theorem cardinal_projectionWitness_le {ι : Type*} [Finite ι] (d : ι → ℕ)
    (m : ℕ) (hd : ∀ i, d i ≤ m) : Nat.card (ProjectionWitness d) ≤ 2^m*Nat.card ι := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  unfold ProjectionWitness
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : ι, 2^m := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ Nat.card (Module.Dual (ZMod 2) (Fin (d i) → ZMod 2)) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
        _ = 2^d i := by
          rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Subspace.dual_finrank_eq]
          simp
        _ ≤ 2^m := Nat.pow_le_pow_right (by decide) (hd i)
    _ = _ := by simp [Nat.card_eq_fintype_card,Nat.mul_comm]

private theorem projectionFailure_withBound_le (R m : ℕ) {ι : Type*} [Finite ι]
    {d : ι → ℕ} (hd : ∀ i, d i ≤ m)
    (p : ∀ i, (Fin R → ZMod 2) →ₗ[ZMod 2] (Fin (d i) → ZMod 2))
    (hp : ∀ i, Function.Surjective (p i)) :
    uniformFraction (fun S : Submodule (ZMod 2) (Fin R → ZMod 2) => ∃ i, S.map (p i) ≠ ⊤) ≤
      5*(2:ℝ)^m*Nat.card ι*(1/2:ℝ)^(R/4) := by
  classical
  let U := Submodule (ZMod 2) (Fin R → ZMod 2)
  let : Fintype (ProjectionWitness d) := Fintype.ofFinite _
  let B (w : ProjectionWitness d) := {S : U | S ≤ LinearMap.ker (projectionFunctional p w)}
  have he : {S : U | ∃ i, S.map (p i) ≠ ⊤} = ⋃ w, B w := by
    ext S
    simpa [B] using projection_failure_iff p S
  change (({S : U | ∃ i, S.map (p i) ≠ ⊤}).ncard:ℝ)/Nat.card U ≤ _
  rw [he]
  have hu : (((⋃ w, B w).ncard:ℕ):ℝ) ≤ ∑ w, ((B w).ncard:ℝ) := by
    exact_mod_cast Set.ncard_iUnion_le_of_fintype B
  calc
    _ ≤ (∑ w, ((B w).ncard:ℝ))/Nat.card U :=
      div_le_div_of_nonneg_right hu (by positivity)
    _ = ∑ w, (B w).ncard/(Nat.card U:ℝ) := Finset.sum_div ..
    _ ≤ ∑ _ : ProjectionWitness d, 5*(1/2:ℝ)^(R/4) := by
      apply Finset.sum_le_sum
      intro w _
      exact uniformFraction_kernel_le R (projectionFunctional p w) (projectionFunctional_ne_zero p hp w)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
      have hc : (Nat.card (ProjectionWitness d):ℝ) ≤ (2:ℝ)^m*Nat.card ι := by
        exact_mod_cast cardinal_projectionWitness_le d m hd
      calc
        _ ≤ ((2:ℝ)^m*Nat.card ι)*(5*(1/2:ℝ)^(R/4)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring

set_option maxHeartbeats 850000 in

theorem configurationJointFull_failure_le (R w : ℕ) (ε : Bool) :
    uniformFraction (fun x : LabelledConfiguration R ε => ¬ ConfigurationJointFull w x) ≤
      5*(2:ℝ)^(4*w)*(w+1)*((R:ℝ)+1)^w*(1/2:ℝ)^(R/4) := by
  classical
  change uniformFraction (fun x : LabelledConfiguration R ε =>
    ¬ ∀ (t : Finset (ProfileBlock ε x.1.val)), t.card ≤ w →
      x.2.2.map (configurationSelectedProjection x.1 t) = ⊤) ≤ _
  refine labelledConfiguration_probability_le ε R (fun p _ S =>
    ¬ ∀ (t : Finset (ProfileBlock ε p.val)), t.card ≤ w →
      S.map (configurationSelectedProjection p t) = ⊤) ?_
  intro p l
  let T := {t : Finset (ProfileBlock ε p.val) // t.card ≤ w}
  let d (t : T) := Fintype.card (SelectedCoordinates p t.val)
  let q (t : T) := (flattenSelectedCoordinates p t.val).toLinearMap.comp
    (configurationSelectedProjection p t.val)
  have hq (t : T) : Function.Surjective (q t) :=
    (flattenSelectedCoordinates p t.val).surjective.comp
      (configurationSelectedProjection_surjective p t.val)
  have hd (t : T) : d t ≤ 4*w :=
    (card_selectedCoordinates_le p t.val).trans (Nat.mul_le_mul_left 4 t.property)
  have htop (S : Submodule (ZMod 2) (Fin R → ZMod 2)) (t : T) :
      S.map (q t) = ⊤ ↔ S.map (configurationSelectedProjection p t.val) = ⊤ := by
    rw [show q t = (flattenSelectedCoordinates p t.val).toLinearMap.comp
      (configurationSelectedProjection p t.val) from rfl,Submodule.map_comp]
    simp
  have hfailure : (fun S : Submodule (ZMod 2) (Fin R → ZMod 2) =>
      ¬ ∀ (t : Finset (ProfileBlock ε p.val)), t.card ≤ w →
        S.map (configurationSelectedProjection p t) = ⊤) =
      (fun S => ∃ t : T, S.map (q t) ≠ ⊤) := by
    funext S
    apply propext
    simp only [not_forall]
    constructor
    · rintro ⟨t,ht,hp⟩
      exact ⟨⟨t,ht⟩,fun h => hp ((htop S ⟨t,ht⟩).mp h)⟩
    · rintro ⟨t,hp⟩
      exact ⟨t.val,t.property,fun h => hp ((htop S t).mpr h)⟩
  rw [hfailure]
  apply (projectionFailure_withBound_le R (4*w) hd q hq).trans
  have hT : (Nat.card T:ℝ) ≤ (w+1)*((R:ℝ)+1)^w := by
    exact_mod_cast bounded_finset_count_le w (R+1) (card_profileBlock_le p) (by omega)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 5*(2:ℝ)^(4*w)))
    (by positivity : 0 ≤ (1/2:ℝ)^(R/4))).trans_eq (by ring)

theorem configurationJointFull_failure_le_degree (n w : ℕ) (ε : Bool) :
    uniformFraction (fun x : LabelledConfiguration (n/2) ε => ¬ ConfigurationJointFull w x) ≤
      10*(2:ℝ)^(4*w)*(w+1)*((n:ℝ)+1)^w*(2:ℝ)^(-(n:ℝ)/8) := by
  apply (configurationJointFull_failure_le (n/2) w ε).trans
  have hn : ((n/2:ℕ):ℝ)+1 ≤ (n:ℝ)+1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.div_le_self n 2) 1
  have hpow : (((n/2:ℕ):ℝ)+1)^w ≤ ((n:ℝ)+1)^w := pow_le_pow_left₀ (by positivity) hn _
  have hf : (1/2:ℝ)^((n/2)/4) ≤ 2*(2:ℝ)^(-(n:ℝ)/8) := by
    rw [one_div,inv_pow,← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    have hfloor : (n:ℝ) ≤ 8*((n/2/4:ℕ):ℝ)+7 := by
      exact_mod_cast (show n ≤ 8*(n/2/4)+7 by omega)
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show -((n/2/4:ℕ):ℝ) ≤ 1-(n:ℝ)/8 by linarith)).trans_eq
    rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one,neg_div]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hf
    (by positivity) (by positivity)).trans_eq (by ring)

end Erdos1162
end M714

section M762
namespace Erdos1162

open MulAction

theorem exists_prime_original_minimal_block
    {p : ℕ} [Fact p.Prime] {A X : Type} [Group A] [Finite A] [Finite X]
    [MulAction A X] [IsPretransitive A X] (hp : IsPGroup p A)
    (x : X) (hdegree : p < Nat.card X) :
    ∃ B : Set X, IsMinimalBlock A x B ∧ Nat.card B = p := by
  classical
  let S := stabilizer A x
  have hindex : S.index = Nat.card X := index_stabilizer_of_transitive A x
  have hS : S < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    rw [he, Subgroup.index_top] at hindex
    have hp := (Fact.out : p.Prime).two_le
    omega
  let : Finite (Subgroup A) :=
    Finite.of_injective (fun H : Subgroup A => (H : Set A)) SetLike.coe_injective
  let : Fintype (Subgroup A) := Fintype.ofFinite _
  let : LocallyFiniteOrder (Subgroup A) := Fintype.toLocallyFiniteOrder
  obtain ⟨K, hSK, _⟩ := exists_covBy_le_of_lt hS
  have hKindex : S.relIndex K = p := Erdos1162.IsPGroup.relIndex_eq_of_covBy hp hSK
  have hK : K < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    rw [he, Subgroup.relIndex_top_right, hindex] at hKindex
    exact (ne_of_gt hdegree) hKindex
  refine ⟨orbit K x, isMinimalBlock_orbit hSK hK.ne, ?_⟩
  exact (card_orbit_eq_relIndex K x).trans hKindex

end Erdos1162
end M762

section M792
open Equiv

namespace Erdos1162

namespace MatchedDihedralCoordinates

def dihedralCodePerm (c : Fin 8) : Perm (Fin 4) :=
  (if 4 ≤ c.val then swap 0 2 * swap 1 3 else 1) *
    ((if c.val.testBit 0 then swap 0 1 else 1) *
      (if c.val.testBit 1 then swap 2 3 else 1))

theorem dihedralCode_commute :
    ∀ c, dihedralCodePerm c * squareFlip = squareFlip * dihedralCodePerm c := by
  decide +kernel

def dihedralCode (c : Fin 8) : dihedralBlock :=
  ⟨dihedralCodePerm c, Subgroup.mem_centralizer_singleton_iff.mpr (dihedralCode_commute c)⟩

private theorem dihedralCode_injective : Function.Injective dihedralCode := by
  intro a b h
  exact (show ∀ a b : Fin 8, dihedralCodePerm a = dihedralCodePerm b → a = b by
    decide +kernel) a b (congrArg Subtype.val h)

private theorem dihedralCode_surjective : Function.Surjective dihedralCode := by
  let : Fintype dihedralBlock := Fintype.ofFinite _
  have hcard : Nat.card dihedralBlock = 8 := card_profileOrbitNormalizer 0
  have h : Fintype.card (Fin 8) = Fintype.card dihedralBlock := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]
  exact ((Fintype.bijective_iff_injective_and_card dihedralCode).mpr
    ⟨dihedralCode_injective, h⟩).2

theorem dihedralCode_exchange : ∀ a : Fin 8,
    (dihedralPairExchange (dihedralCode a)).toAdd.val = a.val / 4 := by
  decide +kernel

def dihedralCodeMul (a b : Fin 8) : Fin 8 :=
  let bits := a.val % 4
  let transported := if 4 ≤ b.val then 2 * (bits % 2) + bits / 2 else bits
  ⟨(4 * ((a.val / 4) ^^^ (b.val / 4)) + (transported ^^^ (b.val % 4))) % 8,
    Nat.mod_lt _ (by decide)⟩

private theorem dihedralCode_mul (a b : Fin 8) :
    dihedralCode (dihedralCodeMul a b) = dihedralCode a * dihedralCode b := by
  apply Subtype.ext
  exact (show ∀ a b : Fin 8,
    dihedralCodePerm (dihedralCodeMul a b) = dihedralCodePerm a * dihedralCodePerm b by
    decide +kernel) a b

def leftCode (c : Fin 32) : Fin 8 :=
  ⟨4 * (c.val / 16) + (c.val / 4) % 4, by have := c.isLt; omega⟩

def rightCode (c : Fin 32) : Fin 8 :=
  ⟨4 * (c.val / 16) + c.val % 4, by have := c.isLt; omega⟩

theorem codes_share_exchange (c : Fin 32) :
    (leftCode c).val / 4 = (rightCode c).val / 4 := by
  have := c.isLt
  change (4 * (c.val / 16) + (c.val / 4) % 4) / 4 =
    (4 * (c.val / 16) + c.val % 4) / 4
  omega

end MatchedDihedralCoordinates

open MatchedDihedralCoordinates

def matchedDihedralCode (c : Fin 32) : matchedDihedral :=
  ⟨(dihedralCode (leftCode c), dihedralCode (rightCode c)), by
    have h : (dihedralPairExchange (dihedralCode (leftCode c))).toAdd.val =
        (dihedralPairExchange (dihedralCode (rightCode c))).toAdd.val := by
      rw [dihedralCode_exchange (leftCode c), dihedralCode_exchange (rightCode c)]
      exact codes_share_exchange c
    exact congrArg Multiplicative.ofAdd ((ZMod.val_injective 2) h)⟩

theorem matchedDihedralCode_injective : Function.Injective matchedDihedralCode := by
  intro a b h
  have hl := dihedralCode_injective (congrArg (fun g : matchedDihedral => g.val.1) h)
  have hr := dihedralCode_injective (congrArg (fun g : matchedDihedral => g.val.2) h)
  exact (show ∀ a b : Fin 32,
    leftCode a = leftCode b → rightCode a = rightCode b → a = b by decide +kernel) a b hl hr

theorem matchedDihedralCode_surjective : Function.Surjective matchedDihedralCode := by
  intro g
  obtain ⟨a, ha⟩ := dihedralCode_surjective g.val.1
  obtain ⟨b, hb⟩ := dihedralCode_surjective g.val.2
  have hq : a.val / 4 = b.val / 4 := by
    rw [← dihedralCode_exchange, ← dihedralCode_exchange, ha, hb, (mem_matchedDihedral _).mp g.property]
  obtain ⟨c, hc₁, hc₂⟩ := (show ∀ a b : Fin 8, a.val / 4 = b.val / 4 →
    ∃ c : Fin 32, leftCode c = a ∧ rightCode c = b by decide +kernel) a b hq
  refine ⟨c, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change dihedralCode (leftCode c) = g.val.1
    simpa only [hc₁] using ha
  · change dihedralCode (rightCode c) = g.val.2
    simpa only [hc₂] using hb

theorem matchedDihedralCode_zero : matchedDihedralCode 0 = 1 := by
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext <;> decide +kernel

def matchedDihedralCodeMul (a b : Fin 32) : Fin 32 :=
  let c := dihedralCodeMul (leftCode a) (leftCode b)
  let d := dihedralCodeMul (rightCode a) (rightCode b)
  ⟨(16 * (c.val / 4) + 4 * (c.val % 4) + d.val % 4) % 32, Nat.mod_lt _ (by decide)⟩

theorem matchedDihedralCode_mul (a b : Fin 32) :
    matchedDihedralCode (matchedDihedralCodeMul a b) =
      matchedDihedralCode a * matchedDihedralCode b := by
  have hl := (show ∀ a b : Fin 32, leftCode (matchedDihedralCodeMul a b) =
    dihedralCodeMul (leftCode a) (leftCode b) by decide +kernel) a b
  have hr := (show ∀ a b : Fin 32, rightCode (matchedDihedralCodeMul a b) =
    dihedralCodeMul (rightCode a) (rightCode b) by decide +kernel) a b
  apply Subtype.ext
  apply Prod.ext
  · change dihedralCode (leftCode (matchedDihedralCodeMul a b)) = _
    rw [hl, dihedralCode_mul]
    rfl
  · change dihedralCode (rightCode (matchedDihedralCodeMul a b)) = _
    rw [hr, dihedralCode_mul]
    rfl

end Erdos1162
end M792

section M814
open Equiv

namespace Erdos1162

def SameTripleSign {b t : ℕ} (B : Subgroup (TripleSignProduct b t)) (i j : Fin t) : Prop :=
  ∀ x : B, x.val.2 i = x.val.2 j

def tripleSignSetoid {b t : ℕ} (B : Subgroup (TripleSignProduct b t)) : Setoid (Fin t) where
  r := SameTripleSign B
  iseqv := ⟨fun _ _ => rfl, fun h x => (h x).symm, fun h₁ h₂ x => (h₁ x).trans (h₂ x)⟩

noncomputable def tripleSignClassCount {b t : ℕ} (B : Subgroup (TripleSignProduct b t)) : ℕ :=
  Nat.card (Quotient (tripleSignSetoid B))

def IsTripleSignChart {b t d : ℕ} (B : Subgroup (TripleSignProduct b t)) (r : Fin t → Fin d) : Prop :=
  Function.Surjective r ∧ ∀ i j, r i = r j ↔ SameTripleSign B i j

theorem exists_tripleSignChart {b t d : ℕ} (B : Subgroup (TripleSignProduct b t))
    (hd : tripleSignClassCount B = d) : ∃ r : Fin t → Fin d, IsTripleSignChart B r := by
  classical
  let p : Fin t → Quotient (tripleSignSetoid B) := Quotient.mk _
  let e : Quotient (tripleSignSetoid B) ≃ Fin d := Finite.equivFinOfCardEq hd
  refine ⟨e ∘ p, e.surjective.comp Quotient.mk_surjective, ?_⟩
  intro i j
  constructor
  · intro h
    exact Quotient.exact (e.injective h)
  · intro h
    exact congrArg e (Quotient.sound h)

theorem tripleSignClassCount_le {b t : ℕ} (B : Subgroup (TripleSignProduct b t)) :
    tripleSignClassCount B ≤ t := by
  obtain ⟨r,hr⟩ := exists_tripleSignChart B rfl
  simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective r hr.1

theorem tripleSignClassCount_pos {b t : ℕ} (B : Subgroup (TripleSignProduct b t)) (ht : 0 < t) :
    0 < tripleSignClassCount B := by
  let x : Fin t := ⟨0, ht⟩
  let : Nonempty (Quotient (tripleSignSetoid B)) := ⟨Quotient.mk _ x⟩
  exact Nat.card_pos

def inflateTripleSigns (b : ℕ) {t d : ℕ} (r : Fin t → Fin d) :
    TripleSignProduct b d →* TripleSignProduct b t :=
  (MonoidHom.id _).prodMap {
    toFun := fun v i => v (r i)
    map_one' := rfl
    map_mul' := fun _ _ => rfl }

theorem inflateTripleSigns_injective (b : ℕ) {t d : ℕ} {r : Fin t → Fin d}
    (hr : Function.Surjective r) : Function.Injective (inflateTripleSigns b r) := by
  intro x y h
  refine Prod.ext ?_ ?_
  · exact congrArg (fun z : TripleSignProduct b t => z.1) h
  · funext j
    obtain ⟨i,rfl⟩ := hr j
    exact congrFun (congrArg Prod.snd h) i

noncomputable def compressTripleSigns (b : ℕ) {t d : ℕ} {r : Fin t → Fin d}
    (hr : Function.Surjective r) : TripleSignProduct b t →* TripleSignProduct b d :=
  inflateTripleSigns b (Function.surjInv hr)

theorem map_compressTripleSigns_recover {b t d : ℕ} (B : Subgroup (TripleSignProduct b t))
    {r : Fin t → Fin d} (hr : Function.Surjective r)
    (hconstant : ∀ i j, r i = r j → SameTripleSign B i j) :
    (B.map (compressTripleSigns b hr)).map (inflateTripleSigns b r) = B := by
  have hfix (x : TripleSignProduct b t) (hx : x ∈ B) :
      (inflateTripleSigns b r) ((compressTripleSigns b hr) x) = x := by
    refine Prod.ext rfl ?_
    funext i
    exact hconstant _ _ (Function.surjInv_eq hr (r i)) ⟨x,hx⟩
  rw [Subgroup.map_map]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change (inflateTripleSigns b r) ((compressTripleSigns b hr) y) ∈ B
    rwa [hfix y hy]
  · intro hx
    exact ⟨x,hx,hfix x hx⟩

theorem card_subgroups_tripleSignProduct_le (b d : ℕ) :
    Nat.card (Subgroup (TripleSignProduct b d)) ≤ Nat.card (Subgroup (Perm (Fin (b+2*d)))) :=
  Nat.card_le_card_of_injective _ (Subgroup.map_injective (realizeTripleSigns_injective b d))

theorem card_tripleSignImages_classCount_le (b t d : ℕ) :
    Nat.card {B : Subgroup (TripleSignProduct b t) // tripleSignClassCount B = d} ≤
      d^t * Nat.card (Subgroup (Perm (Fin (b+2*d)))) := by
  classical
  let A := {B : Subgroup (TripleSignProduct b t) // tripleSignClassCount B = d}
  let Chart := {r : Fin t → Fin d // Function.Surjective r}
  let Code := Chart × Subgroup (TripleSignProduct b d)
  let decode (z : Code) := z.2.map (inflateTripleSigns b z.1.val)
  have cover (B : A) : ∃ z : Code, decode z = B.val := by
    obtain ⟨r,hr,hf⟩ := exists_tripleSignChart B.val B.property
    refine ⟨(⟨r,hr⟩, B.val.map (compressTripleSigns b hr)), ?_⟩
    exact map_compressTripleSigns_recover B.val hr (fun i j h => (hf i j).mp h)
  have hencode : Function.Injective (fun B : A => (cover B).choose) := by
    intro B J he
    exact Subtype.ext ((cover B).choose_spec.symm.trans
      ((congrArg decode he).trans (cover J).choose_spec))
  have hcharts : Nat.card Chart ≤ d^t := by
    have h := Nat.card_le_card_of_injective (Subtype.val : Chart → Fin t → Fin d) Subtype.val_injective
    simpa only [Nat.card_fun, Nat.card_fin] using h
  apply (Nat.card_le_card_of_injective _ hencode).trans
  change Nat.card Code ≤ _
  rw [Nat.card_prod]
  exact Nat.mul_le_mul hcharts (card_subgroups_tripleSignProduct_le b d)

theorem card_binary_tripleSignImages_classCount_le (b t d : ℕ) :
    Nat.card {B : Subgroup (TripleSignProduct b t) // IsPGroup 2 B ∧ tripleSignClassCount B = d} ≤
      d^t * Nat.card (Subgroup (Perm (Fin (b+2*d)))) := by
  let f (B : {B : Subgroup (TripleSignProduct b t) // IsPGroup 2 B ∧ tripleSignClassCount B = d}) :
      {B : Subgroup (TripleSignProduct b t) // tripleSignClassCount B = d} := ⟨B.val,B.property.2⟩
  refine (Nat.card_le_card_of_injective f ?_).trans (card_tripleSignImages_classCount_le b t d)
  intro B J h
  apply Subtype.ext
  exact congrArg (fun z : {B : Subgroup (TripleSignProduct b t) // tripleSignClassCount B = d} =>
    z.val) h

end Erdos1162
end M814

section M822
open Equiv MulAction

namespace Erdos1162

open WreathProduct

section Wreath

variable {A D Q I : Type} [Group A] [Group D] [Group Q] [MulAction Q I]
  (ρ : A →* WreathProduct D Q I) (f : D →* Perm (Fin 3))

abbrev quartetCubicCore : Subgroup A := ((WreathProduct.map (Equiv.Perm.sign.comp f)).comp ρ).ker

theorem quartet_cubic_core_top (n : quartetCubicCore ρ f) : (ρ n.val).right = 1 :=
  (mem_ker_map_comp.mp n.property).1

def quartetCubicCoordinate (i : I) : quartetCubicCore ρ f →* D :=
  (Equiv.Perm.sign.comp f).ker.subtype.comp (WreathProduct.kernelCoordinate ρ _ i)

private def quartetCubicPermutation (i : I) : quartetCubicCore ρ f →* alternatingGroup (Fin 3) :=
  (f.comp (quartetCubicCoordinate ρ f i)).codRestrict _ (fun n =>
    (WreathProduct.kernelCoordinate ρ (Equiv.Perm.sign.comp f) i n).property)

private theorem quartet_card_alt_three : Nat.card (alternatingGroup (Fin 3)) = 3 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

theorem quartet_cubic_core_isPGroup (hρ : Function.Injective ρ) (hf : Function.Injective f) :
    IsPGroup 3 (quartetCubicCore ρ f) := by
  intro n
  refine ⟨1,?_⟩
  rw [pow_one]
  apply pi_kernelCoordinate_injective hρ (Equiv.Perm.sign.comp f)
  funext i
  apply Subtype.ext
  change quartetCubicCoordinate ρ f i (n^3) = quartetCubicCoordinate ρ f i 1
  rw [map_pow, map_one]
  apply hf
  have h := congrArg (fun g : alternatingGroup (Fin 3) => g.val)
    (pow_card_eq_one' (x := quartetCubicPermutation ρ f i n))
  rw [quartet_card_alt_three] at h
  change (f (quartetCubicCoordinate ρ f i n))^3 = 1 at h
  simpa only [map_pow, map_one] using h

theorem quartetCubicCoordinate_conj (a : A) (n : quartetCubicCore ρ f) (i : I) :
    quartetCubicCoordinate ρ f ((ρ a).right • i) (MulAut.conjNormal a n) =
      (ρ a).left ((ρ a).right • i) * quartetCubicCoordinate ρ f i n *
        ((ρ a).left ((ρ a).right • i))⁻¹ := by
  change (ρ (a*n.val*a⁻¹)).left ((ρ a).right • i) = _
  simp only [map_mul, map_inv, mul_left_apply, SemidirectProduct.mul_right, inv_left_apply,
    quartet_cubic_core_top ρ f n, mul_one, inv_smul_smul]
  rfl

theorem quartet_cubic_coordinate_card (hρ : Function.Injective ρ) (hf : Function.Injective f)
    (htrans : ∀ i j : I, ∃ a : A, (ρ a).right • i = j)
    (hN : quartetCubicCore ρ f ≠ ⊥) (i : I) :
    Nat.card (quartetCubicCoordinate ρ f i).range = 3 := by
  let c := quartetCubicCoordinate ρ f i
  let j : c.range →* alternatingGroup (Fin 3) :=
    (f.comp c.range.subtype).codRestrict _ (fun y => by
      obtain ⟨n,hn⟩ := y.property
      change Equiv.Perm.sign (f y.val) = 1
      rw [← hn]
      exact (quartetCubicPermutation ρ f i n).property)
  have hj : Function.Injective j := fun _ _ h => Subtype.ext
    (hf (congrArg (fun d : alternatingGroup (Fin 3) => d.val) h))
  have hd := Subgroup.card_dvd_of_injective j hj
  rw [quartet_card_alt_three] at hd
  rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
  · exfalso
    apply hN
    apply bot_unique
    intro n hn
    have he : (⟨n,hn⟩ : quartetCubicCore ρ f) = 1 := by
      apply pi_kernelCoordinate_injective hρ (Equiv.Perm.sign.comp f)
      funext k
      apply Subtype.ext
      obtain ⟨a,ha⟩ := htrans k i
      let n' : quartetCubicCore ρ f := MulAut.conjNormal a ⟨n,hn⟩
      let : Subsingleton c.range := (Nat.card_eq_one_iff_unique.mp h).1
      have hh : c n' = 1 := congrArg Subtype.val (Subsingleton.elim (c.rangeRestrict n') 1)
      have hmove := quartetCubicCoordinate_conj ρ f a ⟨n,hn⟩ k
      rw [ha] at hmove
      change c n' = (ρ a).left i * quartetCubicCoordinate ρ f k ⟨n,hn⟩ * ((ρ a).left i)⁻¹ at hmove
      rw [hh] at hmove
      change quartetCubicCoordinate ρ f k ⟨n,hn⟩ = quartetCubicCoordinate ρ f k 1
      rw [map_one]
      have hfix := congrArg (fun u => ((ρ a).left i)⁻¹*u*(ρ a).left i) hmove.symm
      convert hfix using 1 <;> group
    exact congrArg Subtype.val he
  · exact h

theorem quartet_cubic_core_local_dual_orbit (hρ : Function.Injective ρ) (hf : Function.Injective f)
    (htrans : ∀ i j : I, ∃ a : A, (ρ a).right • i = j)
    (hN : quartetCubicCore ρ f ≠ ⊥) (i : I) :
    ∃ v : Module.Dual (ZMod 2) QuartetBinaryPlane, v ≠ 0 ∧
      ∀ w : Module.Dual (ZMod 2) QuartetBinaryPlane, w ≠ 0 →
        ∃ n : quartetCubicCore ρ f,
          quartetPairingRepresentation.dual (f (quartetCubicCoordinate ρ f i n)) v = w := by
  let : Finite D := Finite.of_injective f hf
  let c := quartetCubicCoordinate ρ f i
  let σ := quartetPairingRepresentation.comp (f.comp c.range.subtype)
  have hσ : Function.Injective σ := quartetPairingRepresentation_injective.comp
    (hf.comp Subtype.val_injective)
  obtain ⟨v,hv,hall⟩ := quartet_binary_dual_orbit_of_card_three σ
    (quartet_cubic_coordinate_card ρ f hρ hf htrans hN i) hσ
  refine ⟨v,hv,fun w hw => ?_⟩
  obtain ⟨z,hz⟩ := hall w hw
  obtain ⟨n,hn⟩ := z.property
  refine ⟨n,?_⟩
  rw [show quartetCubicCoordinate ρ f i n = z.val from hn]
  rw [Representation.dual_apply] at hz ⊢
  change (Module.Dual.transpose (quartetPairingRepresentation (f (z⁻¹ : c.range).val))) v = w at hz
  rw [Subgroup.coe_inv, map_inv] at hz
  exact hz

end Wreath

end Erdos1162
end M822

section M843
open scoped IsMulCommutative

namespace Erdos1162

theorem card_subgroups_le_of_coprime_index {G : Type*} [CommGroup G] [Finite G]
    (P : Subgroup G) (hcop : (Nat.card P).Coprime P.index) :
    Nat.card (Subgroup G) ≤ Nat.card (Subgroup P) * Nat.card (Subgroup (G ⧸ P)) := by
  let q := QuotientGroup.mk' P
  let encode (H : Subgroup G) := (H.subgroupOf P, H.map q)
  have recover {H K : Subgroup G} (h₁ : H.subgroupOf P ≤ K.subgroupOf P)
      (h₂ : H.map q ≤ K.map q) : H ≤ K := by
    intro x hx
    have hindex : x ^ P.index ∈ K := @h₁ ⟨x ^ P.index, P.pow_index_mem x⟩ (H.pow_mem hx _)
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp (h₂ (Subgroup.mem_map_of_mem q hx))
    have hxy : x / y ∈ P := (QuotientGroup.eq_one_iff _).mp (by
      change q (x / y) = 1
      rw [map_div, hyx, div_self'])
    have hp : (x / y) ^ Nat.card P = 1 :=
      congrArg Subtype.val (pow_card_eq_one' (x := (⟨x/y, hxy⟩ : P)))
    have he : x ^ Nat.card P = y ^ Nat.card P := div_eq_one.mp (by simpa only [div_pow] using hp)
    apply (QuotientGroup.eq_one_iff x).mp
    apply (pow_eq_one_iff_of_coprime hcop).mp
    exact ⟨by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, he]; exact K.pow_mem hy _,
           by rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr hindex⟩
  have hi : Function.Injective encode := fun H K he =>
    le_antisymm (recover (congrArg Prod.fst he).le (congrArg Prod.snd he).le)
      (recover (congrArg Prod.fst he).ge (congrArg Prod.snd he).ge)
  exact (Nat.card_le_card_of_injective encode hi).trans_eq (Nat.card_prod _ _)

theorem binary_and_odd_subgroup_counts {G : Type*} [CommGroup G] [Finite G] (a u : ℕ)
    (hcard : Nat.card G = 2^a * u) (hu : Odd u) :
    ∃ P : Subgroup G, Nat.card P = 2^a ∧ Nat.card (G ⧸ P) = u ∧
      Nat.card (Subgroup G) ≤ Nat.card (Subgroup P) * Nat.card (Subgroup (G ⧸ P)) := by
  obtain ⟨P,hP⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 2 (show 2^a ∣ Nat.card G from ⟨u, hcard⟩)
  have hs := P.card_mul_index
  rw [hP, hcard] at hs
  have hidx : P.index = u := Nat.eq_of_mul_eq_mul_left (by positivity) hs
  refine ⟨P, hP, hidx, card_subgroups_le_of_coprime_index P ?_⟩
  rw [hP, hidx]
  exact hu.coprime_two_left.pow_left a

theorem card_subgroups_abelian_le {G : Type*} [Group G] [IsMulCommutative G] [Finite G]
    (a b u : ℕ) (hcard : Nat.card G = 2^a * u) (hu : Odd u) (hb : u ≤ 3^b) :
    Nat.card (Subgroup G) ≤ ((a + 1) * 2 ^ ((a + 1)^2 / 4)) *
      ((b + 1) * 3 ^ ((b + 1)^2 / 4)) := by
  obtain ⟨P,hP,hQ,h⟩ := binary_and_odd_subgroup_counts a u hcard hu
  exact h.trans (Nat.mul_le_mul (card_subgroups_pGroup_le 2 a hP)
    (card_subgroups_odd_le b (hQ.symm ▸ hu) (hQ.symm ▸ hb)))

end Erdos1162
end M843

section M846
open Filter
open scoped Topology

namespace Erdos1162

theorem subgroupCount_div_benchmark_tendsto_of_mul_two_pow_le {count : ℕ → ℕ}
    (h : ∀ᶠ n : ℕ in atTop, count n * 2 ^ n ≤
      Nat.card (LabelledConfiguration (n / 2) (decide (n % 2 = 1)))) :
    Tendsto (fun n => (count n : ℝ) / subgroupCountBenchmark n) atTop (𝓝 0) := by
  have hdec : Tendsto (fun n : ℕ => ((2 : ℝ)^n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  apply squeeze_zero' _ _ hdec
  · filter_upwards with n
    rw [← card_configuration_eq_benchmark]
    positivity
  · filter_upwards [h] with n hn
    rw [← card_configuration_eq_benchmark]
    have hpos : (0 : ℝ) < Nat.card (LabelledConfiguration (n/2) (decide (n %2 = 1))) :=
      by exact_mod_cast Nat.card_pos
    rw [← one_div, div_le_div_iff₀ hpos (by positivity), one_mul]
    exact_mod_cast hn

end Erdos1162
end M846

section M847
namespace Erdos1162

theorem profileContribution_le_configurationCount {R : ℕ} {ε : Bool} {p : OrbitProfile}
    (hp : p ∈ profileFiber R ε) :
    ((2*R + ε.toNat).factorial : ℝ) * profileWeight p *
      Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) ≤ Nat.card (LabelledConfiguration R ε) := by
  let U := Submodule (ZMod 2) (Fin R → ZMod 2)
  let f : ProfileLayout ε p × U → LabelledConfiguration R ε := fun x => ⟨⟨p, hp⟩, x⟩
  have hi : Function.Injective f := fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod] at h
  rw [← card_profileLayout hp]
  exact_mod_cast h

theorem octetProfile_benchmark_lower (n : ℕ) :
    (n.factorial : ℝ) * Nat.card (Submodule (ZMod 2) (Fin (n/2) → ZMod 2)) ≤
      ((384 : ℝ) ^ (n/2/4) * (n/2/4).factorial * 2 ^ (n/2 %4) * (n/2 %4).factorial) *
        subgroupCountBenchmark n := by
  let R := n / 2
  let ε := decide (n % 2 = 1)
  let p : OrbitProfile := ((((0, 0), R % 4), R / 4), false)
  have hp : p ∈ profileFiber R ε := by
    simp [p, profileRank, lightDegree]
    omega
  have h := profileContribution_le_configurationCount hp
  rw [degree_from_rank_parity n, card_configuration_eq_benchmark] at h
  let D : ℝ := 384 ^ (R/4) * (R/4).factorial * 2 ^ (R %4) * (R %4).factorial
  have hw : D * profileWeight p = 1 := by
    simp [D, p, profileWeight, orbitWeight]
    field_simp
  change _ ≤ D * subgroupCountBenchmark n
  calc
    _ = D * ((n.factorial : ℝ) * profileWeight p *
        Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2))) := by
      calc
        _ = (D * profileWeight p) * ((n.factorial : ℝ) *
              Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2))) := by rw [hw, one_mul]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by dsimp [D]; positivity)

end Erdos1162
end M847

section M885
open Equiv Equiv.Perm
open scoped BigOperators

namespace Erdos1162

set_option maxRecDepth 2048 in
local instance natFourFiniteMonoidHom {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] :
    Finite (A →* B) :=
  Finite.of_injective _ (DFunLike.coe_injective : Function.Injective fun φ : A →* B => (φ : A → B))

set_option maxRecDepth 2048 in
local instance natFourNormalLabel {A : Type*} [Group A] (K : {K : Subgroup A // K.Normal}) :
    K.1.Normal :=
  K.2

set_option maxRecDepth 2048 in
private theorem perm_three_exists_commutator :
    ∀ a : Perm (Fin 3), a ≠ 1 → ∃ b : Perm (Fin 3),
      a * b * a⁻¹ * b⁻¹ ≠ 1 ∧ (a * b * a⁻¹ * b⁻¹) ^ 3 = 1 := by
  decide

set_option maxRecDepth 2048 in
private theorem perm_three_even_conjugate :
    ∀ x y : Perm (Fin 3), x ^ 3 = 1 → x ≠ 1 → sign y = 1 → y ≠ 1 →
      ∃ k : Perm (Fin 3), k * x * k⁻¹ = y := by
  decide

set_option maxRecDepth 2048 in
private theorem commutator_mem_of_left_mem {A : Type*} [Group A] {K : Subgroup A}
    (hK : K.Normal) {a : A} (ha : a ∈ K) (b : A) : a * b * a⁻¹ * b⁻¹ ∈ K := by
  have hconj : b * a⁻¹ * b⁻¹ ∈ K := hK.conj_mem _ (K.inv_mem ha) b
  simpa only [mul_assoc] using K.mul_mem ha hconj

set_option maxRecDepth 2048 in
private theorem normal_perm_three_cases (K : Subgroup (Perm (Fin 3))) (hK : K.Normal) :
    K = ⊥ ∨ K = alternatingGroup (Fin 3) ∨ K = ⊤ := by
  rcases K.bot_or_exists_ne_one with hbot | ⟨a, haK, ha1⟩
  · exact Or.inl hbot
  right
  obtain ⟨b, hne, hcube⟩ := perm_three_exists_commutator a ha1
  have hcK : a * b * a⁻¹ * b⁻¹ ∈ K := commutator_mem_of_left_mem hK haK b
  have hAK : alternatingGroup (Fin 3) ≤ K := by
    intro y hy
    by_cases hy1 : y = 1
    · rw [hy1]
      exact K.one_mem
    obtain ⟨k, rfl⟩ := perm_three_even_conjugate _ y hcube hne (mem_alternatingGroup.1 hy) hy1
    exact hK.conj_mem _ hcK k
  by_cases hKA : K ≤ alternatingGroup (Fin 3)
  · exact Or.inl (le_antisymm hKA hAK)
  right
  obtain ⟨z, hzK, hzA⟩ := IsConcreteLE.not_le_iff_exists.1 hKA
  refine eq_top_iff.2 fun y _ => ?_
  by_cases hyA : y ∈ alternatingGroup (Fin 3)
  · exact hAK hyA
  have hz : sign z = -1 := (Int.units_eq_one_or _).resolve_left (mt mem_alternatingGroup.2 hzA)
  have hy : sign y = -1 := (Int.units_eq_one_or _).resolve_left (mt mem_alternatingGroup.2 hyA)
  have hzy : z⁻¹ * y ∈ alternatingGroup (Fin 3) := by
    rw [mem_alternatingGroup, map_mul, map_inv, hz, hy]
    decide
  simpa using K.mul_mem hzK (hAK hzy)

set_option maxRecDepth 2048 in
private def perm_three_signFlip : Perm (Fin 3) →* Perm (Fin 3) :=
  MonoidHom.mk' (fun g => if sign g = 1 then 1 else swap 0 1) (by decide)

set_option maxRecDepth 2048 in
private theorem perm_three_signFlip_ker :
    perm_three_signFlip.ker = alternatingGroup (Fin 3) := by
  have hflip : ∀ g : Perm (Fin 3), perm_three_signFlip g = 1 ↔ sign g = 1 := by
    decide
  ext g
  rw [MonoidHom.mem_ker, mem_alternatingGroup]
  exact hflip g

set_option maxRecDepth 2048 in
private theorem perm_three_quotient_embedding (K : Subgroup (Perm (Fin 3))) [K.Normal] :
    ∃ ι : Perm (Fin 3) ⧸ K →* Perm (Fin 3), Function.Injective ι := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Perm (Fin 3) →* Perm (Fin 3), φ.ker = K := by
    rcases normal_perm_three_cases K inferInstance with rfl | rfl | rfl
    · exact ⟨MonoidHom.id _, MonoidHom.ker_id⟩
    · exact ⟨perm_three_signFlip, perm_three_signFlip_ker⟩
    · exact ⟨1, MonoidHom.ker_one⟩
  exact ⟨(QuotientGroup.kerLift φ).comp (QuotientGroup.quotientMulEquivOfEq hφ.symm).toMonoidHom,
    (QuotientGroup.kerLift_injective φ).comp (MulEquiv.injective _)⟩

set_option maxRecDepth 2048 in
private theorem card_normal_perm_three_le :
    Nat.card {K : Subgroup (Perm (Fin 3)) // K.Normal} ≤ 3 := by
  classical
  have hA0 : alternatingGroup (Fin 3) ≠ ⊥ := by
    intro h
    have hmem : swap (0 : Fin 3) 1 * swap 1 2 ∈ alternatingGroup (Fin 3) := by
      rw [mem_alternatingGroup]
      decide
    rw [h, Subgroup.mem_bot] at hmem
    exact absurd hmem (by decide)
  have hAt : alternatingGroup (Fin 3) ≠ ⊤ := by
    intro h
    have hmem : swap (0 : Fin 3) 1 ∈ alternatingGroup (Fin 3) := h ▸ Subgroup.mem_top _
    rw [mem_alternatingGroup] at hmem
    exact absurd hmem (by decide)
  have h0t : (⊥ : Subgroup (Perm (Fin 3))) ≠ ⊤ := bot_ne_top
  let code : {K : Subgroup (Perm (Fin 3)) // K.Normal} → Fin 3 := fun K =>
    if K.1 = ⊥ then 0 else if K.1 = alternatingGroup (Fin 3) then 1 else 2
  have hcode : Function.Injective code := by
    intro K K' h
    apply Subtype.ext
    rcases normal_perm_three_cases K.1 K.2 with h1 | h1 | h1 <;>
      rcases normal_perm_three_cases K'.1 K'.2 with h2 | h2 | h2 <;>
      simp_all [code, Ne.symm hAt, Ne.symm h0t]
  simpa using Nat.card_le_card_of_injective code hcode

set_option maxRecDepth 2048 in
theorem card_orbitQuotientMap_perm_three_le (J : Type*) [Group J] [Finite J] :
    Nat.card (OrbitQuotientMap J (Perm (Fin 3))) ≤ 3 * Nat.card (J →* Perm (Fin 3)) := by
  classical
  let _ : Fintype {K : Subgroup (Perm (Fin 3)) // K.Normal} := Fintype.ofFinite _
  have hfibre : ∀ K : {K : Subgroup (Perm (Fin 3)) // K.Normal},
      Nat.card {f : J →* Perm (Fin 3) ⧸ K.1 // Function.Surjective f} ≤
        Nat.card (J →* Perm (Fin 3)) := by
    intro K
    obtain ⟨ι, hι⟩ := perm_three_quotient_embedding K.1
    refine Nat.card_le_card_of_injective (fun f => ι.comp f.1) fun f f' hff' => ?_
    exact Subtype.ext (MonoidHom.ext fun x => hι (DFunLike.congr_fun hff' x))
  calc Nat.card (OrbitQuotientMap J (Perm (Fin 3)))
      = ∑ K : {K : Subgroup (Perm (Fin 3)) // K.Normal},
          Nat.card {f : J →* Perm (Fin 3) ⧸ K.1 // Function.Surjective f} := Nat.card_sigma
    _ ≤ ∑ _K : {K : Subgroup (Perm (Fin 3)) // K.Normal}, Nat.card (J →* Perm (Fin 3)) :=
        Finset.sum_le_sum fun K _ => hfibre K
    _ = Nat.card {K : Subgroup (Perm (Fin 3)) // K.Normal} * Nat.card (J →* Perm (Fin 3)) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    _ ≤ 3 * Nat.card (J →* Perm (Fin 3)) :=
        Nat.mul_le_mul_right _ card_normal_perm_three_le

set_option maxRecDepth 2048 in
private theorem perm_four_exists_commutator :
    ∀ a : Perm (Fin 4), a ≠ 1 → ∃ b : Perm (Fin 4),
      a * b * a⁻¹ * b⁻¹ ≠ 1 ∧ ∀ i : Fin 3, quartetPairFun (a * b * a⁻¹ * b⁻¹) i = i := by
  decide

set_option maxRecDepth 2048 in
private theorem perm_four_pairing_conjugate :
    ∀ x y : Perm (Fin 4), (∀ i : Fin 3, quartetPairFun x i = i) →
      (∀ i : Fin 3, quartetPairFun y i = i) → x ≠ 1 → y ≠ 1 →
        ∃ k : Perm (Fin 4), k * x * k⁻¹ = y := by
  decide

set_option maxRecDepth 2048 in
theorem quartetPairingOnFour_ker_le_of_ne_bot (N : Subgroup (Perm (Fin 4)))
    (hN : N.Normal) (hn : N ≠ ⊥) : quartetPairingOnFour.ker ≤ N := by
  obtain ⟨a, haN, ha1⟩ := N.bot_or_exists_ne_one.resolve_left hn
  obtain ⟨b, hne, hfix⟩ := perm_four_exists_commutator a ha1
  have hcN : a * b * a⁻¹ * b⁻¹ ∈ N := commutator_mem_of_left_mem hN haN b
  intro y hy
  by_cases hy1 : y = 1
  · rw [hy1]
    exact N.one_mem
  have hyfix : ∀ i : Fin 3, quartetPairFun y i = i := fun i =>
    congrArg (fun p : Perm (Fin 3) => p i) (MonoidHom.mem_ker.1 hy)
  obtain ⟨k, rfl⟩ := perm_four_pairing_conjugate _ y hfix hyfix hne hy1
  exact hN.conj_mem _ hcN k

set_option maxRecDepth 2048 in
private def surjectiveHomCongr {J A B : Type*} [Group J] [Group A] [Group B] (e : A ≃* B) :
    {f : J →* A // Function.Surjective f} ≃ {f : J →* B // Function.Surjective f} where
  toFun f := ⟨e.toMonoidHom.comp f.1, e.surjective.comp f.2⟩
  invFun f := ⟨e.symm.toMonoidHom.comp f.1, e.symm.surjective.comp f.2⟩
  left_inv f := Subtype.ext (MonoidHom.ext fun x => e.symm_apply_apply (f.1 x))
  right_inv f := Subtype.ext (MonoidHom.ext fun x => e.apply_symm_apply (f.1 x))

set_option maxRecDepth 2048 in
private noncomputable def quotientMulEquivOfMapEq {U Q : Type*} [Group U] [Group Q]
    (π : U →* Q) (hπ : Function.Surjective π) (K : Subgroup U) [K.Normal]
    (M : Subgroup Q) [M.Normal] (hKM : K.map π = M) (hK : π.ker ≤ K) : U ⧸ K ≃* Q ⧸ M :=
  have hker : ((QuotientGroup.mk' M).comp π).ker = K := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', ← hKM, Subgroup.comap_map_eq,
      sup_eq_left.2 hK]
  (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ ((QuotientGroup.mk'_surjective _).comp hπ))

set_option maxRecDepth 2048 in
private def mapNormalLabel {U Q : Type*} [Group U] [Group Q] (π : U →* Q)
    (hπ : Function.Surjective π) (K : {K : Subgroup U // K.Normal}) :
    {K : Subgroup Q // K.Normal} :=
  ⟨K.1.map π, K.2.map π hπ⟩

set_option maxRecDepth 2048 in
theorem card_orbitQuotientMap_le_of_ker_le {U Q : Type*} [Group U] [Finite U] [Group Q]
    [Finite Q] (J : Type*) [Group J] [Finite J] (π : U →* Q) (hπ : Function.Surjective π)
    (hker : ∀ N : Subgroup U, N.Normal → N ≠ ⊥ → π.ker ≤ N) :
    Nat.card (OrbitQuotientMap J U) ≤
      Nat.card (OrbitQuotientMap J Q) + Nat.card {f : J →* U // Function.Surjective f} := by
  classical
  let _ : Fintype {K : Subgroup U // K.Normal} := Fintype.ofFinite _
  let _ : Fintype {K : Subgroup Q // K.Normal} := Fintype.ofFinite _
  let trivialLabel : {K : Subgroup U // K.Normal} := ⟨⊥, inferInstance⟩
  let push := mapNormalLabel π hπ
  have hne : ∀ K ∈ Finset.univ.erase trivialLabel, K.1 ≠ ⊥ := fun K hK h0 =>
    (Finset.mem_erase.1 hK).1 (Subtype.ext h0)
  have hcomap : ∀ K ∈ Finset.univ.erase trivialLabel, (K.1.map π).comap π = K.1 := fun K hK => by
    rw [Subgroup.comap_map_eq, sup_eq_left.2 (hker _ K.2 (hne K hK))]
  have hinj : Set.InjOn push (Finset.univ.erase trivialLabel : Set _) := by
    intro K hK K' hK' h
    apply Subtype.ext
    rw [← hcomap K hK, ← hcomap K' hK']
    exact congrArg (fun M : {K : Subgroup Q // K.Normal} => M.1.comap π) h
  have hfibre : ∀ K ∈ Finset.univ.erase trivialLabel,
      Nat.card {f : J →* U ⧸ K.1 // Function.Surjective f} =
        Nat.card {f : J →* Q ⧸ (push K).1 // Function.Surjective f} := fun K hK =>
    Nat.card_congr (surjectiveHomCongr
      (quotientMulEquivOfMapEq π hπ K.1 (push K).1 rfl (hker _ K.2 (hne K hK))))
  have htrivial : Nat.card {f : J →* U ⧸ trivialLabel.1 // Function.Surjective f} =
      Nat.card {f : J →* U // Function.Surjective f} :=
    Nat.card_congr (surjectiveHomCongr QuotientGroup.quotientBot)
  have hsplit : Nat.card (OrbitQuotientMap J U) =
      Nat.card {f : J →* U // Function.Surjective f} +
        ∑ K ∈ Finset.univ.erase trivialLabel,
          Nat.card {f : J →* U ⧸ K.1 // Function.Surjective f} := by
    rw [← htrivial, Finset.add_sum_erase _
      (fun K : {K : Subgroup U // K.Normal} =>
        Nat.card {f : J →* U ⧸ K.1 // Function.Surjective f}) (Finset.mem_univ trivialLabel)]
    exact Nat.card_sigma
  have hrest : ∑ K ∈ Finset.univ.erase trivialLabel,
      Nat.card {f : J →* U ⧸ K.1 // Function.Surjective f} ≤ Nat.card (OrbitQuotientMap J Q) :=
    calc ∑ K ∈ Finset.univ.erase trivialLabel,
          Nat.card {f : J →* U ⧸ K.1 // Function.Surjective f}
        = ∑ K ∈ Finset.univ.erase trivialLabel,
            Nat.card {f : J →* Q ⧸ (push K).1 // Function.Surjective f} :=
          Finset.sum_congr rfl hfibre
      _ = ∑ M ∈ (Finset.univ.erase trivialLabel).image push,
            Nat.card {f : J →* Q ⧸ M.1 // Function.Surjective f} :=
          (Finset.sum_image (f := fun M : {K : Subgroup Q // K.Normal} =>
            Nat.card {f : J →* Q ⧸ M.1 // Function.Surjective f}) hinj).symm
      _ ≤ ∑ M : {K : Subgroup Q // K.Normal},
            Nat.card {f : J →* Q ⧸ M.1 // Function.Surjective f} :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = Nat.card (OrbitQuotientMap J Q) := Nat.card_sigma.symm
  omega

set_option maxRecDepth 2048 in
theorem card_orbitQuotientMap_perm_four_le (J : Type*) [Group J] [Finite J] :
    Nat.card (OrbitQuotientMap J (Perm (Fin 4))) ≤
      Nat.card (OrbitQuotientMap J (Perm (Fin 3))) +
        Nat.card {f : J →* Perm (Fin 4) // Function.Surjective f} :=
  card_orbitQuotientMap_le_of_ker_le J quartetPairingOnFour quartetPairingOnFour_surjective
    quartetPairingOnFour_ker_le_of_ne_bot

end Erdos1162
end M885

section M889
open MulAction
open scoped Pointwise

namespace Erdos1162

variable {A Ω A' Ω' : Type*} [Group A] [MulAction A Ω] [Group A'] [MulAction A' Ω']
  {f : A →* A'} {e : Ω ≃ Ω'} (he : ∀ a ω, e (a • ω) = f a • e ω)

include he

theorem image_smul_set_of_map_smul (a : A) (C : Set Ω) : e '' (a • C) = f a • e '' C :=
  image_smul_setₛₗ (⟨e, he⟩ : Ω →ₑ[⇑f] Ω') a C

theorem isBlock_image_iff (hf : Function.Surjective f) {B : Set Ω} :
    IsBlock A' (e '' B) ↔ IsBlock A B := by
  constructor
  · intro h
    have h' := h.preimage (⟨e, he⟩ : Ω →ₑ[⇑f] Ω')
    rwa [show ⇑(⟨e, he⟩ : Ω →ₑ[⇑f] Ω') ⁻¹' (e '' B) = B from e.preimage_image B] at h'
  · exact fun h => h.image (⟨e, he⟩ : Ω →ₑ[⇑f] Ω') hf e.injective

theorem isPretransitive_of_map_smul [IsPretransitive A Ω] : IsPretransitive A' Ω' :=
  IsPretransitive.of_surjective_map (f := (⟨e, he⟩ : Ω →ₑ[⇑f] Ω')) e.surjective inferInstance

omit he in

theorem isTrivialBlock_image_iff (e : Ω ≃ Ω') {B : Set Ω} :
    IsTrivialBlock (e '' B) ↔ IsTrivialBlock B := by
  unfold IsTrivialBlock
  rw [e.injective.subsingleton_image_iff, ← Set.image_univ_of_surjective e.surjective,
    Set.image_eq_image e.injective]

theorem isMinimalBlock_image_iff (hf : Function.Surjective f) {ω₀ : Ω} {B : Set Ω} :
    IsMinimalBlock A' (e ω₀) (e '' B) ↔ IsMinimalBlock A ω₀ B := by
  constructor
  · intro h
    refine ⟨(isBlock_image_iff he hf).mp h.isBlock,
      (isTrivialBlock_image_iff e).not.mp h.not_isTrivialBlock,
      e.injective.mem_set_image.mp h.mem, fun C hC hCt hω hCB => ?_⟩
    exact Set.image_injective.mpr e.injective (h.eq_of_subset ((isBlock_image_iff he hf).mpr hC)
      ((isTrivialBlock_image_iff e).not.mpr hCt) (Set.mem_image_of_mem e hω)
      (Set.image_mono hCB))
  · intro h
    refine ⟨(isBlock_image_iff he hf).mpr h.isBlock,
      (isTrivialBlock_image_iff e).not.mpr h.not_isTrivialBlock, Set.mem_image_of_mem e h.mem,
      fun C hC hCt hω hCB => ?_⟩
    obtain ⟨C, rfl⟩ : ∃ C₀, e '' C₀ = C := ⟨e ⁻¹' C, e.image_preimage C⟩
    rw [h.eq_of_subset ((isBlock_image_iff he hf).mp hC) ((isTrivialBlock_image_iff e).not.mp hCt)
      (e.injective.mem_set_image.mp hω) ((Set.image_subset_image_iff e.injective).mp hCB)]

def blockSystemCongr (hf : Function.Surjective f) (B : Set Ω) :
    blockSystem A B ≃ blockSystem A' (e '' B) where
  toFun Δ := ⟨e '' Δ, by
    obtain ⟨a, ha⟩ := Δ.2
    exact ⟨f a, (image_smul_set_of_map_smul he a B).symm.trans (congrArg (e '' ·) ha)⟩⟩
  invFun Δ := ⟨e ⁻¹' Δ, by
    obtain ⟨a', ha'⟩ := Δ.2
    obtain ⟨a, rfl⟩ := hf a'
    have ha : f a • e '' B = Δ := ha'
    refine ⟨a, ?_⟩
    show a • B = e ⁻¹' Δ
    rw [← ha, ← image_smul_set_of_map_smul he, e.preimage_image]⟩
  left_inv Δ := Subtype.ext (e.preimage_image Δ)
  right_inv Δ := Subtype.ext (e.image_preimage Δ)

@[simp]
theorem coe_blockSystemCongr_apply (hf : Function.Surjective f) {B : Set Ω}
    (Δ : blockSystem A B) : (blockSystemCongr he hf B Δ : Set Ω') = e '' Δ :=
  rfl

theorem blockContaining_image (hf : Function.Surjective f) [IsPretransitive A Ω] {B : Set Ω}
    (hB : IsBlock A B) (hne : B.Nonempty) (ω : Ω) :
    blockContaining A' (e '' B) (e ω) = blockSystemCongr he hf B (blockContaining A B ω) :=
  blockContaining_eq_of_mem ((isBlock_image_iff he hf).mpr hB)
    (Set.mem_image_of_mem e (mem_blockContaining hne ω))

theorem card_blockSystem_image (hf : Function.Surjective f) (B : Set Ω) :
    Nat.card (blockSystem A' (e '' B)) = Nat.card (blockSystem A B) :=
  Nat.card_congr (blockSystemCongr he hf B).symm

end Erdos1162
end M889

section M950
open MulAction
open scoped Pointwise

namespace Erdos1162

variable {U Ω : Type*} [Group U] [MulAction U Ω] [IsPretransitive U Ω] {B : Set Ω}

theorem exists_equiv_forall_mem_pairPartitionStabilizer (hΩ : Nat.card Ω = 6) (hB : IsBlock U B)
    (hB₂ : Nat.card B = 2) :
    ∃ φ : Ω ≃ Multiplicative (ZMod 2) × Fin 3,
      (∀ ω₁ ω₂ : Ω, (φ ω₁).2 = (φ ω₂).2 ↔ blockContaining U B ω₁ = blockContaining U B ω₂) ∧
        ∀ u : U, φ.permCongr (MulAction.toPerm u) ∈ pairPartitionStabilizer := by
  have hne : B.Nonempty := Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp (by omega)).1
  have hcard : Nat.card (blockSystem U B) = 3 := by
    have h := card_mul_card_blockSystem hB hne
    rw [hB₂, hΩ] at h
    omega
  have : Finite (blockSystem U B) := Nat.finite_of_card_ne_zero (by omega)
  let S := canonicalLabelling hB hne
  have hS : Nat.card S.baseBlock = 2 := hB₂
  have : Finite S.baseBlock := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨g⟩ : Nonempty (Transversal U S.baseLabel) := inferInstance
  let eB : S.baseBlock ≃ Multiplicative (ZMod 2) :=
    (Finite.equivFinOfCardEq hS).trans (Finite.equivFinOfCardEq (by
      rw [Nat.card_eq_fintype_card]
      rfl)).symm
  let eL : blockSystem U B ≃ Fin 3 := Finite.equivFinOfCardEq hcard
  have hpair (ω : Ω) : ((S.pointEquiv g).symm.trans (Equiv.prodCongr eB eL) ω).2 =
      eL (blockContaining U B ω) := by
    change eL ((S.pointEquiv g).symm ω).2 = _
    rw [LabelledBlockSystem.pointEquiv_symm_apply_snd, canonicalLabelling_blockMap_apply]
  refine ⟨(S.pointEquiv g).symm.trans (Equiv.prodCongr eB eL), fun ω₁ ω₂ => ?_, fun u =>
    ⟨eL.permCongr (MulAction.toPerm u), fun x => ?_⟩⟩
  · rw [hpair, hpair, eL.injective.eq_iff]
  · change eL ((S.pointEquiv g).symm (u • S.pointEquiv g ((eB.prodCongr eL).symm x))).2 =
      eL (u • eL.symm x.2)
    rw [LabelledBlockSystem.pointEquiv_symm_apply_snd, map_smul,
      LabelledBlockSystem.blockMap_pointEquiv]
    rfl

theorem exists_injective_permFourProd_of_isBlock [FaithfulSMul U Ω] (hΩ : Nat.card Ω = 6)
    (hB : IsBlock U B) (hB₂ : Nat.card B = 2) :
    ∃ ι : U →* Equiv.Perm (Fin 4) × Multiplicative (ZMod 2), Function.Injective ι := by
  obtain ⟨φ, -, hφ⟩ := exists_equiv_forall_mem_pairPartitionStabilizer hΩ hB hB₂
  let ρ : U →* Equiv.Perm (Multiplicative (ZMod 2) × Fin 3) :=
    φ.permCongrHom.toMonoidHom.comp (toPermHom U Ω)
  have hρ : Function.Injective ρ := φ.permCongrHom.injective.comp MulAction.toPerm_injective
  refine ⟨pairPartitionStabilizerEquiv.toMonoidHom.comp (ρ.codRestrict _ hφ), ?_⟩
  exact pairPartitionStabilizerEquiv.injective.comp fun u v h => hρ (congrArg Subtype.val h)

theorem IsMinimalBlock.exists_injective_permFourProd [FaithfulSMul U Ω] {ω₀ : Ω}
    (hB : IsMinimalBlock U ω₀ B) (hΩ : Nat.card Ω = 6) (hB₂ : Nat.card B = 2) :
    ∃ ι : U →* Equiv.Perm (Fin 4) × Multiplicative (ZMod 2), Function.Injective ι :=
  exists_injective_permFourProd_of_isBlock hΩ hB.isBlock hB₂

end Erdos1162
end M950

section M978
open Equiv MulAction
open scoped IsMulCommutative

namespace Erdos1162

theorem primitive_commutative_normal_centralizer_eq
    {G X : Type} [Group G] [MulAction G X] [FaithfulSMul G X]
    (hP : IsPreprimitive G X) (x : X) (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (hne : N ≠ ⊥) : Subgroup.centralizer (N : Set G) = N := by
  let e := primitive_commutative_normal_eval_equiv hP x N hne
  apply le_antisymm
  · intro g hg
    let v := e.symm (g • x)
    have hv : (v : G) • x = g • x := e.apply_symm_apply _
    have he : (v : G) = g := by
      apply eq_of_smul_eq_smul (α := X)
      intro y
      obtain ⟨z,rfl⟩ := e.surjective y
      change (v : G) • ((z : G) • x) = g • ((z : G) • x)
      have hzv : (v : G) * (z : G) = (z : G) * (v : G) :=
        congrArg Subtype.val (mul_comm' v z)
      have hzg := Subgroup.mem_centralizer_iff.mp hg z.val z.property
      rw [← mul_smul,← mul_smul,hzv,← hzg,mul_smul,mul_smul,hv]
    exact he ▸ v.property
  · intro g hg
    exact Subgroup.mem_centralizer_iff.mpr (fun z hz =>
      congrArg Subtype.val (mul_comm' (⟨z,hz⟩ : N) ⟨g,hg⟩))

theorem primitive_commutative_minimal_normal_le_nontrivial_normal
    {G X : Type} [Group G] [MulAction G X] [FaithfulSMul G X]
    (hP : IsPreprimitive G X) (x : X) (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N)
    (M : Subgroup G) [M.Normal] (hM : M ≠ ⊥) : N ≤ M := by
  rcases hmin (M ⊓ N) inferInstance inf_le_right with h | h
  · have hb : ⁅M,N⁆ = ⊥ := le_bot_iff.mp (h ▸ Subgroup.commutator_le_inf M N)
    have hc := Subgroup.commutator_eq_bot_iff_le_centralizer.mp hb
    rw [primitive_commutative_normal_centralizer_eq hP x N hne] at hc
    exact (hM ((inf_of_le_left hc).symm.trans h)).elim
  · exact h ▸ inf_le_left

theorem primitive_nine_translation_plane
    (U : Subgroup (Perm (Fin 9))) (hU : IsPreprimitive U (Fin 9))
    (N : Subgroup U) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ N → K = ⊥ ∨ K = N) :
    Nonempty (N ≃* Multiplicative TernaryPlane) := by
  let e := primitive_commutative_normal_eval_equiv hU (0 : Fin 9) N hne
  have hN : Nat.card N = 9 := (Nat.card_congr e).trans (Nat.card_fin _)
  obtain ⟨p,hp,hd,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hne hmin
  rw [hN, show (9 : ℕ) = 3^2 by decide] at hd
  have hp3 := (Nat.Prime.dvd_of_dvd_pow hp hd)
  have he : p = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3 |>.resolve_left hp.ne_one
  subst p
  let : Module (ZMod 3) (Additive N) := subgroupZModModule N hpow
  let : Fintype (Additive N) := Fintype.ofFinite _
  have hDim := Module.card_eq_pow_finrank (K := ZMod 3) (V := Additive N)
  have hA : Fintype.card (Additive N) = 3^2 := by
    rw [← Nat.card_eq_fintype_card]
    exact hN
  rw [hA,ZMod.card] at hDim
  have hDim' : Module.finrank (ZMod 3) (Additive N) = 2 := le_antisymm
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hDim.ge)
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hDim.le)
  let c := (Module.finBasisOfFinrankEq (ZMod 3) (Additive N) hDim').equivFun
  exact ⟨c.toAddEquiv.toMultiplicative⟩

theorem primitive_nine_affine_projective_quotient
    (U : Subgroup (Perm (Fin 9))) (hU : IsPreprimitive U (Fin 9))
    (N : Subgroup U) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ N → K = ⊥ ∨ K = N) :
    ∃ (P : Subgroup (Perm (Fin 4))) (π : (U ⧸ N) →* P), Function.Surjective π ∧
      π.ker ≤ Subgroup.center (U ⧸ N) ∧ Nat.card π.ker ≤ 2 := by
  obtain ⟨e⟩ := primitive_nine_translation_plane U hU N hne hmin
  let f := MulAut.conjNormal (H := N)
  have hk : f.ker = N := by
    apply Eq.trans _ (primitive_commutative_normal_centralizer_eq hU (0 : Fin 9) N hne)
    ext g
    constructor
    · intro hg
      apply Subgroup.mem_centralizer_iff.mpr
      intro y hy
      have he := congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) (⟨y,hy⟩ : N))
      change g * y * g⁻¹ = y at he
      have hh := congrArg (fun z : U => z*g) he
      simpa [mul_assoc] using hh.symm
    · intro hg
      apply MonoidHom.mem_ker.mpr
      apply MulEquiv.ext
      intro y
      apply Subtype.ext
      change g * y.val * g⁻¹ = y.val
      rw [← Subgroup.mem_centralizer_iff.mp hg y.val y.property]
      simp [mul_assoc]
  let m := QuotientGroup.lift N f hk.ge
  have hm := (QuotientGroup.injective_lift_iff N f hk.ge).mpr hk.symm
  let a := (MulAut.congr e).trans (MulAutMultiplicative TernaryPlane)
  let j := a.toMonoidHom.comp m
  have hj : Function.Injective j := a.injective.comp hm
  let q := ternaryPlaneProjectiveAction.comp j
  refine ⟨q.range,q.rangeRestrict,q.rangeRestrict_surjective,?_,?_⟩
  · intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply hj
    rw [map_mul,map_mul]
    have hz := ternaryPlaneProjectiveAction_kernel.1 (show j x ∈ ternaryPlaneProjectiveAction.ker by
      exact congrArg Subtype.val (MonoidHom.mem_ker.mp hx))
    exact Subgroup.mem_center_iff.mp hz (j y)
  · let g (x : q.rangeRestrict.ker) : ternaryPlaneProjectiveAction.ker :=
      ⟨j x.val,congrArg Subtype.val (MonoidHom.mem_ker.mp x.property)⟩
    have hg : Function.Injective g := fun x y h => Subtype.ext (hj (congrArg Subtype.val h))
    exact (Nat.card_le_card_of_injective g hg).trans ternaryPlaneProjectiveAction_kernel.2

end Erdos1162
end M978

section M987
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

def HasTwoQuartetLocalAction (U : Subgroup (Perm (Fin 8))) : Prop :=
  ∃ ht : IsPretransitive U (Fin 8), letI := ht
    ∃ (x : Fin 8) (B : Set (Fin 8)), IsMinimalBlock U x B ∧
      Nat.card B = 4 ∧ Nat.card (blockSystem U B) = 2 ∧
        3 ∣ Nat.card (inducedGroup (stabilizer U B) B)

def HasTwoQuartetOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, HasTwoQuartetLocalAction U ∧ ∃ u, InducesLocalAction H u U

end Erdos1162
end M987

section M991
open Equiv MulAction
open scoped BigOperators Polynomial

namespace Erdos1162

variable {G D Q I k V : Type} [Group G] [Group D] [Group Q] [MulAction Q I]
  [Fintype I] [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem wreath_fibre_cycle_cover_uniform
    (ρ : G →* WreathProduct D Q I) (τ : Representation k D V)
    (g : G) {r : ℕ} (seeds : Fin r → I)
    (hcover : ∀ i, ∃ j : Fin r, ∃ n : ℕ, (ρ g).right^n • seeds j = i) :
    SubrepresentationsGeneratedByAtMost (wreathCoordinateRepresentation ρ τ)
      (Module.finrank k V * r) := by
  classical
  let W := wreathCoordinateRepresentation ρ τ
  let b := Module.finBasis k V
  let e := Module.AEval'.of (W g)
  let labels : Fin (Module.finrank k V * r) ≃ Fin (Module.finrank k V) × Fin r :=
    finProdFinEquiv.symm
  let v (j : Fin (Module.finrank k V * r)) :=
    e (Pi.single (seeds (labels j).2) (b (labels j).1))
  let S : Submodule k[X] (Module.AEval' (W g)) := Submodule.span k[X] (Set.range v)
  let T : Submodule k (I → V) := (S.restrictScalars k).comap e.toLinearMap
  have hseed (j : Fin r) (x : V) : e (Pi.single (seeds j) x) ∈ S := by
    let f := LinearMap.single k (fun _ : I => V) (seeds j)
    have h : ⊤ ≤ T.comap f := by
      rw [← b.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      change e (Pi.single (seeds j) (b a)) ∈ S
      have he : v (labels.symm (a,j)) ∈ S :=
        Submodule.subset_span ⟨labels.symm (a,j),rfl⟩
      simpa only [v,Equiv.apply_symm_apply] using he
    exact h Submodule.mem_top
  have hsingle (i : I) (x : V) : e (Pi.single i x) ∈ S := by
    obtain ⟨j,n,hn⟩ := hcover i
    have hi : (ρ (g^n)).right • seeds j = i := by
      change wreathTopHom ρ (g^n) • seeds j = i
      rw [map_pow]
      exact hn
    let a := (ρ (g^n)).left i
    let y := τ a⁻¹ x
    have h := S.smul_mem (Polynomial.X^n : k[X]) (hseed j y)
    rw [Module.AEval'.X_pow_smul_of,← map_pow,Module.End.smul_def] at h
    change e (wreathCoordinateRepresentation ρ τ (g^n) (Pi.single (seeds j) y)) ∈ S at h
    rw [wreathCoordinateRepresentation_single,hi] at h
    have hy : τ a y = x := by
      change τ a (τ a⁻¹ x) = x
      rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]
      rfl
    change e (Pi.single i (τ a y)) ∈ S at h
    rwa [hy] at h
  apply SubrepresentationsGeneratedByAtMost.of_aeval_span_eq_top W g (s := v)
  apply top_unique
  intro x _
  let w := e.symm x
  have h : (∑ i, e (Pi.single i (w i))) ∈ S :=
    S.sum_mem (fun i _ => hsingle i (w i))
  rw [← map_sum, LinearMap.sum_single_apply, LinearEquiv.apply_symm_apply] at h
  exact h

theorem wreath_fibre_dual_cycle_cover_uniform
    (ρ : G →* WreathProduct D Q I) (τ : Representation k D V)
    (g : G) {r : ℕ} (seeds : Fin r → I)
    (hcover : ∀ i, ∃ j : Fin r, ∃ n : ℕ, (ρ g).right^n • seeds j = i) :
    SubrepresentationsGeneratedByAtMost (wreathCoordinateRepresentation ρ τ).dual
      (Module.finrank k V * r) := by
  classical
  let e := wreathCoordinateDualEquiv ρ τ
  have h := wreath_fibre_cycle_cover_uniform ρ τ.dual g seeds hcover
  rw [Subspace.dual_finrank_eq] at h
  exact h.of_surjective_intertwining e.symm.toIntertwiningMap e.symm.surjective

theorem wreath_coordinate_dual_of_pretransitive [Finite G]
    (ρ : G →* WreathProduct D Q I) (τ : Representation k D V)
    (hTop : ∀ i j : I, ∃ a : G, (ρ a).right • i = j) (hI : 2 ≤ Nat.card I) :
    SubrepresentationsGeneratedByAtMost (wreathCoordinateRepresentation ρ τ).dual
      (Module.finrank k V * (Nat.card I/2)) := by
  classical
  let f := wreathTopHom ρ
  let : MulAction G I := MulAction.compHom I f
  let : IsPretransitive G I := ⟨hTop⟩
  obtain ⟨g,hg⟩ := exists_smul_derangement (G := G) (I := I) hI
  let σ := MulAction.toPermHom Q I (ρ g).right
  obtain ⟨seeds,hcover⟩ := derangement_cycle_cover σ hg
  apply wreath_fibre_dual_cycle_cover_uniform ρ τ g seeds
  intro i
  obtain ⟨j,n,hn⟩ := hcover i
  refine ⟨j,n,?_⟩
  change (MulAction.toPermHom Q I ((ρ g).right^n)) (seeds j) = i
  rw [map_pow]
  exact hn

end Erdos1162
end M991

section M1001
open MulAction
open scoped BigOperators MonoidAlgebra

namespace Erdos1162

open WreathProduct

variable {G D Q I k V : Type*} [Group G] [Group D] [Group Q] [MulAction Q I]
  [Field k] [AddCommGroup V] [Module k V] [Finite I]

theorem wreath_coordinate_generatedBy_of_stabilizer_seeds
    (ρ : G →* WreathProduct D Q I) (ℓ : Representation k D V)
    {O : Type*} [Fintype O] (r : O → I) (t : O → ℕ) (b : (o : O) → Fin (t o) → V)
    (hcover : ∀ i, ∃ o g, (ρ g).right • r o = i)
    (hspan : ∀ o, Submodule.span k (Set.range fun a :
      Fin (t o) × {g : G // (ρ g).right • r o = r o} => ℓ ((ρ a.2.val).left (r o)) (b o a.1)) = ⊤)
    {n : ℕ} (hcount : ∑ o, t o ≤ n) :
    GeneratedByAtMost (wreathCoordinateRepresentation ρ ℓ) n := by
  classical
  let : Fintype I := Fintype.ofFinite _
  let R := wreathCoordinateRepresentation ρ ℓ
  let seed (a : Σ o : O, Fin (t o)) : R.asModule := R.asModuleEquiv.symm (Pi.single (r a.1) (b a.1 a.2))
  let S : Submodule k[G] R.asModule := Submodule.span k[G] (Set.range seed)
  let P : Subrepresentation R := Subrepresentation.ofSubmodule' S
  have hlocal (o : O) (z : V) : Pi.single (r o) z ∈ P.toSubmodule := by
    let f := LinearMap.single k (fun _ : I => V) (r o)
    have hle : Submodule.span k (Set.range fun a : Fin (t o) × {g : G // (ρ g).right • r o = r o} =>
        ℓ ((ρ a.2.val).left (r o)) (b o a.1)) ≤ P.toSubmodule.comap f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨j,g⟩,rfl⟩
      have hs : Pi.single (r o) (b o j) ∈ P.toSubmodule := by
        change seed ⟨o,j⟩ ∈ S
        exact Submodule.subset_span ⟨⟨o,j⟩,rfl⟩
      have hg := P.apply_mem_toSubmodule g.val hs
      change wreathCoordinateRepresentation ρ ℓ g.val (Pi.single (r o) (b o j)) ∈ P.toSubmodule at hg
      rw [wreathCoordinateRepresentation_single,g.property] at hg
      exact hg
    apply hle
    rw [hspan]
    exact Submodule.mem_top
  have hsingle (i : I) (z : V) : Pi.single i z ∈ P.toSubmodule := by
    obtain ⟨o,g,hg⟩ := hcover i
    let a := (ρ g).left i
    have ha : ℓ a (ℓ a⁻¹ z) = z := by
      change (ℓ a * ℓ a⁻¹) z = z
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    have h := P.apply_mem_toSubmodule g (hlocal o (ℓ a⁻¹ z))
    change wreathCoordinateRepresentation ρ ℓ g (Pi.single (r o) (ℓ a⁻¹ z)) ∈ P.toSubmodule at h
    rw [wreathCoordinateRepresentation_single,hg,ha] at h
    exact h
  have htop : S = ⊤ := by
    apply top_unique
    intro z _
    change R.asModuleEquiv z ∈ P.toSubmodule
    rw [← Finset.univ_sum_single (R.asModuleEquiv z)]
    exact Submodule.sum_mem _ (fun i _ => hsingle i (R.asModuleEquiv z i))
  exact GeneratedByAtMost.of_card_le seed (by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using hcount) htop

end Erdos1162
end M1001

section M15
open Function

namespace Erdos1162

private theorem log_card_subgroup_perm_le {b : ℕ} (F : Subgroup (Equiv.Perm (Fin b))) :
    Nat.log 2 (Nat.card F) ≤ b * (b + 1) := by

  let matrix (σ : F) (p : Fin b × Fin b) : Bool := decide ((σ : Equiv.Perm (Fin b)) p.1 = p.2)
  have hmatrix : Injective matrix := by
    intro σ τ h
    refine Subtype.ext (Equiv.ext fun i => ?_)
    have hi : (τ : Equiv.Perm (Fin b)) i = (σ : Equiv.Perm (Fin b)) i := by
      simpa [matrix] using congrFun h (i, (σ : Equiv.Perm (Fin b)) i)
    exact hi.symm
  have hF : Nat.card F < 2 ^ (b * (b + 1) + 1) :=
    calc
      Nat.card F ≤ Nat.card (Fin b × Fin b → Bool) := Nat.card_le_card_of_injective matrix hmatrix
      _ = 2 ^ (b * b) := by
        rw [Nat.card_fun, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool),
          Fintype.card_bool]
      _ < 2 ^ (b * (b + 1) + 1) :=
        Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_of_le (Nat.mul_le_mul_left b (Nat.le_succ b)))
  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow Nat.card_pos.ne' hF)

theorem card_orbitQuotientMap_le_of_ker_mulEquiv_pi {b : ℕ} (J : Subgroup (Equiv.Perm (Fin b)))
    {U Q : Type} {I : Type*} [Group U] [Group Q] [Finite U] [Finite Q] [Finite I] {T : I → Type*}
    [∀ i, Group (T i)] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] [∀ i, IsCenterless (T i)]
    {π : U →* Q} (hπ : Surjective π) (e : π.ker ≃* ∀ i, T i) {A : ℕ}
    (hA : ∀ i, Nat.card (MulAut (T i)) ≤ A) :
    Nat.card (OrbitQuotientMap J U) ≤
      Nat.card {N : Subgroup π.ker // N.Normal} * (1 + b * (b + 1) * A) ^ Nat.card I *
        Nat.card π.ker ^ Group.rank Q * Nat.card (OrbitQuotientMap J Q) :=
  orbitQuotientMap_le_kernel_mul J π hπ _ fun F _ =>
    card_orbitQuotientMap_le_of_mulEquiv_pi e hA (log_card_subgroup_perm_le F)

end Erdos1162
end M15

section M18
namespace Erdos1162

theorem orbitQuotientMap_card_le_of_surjective
    {G U Q : Type} [Group G] [Group U] [Group Q] [Finite G] [Finite U]
    (J : Subgroup G) (π : U →* Q) (hπ : Function.Surjective π) :
    Nat.card (OrbitQuotientMap J Q) ≤ Nat.card (OrbitQuotientMap J U) := by
  rw [card_orbitQuotientMap_eq_fibre, card_orbitQuotientMap_eq_fibre]
  apply Nat.card_le_card_of_surjective (OrbitFibre.quotientImage (J := J) π hπ)
  intro T
  let f := (MonoidHom.id G).prodMap π
  have hf : Function.Surjective f := Function.Surjective.prodMap Function.surjective_id hπ
  let S := T.val.comap f
  have hmap : S.map f = T.val := Subgroup.map_comap_eq_self_of_surjective hf _
  have hfirst : S.map (MonoidHom.fst G U) = J := by
    calc
      _ = (S.map f).map (MonoidHom.fst G Q) := (Subgroup.map_map _ _ _).symm
      _ = J := hmap ▸ T.property.1
  have hsecond : S.map (MonoidHom.snd G U) = ⊤ := by
    apply top_unique
    intro u _
    have hu : π u ∈ T.val.map (MonoidHom.snd G Q) := by
      rw [T.property.2]
      exact Subgroup.mem_top _
    obtain ⟨⟨g,q⟩,hg,hq⟩ := hu
    change q = π u at hq
    exact ⟨(g,u),show (g,π u) ∈ T.val from hq ▸ hg,rfl⟩
  exact ⟨⟨S,hfirst,hsecond⟩,Subtype.ext hmap⟩

end Erdos1162
end M18
