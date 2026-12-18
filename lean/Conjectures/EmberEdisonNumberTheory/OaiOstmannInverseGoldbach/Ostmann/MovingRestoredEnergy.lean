import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingTemplateSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternLogIntegrand
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PermutedAdditiveCancellation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PivotLossBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularOffDiagonal
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGiantLiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingHarmonicKeyMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularTemplate
import Mathlib.Data.List.NodupEquivFin
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.IntervalArithmeticStep

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplatePrimeCore.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

local instance coreSum_neZero {J I : Type*} (q : J → ℕ) (p : I → ℕ)
    [∀ j, NeZero (q j)] [∀ i, NeZero (p i)] (i : J ⊕ I) :
    NeZero (Sum.elim q p i) := by
  cases i <;> dsimp only [Sum.elim] <;> infer_instance


theorem movingTemplatePrimeCore_eq_full {σ I : Type} [Fintype σ]
    (pSpec : I → ℕ) [∀ i, Fact (pSpec i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (pSpec i) → ℂ) (Dq : ∀ i, (ZMod (pSpec i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n r m : ℕ) (s : ℤ) (y : MovingRegularSlot n r m → σ)
    (q : Bool → ℕ) [∀ b, Fact (q b).Prime]
    (hprime : ∀ i, (value (y i)).Prime)
    (greg ggiant : ∀ p : ℕ, ZMod p → ℂ) (favorable : ℕ → Bool) :
    let _ : ∀ i, Fact ((value ∘ y) i).Prime := fun i => ⟨hprime i⟩
    movingPrimeCore pSpec value outside μ childBound pivotBound V f g Dq S ψ X lo hi φ G
      n m (movingTemplateSmall n r m) (movingTemplateBulk n r m) greg ggiant favorable
      s y (Real.log (q true)) (Real.log (q false)) =
    movingRegularTransform (Sum.elim q (value ∘ y))
      (fun i => match i with
        | .inl b => fun t => if favorable (q b) then complexUnitPhase (ggiant (q b) t) else 0
        | .inr j => greg (value (y j))) outside.prod s *
      movingTemplateCoefficient value outside μ childBound pivotBound V
        (movingOriginalLeaf value pSpec (fun _ => f) g Dq S ψ X lo hi) φ G n r m s y
        (q true) (q false) := by
  let : ∀ i, Fact ((value ∘ y) i).Prime := fun i => ⟨hprime i⟩
  dsimp only
  have hfull := movingTemplateCoefficient_full_transform value outside μ childBound pivotBound V
    (movingOriginalLeaf value pSpec (fun _ => f) g Dq S ψ X lo hi) φ G n r m s y q hprime
    greg ggiant favorable
  have hphase := movingGiantPhase_regularFactor_eq value outside
    (movingTemplateSmall n r m) (bulkSlotLeaves n m (movingTemplateBulk n r m)) y q
    (value ∘ y) (movingTemplate_product value n r m y) greg ggiant favorable s
  have hq (b : Bool) : 0 < (q b : ℝ) := Nat.cast_pos.mpr (Fact.out : (q b).Prime).pos
  unfold movingPrimeCore
  rw [hphase, Real.exp_log (hq true), Real.exp_log (hq false), Nat.floor_natCast, Nat.floor_natCast]
  exact hfull.symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTransferSlots.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingRegularTransform_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (p : J → ℕ) [∀ j, NeZero (p j)]
    (g : ∀ j, ZMod (p j) → ℂ) (D : ℕ) (s : ℤ) :
    let _ : ∀ i, NeZero (p (e i)) := fun _i => inferInstance
    movingRegularTransform (fun i => p (e i)) (fun i => g (e i)) D s =
      movingRegularTransform p g D s := by
  dsimp only
  unfold movingRegularTransform
  simp_rw [tupleCofactor_equiv e p (fun j => NeZero.ne (p j))]
  exact e.prod_comp (fun j => g j ((s : ZMod (p j)) *
    ((D * tupleCofactor p j : ℕ) : ZMod (p j))⁻¹))


def movingTransferSlotEquiv (n r m : ℕ) :
    ((Unit ⊕ (TreeLeafIndex n × Fin 4)) ⊕ (Unit ⊕ MovingRegularSlot n r m)) ≃
      (Bool ⊕ MovingRegularSlot n (4 + r) m) where
  toFun
    | .inl (.inl _) => .inl true
    | .inl (.inr i) => .inr (movingReverseTemplate n r m (.inl i))
    | .inr (.inl _) => .inl false
    | .inr (.inr i) => .inr (movingReverseTemplate n r m (.inr i))
  invFun
    | .inl true => .inl (.inl ())
    | .inl false => .inr (.inl ())
    | .inr j => match (movingReverseTemplate n r m).symm j with
      | .inl i => .inl (.inr i)
      | .inr i => .inr (.inr i)
  left_inv := by
    intro i
    rcases i with ((u | i) | (u | i))
    · cases u; rfl
    · change (match (movingReverseTemplate n r m).symm (movingReverseTemplate n r m (.inl i)) with
        | .inl j => Sum.inl (Sum.inr j)
        | .inr j => Sum.inr (Sum.inr j)) = _
      rw [Equiv.symm_apply_apply]
    · cases u; rfl
    · change (match (movingReverseTemplate n r m).symm (movingReverseTemplate n r m (.inr i)) with
        | .inl j => Sum.inl (Sum.inr j)
        | .inr j => Sum.inr (Sum.inr j)) = _
      rw [Equiv.symm_apply_apply]
  right_inv := by
    intro i
    rcases i with (b | j)
    · cases b <;> rfl
    · have h := (movingReverseTemplate n r m).apply_symm_apply j
      cases he : (movingReverseTemplate n r m).symm j with
      | inl k =>
        simp only [he] at h ⊢
        exact congrArg Sum.inr h
      | inr k =>
        simp only [he] at h ⊢
        exact congrArg Sum.inr h

@[simp] theorem movingTransferSlotEquiv_pivot (n r m : ℕ) :
    movingTransferSlotEquiv n r m (.inl (.inl ())) = .inl true := rfl

@[simp] theorem movingTransferSlotEquiv_old_giant (n r m : ℕ) :
    movingTransferSlotEquiv n r m (.inr (.inl ())) = .inl false := rfl


theorem movingTransferSlotEquiv_values {A : Type*} (value : A → ℕ) (n r m : ℕ)
    (u : TreeLeafIndex n × Fin 4 → A) (y : MovingRegularSlot n r m → A) (XL XR : ℕ) :
    (fun i => Sum.elim (fun b => if b then XL else XR)
      (value ∘ movingRestoreSample n r m u y) (movingTransferSlotEquiv n r m i)) =
    Sum.elim (Sum.elim (fun _ : Unit => XL) (value ∘ u))
      (Sum.elim (fun _ : Unit => XR) (value ∘ y)) := by
  funext i
  rcases i with ((j | j) | (j | j))
  · rfl
  · change value (movingRestoreSample n r m u y (movingReverseTemplate n r m (.inl j))) = value (u j)
    simp only [movingRestoreSample, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
  · rfl
  · change value (movingRestoreSample n r m u y (movingReverseTemplate n r m (.inr j))) = value (y j)
    simp only [movingRestoreSample, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTransferTransform.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


noncomputable def movingTaggedTransform {I : Type*} [Fintype I]
    (p : I → ℕ) (giant : I → Bool)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) (D : ℕ) (s : ℤ) : ℂ :=
  ∏ i, (if giant i then
      (fun t => if favorable (p i) then complexUnitPhase (ggiant (p i) t) else 0)
    else greg (p i))
      ((s : ZMod (p i)) * ((D * tupleCofactor p i : ℕ) : ZMod (p i))⁻¹)

theorem movingTaggedTransform_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (p : J → ℕ) (hp : ∀ j, p j ≠ 0) (giant : J → Bool)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) (D : ℕ) (s : ℤ) :
    movingTaggedTransform (p ∘ e) (giant ∘ e) greg ggiant favorable D s =
      movingTaggedTransform p giant greg ggiant favorable D s := by
  unfold movingTaggedTransform
  dsimp only [Function.comp_def]
  simp_rw [tupleCofactor_equiv e p hp]
  exact e.prod_comp (fun j => (if giant j then
      (fun t => if favorable (p j) then complexUnitPhase (ggiant (p j) t) else 0)
    else greg (p j))
      ((s : ZMod (p j)) * ((D * tupleCofactor p j : ℕ) : ZMod (p j))⁻¹))


theorem movingTaggedTransform_restored {A : Type*} (value : A → ℕ)
    (n r m : ℕ) (u : TreeLeafIndex n × Fin 4 → A)
    (y : MovingRegularSlot n r m → A) (XL XR : ℕ)
    (hXL : XL ≠ 0) (hXR : XR ≠ 0)
    (hu : ∀ i, value (u i) ≠ 0) (hy : ∀ i, value (y i) ≠ 0)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) (D : ℕ) (s : ℤ) :
    movingTaggedTransform
      (Sum.elim (fun b : Bool => if b then XL else XR)
        (value ∘ movingRestoreSample n r m u y))
      (Sum.elim (fun _ => true) (fun _ => false)) greg ggiant favorable D s =
    movingTaggedTransform
      (Sum.elim (Sum.elim (fun _ : Unit => XL) (value ∘ u))
        (Sum.elim (fun _ : Unit => XR) (value ∘ y)))
      (Sum.elim (Sum.elim (fun _ : Unit => true) (fun _ => false))
        (Sum.elim (fun _ : Unit => true) (fun _ => false))) greg ggiant favorable D s := by
  let p : Bool ⊕ MovingRegularSlot n (4 + r) m → ℕ :=
    Sum.elim (fun b : Bool => if b then XL else XR)
    (value ∘ movingRestoreSample n r m u y)
  let t : Bool ⊕ MovingRegularSlot n (4 + r) m → Bool :=
    Sum.elim (fun _ => true) (fun _ => false)
  have hp : ∀ i, p i ≠ 0 := by
    intro i
    rcases i with (b | i)
    · cases b <;> assumption
    · change value (movingRestoreSample n r m u y i) ≠ 0
      unfold movingRestoreSample
      dsimp only [Function.comp_apply]
      cases he : (movingReverseTemplate n r m).symm i with
      | inl j => exact hu j
      | inr j => exact hy j
  have ht : t ∘ movingTransferSlotEquiv n r m =
      Sum.elim (Sum.elim (fun _ : Unit => true) (fun _ => false))
        (Sum.elim (fun _ : Unit => true) (fun _ => false)) := by
    funext i
    rcases i with ((i | i) | (i | i)) <;> rfl
  have he := movingTaggedTransform_equiv (movingTransferSlotEquiv n r m) p hp t
    greg ggiant favorable D s
  rw [ht] at he
  have hv := movingTransferSlotEquiv_values value n r m u y XL XR
  change p ∘ movingTransferSlotEquiv n r m = _ at hv
  rw [hv] at he
  exact he.symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPairedTransform.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

local instance pairedSum_neZero {J I : Type*} (q : J → ℕ) (p : I → ℕ)
    [∀ j, NeZero (q j)] [∀ i, NeZero (p i)] (i : J ⊕ I) :
    NeZero (Sum.elim q p i) := by
  cases i <;> dsimp only [Sum.elim] <;> infer_instance

def movingPairedGiantEquiv (n r m : ℕ) :
    ((Unit ⊕ MovingRegularSlot n r m) ⊕ (Unit ⊕ MovingRegularSlot n r m)) ≃
      (Bool ⊕ MovingRegularSlot (n + 1) r m) where
  toFun
    | .inl (.inl _) => .inl true
    | .inl (.inr i) => .inr (.inl i.1, i.2)
    | .inr (.inl _) => .inl false
    | .inr (.inr i) => .inr (.inr i.1, i.2)
  invFun
    | .inl true => .inl (.inl ())
    | .inl false => .inr (.inl ())
    | .inr (.inl i, j) => .inl (.inr (i, j))
    | .inr (.inr i, j) => .inr (.inr (i, j))
  left_inv := by
    intro i
    rcases i with ((u | ⟨i, j⟩) | (u | ⟨i, j⟩))
    · cases u; rfl
    · rfl
    · cases u; rfl
    · rfl
  right_inv := by
    intro i
    rcases i with (b | ⟨i, j⟩)
    · cases b <;> rfl
    · cases i <;> rfl


theorem movingTaggedTransform_paired {A : Type*} (value : A → ℕ)
    (n r m : ℕ) (left right : MovingRegularSlot n r m → A) (XL XR : ℕ)
    (hXL : XL ≠ 0) (hXR : XR ≠ 0)
    (hleft : ∀ i, value (left i) ≠ 0) (hright : ∀ i, value (right i) ≠ 0)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) (D : ℕ) (s : ℤ) :
    movingTaggedTransform
      (Sum.elim (Sum.elim (fun _ : Unit => XL) (value ∘ left))
        (Sum.elim (fun _ : Unit => XR) (value ∘ right)))
      (Sum.elim (Sum.elim (fun _ : Unit => true) (fun _ => false))
        (Sum.elim (fun _ : Unit => true) (fun _ => false))) greg ggiant favorable D s =
    movingTaggedTransform
      (Sum.elim (fun b : Bool => if b then XL else XR)
        (value ∘ movingTemplatePairSample n r m left right))
      (Sum.elim (fun _ => true) (fun _ => false)) greg ggiant favorable D s := by
  let p : Bool ⊕ MovingRegularSlot (n + 1) r m → ℕ :=
    Sum.elim (fun b => if b then XL else XR)
      (value ∘ movingTemplatePairSample n r m left right)
  let t : Bool ⊕ MovingRegularSlot (n + 1) r m → Bool :=
    Sum.elim (fun _ => true) (fun _ => false)
  have hp : ∀ i, p i ≠ 0 := by
    intro i
    rcases i with (b | ⟨j, k⟩)
    · cases b <;> assumption
    · cases j with
      | inl j => exact hleft (j, k)
      | inr j => exact hright (j, k)
  have ht : t ∘ movingPairedGiantEquiv n r m =
      Sum.elim (Sum.elim (fun _ : Unit => true) (fun _ => false))
        (Sum.elim (fun _ : Unit => true) (fun _ => false)) := by
    funext i
    rcases i with ((i | i) | (i | i)) <;> rfl
  have hv : p ∘ movingPairedGiantEquiv n r m =
      Sum.elim (Sum.elim (fun _ : Unit => XL) (value ∘ left))
        (Sum.elim (fun _ : Unit => XR) (value ∘ right)) := by
    funext i
    rcases i with ((i | i) | (i | i)) <;> rfl
  have he := movingTaggedTransform_equiv (movingPairedGiantEquiv n r m) p hp t
    greg ggiant favorable D s
  rw [ht, hv] at he
  exact he


theorem movingTaggedTransform_full {I : Type*} [Fintype I]
    (q : Bool → ℕ) (p : I → ℕ) [∀ b, NeZero (q b)] [∀ i, NeZero (p i)]
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) (D : ℕ) (s : ℤ) :
    movingTaggedTransform (Sum.elim q p)
      (Sum.elim (fun _ => true) (fun _ => false)) greg ggiant favorable D s =
    movingRegularTransform (Sum.elim q p)
      (fun i => match i with
        | .inl b => fun t => if favorable (q b) then complexUnitPhase (ggiant (q b) t) else 0
        | .inr j => greg (p j)) D s := by
  unfold movingTaggedTransform movingRegularTransform
  apply Finset.prod_congr rfl
  intro i _
  cases i <;> rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOneGiant.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

local instance oneGiantSum_neZero {J I : Type*} (q : J → ℕ) (p : I → ℕ)
    [∀ j, NeZero (q j)] [∀ i, NeZero (p i)] (i : J ⊕ I) :
    NeZero (Sum.elim q p i) := by
  cases i <;> dsimp only [Sum.elim] <;> infer_instance

def movingOneGiantModuli {I : Type*} (X : ℕ) (p : I → ℕ) : Unit ⊕ I → ℕ :=
  Sum.elim (fun _ => X) p

instance movingOneGiantModuli_prime {I : Type*} (X : ℕ) (p : I → ℕ)
    [Fact X.Prime] [∀ i, Fact (p i).Prime] (i : Unit ⊕ I) :
    Fact (movingOneGiantModuli X p i).Prime := by
  cases i <;> dsimp only [movingOneGiantModuli, Sum.elim] <;> infer_instance

instance movingOneGiantModuli_neZero {I : Type*} (X : ℕ) (p : I → ℕ)
    [NeZero X] [∀ i, NeZero (p i)] (i : Unit ⊕ I) :
    NeZero (movingOneGiantModuli X p i) := by
  cases i <;> dsimp only [movingOneGiantModuli, Sum.elim] <;> infer_instance

noncomputable def movingOneGiantFactors {I : Type*} (X : ℕ) (p : I → ℕ)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) :
    ∀ i, ZMod (movingOneGiantModuli X p i) → ℂ
  | .inl _ => fun t => if favorable X then complexUnitPhase (ggiant X t) else 0
  | .inr i => greg (p i)

theorem movingOneGiantModuli_product {I : Type*} [Fintype I] (X : ℕ) (p : I → ℕ) :
    (∏ i, movingOneGiantModuli X p i) = X * ∏ i, p i := by
  simp only [movingOneGiantModuli, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.prod_unique]

theorem movingOneGiantFactors_giant_norm {I : Type*} (X : ℕ) (p : I → ℕ)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool)
    (x : ZMod X) :
    ‖movingOneGiantFactors X p greg ggiant favorable (.inl ()) x‖ ≤ 1 := by
  dsimp only [movingOneGiantFactors]
  split_ifs
  · exact complexUnitPhase_norm_le _
  · simp only [norm_zero, zero_le_one]

theorem movingOneGiantFactors_neg {I : Type*} (X : ℕ) (p : I → ℕ)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool)
    (hgiant : ∀ x, ggiant X (-x) = conj (ggiant X x))
    (hregular : ∀ i x, greg (p i) (-x) = conj (greg (p i) x))
    (i : Unit ⊕ I) (x : ZMod (movingOneGiantModuli X p i)) :
    movingOneGiantFactors X p greg ggiant favorable i (-x) =
      conj (movingOneGiantFactors X p greg ggiant favorable i x) := by
  cases i with
  | inl _ =>
    dsimp only [movingOneGiantFactors]
    split_ifs
    · exact (congrArg complexUnitPhase (hgiant x)).trans (complexUnitPhase_conj _)
    · exact (map_zero _).symm
  | inr i => exact hregular i x

theorem movingOneGiant_restored {σ : Type*} (value : σ → ℕ)
    (n r m : ℕ) (u : TreeLeafIndex n × Fin 4 → σ)
    (y : MovingRegularSlot n r m → σ) (P X : ℕ)
    (hP : P ≠ 0) (hX : X ≠ 0) (hu : ∀ i, value (u i) ≠ 0) (hy : ∀ i, value (y i) ≠ 0)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) (D : ℕ) (s : ℤ) :
    let _ : NeZero P := ⟨hP⟩
    let _ : NeZero X := ⟨hX⟩
    let _ : ∀ i, NeZero ((value ∘ u) i) := fun i => ⟨hu i⟩
    let _ : ∀ i, NeZero ((value ∘ y) i) := fun i => ⟨hy i⟩
    movingTaggedTransform
      (Sum.elim (fun b : Bool => if b then P else X)
        (value ∘ movingRestoreSample n r m u y))
      (Sum.elim (fun _ => true) (fun _ => false)) greg ggiant favorable D s =
    movingRegularTransform
      (Sum.elim (movingOneGiantModuli P (value ∘ u)) (movingOneGiantModuli X (value ∘ y)))
      (movingSumFactors (movingOneGiantModuli P (value ∘ u))
        (movingOneGiantModuli X (value ∘ y))
        (movingOneGiantFactors P (value ∘ u) greg ggiant favorable)
        (movingOneGiantFactors X (value ∘ y) greg ggiant favorable)) D s := by
  dsimp only
  rw [movingTaggedTransform_restored value n r m u y P X hP hX hu hy]
  unfold movingTaggedTransform movingRegularTransform
  apply Finset.prod_congr rfl
  intro i _
  rcases i with ((i | i) | (i | i)) <;> rfl


theorem movingOneGiant_restored_average {σ A : Type} [Fintype σ] [Fintype A]
    (value : σ → ℕ) (hvalue : ∀ z, value z ≠ 0) (n r m : ℕ)
    (P : Finset ℕ) (hP : ∀ p : P, (p : ℕ) ≠ 0)
    (X : A → ℕ) (hX : ∀ a, X a ≠ 0) (y : A → MovingRegularSlot n r m → σ)
    (v : A → ℤ) (D : ℕ)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool)
    (wU : (TreeLeafIndex n × Fin 4 → σ) → ℂ) (wP : P → ℂ)
    (W : (TreeLeafIndex n × Fin 4 → σ) → P → A → ℂ) :
    let _ : ∀ p : P, NeZero (p : ℕ) := fun p => ⟨hP p⟩
    let _ : ∀ a, NeZero (X a) := fun a => ⟨hX a⟩
    let _ : ∀ z, NeZero (value z) := fun z => ⟨hvalue z⟩
    let _ : ∀ (u : TreeLeafIndex n × Fin 4 → σ) i, NeZero ((value ∘ u) i) := fun u i => ⟨hvalue (u i)⟩
    let _ : ∀ a i, NeZero ((value ∘ y a) i) := fun a i => ⟨hvalue (y a i)⟩
    (∑ u : TreeLeafIndex n × Fin 4 → σ, wU u * ∑ p : P, wP p * ∑ a, W u p a *
      movingTaggedTransform
        (Sum.elim (fun b : Bool => if b then (p : ℕ) else X a)
          (value ∘ movingRestoreSample n r m u (y a)))
        (Sum.elim (fun _ => true) (fun _ => false)) greg ggiant favorable D (v a)) =
    ∑ u : TreeLeafIndex n × Fin 4 → σ, wU u * ∑ p : P, wP p * ∑ a, W u p a *
      movingRegularTransform
        (Sum.elim (movingOneGiantModuli (p : ℕ) (value ∘ u))
          (movingOneGiantModuli (X a) (value ∘ y a)))
        (movingSumFactors (movingOneGiantModuli (p : ℕ) (value ∘ u))
          (movingOneGiantModuli (X a) (value ∘ y a))
          (movingOneGiantFactors (p : ℕ) (value ∘ u) greg ggiant favorable)
          (movingOneGiantFactors (X a) (value ∘ y a) greg ggiant favorable)) D (v a) := by
  dsimp only
  apply Finset.sum_congr rfl
  intro u _
  apply congrArg (fun z : ℂ => wU u * z)
  apply Finset.sum_congr rfl
  intro p _
  apply congrArg (fun z : ℂ => wP p * z)
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (fun z : ℂ => W u p a * z)
    (movingOneGiant_restored value n r m u (y a) p (X a) (hP p) (hX a)
      (fun i => hvalue (u i)) (fun i => hvalue (y a i)) greg ggiant favorable D (v a))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTransformedIntegerNode.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingTemplateCoefficient_transformed_integer_node {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (hV : Monotone V)
    (F : MovingSlotState σ → ℤ → ℂ) (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (s : ℤ)
    (hsV : s.natAbs ≤ V (n + 1))
    (left right : MovingRegularSlot n r m → σ) (XL XR : ℕ)
    (hXL : XL.Prime) (hXR : XR.Prime)
    (hVL : V (n + 1) < XL) (hVR : V (n + 1) < XR)
    (I : Finset ℕ) (hI : ∀ p ∈ I, 0 < p)
    (hφ : ∀ p : ℕ, 0 < p → φ (Real.log p - G (n + 1)) ≠ 0 → p ∈ I)
    (hchild : V n ≤ childBound (n + 1))
    (hgap : 2 * pivotBound (n + 1) * childBound (n + 1) < XR * ∏ i, value (right i))
    (hRH : ∀ q, q.Prime → q ∣ XR * (∏ i, value (right i)) → V (n + 1) < q)
    (hcomp : ∀ u : TreeLeafIndex n × Fin 4 → σ, (∏ i, μ n (u i)) ≠ 0 →
      (∀ p ∈ I, p * (∏ i, value (u i)) ≤ pivotBound (n + 1)) ∧
      (∀ q, q.Prime → q ∣ ∏ i, value (u i) → childBound (n + 1) < q))
    (hleft : ∀ i, value (left i) ≠ 0) (hright : ∀ i, value (right i) ≠ 0)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) :
    movingTemplateCoefficient value outside μ childBound pivotBound V F φ G (n + 1) r m s
      (movingTemplatePairSample n r m left right) XL XR *
      movingTaggedTransform
        (Sum.elim (fun b : Bool => if b then XL else XR)
          (value ∘ movingTemplatePairSample n r m left right))
        (Sum.elim (fun _ => true) (fun _ => false)) greg ggiant favorable outside.prod s =
    ∑ u : TreeLeafIndex n × Fin 4 → σ,
      (((∏ i, μ n (u i)) * ((∏ i, value (u i)) : ℝ) : ℝ) : ℂ) *
      ∑ v : transferFrequencyRange (V n), ∑ w : transferFrequencyRange (V n),
        let LH := XL * ∏ i, value (left i)
        let RH := XR * ∏ i, value (right i)
        let p := reconstructedPivot (v.val * RH - w.val * LH) (s * ∏ i, value (u i))
        if validTransferredPivot I (v.val * RH - w.val * LH) (s * ∏ i, value (u i)) then
          (φ (Real.log p - G (n + 1)) : ℂ) *
            movingTemplateCoefficient value outside μ childBound pivotBound V F φ G n (4 + r) m v.val
              (movingRestoreSample n r m u left) p XL *
            star (movingTemplateCoefficient value outside μ childBound pivotBound V F φ G n (4 + r) m w.val
              (movingRestoreSample n r m u right) p XR) *
            movingTaggedTransform
              (Sum.elim (movingOneGiantModuli XL (value ∘ left))
                (movingOneGiantModuli XR (value ∘ right)))
              (Sum.elim (Sum.elim (fun _ : Unit => true) (fun _ => false))
                (Sum.elim (fun _ : Unit => true) (fun _ => false)))
              greg ggiant favorable outside.prod s
        else 0 := by
  have hn := movingTemplateCoefficient_integer_node value outside μ childBound pivotBound V hV
    F hF φ G n r m s hsV left right XL XR hXL hXR hVL hVR I hI hφ hchild hgap hRH hcomp
  have ht := movingTaggedTransform_paired value n r m left right XL XR
    hXL.ne_zero hXR.ne_zero hleft hright greg ggiant favorable outside.prod s
  rw [hn, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [mul_assoc, Finset.sum_mul]
  apply congrArg (fun z : ℂ =>
    (((∏ i, μ n (u i)) * ((∏ i, value (u i)) : ℝ) : ℝ) : ℂ) * z)
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  dsimp only
  split_ifs
  · congr 1
    exact ht.symm
  · exact zero_mul _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingAveragedIntegerNode.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingTemplateSidePrior {σ : Type} (n r m : ℕ)
    (ν : MovingRegularSlot (n + 1) r m → σ → ℝ) (left : Bool)
    (y : MovingRegularSlot n r m → σ) : ℝ :=
  ∏ i, ν (if left then (.inl i.1, i.2) else (.inr i.1, i.2)) (y i)

noncomputable def movingTemplateIntegerFourierTerm {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (I : Finset ℕ)
    (XL XR : ℕ) (s : ℤ) (left right : MovingRegularSlot n r m → σ)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool)
    (u : TreeLeafIndex n × Fin 4 → σ) (v w : ℤ) : ℂ :=
  let LH := XL * ∏ i, value (left i)
  let RH := XR * ∏ i, value (right i)
  let p := reconstructedPivot (v * RH - w * LH) (s * ∏ i, value (u i))
  if validTransferredPivot I (v * RH - w * LH) (s * ∏ i, value (u i)) then
    (φ (Real.log p - G (n + 1)) : ℂ) *
      movingTemplateCoefficient value outside μ childBound pivotBound V F φ G n (4 + r) m v
        (movingRestoreSample n r m u left) p XL *
      star (movingTemplateCoefficient value outside μ childBound pivotBound V F φ G n (4 + r) m w
        (movingRestoreSample n r m u right) p XR) *
      movingTaggedTransform
        (Sum.elim (movingOneGiantModuli XL (value ∘ left))
          (movingOneGiantModuli XR (value ∘ right)))
        (Sum.elim (Sum.elim (fun _ : Unit => true) (fun _ => false))
          (Sum.elim (fun _ : Unit => true) (fun _ => false)))
        greg ggiant favorable outside.prod s
  else 0


theorem movingTemplateCoefficient_averaged_integer_node {σ : Type} [Fintype σ]
    (value : σ → ℕ) (hvalue : ∀ a, (value a).Prime) (outside : List ℕ)
    (μ : ℕ → σ → ℝ) (childBound pivotBound V : ℕ → ℕ) (hV : Monotone V)
    (F : MovingSlotState σ → ℤ → ℂ) (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (s : ℤ)
    (hsV : s.natAbs ≤ V (n + 1))
    (ν : MovingRegularSlot (n + 1) r m → σ → ℝ)
    (XL XR : ℕ) (hXL : XL.Prime) (hXR : XR.Prime)
    (hVL : V (n + 1) < XL) (hVR : V (n + 1) < XR)
    (I : Finset ℕ) (hI : ∀ p ∈ I, 0 < p)
    (hφ : ∀ p : ℕ, 0 < p → φ (Real.log p - G (n + 1)) ≠ 0 → p ∈ I)
    (hchild : V n ≤ childBound (n + 1))
    (hgap : ∀ right, movingTemplateSidePrior n r m ν false right ≠ 0 →
      2 * pivotBound (n + 1) * childBound (n + 1) < XR * ∏ i, value (right i))
    (hRH : ∀ right, movingTemplateSidePrior n r m ν false right ≠ 0 →
      ∀ q, q.Prime → q ∣ XR * (∏ i, value (right i)) → V (n + 1) < q)
    (hcomp : ∀ u : TreeLeafIndex n × Fin 4 → σ, (∏ i, μ n (u i)) ≠ 0 →
      (∀ p ∈ I, p * (∏ i, value (u i)) ≤ pivotBound (n + 1)) ∧
      (∀ q, q.Prime → q ∣ ∏ i, value (u i) → childBound (n + 1) < q))
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) :
    (∑ y : MovingRegularSlot (n + 1) r m → σ, ((∏ i, ν i (y i) : ℝ) : ℂ) *
      (movingTemplateCoefficient value outside μ childBound pivotBound V F φ G (n + 1) r m s y XL XR *
        movingTaggedTransform
          (Sum.elim (fun b : Bool => if b then XL else XR) (value ∘ y))
          (Sum.elim (fun _ => true) (fun _ => false)) greg ggiant favorable outside.prod s)) =
    ∑ u : TreeLeafIndex n × Fin 4 → σ,
      (((∏ i, μ n (u i)) * ((∏ i, value (u i)) : ℝ) : ℝ) : ℂ) *
      ∑ left : MovingRegularSlot n r m → σ, (movingTemplateSidePrior n r m ν true left : ℂ) *
        ∑ right : MovingRegularSlot n r m → σ, (movingTemplateSidePrior n r m ν false right : ℂ) *
          ∑ v : transferFrequencyRange (V n), ∑ w : transferFrequencyRange (V n),
            movingTemplateIntegerFourierTerm value outside μ childBound pivotBound V F φ G n r m I
              XL XR s left right greg ggiant favorable u v.val w.val := by
  let A := fun y : MovingRegularSlot (n + 1) r m → σ =>
    movingTemplateCoefficient value outside μ childBound pivotBound V F φ G (n + 1) r m s y XL XR *
      movingTaggedTransform
        (Sum.elim (fun b : Bool => if b then XL else XR) (value ∘ y))
        (Sum.elim (fun _ => true) (fun _ => false)) greg ggiant favorable outside.prod s
  let M := fun u : TreeLeafIndex n × Fin 4 → σ =>
    (((∏ i, μ n (u i)) * ((∏ i, value (u i)) : ℝ) : ℝ) : ℂ)
  let B := fun left right u =>
    ∑ v : transferFrequencyRange (V n), ∑ w : transferFrequencyRange (V n),
      movingTemplateIntegerFourierTerm value outside μ childBound pivotBound V F φ G n r m I
        XL XR s left right greg ggiant favorable u v.val w.val
  have hn left right (hr : movingTemplateSidePrior n r m ν false right ≠ 0) :
      A (movingTemplatePairSample n r m left right) = ∑ u, M u * B left right u := by
    exact movingTemplateCoefficient_transformed_integer_node value outside μ childBound pivotBound V hV
      F hF φ G n r m s hsV left right XL XR hXL hXR hVL hVR I hI hφ hchild
      (hgap right hr) (hRH right hr) hcomp (fun i => (hvalue _).ne_zero)
      (fun i => (hvalue _).ne_zero) greg ggiant favorable
  change (∑ y, ((∏ i, ν i (y i) : ℝ) : ℂ) * A y) = _
  rw [movingTemplatePair_average]
  change (∑ left, (movingTemplateSidePrior n r m ν true left : ℂ) *
    ∑ right, (movingTemplateSidePrior n r m ν false right : ℂ) *
      A (movingTemplatePairSample n r m left right)) = _
  have he : (∑ left, (movingTemplateSidePrior n r m ν true left : ℂ) *
      ∑ right, (movingTemplateSidePrior n r m ν false right : ℂ) *
        A (movingTemplatePairSample n r m left right)) =
      ∑ left, (movingTemplateSidePrior n r m ν true left : ℂ) *
        ∑ right, (movingTemplateSidePrior n r m ν false right : ℂ) *
          ∑ u, M u * B left right u := by
    apply Finset.sum_congr rfl
    intro left _
    congr 1
    apply Finset.sum_congr rfl
    intro right _
    by_cases hr : movingTemplateSidePrior n r m ν false right = 0
    · simp only [hr, Complex.ofReal_zero, zero_mul]
    · rw [hn left right hr]
  rw [he]
  change _ = ∑ u, M u * ∑ left, (movingTemplateSidePrior n r m ν true left : ℂ) *
    ∑ right, (movingTemplateSidePrior n r m ν false right : ℂ) * B left right u
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext left
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro left _
  apply Finset.sum_congr rfl
  intro right _
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateAmplitude.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


noncomputable def movingTemplatePrimeAmplitude {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ)
    (Pg : Finset ℕ) (ρ : Pg → ℝ) (ν : MovingRegularSlot n r m → σ → ℝ)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) : ℂ :=
  ∑ XL : Pg, (ρ XL : ℂ) * ∑ XR : Pg, (ρ XR : ℂ) *
    ∑ s : transferFrequencyRange (V n),
      ∑ y : MovingRegularSlot n r m → σ, ((∏ i, ν i (y i) : ℝ) : ℂ) *
        (movingTemplateCoefficient value outside μ childBound pivotBound V F φ G n r m
          s.val y XL XR *
          movingTaggedTransform
            (Sum.elim (fun b : Bool => if b then (XL : ℕ) else (XR : ℕ)) (value ∘ y))
            (Sum.elim (fun _ => true) (fun _ => false)) greg ggiant favorable outside.prod s.val)


theorem movingTemplatePrimeAmplitude_next {σ : Type} [Fintype σ]
    (value : σ → ℕ) (hvalue : ∀ a, (value a).Prime) (outside : List ℕ)
    (μ : ℕ → σ → ℝ) (childBound pivotBound V : ℕ → ℕ) (hV : Monotone V)
    (F : MovingSlotState σ → ℤ → ℂ) (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ)
    (Pg : Finset ℕ) (hPg : ∀ q ∈ Pg, q.Prime) (ρ : Pg → ℝ)
    (ν : MovingRegularSlot (n + 1) r m → σ → ℝ)
    (hlarge : ∀ q : Pg, V (n + 1) < (q : ℕ))
    (I : Finset ℕ) (hI : ∀ p ∈ I, 0 < p)
    (hφ : ∀ p : ℕ, 0 < p → φ (Real.log p - G (n + 1)) ≠ 0 → p ∈ I)
    (hchild : V n ≤ childBound (n + 1))
    (hgap : ∀ XR : Pg, ∀ right, movingTemplateSidePrior n r m ν false right ≠ 0 →
      2 * pivotBound (n + 1) * childBound (n + 1) < (XR : ℕ) * ∏ i, value (right i))
    (hRH : ∀ XR : Pg, ∀ right, movingTemplateSidePrior n r m ν false right ≠ 0 →
      ∀ q, q.Prime → q ∣ (XR : ℕ) * (∏ i, value (right i)) → V (n + 1) < q)
    (hcomp : ∀ u : TreeLeafIndex n × Fin 4 → σ, (∏ i, μ n (u i)) ≠ 0 →
      (∀ p ∈ I, p * (∏ i, value (u i)) ≤ pivotBound (n + 1)) ∧
      (∀ q, q.Prime → q ∣ ∏ i, value (u i) → childBound (n + 1) < q))
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) :
    movingTemplatePrimeAmplitude value outside μ childBound pivotBound V F φ G (n + 1) r m
      Pg ρ ν greg ggiant favorable =
    ∑ XL : Pg, (ρ XL : ℂ) * ∑ XR : Pg, (ρ XR : ℂ) *
      ∑ s : transferFrequencyRange (V (n + 1)),
        ∑ u : TreeLeafIndex n × Fin 4 → σ,
          (((∏ i, μ n (u i)) * ((∏ i, value (u i)) : ℝ) : ℝ) : ℂ) *
            ∑ left : MovingRegularSlot n r m → σ, (movingTemplateSidePrior n r m ν true left : ℂ) *
              ∑ right : MovingRegularSlot n r m → σ, (movingTemplateSidePrior n r m ν false right : ℂ) *
                ∑ v : transferFrequencyRange (V n), ∑ w : transferFrequencyRange (V n),
                  movingTemplateIntegerFourierTerm value outside μ childBound pivotBound V F φ G
                    n r m I XL XR s.val left right greg ggiant favorable u v.val w.val := by
  unfold movingTemplatePrimeAmplitude
  apply Finset.sum_congr rfl
  intro XL _
  apply congrArg (fun z : ℂ => (ρ XL : ℂ) * z)
  apply Finset.sum_congr rfl
  intro XR _
  apply congrArg (fun z : ℂ => (ρ XR : ℂ) * z)
  apply Finset.sum_congr rfl
  intro s _
  have hs := (mem_transferFrequencyRange (V (n + 1)) s.val).mp s.property
  have h := movingTemplateCoefficient_averaged_integer_node value hvalue outside μ
    childBound pivotBound V hV F hF φ G n r m s.val hs ν XL XR
    (hPg _ XL.property) (hPg _ XR.property) (hlarge XL) (hlarge XR)
    I hI hφ hchild (hgap XR) (hRH XR) hcomp greg ggiant favorable
  exact h


end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateAmplitudeRestore.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingTemplateRestoredPrior {σ : Type} (n r m : ℕ)
    (μ : σ → ℝ) (ν : MovingRegularSlot n r m → σ → ℝ) :
    MovingRegularSlot n (4 + r) m → σ → ℝ := fun i =>
  Sum.elim (fun _ => μ) ν ((movingReverseTemplate n r m).symm i)


theorem movingTemplatePrimeAmplitude_restore {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ)
    (Pg : Finset ℕ) (ρ : Pg → ℝ) (ν : MovingRegularSlot n r m → σ → ℝ)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) :
    movingTemplatePrimeAmplitude value outside μ childBound pivotBound V F φ G n (4 + r) m
      Pg ρ (movingTemplateRestoredPrior n r m (μ n) ν) greg ggiant favorable =
    ∑ u : TreeLeafIndex n × Fin 4 → σ, ((∏ i, μ n (u i) : ℝ) : ℂ) *
      ∑ XL : Pg, (ρ XL : ℂ) * ∑ XR : Pg, (ρ XR : ℂ) *
        ∑ s : transferFrequencyRange (V n),
          ∑ y : MovingRegularSlot n r m → σ, ((∏ i, ν i (y i) : ℝ) : ℂ) *
            (movingTemplateCoefficient value outside μ childBound pivotBound V F φ G n (4 + r) m
              s.val (movingRestoreSample n r m u y) XL XR *
              movingTaggedTransform
                (Sum.elim (fun b : Bool => if b then (XL : ℕ) else (XR : ℕ))
                  (value ∘ movingRestoreSample n r m u y))
                (Sum.elim (fun _ => true) (fun _ => false)) greg ggiant favorable outside.prod s.val) := by
  unfold movingTemplatePrimeAmplitude
  have hinner (XL XR : Pg) (s : transferFrequencyRange (V n)) :=
    movingReverseTemplate_average n r m (movingTemplateRestoredPrior n r m (μ n) ν)
      (fun y => movingTemplateCoefficient value outside μ childBound pivotBound V F φ G
        n (4 + r) m s.val y XL XR *
        movingTaggedTransform
          (Sum.elim (fun b : Bool => if b then (XL : ℕ) else (XR : ℕ)) (value ∘ y))
          (Sum.elim (fun _ => true) (fun _ => false)) greg ggiant favorable outside.prod s.val)
  simp_rw [hinner]
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext XL
    arg 2
    ext XR
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext XL
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro XL _
  apply Finset.sum_congr rfl
  intro XR _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro y _
  simp only [movingTemplateRestoredPrior, Equiv.symm_apply_apply, Sum.elim_inl,
    Sum.elim_inr]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOneGiantDiagonal.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

local instance oneGiantDiagonalSum_neZero {J I : Type*} (Q : J → ℕ) (L : I → ℕ)
    [∀ j, NeZero (Q j)] [∀ i, NeZero (L i)] (i : J ⊕ I) :
    NeZero (Sum.elim Q L i) := by
  cases i <;> dsimp only [Sum.elim] <;> infer_instance


theorem oneGiant_product_eq {J : Type*} [Fintype J]
    (X Y : ℕ) (hX : X.Prime) (hY : Y.Prime)
    (p q : J → ℕ) (hq : ∀ i, (q i).Prime)
    (hsep : ∀ i, X ≠ q i)
    (he : X * ∏ i, p i = Y * ∏ i, q i) :
    X = Y ∧ (∏ i, p i) = ∏ i, q i := by
  have hd : X ∣ Y * ∏ i, q i := he ▸ Nat.dvd_mul_right X (∏ i, p i)
  have hXY : X ∣ Y := by
    rcases hX.dvd_mul.mp hd with h | h
    · exact h
    · obtain ⟨i, hi⟩ := prime_dvd_prime_product q hq X hX h
      exact (hsep i hi).elim
  have h := (Nat.dvd_prime hY).mp hXY
  have hEq : X = Y := h.resolve_left hX.ne_one
  exact ⟨hEq, Nat.eq_of_mul_eq_mul_left hX.pos (hEq ▸ he)⟩


theorem movingOneGiant_transform_product {J : Type*} [Fintype J]
    (X : ℕ) [Fact X.Prime] (p : J → ℕ) [∀ i, Fact (p i).Prime]
    (hp : Function.Injective p)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool)
    (D : ℕ) (v : ℤ) :
    movingRegularTransform (movingOneGiantModuli X p)
        (movingOneGiantFactors X p greg ggiant favorable) D v =
      (if favorable X then
        complexUnitPhase (ggiant X ((v : ZMod X) * ((D * ∏ i, p i : ℕ) : ZMod X)⁻¹))
       else 0) * primeProductTransform greg (D * X) (∏ i, p i) v := by
  calc
    _ = movingRegularTransform (fun _ : Unit => X)
        (fun _ t => if favorable X then complexUnitPhase (ggiant X t) else 0)
        (D * ∏ i, p i) v *
        movingRegularTransform p (fun j => greg (p j)) (D * ∏ _ : Unit, X) v := by
      convert moving_regular_transform_split (fun _ : Unit => X) p
        (fun _ t => if favorable X then complexUnitPhase (ggiant X t) else 0)
        (fun j => greg (p j)) D v using 1
      congr 1
      funext i
      cases i <;> rfl
    _ = _ := by
      rw [movingRegularTransform_eq_primeProduct p hp]
      simp only [movingRegularTransform, tupleCofactor, Finset.univ_unique,
        Finset.erase_singleton, Finset.prod_empty, Finset.prod_singleton, mul_one]


theorem movingOneGiant_pivot_diagonal_le {A J : Type*} [Fintype A] [Fintype J]
    (X : A → ℕ) [∀ a, Fact (X a).Prime]
    (p : A → J → ℕ) [∀ a i, Fact (p a i).Prime]
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool)
    (D : ℕ) (v : A → ℤ) (W : A → ℂ)
    (hinj : ∀ a, W a ≠ 0 → Function.Injective (p a))
    (hv : ∀ a, W a ≠ 0 → v a ≠ 0)
    (hvg : ∀ a, W a ≠ 0 → (v a).natAbs < X a)
    (hvr : ∀ a, W a ≠ 0 → ∀ i, (v a).natAbs < p a i)
    (hsep : ∀ a b, W a ≠ 0 → W b ≠ 0 → ∀ i, X a ≠ p b i) :
    (pivotDiagonal (fun a => X a * ∏ i, p a i) v
      (fun a => W a * movingRegularTransform (movingOneGiantModuli (X a) (p a))
        (movingOneGiantFactors (X a) (p a) greg ggiant favorable) D (v a))).re ≤
    ∑ k ∈ Finset.univ.image (fun a => (X a, (∏ i, p a i), v a)),
      ‖primeProductTransform greg (D * k.1) k.2.1 k.2.2‖ ^ 2 *
        ‖groupedCoefficient (fun a => (X a, (∏ i, p a i), v a)) W k‖ ^ 2 := by
  let key := fun a => (X a, (∏ i, p a i), v a)
  let phase := fun k : ℕ × ℕ × ℤ =>
    if favorable k.1 then
      complexUnitPhase (ggiant k.1
        ((k.2.2 : ZMod k.1) * ((D * k.2.1 : ℕ) : ZMod k.1)⁻¹))
    else 0
  let regular := fun k : ℕ × ℕ × ℤ => primeProductTransform greg (D * k.1) k.2.1 k.2.2
  have hphase (k : ℕ × ℕ × ℤ) : ‖phase k‖ ≤ 1 := by
    dsimp only [phase]
    split_ifs
    · exact complexUnitPhase_norm_le _
    · simp only [norm_zero, zero_le_one]
  have hsmall a (ha : W a ≠ 0) q (hq : q.Prime) (hd : q ∣ X a * ∏ i, p a i) :
      (v a).natAbs < q := by
    rcases hq.dvd_mul.mp hd with hd | hd
    · have he := (Nat.dvd_prime (Fact.out : (X a).Prime)).mp hd
      rw [he.resolve_left hq.ne_one]
      exact hvg a ha
    · obtain ⟨i, rfl⟩ := prime_dvd_prime_product (p a) (fun i => Fact.out) q hq hd
      exact hvr a ha i
  have he : pivotDiagonal (fun a => X a * ∏ i, p a i) v
      (fun a => W a * movingRegularTransform (movingOneGiantModuli (X a) (p a))
        (movingOneGiantFactors (X a) (p a) greg ggiant favorable) D (v a)) =
      ∑ a, ∑ b, if key a = key b then
        (W a * (phase (key a) * regular (key a))) *
          conj (W b * (phase (key b) * regular (key b))) else 0 := by
    unfold pivotDiagonal
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases ha : W a = 0
    · simp only [ha, zero_mul, ite_self]
    by_cases hb : W b = 0
    · simp only [hb, zero_mul, map_zero, mul_zero, ite_self]
    have hz := pivot_zero_numerator_iff (X a * ∏ i, p a i) (X b * ∏ i, p b i)
      (Nat.mul_pos (Fact.out : (X a).Prime).pos
        (Finset.prod_pos (fun i _ => (Fact.out : (p a i).Prime).pos)))
      (v a) (v b) (hv a ha) (hv b hb) (hsmall a ha) (hsmall b hb)
    have hk : ((X a * ∏ i, p a i) = X b * ∏ i, p b i) ∧ v a = v b ↔ key a = key b := by
      constructor
      · rintro ⟨hp, hv⟩
        obtain ⟨hX, hR⟩ := oneGiant_product_eq (X a) (X b) Fact.out Fact.out
          (p a) (p b) (fun i => Fact.out) (hsep a b ha hb) hp
        exact Prod.ext hX (Prod.ext hR hv)
      · intro h
        have h' : X a = X b ∧ (∏ i, p a i) = ∏ i, p b i ∧ v a = v b := by
          simpa only [key, Prod.mk.injEq] using h
        exact ⟨by rw [h'.1, h'.2.1], h'.2.2⟩
    simp only [hz.trans hk]
    rw [movingOneGiant_transform_product (X a) (p a) (hinj a ha),
      movingOneGiant_transform_product (X b) (p b) (hinj b hb)]
  rw [he, finite_diagonal_common_transform key W (fun k => phase k * regular k)]
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (hphase k))


theorem movingOneGiant_weighted_pivot_diagonal_le {A J : Type*} [Fintype A] [Fintype J]
    (X : A → ℕ) [∀ a, Fact (X a).Prime]
    (p : A → J → ℕ) [∀ a i, Fact (p a i).Prime]
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool)
    (D : ℕ) (v : A → ℤ) (μ : A → ℝ) (W : A → ℂ) (θ : ℕ × ℕ × ℤ → ℝ)
    (hμ : ∀ a, 0 ≤ μ a)
    (hinj : ∀ a, (μ a : ℂ) * W a ≠ 0 → Function.Injective (p a))
    (hv : ∀ a, (μ a : ℂ) * W a ≠ 0 → v a ≠ 0)
    (hvg : ∀ a, (μ a : ℂ) * W a ≠ 0 → (v a).natAbs < X a)
    (hvr : ∀ a, (μ a : ℂ) * W a ≠ 0 → ∀ i, (v a).natAbs < p a i)
    (hsep : ∀ a b, (μ a : ℂ) * W a ≠ 0 → (μ b : ℂ) * W b ≠ 0 → ∀ i, X a ≠ p b i)
    (hmass : ∀ k, (∑ a, if (X a, (∏ i, p a i), v a) = k then μ a else 0) ≤ θ k) :
    (pivotDiagonal (fun a => X a * ∏ i, p a i) v
      (fun a => (μ a : ℂ) * W a * movingRegularTransform (movingOneGiantModuli (X a) (p a))
        (movingOneGiantFactors (X a) (p a) greg ggiant favorable) D (v a))).re ≤
    ∑ a, μ a * θ (X a, (∏ i, p a i), v a) *
      ‖W a * primeProductTransform greg (D * X a) (∏ i, p a i) (v a)‖ ^ 2 := by
  exact (movingOneGiant_pivot_diagonal_le X p greg ggiant favorable D v
    (fun a => (μ a : ℂ) * W a) hinj hv hvg hvr hsep).trans
    (finite_grouped_weighted_energy_le (fun a => (X a, (∏ i, p a i), v a)) μ W
      (fun k => primeProductTransform greg (D * k.1) k.2.1 k.2.2) θ hμ hmass)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingHarmonicDiagonal.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingOneGiant_harmonic_diagonal_le {A I : Type*} [Fintype A] [Fintype I]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : I → Finset ℕ)
    (X : A → ℕ) (hX : ∀ a, (X a).Prime)
    (y : A → I → P) (v : A → ℤ) (μ : A → ℝ) (W : A → ℂ)
    (hμ : ∀ a, 0 ≤ μ a) (g : ℕ → ℝ) (hg : ∀ q, 0 ≤ g q)
    (hrow : ∀ a b, X a = X b → y a = y b → v a = v b → a = b)
    (hpoint : ∀ a, μ a ≤ g (X a) * ∏ i, primeSubsetPrior P (Q i) (y a i))
    (hinj : ∀ a, (μ a : ℂ) * W a ≠ 0 → Function.Injective (y a))
    (hv : ∀ a, (μ a : ℂ) * W a ≠ 0 → v a ≠ 0)
    (hvg : ∀ a, (μ a : ℂ) * W a ≠ 0 → (v a).natAbs < X a)
    (hvr : ∀ a, (μ a : ℂ) * W a ≠ 0 → ∀ i, (v a).natAbs < (y a i : ℕ))
    (hsep : ∀ a b, (μ a : ℂ) * W a ≠ 0 → (μ b : ℂ) * W b ≠ 0 →
      ∀ i, X a ≠ (y b i : ℕ))
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) (D : ℕ) :
    let _ : ∀ a, Fact (X a).Prime := fun a => ⟨hX a⟩
    let _ : ∀ a i, Fact (y a i : ℕ).Prime := fun a i => ⟨hP _ (y a i).property⟩
    let θ := fun k : ℕ × ℕ × ℤ => g k.1 * ((Fintype.card I).factorial : ℝ) *
      (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * (k.2.1 : ℝ)⁻¹
    (pivotDiagonal (fun a => X a * ∏ i, (y a i : ℕ)) v
      (fun a => (μ a : ℂ) * W a *
        movingRegularTransform (movingOneGiantModuli (X a) (fun i => (y a i : ℕ)))
          (movingOneGiantFactors (X a) (fun i => (y a i : ℕ)) greg ggiant favorable) D (v a))).re ≤
      ∑ a, μ a * θ (X a, (∏ i, (y a i : ℕ)), v a) *
        ‖W a * primeProductTransform greg (D * X a) (∏ i, (y a i : ℕ)) (v a)‖ ^ 2 := by
  let _ : ∀ a, Fact (X a).Prime := fun a => ⟨hX a⟩
  let _ : ∀ a i, Fact (y a i : ℕ).Prime := fun a i => ⟨hP _ (y a i).property⟩
  let μ' := fun a => if Function.Injective (y a) then μ a else 0
  let θ := fun k : ℕ × ℕ × ℤ => g k.1 * ((Fintype.card I).factorial : ℝ) *
    (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * (k.2.1 : ℝ)⁻¹
  have hμ' a : 0 ≤ μ' a := by
    dsimp only [μ']
    split_ifs
    · exact hμ a
    · exact le_rfl
  have he a : (μ' a : ℂ) * W a = (μ a : ℂ) * W a := by
    by_cases hi : Function.Injective (y a)
    · simp only [μ', ite_eq_left hi]
    · have hz : (μ a : ℂ) * W a = 0 := by
        by_contra h
        exact hi (hinj a h)
      simp only [μ', ite_eq_right hi, Complex.ofReal_zero, zero_mul, hz]
  have hmass k : (∑ a, if (X a, (∏ i, (y a i : ℕ)), v a) = k then μ' a else 0) ≤ θ k := by
    apply indexed_harmonic_key_mass P hP Q X y v μ' g hg hrow
    · intro a ha
      by_contra hi
      simp only [μ', ite_eq_right hi, ne_eq, not_true_eq_false] at ha
    · intro a _
      by_cases hi : Function.Injective (y a)
      · simpa only [μ', ite_eq_left hi] using hpoint a
      · simp only [μ', ite_eq_right hi]
        exact mul_nonneg (hg _) (Finset.prod_nonneg
          (fun i _ => primeSubsetPrior_nonneg P (Q i) (y a i)))
  have ht := movingOneGiant_weighted_pivot_diagonal_le X (fun a i => (y a i : ℕ))
    greg ggiant favorable D v μ' W θ hμ'
    (fun a ha i j hij => hinj a (by simpa only [he] using ha) (Subtype.ext hij))
    (fun a ha => hv a (by simpa only [he] using ha))
    (fun a ha => hvg a (by simpa only [he] using ha))
    (fun a ha => hvr a (by simpa only [he] using ha))
    (fun a b ha hb => hsep a b (by simpa only [he] using ha) (by simpa only [he] using hb)) hmass
  simp only [he] at ht
  convert ht using 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases hi : Function.Injective (y a)
  · simp only [μ', ite_eq_left hi, θ]
  · have hz : (μ a : ℂ) * W a = 0 := by
      by_contra h
      exact hi (hinj a h)
    rcases mul_eq_zero.mp hz with hm | hW
    · have hm' : μ a = 0 := by exact_mod_cast hm
      simp only [μ', ite_eq_right hi, hm', zero_mul]
    · simp only [μ', ite_eq_right hi, hW, zero_mul, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingHarmonicGroupedEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingOneGiant_harmonic_grouped_diagonal_le {A I : Type*} [Fintype A] [Fintype I]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : I → Finset ℕ)
    (X : A → ℕ) (hX : ∀ a, (X a).Prime)
    (y : A → I → P) (v : A → ℤ) (μ : A → ℝ) (W Wnew : A → ℂ)
    (hμ : ∀ a, 0 ≤ μ a) (g : ℕ → ℝ) (hg : ∀ q, 0 ≤ g q)
    (hrow : ∀ a b, X a = X b → y a = y b → v a = v b → a = b)
    (hpoint : ∀ a, μ a ≤ g (X a) * ∏ i, primeSubsetPrior P (Q i) (y a i))
    (hinj : ∀ a, (μ a : ℂ) * W a ≠ 0 → Function.Injective (y a))
    (hv : ∀ a, (μ a : ℂ) * W a ≠ 0 → v a ≠ 0)
    (hvg : ∀ a, (μ a : ℂ) * W a ≠ 0 → (v a).natAbs < X a)
    (hvr : ∀ a, (μ a : ℂ) * W a ≠ 0 → ∀ i, (v a).natAbs < (y a i : ℕ))
    (hsep : ∀ a b, (μ a : ℂ) * W a ≠ 0 → (μ b : ℂ) * W b ≠ 0 →
      ∀ i, X a ≠ (y b i : ℕ))
    (hgroup : ∀ k : ℕ × ℕ × ℤ,
      groupedCoefficient (fun a => (X a, (∏ i, (y a i : ℕ)), v a))
        (fun a => (μ a : ℂ) * W a) k =
      groupedCoefficient (fun a => (X a, (∏ i, (y a i : ℕ)), v a))
        (fun a => (μ a : ℂ) * Wnew a) k)
    (hnewinj : ∀ a, (μ a : ℂ) * Wnew a ≠ 0 → Function.Injective (y a))
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) (D : ℕ) :
    let _ : ∀ a, Fact (X a).Prime := fun a => ⟨hX a⟩
    let _ : ∀ a i, Fact (y a i : ℕ).Prime := fun a i => ⟨hP _ (y a i).property⟩
    let θ := fun k : ℕ × ℕ × ℤ => g k.1 * ((Fintype.card I).factorial : ℝ) *
      (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * (k.2.1 : ℝ)⁻¹
    (pivotDiagonal (fun a => X a * ∏ i, (y a i : ℕ)) v
      (fun a => (μ a : ℂ) * W a *
        movingRegularTransform (movingOneGiantModuli (X a) (fun i => (y a i : ℕ)))
          (movingOneGiantFactors (X a) (fun i => (y a i : ℕ)) greg ggiant favorable) D (v a))).re ≤
      ∑ a, μ a * θ (X a, (∏ i, (y a i : ℕ)), v a) *
        ‖Wnew a * primeProductTransform greg (D * X a) (∏ i, (y a i : ℕ)) (v a)‖ ^ 2 := by
  let _ : ∀ a, Fact (X a).Prime := fun a => ⟨hX a⟩
  let _ : ∀ a i, Fact (y a i : ℕ).Prime := fun a i => ⟨hP _ (y a i).property⟩
  let μ' := fun a => if Function.Injective (y a) then μ a else 0
  let θ := fun k : ℕ × ℕ × ℤ => g k.1 * ((Fintype.card I).factorial : ℝ) *
    (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * (k.2.1 : ℝ)⁻¹
  have hμ' a : 0 ≤ μ' a := by
    dsimp only [μ']
    split_ifs
    · exact hμ a
    · exact le_rfl
  have he a : (μ' a : ℂ) * Wnew a = (μ a : ℂ) * Wnew a := by
    by_cases hi : Function.Injective (y a)
    · simp only [μ', ite_eq_left hi]
    · have hz : (μ a : ℂ) * Wnew a = 0 := by
        by_contra h
        exact hi (hnewinj a h)
      simp only [μ', ite_eq_right hi, Complex.ofReal_zero, zero_mul, hz]
  have hmass k : (∑ a, if (X a, (∏ i, (y a i : ℕ)), v a) = k then μ' a else 0) ≤ θ k := by
    apply indexed_harmonic_key_mass P hP Q X y v μ' g hg hrow
    · intro a ha
      by_contra hi
      simp only [μ', ite_eq_right hi, ne_eq, not_true_eq_false] at ha
    · intro a _
      by_cases hi : Function.Injective (y a)
      · simpa only [μ', ite_eq_left hi] using hpoint a
      · simp only [μ', ite_eq_right hi]
        exact mul_nonneg (hg _) (Finset.prod_nonneg
          (fun i _ => primeSubsetPrior_nonneg P (Q i) (y a i)))
  have hd := movingOneGiant_pivot_diagonal_le X (fun a i => (y a i : ℕ))
    greg ggiant favorable D v (fun a => (μ a : ℂ) * W a)
    (fun a ha i j hij => hinj a ha (Subtype.ext hij)) hv hvg hvr hsep
  have ht := finite_grouped_weighted_energy_le
    (fun a => (X a, (∏ i, (y a i : ℕ)), v a)) μ' Wnew
    (fun k => primeProductTransform greg (D * k.1) k.2.1 k.2.2) θ hμ' hmass
  have hgroup' (k : ℕ × ℕ × ℤ) :
      groupedCoefficient (fun a => (X a, (∏ i, (y a i : ℕ)), v a))
        (fun a => (μ a : ℂ) * W a) k =
      groupedCoefficient (fun a => (X a, (∏ i, (y a i : ℕ)), v a))
        (fun a => (μ' a : ℂ) * Wnew a) k := by
    rw [hgroup k]
    simp only [he]
  simp only [hgroup'] at hd
  have hfinal := hd.trans ht
  convert hfinal using 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases hi : Function.Injective (y a)
  · simp only [μ', ite_eq_left hi, θ]
  · have hz : (μ a : ℂ) * Wnew a = 0 := by
      by_contra h
      exact hi (hnewinj a h)
    rcases mul_eq_zero.mp hz with hm | hW
    · have hm' : μ a = 0 := by exact_mod_cast hm
      simp only [μ', ite_eq_right hi, hm', zero_mul]
    · simp only [μ', ite_eq_right hi, hW, zero_mul, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRestoredMultiplier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


def movingRestoredActive (n r m : ℕ) : MovingRegularSlot n (4 + r) m → Bool :=
  Sum.elim (fun _ => false) (fun _ => true) ∘ (movingReverseTemplate n r m).symm

@[simp] theorem movingRestoredActive_compensation (n r m : ℕ)
    (i : TreeLeafIndex n × Fin 4) :
    movingRestoredActive n r m (movingReverseTemplate n r m (.inl i)) = false := by
  simp only [movingRestoredActive, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]

@[simp] theorem movingRestoredActive_surviving (n r m : ℕ)
    (i : MovingRegularSlot n r m) :
    movingRestoredActive n r m (movingReverseTemplate n r m (.inr i)) = true := by
  simp only [movingRestoredActive, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

@[simp] theorem movingRestoredActive_bulk (n r m : ℕ) (i : TreeLeafIndex n × Fin m) :
    movingRestoredActive n r m (movingTemplateBulk n (4 + r) m i) = true := by
  rw [← movingReverseTemplate_bulk, movingRestoredActive_surviving]

theorem movingRestoredActive_inactive_not_bulk (n r m : ℕ)
    (i : MovingRegularSlot n (4 + r) m) (hi : movingRestoredActive n r m i = false) :
    i ∉ Set.range (movingTemplateBulk n (4 + r) m) := by
  rintro ⟨j, rfl⟩
  simp only [movingRestoredActive_bulk, Bool.true_eq_false] at hi


theorem movingRegularTransform_restored_active {A : Type*} (value : A → ℕ)
    (hprime : ∀ a, (value a).Prime) (n r m : ℕ)
    (u : TreeLeafIndex n × Fin 4 → A) (y : MovingRegularSlot n r m → A)
    (g : ∀ q : ℕ, ZMod q → ℂ) (D : ℕ) (s : ℤ) :
    let x := movingRestoreSample n r m u y
    let _ : ∀ i, NeZero ((value ∘ x) i) := fun i => ⟨(hprime (x i)).ne_zero⟩
    let _ : ∀ i, NeZero ((value ∘ y) i) := fun i => ⟨(hprime (y i)).ne_zero⟩
    movingRegularTransform (value ∘ x)
      (fun i z => if movingRestoredActive n r m i then g (value (x i)) z else 1) D s =
      movingRegularTransform (value ∘ y) (fun i => g (value (y i)))
        (D * ∏ i, value (u i)) s := by
  dsimp only
  let x := movingRestoreSample n r m u y
  let p := value ∘ x
  let _ : ∀ i, NeZero (p i) := fun i => ⟨(hprime (x i)).ne_zero⟩
  let _ : ∀ i, Fact (value (u i)).Prime := fun _ => ⟨hprime _⟩
  let _ : ∀ i, Fact (value (y i)).Prime := fun _ => ⟨hprime _⟩
  have he := movingRegularTransform_equiv (movingReverseTemplate n r m) p
    (fun i z => if movingRestoredActive n r m i then g (p i) z else 1) D s
  dsimp only at he
  apply he.symm.trans
  have hp : (fun i => p (movingReverseTemplate n r m i)) =
      Sum.elim (value ∘ u) (value ∘ y) := by
    funext i
    simp only [p, x, Function.comp_apply, movingRestoreSample, Equiv.symm_apply_apply]
    cases i <;> rfl

  unfold movingRegularTransform
  rw [Fintype.prod_sum_type]
  have hu : (∏ i : TreeLeafIndex n × Fin 4,
      (if movingRestoredActive n r m (movingReverseTemplate n r m (.inl i)) then
        g (p (movingReverseTemplate n r m (.inl i)))
          ((s : ZMod (p (movingReverseTemplate n r m (.inl i)))) *
            ((D * tupleCofactor (fun j => p (movingReverseTemplate n r m j)) (.inl i) : ℕ) :
              ZMod (p (movingReverseTemplate n r m (.inl i))))⁻¹)
      else 1)) = 1 := by simp only [movingRestoredActive_compensation, Bool.false_eq_true,
        ite_false, Finset.prod_const_one]
  rw [hu, one_mul]
  apply Finset.prod_congr rfl
  intro i _
  simp only [movingRestoredActive_surviving, ite_true]
  have hc : tupleCofactor (fun j => p (movingReverseTemplate n r m j)) (.inr i) =
      (∏ j, value (u j)) * tupleCofactor (value ∘ y) i := by
    rw [hp, tupleCofactor_sum_right (value ∘ u) (value ∘ y) i (hprime (y i)).ne_zero]
    rfl
  rw [hc]
  let T (a : A) (M : ℕ) : ℂ :=
    g (value a) ((s : ZMod (value a)) * (M : ZMod (value a))⁻¹)
  change T (Sum.elim u y ((movingReverseTemplate n r m).symm
      (movingReverseTemplate n r m (.inr i))))
      (D * ((∏ j, value (u j)) * tupleCofactor (value ∘ y) i)) =
    T (y i) ((D * ∏ j, value (u j)) * tupleCofactor (value ∘ y) i)
  rw [Equiv.symm_apply_apply]
  congr 1
  ac_rfl


theorem naturalRegularMultiplier_restored_active {A : Type*} (value : A → ℕ)
    (hprime : ∀ a, (value a).Prime) (n r m : ℕ)
    (u : TreeLeafIndex n × Fin 4 → A) (y : MovingRegularSlot n r m → A)
    (g : ∀ q : ℕ, ZMod q → ℂ) (D XL XR : ℕ) (s : ℤ) :
    let x := movingRestoreSample n r m u y
    let _ : ∀ i, Fact ((value ∘ x) i).Prime := fun i => ⟨hprime (x i)⟩
    let _ : ∀ i, Fact ((value ∘ y) i).Prime := fun i => ⟨hprime (y i)⟩
    naturalRegularMultiplier (value ∘ x) (movingRestoredActive n r m) s
      (fun i => ((D * tupleCofactor (value ∘ x) i : ℕ) : ZMod ((value ∘ x) i)))
      (fun i => g (value (x i))) XL XR =
    ‖movingRegularTransform (value ∘ y) (fun i => g (value (y i)))
      (D * XL * XR * ∏ i, value (u i)) s‖ ^ 2 := by
  dsimp only
  let _ : ∀ i, Fact ((value ∘ movingRestoreSample n r m u y) i).Prime :=
    fun i => ⟨hprime _⟩
  let _ : ∀ i, Fact ((value ∘ y) i).Prime := fun i => ⟨hprime _⟩
  rw [naturalRegularMultiplier_eq_transform_norm]
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2)
    (movingRegularTransform_restored_active value hprime n r m u y g (D * XL * XR) s)

theorem naturalRegularMultiplier_restored_primeProduct {A : Type*} (value : A → ℕ)
    (hprime : ∀ a, (value a).Prime) (n r m : ℕ)
    (u : TreeLeafIndex n × Fin 4 → A) (y : MovingRegularSlot n r m → A)
    (hy : Function.Injective (value ∘ y))
    (g : ∀ q : ℕ, ZMod q → ℂ) (D XL XR : ℕ) (s : ℤ) :
    let x := movingRestoreSample n r m u y
    let _ : ∀ i, Fact ((value ∘ x) i).Prime := fun i => ⟨hprime (x i)⟩
    naturalRegularMultiplier (value ∘ x) (movingRestoredActive n r m) s
      (fun i => ((D * tupleCofactor (value ∘ x) i : ℕ) : ZMod ((value ∘ x) i)))
      (fun i => g (value (x i))) XL XR =
    ‖primeProductTransform g (D * XL * XR * ∏ i, value (u i)) (∏ i, value (y i)) s‖ ^ 2 := by
  dsimp only
  let _ : ∀ i, Fact ((value ∘ movingRestoreSample n r m u y) i).Prime :=
    fun i => ⟨hprime _⟩
  let _ : ∀ i, Fact ((value ∘ y) i).Prime := fun i => ⟨hprime _⟩
  rw [naturalRegularMultiplier_restored_active value hprime]
  simpa only [Function.comp_def] using congrArg (fun z : ℂ => ‖z‖ ^ 2)
    (movingRegularTransform_eq_primeProduct (value ∘ y) hy g
      (D * XL * XR * ∏ i, value (u i)) s)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateEnumeration.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingTemplateSlotList_nodup (n r m : ℕ) :
    (movingTemplateSlotList n r m).Nodup := by
  unfold movingTemplateSlotList movingTemplateSmall
  apply List.nodup_append.mpr
  refine ⟨bulkSlotLeaves_nodup n r _ ?_,
    bulkSlotLeaves_nodup n m _ (movingTemplateBulk n r m).injective, ?_⟩
  · intro i j h
    exact Prod.ext (congrArg (fun z : MovingRegularSlot n r m => z.1) h)
      (Sum.inl.inj (congrArg (fun z : MovingRegularSlot n r m => z.2) h))
  · intro a ha b hb hab
    obtain ⟨i, rfl⟩ := (mem_flatten_bulkSlotLeaves n r _ a).mp ha
    obtain ⟨j, rfl⟩ := (mem_flatten_bulkSlotLeaves n m _ b).mp hb
    have hh : (Sum.inl i.2 : Fin r ⊕ Fin m) = Sum.inr j.2 :=
      congrArg (fun z : MovingRegularSlot n r m => z.2) hab
    cases hh

noncomputable def movingTemplateListEquiv (n r m : ℕ) :
    Fin (movingTemplateSlotList n r m).length ≃ MovingRegularSlot n r m :=
  List.Nodup.getEquivOfForallMemList (movingTemplateSlotList n r m)
    (movingTemplateSlotList_nodup n r m) (mem_movingTemplateSlotList n r m)

@[simp] theorem movingTemplateListEquiv_apply (n r m : ℕ)
    (i : Fin (movingTemplateSlotList n r m).length) :
    movingTemplateListEquiv n r m i = (movingTemplateSlotList n r m).get i := rfl

theorem movingTemplate_multiplier_list {A : Type*} (value : A → ℕ)
    (hprime : ∀ a, (value a).Prime) (n r m : ℕ)
    (x : MovingRegularSlot n r m → A) (active : MovingRegularSlot n r m → Bool)
    (g : ∀ q : ℕ, ZMod q → ℂ) (D XL XR : ℕ) (s : ℤ) :
    let L := movingTemplateSlotList n r m
    let p := fun i : Fin L.length => value (x (L.get i))
    let _ : ∀ i, Fact (p i).Prime := fun _ => ⟨hprime _⟩
    let _ : ∀ i, Fact ((value ∘ x) i).Prime := fun _ => ⟨hprime _⟩
    naturalRegularMultiplier p (fun i => active (L.get i)) s
      (fun i => ((D * tupleCofactor p i : ℕ) : ZMod (p i)))
      (fun i => g (p i)) XL XR =
    naturalRegularMultiplier (value ∘ x) active s
      (fun i => ((D * tupleCofactor (value ∘ x) i : ℕ) : ZMod ((value ∘ x) i)))
      (fun i => g (value (x i))) XL XR := by
  dsimp only
  let _ : ∀ i, Fact ((value ∘ x) i).Prime := fun _ => ⟨hprime _⟩
  let _ : ∀ i : Fin (movingTemplateSlotList n r m).length,
      Fact (value (x ((movingTemplateSlotList n r m).get i))).Prime := fun _ => ⟨hprime _⟩
  rw [naturalRegularMultiplier_eq_transform_norm, naturalRegularMultiplier_eq_transform_norm]
  have he := movingRegularTransform_equiv (movingTemplateListEquiv n r m) (value ∘ x)
    (fun i z => if active i then g (value (x i)) z else 1) (D * XL * XR) s
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternTemplateEnumeration.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingPatternTemplateSlots_eq {C : Type*} {N : ℕ} (n r m : ℕ)
    (e : Fin (N + 1) ≃ MovingRegularSlot n r m ⊕ C) :
    movingPatternRegularSlots e n m (movingTemplateSmall n r m) (movingTemplateBulk n r m) =
      (movingTemplateSlotList n r m).map (fun b => e.symm (.inl b)) := by
  exact movingPatternRegularSlots_eq_map e _ _

noncomputable def movingPatternTemplateEquiv {C : Type*} {N : ℕ} (n r m : ℕ)
    (e : Fin (N + 1) ≃ MovingRegularSlot n r m ⊕ C) :
    Fin (movingPatternRegularSlots e n m (movingTemplateSmall n r m)
      (movingTemplateBulk n r m)).length ≃ MovingRegularSlot n r m :=
  (finCongr (by rw [movingPatternTemplateSlots_eq, List.length_map])).trans
    (movingTemplateListEquiv n r m)

theorem movingPatternTemplateEquiv_label {C : Type*} {N : ℕ} (n r m : ℕ)
    (e : Fin (N + 1) ≃ MovingRegularSlot n r m ⊕ C)
    (i : Fin (movingPatternRegularSlots e n m (movingTemplateSmall n r m)
      (movingTemplateBulk n r m)).length) :
    (movingPatternRegularSlots e n m (movingTemplateSmall n r m)
      (movingTemplateBulk n r m)).get i = e.symm (.inl (movingPatternTemplateEquiv n r m e i)) := by
  simp only [movingPatternTemplateEquiv, Equiv.trans_apply, movingTemplateListEquiv_apply,
    List.get_eq_getElem, movingPatternTemplateSlots_eq, List.getElem_map, finCongr_apply,
    Fin.val_cast]


theorem movingPatternTemplate_inactive_not_bulk {C : Type*} {N : ℕ} (n r m : ℕ)
    (e : Fin (N + 1) ≃ MovingRegularSlot n r m ⊕ C)
    (active : MovingRegularSlot n r m → Bool)
    (hactive : ∀ j, active (movingTemplateBulk n r m j) = true)
    (i : Fin (movingPatternRegularSlots e n m (movingTemplateSmall n r m)
      (movingTemplateBulk n r m)).length)
    (hi : active (movingPatternTemplateEquiv n r m e i) = false) :
    (movingPatternRegularSlots e n m (movingTemplateSmall n r m)
      (movingTemplateBulk n r m)).get i ∉
      Set.range (movingPatternBulkEmbedding e (movingTemplateBulk n r m)) := by
  rintro ⟨j, hj⟩
  rw [movingPatternTemplateEquiv_label] at hj
  have he : movingTemplateBulk n r m j = movingPatternTemplateEquiv n r m e i := by
    apply Sum.inl.inj
    apply e.symm.injective
    exact hj
  rw [← he, hactive j] at hi
  cases hi

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRestoredEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingReverseTemplate_average_real {A : Type*} [Fintype A] (n r m : ℕ)
    (ν : MovingRegularSlot n (4 + r) m → A → ℝ)
    (F : (MovingRegularSlot n (4 + r) m → A) → ℝ) :
    (∑ x, (∏ i, ν i (x i)) * F x) =
      ∑ u : TreeLeafIndex n × Fin 4 → A,
        (∏ i, ν (movingReverseTemplate n r m (.inl i)) (u i)) *
        ∑ y : MovingRegularSlot n r m → A,
          (∏ i, ν (movingReverseTemplate n r m (.inr i)) (y i)) *
          F (movingRestoreSample n r m u y) := by
  have h := movingReverseTemplate_average n r m ν (fun x => (F x : ℂ))
  exact_mod_cast h

theorem movingTemplateRestoredPrior_average_real {A : Type} [Fintype A] (n r m : ℕ)
    (μ : A → ℝ) (ν : MovingRegularSlot n r m → A → ℝ)
    (F : (MovingRegularSlot n (4 + r) m → A) → ℝ) :
    (∑ x, (∏ i, movingTemplateRestoredPrior n r m μ ν i (x i)) * F x) =
      ∑ u : TreeLeafIndex n × Fin 4 → A, (∏ i, μ (u i)) *
        ∑ y : MovingRegularSlot n r m → A, (∏ i, ν i (y i)) *
          F (movingRestoreSample n r m u y) := by
  simpa only [movingTemplateRestoredPrior, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr] using
    movingReverseTemplate_average_real n r m (movingTemplateRestoredPrior n r m μ ν) F


theorem movingTemplateCoefficient_restored_multiplier {A : Type} [Fintype A]
    (value : A → ℕ) (hprime : ∀ a, (value a).Prime)
    (outside : List ℕ) (μ : ℕ → A → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (F : MovingSlotState A → ℤ → ℂ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n r m : ℕ) (s : ℤ) (u : TreeLeafIndex n × Fin 4 → A)
    (y : MovingRegularSlot n r m → A) (XL XR : ℕ) (g : ∀ q : ℕ, ZMod q → ℂ) :
    let x := movingRestoreSample n r m u y
    let _ : ∀ i, Fact ((value ∘ x) i).Prime := fun i => ⟨hprime (x i)⟩
    let C := movingTemplateCoefficient value outside μ childBound pivotBound V F φ G
      n (4 + r) m s x XL XR
    ‖C‖ ^ 2 * naturalRegularMultiplier (value ∘ x) (movingRestoredActive n r m) s
      (fun i => ((outside.prod * tupleCofactor (value ∘ x) i : ℕ) : ZMod ((value ∘ x) i)))
      (fun i => g (value (x i))) XL XR =
      ‖C * primeProductTransform g (outside.prod * XL * XR * ∏ i, value (u i))
        (∏ i, value (y i)) s‖ ^ 2 := by
  intro x inst C
  by_cases hC : C = 0
  · simp only [hC, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
  have hi := movingTemplateCoefficient_nonzero_injective value outside μ childBound
    pivotBound V F φ G n (4 + r) m s x XL XR (fun i => hprime (x i)) hC
  have hx (i : MovingRegularSlot n r m) :
      x (movingReverseTemplate n r m (.inr i)) = y i := by
    simp only [x, movingRestoreSample, Function.comp_apply, Equiv.symm_apply_apply,
      Sum.elim_inr]
  have hy : Function.Injective (value ∘ y) := by
    intro i j hij
    apply Sum.inr.inj
    apply (movingReverseTemplate n r m).injective
    apply hi
    simpa only [Function.comp_apply, hx] using hij
  have he := naturalRegularMultiplier_restored_primeProduct value hprime n r m u y hy
    g outside.prod XL XR s
  change naturalRegularMultiplier (value ∘ x) (movingRestoredActive n r m) s _ _ XL XR = _ at he
  rw [he, norm_mul, mul_pow]

end Ostmann

end OAI

end
