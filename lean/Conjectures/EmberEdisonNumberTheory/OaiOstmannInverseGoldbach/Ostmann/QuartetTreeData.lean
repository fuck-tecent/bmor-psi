import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PairedFrequencyProjection
import Mathlib.Logic.Equiv.Prod
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SampleEqualityPatterns
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PairPopulationFibers

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetSymmetry.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

noncomputable def quartetFourierEnergy {p : ℕ} [Fact p.Prime]
    (P Q : MulChar (ZMod p) ℂ → ZMod p → ℂ)
    (left right : Bool) (ν : MulChar (ZMod p) ℂ) : ℝ :=
  ∑ χ : MulChar (ZMod p) ℂ, ∑ ψ : MulChar (ZMod p) ℂ, ∑ a : ZMod p,
    ‖additiveFourier (fun x => P χ x * quartetLeftTwist left right ν χ ψ x) a‖ ^ 2 *
    ‖additiveFourier (fun x => Q ψ x * quartetRightTwist left right ν χ ψ x) (-a)‖ ^ 2

theorem quartetFourierEnergy_swap {p : ℕ} [Fact p.Prime]
    (P Q : MulChar (ZMod p) ℂ → ZMod p → ℂ)
    (left right : Bool) (ν : MulChar (ZMod p) ℂ) :
    quartetFourierEnergy P Q left right ν = quartetFourierEnergy Q P right left ν⁻¹ := by
  have hL (χ ψ : MulChar (ZMod p) ℂ) :
      quartetLeftTwist left right ν χ ψ = quartetRightTwist right left ν⁻¹ ψ χ := by
    cases left <;> cases right <;>
      simp [quartetLeftTwist, quartetRightTwist, mul_comm, mul_left_comm, mul_assoc]
  have hR (χ ψ : MulChar (ZMod p) ℂ) :
      quartetRightTwist left right ν χ ψ = quartetLeftTwist right left ν⁻¹ ψ χ := by
    cases left <;> cases right <;>
      simp [quartetLeftTwist, quartetRightTwist, mul_comm, mul_assoc]
  unfold quartetFourierEnergy
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ψ _
  apply Finset.sum_congr rfl
  intro χ _
  simp_rw [hL, hR]
  calc
    _ = ∑ a : ZMod p,
        ‖additiveFourier (fun x => Q ψ x * quartetLeftTwist right left ν⁻¹ ψ χ x) (-a)‖ ^ 2 *
        ‖additiveFourier (fun x => P χ x * quartetRightTwist right left ν⁻¹ ψ χ x) a‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      exact mul_comm _ _
    _ = _ := by
      simpa only [Equiv.neg_apply, neg_neg] using
        (Equiv.neg (ZMod p)).bijective.sum_comp (fun a =>
          ‖additiveFourier (fun x => Q ψ x * quartetLeftTwist right left ν⁻¹ ψ χ x) a‖ ^ 2 *
          ‖additiveFourier (fun x => P χ x * quartetRightTwist right left ν⁻¹ ψ χ x) (-a)‖ ^ 2)

theorem right_friendly_fourier_sum_le {p : ℕ} [Fact p.Prime]
    (P Q : MulChar (ZMod p) ℂ → ZMod p → ℂ)
    (δ S : ℝ) (hδ : 0 ≤ δ)
    (hQ : ∀ (η : MulChar (ZMod p) ℂ) (a : ZMod p),
      (∑ ψ : MulChar (ZMod p) ℂ,
        ‖additiveFourier (fun x => Q ψ x * ψ x * η x) a‖ ^ 2) ≤ δ)
    (hP : (∑ χ : MulChar (ZMod p) ℂ, ∑ a : ZMod p,
      ‖additiveFourier (P χ) a‖ ^ 2) ≤ S)
    (left : Bool) (ν : MulChar (ZMod p) ℂ) :
    quartetFourierEnergy P Q left true ν ≤ δ * S := by
  rw [quartetFourierEnergy_swap]
  exact left_friendly_fourier_sum_le Q P δ S hδ hQ hP left ν⁻¹

theorem quartetParameterValue_right_friendly_bound {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (hh : h 0 = 0)
    (henergy : (∑ x : ZMod p, ‖h x‖ ^ 2) ≤ (p : ℝ))
    (ε : ℝ) (hmixed : MixedFourierBound h ε) (S : ℝ)
    (hS : (∑ χ : MulChar (ZMod p) ℂ, ∑ a : ZMod p,
      ‖additiveFourier (pairAutocorrelation g χ) a‖ ^ 2) ≤ S)
    (left : Bool) (ν : MulChar (ZMod p) ℂ) :
    (p : ℝ)⁻¹ * (∑ y : ZMod p,
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * (∑ z : (ZMod p)ˣ,
        (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
          ∑ t : (ZMod p)ˣ, ‖quartetParameterValue g h left true ν y z t‖ ^ 2)) ≤
      (((p : ℝ) / ((p : ℝ) - 1)) * (ε ^ 4 + Real.sqrt (3 / (p : ℝ)))) * S := by
  rw [quartetParameterValue_parseval]
  apply right_friendly_fourier_sum_le _ _ _ _ _ _ hS left ν
  · have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    positivity
  · intro η a
    exact uniform_mellin_bound_of_fourier_bound h hh henergy ε hmixed η a

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/TreeLeafIndex.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

def TreeLeafIndex : ℕ → Type
  | 0 => Unit
  | n + 1 => TreeLeafIndex n ⊕ TreeLeafIndex n

instance treeLeafIndexFintype (n : ℕ) : Fintype (TreeLeafIndex n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact @instFintypeSum _ _ ih ih

instance treeLeafIndexDecidableEq (n : ℕ) : DecidableEq (TreeLeafIndex n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n ih => exact @instDecidableEqSum _ _ ih ih

instance treeLeafIndexNonempty (n : ℕ) : Nonempty (TreeLeafIndex n) := by
  induction n with
  | zero => exact ⟨()⟩
  | succ n ih => exact ⟨Sum.inl (Classical.choice ih)⟩

def treeLeafTupleEquiv (A : Type*) : (n : ℕ) →
    TreeLeafTuple A n ≃ (TreeLeafIndex n → A)
  | 0 =>
    { toFun := fun a _ => a
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => by funext u; cases u; rfl }
  | n + 1 => (Equiv.prodCongr (treeLeafTupleEquiv A n) (treeLeafTupleEquiv A n)).trans
      (Equiv.sumArrowEquivProdArrow (TreeLeafIndex n) (TreeLeafIndex n) A).symm

theorem card_treeLeafIndex (n : ℕ) : Fintype.card (TreeLeafIndex n) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (TreeLeafIndex n ⊕ TreeLeafIndex n) = _
    rw [Fintype.card_sum, ih, pow_succ]
    omega

def bottomQuartet : (n : ℕ) → TreeLeafIndex (n + 2) → TreeLeafIndex n
  | 0, _ => ()
  | n + 1, .inl i => .inl (bottomQuartet n i)
  | n + 1, .inr i => .inr (bottomQuartet n i)

noncomputable def indexedRationalAmplitude {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) {n : ℕ} {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ n C) (XL XR : (ZMod p)ˣ)
    (c : TreeLeafTuple Bool n) (m : TreeLeafIndex n → (ZMod p)ˣ) : ℂ :=
  rationalTreeAmplitude g D T XL XR c ((treeLeafTupleEquiv (ZMod p)ˣ n).symm m)

theorem indexedRationalAmplitude_l2_bound {p : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (D : (ZMod p)ˣ) {n : ℕ} {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ n C) (XL XR : (ZMod p)ˣ)
    (c : TreeLeafTuple Bool n) :
    (∑ m : TreeLeafIndex n → (ZMod p)ˣ, ‖indexedRationalAmplitude g D T XL XR c m‖ ^ 2) /
      (Fintype.card (TreeLeafIndex n → (ZMod p)ˣ) : ℝ) ≤ (3 : ℝ) ^ (2 ^ n) := by
  have hsum := (treeLeafTupleEquiv (ZMod p)ˣ n).symm.sum_comp
    (fun m => ‖rationalTreeAmplitude g D T XL XR c m‖ ^ 2)
  have hcard := Fintype.card_congr (treeLeafTupleEquiv (ZMod p)ˣ n)
  change (∑ m : TreeLeafIndex n → (ZMod p)ˣ,
    ‖rationalTreeAmplitude g D T XL XR c ((treeLeafTupleEquiv (ZMod p)ˣ n).symm m)‖ ^ 2) /
    (Fintype.card (TreeLeafIndex n → (ZMod p)ˣ) : ℝ) ≤ _
  rw [hsum, ← hcard]
  exact rationalTreeAmplitude_l2_bound hp g hg henergy D T XL XR c

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/TreeArrangementFraction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def BadTreeArrangement {n m : ℕ} (e : Equiv.Perm (TreeLeafIndex n × Fin m)) : Prop :=
  3 * Fintype.card (TreeLeafIndex n) <
    4 * Fintype.card (arrangementGraph m e).ConnectedComponent

theorem badTreeArrangement_fraction_bound (n m : ℕ) (hm : 1 ≤ m) :
    (Fintype.card {e : Equiv.Perm (TreeLeafIndex n × Fin m) // BadTreeArrangement e} : ℝ) /
        (Fintype.card (Equiv.Perm (TreeLeafIndex n × Fin m)) : ℝ) ≤
      ((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) *
        Real.exp ((2 ^ n : ℝ) * m * (-(3 / 4 : ℝ) * Real.log (2 ^ n : ℕ) + 5 / 4)) := by
  let f : TreeLeafIndex n ≃ Fin (2 ^ n) :=
    (Fintype.equivFin _).trans (finCongr (card_treeLeafIndex n))
  let E := (f.prodCongr (Equiv.refl (Fin m))).permCongr
  have hbad (e : Equiv.Perm (TreeLeafIndex n × Fin m)) :
      BadTreeArrangement e ↔ BadBulkArrangement (E e) := by
    change _ ↔ 3 * 2 ^ n < 4 * Fintype.card (arrangementGraph m (reindexArrangement f e)).ConnectedComponent
    rw [arrangement_component_count_reindex]
    simp only [BadTreeArrangement, card_treeLeafIndex]
  have he := E.subtypeEquiv hbad
  rw [Fintype.card_congr he, Fintype.card_congr E, card_bulkPerm]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    badBulkArrangement_fraction_bound (r := 2 ^ n) (pow_pos (by decide : 0 < (2 : ℕ)) n) hm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/TreeProfile.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

def treeWeightsNonneg {p : ℕ} : (n : ℕ) → TreeLeafTuple (ZMod p → ℝ) n → Prop
  | 0, w => ∀ x, 0 ≤ w x
  | n + 1, w => treeWeightsNonneg n w.1 ∧ treeWeightsNonneg n w.2

noncomputable def treeProfileMean {p : ℕ} [Fact p.Prime] :
    (n : ℕ) → TreeLeafTuple (ZMod p → ℝ) n → ℝ
  | 0, w => (∑ x : (ZMod p)ˣ, w x) / (Fintype.card (ZMod p)ˣ : ℝ)
  | n + 1, w => treeProfileMean n w.1 * treeProfileMean n w.2

noncomputable def treeProfileMajorant {p : ℕ} [Fact p.Prime] :
    (n : ℕ) → TreeLeafTuple (ZMod p → ℝ) n → ZMod p → ℝ
  | 0, w, d => if d = 0 then 0 else w d
  | n + 1, w, d => if d = 0 then 0 else
      (2 / (Fintype.card (ZMod p)ˣ : ℝ)) *
        differenceMoment (treeProfileMajorant n w.1) (treeProfileMajorant n w.2) d

theorem treeProfileMajorant_zero {p : ℕ} [Fact p.Prime]
    (n : ℕ) (w : TreeLeafTuple (ZMod p → ℝ) n) : treeProfileMajorant n w 0 = 0 := by
  cases n <;> simp [treeProfileMajorant]

theorem treeProfileMajorant_nonneg {p : ℕ} [Fact p.Prime]
    (n : ℕ) (w : TreeLeafTuple (ZMod p → ℝ) n) (hw : treeWeightsNonneg n w)
    (d : ZMod p) : 0 ≤ treeProfileMajorant n w d := by
  induction n generalizing d with
  | zero =>
    simp only [treeProfileMajorant]
    split_ifs
    · exact le_rfl
    · exact hw d
  | succ n ih =>
    simp only [treeProfileMajorant]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity)
        (differenceMoment_nonneg _ _ (ih w.1 hw.1) (ih w.2 hw.2) d)

theorem treeProfileMean_nonneg {p : ℕ} [Fact p.Prime]
    (n : ℕ) (w : TreeLeafTuple (ZMod p → ℝ) n) (hw : treeWeightsNonneg n w) :
    0 ≤ treeProfileMean n w := by
  induction n with
  | zero => exact div_nonneg (Finset.sum_nonneg fun x _ => hw x) (Nat.cast_nonneg _)
  | succ n ih => exact mul_nonneg (ih w.1 hw.1) (ih w.2 hw.2)

theorem treeProfileMajorant_mean_le {p : ℕ} [Fact p.Prime]
    (n : ℕ) (w : TreeLeafTuple (ZMod p → ℝ) n) (hw : treeWeightsNonneg n w) :
    (∑ d : (ZMod p)ˣ, treeProfileMajorant n w d) /
      (Fintype.card (ZMod p)ˣ : ℝ) ≤
        (2 : ℝ) ^ (2 ^ n - 1) * treeProfileMean n w := by
  induction n with
  | zero => simp [treeProfileMajorant, treeProfileMean, Units.ne_zero]
  | succ n ih =>
    have hU : 0 < (Fintype.card (ZMod p)ˣ : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hL := ih w.1 hw.1
    have hR := ih w.2 hw.2
    have hzL := sum_units_eq_sum_of_zero _ (treeProfileMajorant_zero n w.1)
    have hzR := sum_units_eq_sum_of_zero _ (treeProfileMajorant_zero n w.2)
    have hnL : 0 ≤ (∑ d : (ZMod p)ˣ, treeProfileMajorant n w.1 d) /
        (Fintype.card (ZMod p)ˣ : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun d _ => treeProfileMajorant_nonneg n w.1 hw.1 d) hU.le
    have hnR : 0 ≤ (2 : ℝ) ^ (2 ^ n - 1) * treeProfileMean n w.2 :=
      mul_nonneg (by positivity) (treeProfileMean_nonneg n w.2 hw.2)
    calc
      _ = (2 / (Fintype.card (ZMod p)ˣ : ℝ)) *
          (∑ d : (ZMod p)ˣ,
            differenceMoment (treeProfileMajorant n w.1) (treeProfileMajorant n w.2) d) /
              (Fintype.card (ZMod p)ˣ : ℝ) := by
        simp only [treeProfileMajorant, Units.ne_zero, ite_false, ← Finset.mul_sum]
      _ ≤ (2 / (Fintype.card (ZMod p)ˣ : ℝ)) *
          ((∑ x : ZMod p, treeProfileMajorant n w.1 x) *
            ∑ x : ZMod p, treeProfileMajorant n w.2 x) /
              (Fintype.card (ZMod p)ˣ : ℝ) := by
        apply div_le_div_of_nonneg_right _ hU.le
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_units_differenceMoment_le _ _
          (treeProfileMajorant_nonneg n w.1 hw.1) (treeProfileMajorant_nonneg n w.2 hw.2)
      _ = 2 * (((∑ d : (ZMod p)ˣ, treeProfileMajorant n w.1 d) /
          (Fintype.card (ZMod p)ˣ : ℝ)) *
          ((∑ d : (ZMod p)ˣ, treeProfileMajorant n w.2 d) /
          (Fintype.card (ZMod p)ˣ : ℝ))) := by rw [← hzL, ← hzR]; ring
      _ ≤ 2 * (((2 : ℝ) ^ (2 ^ n - 1) * treeProfileMean n w.1) *
          ((2 : ℝ) ^ (2 ^ n - 1) * treeProfileMean n w.2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hL hR
          (div_nonneg (Finset.sum_nonneg fun d _ =>
            treeProfileMajorant_nonneg n w.2 hw.2 d) hU.le)
          (mul_nonneg (by positivity) (treeProfileMean_nonneg n w.1 hw.1))) (by norm_num)
      _ = _ := by
        have hn : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
        have he : 2 ^ (n + 1) - 1 = (2 ^ n - 1) + (2 ^ n - 1) + 1 := by
          rw [pow_succ]; omega
        rw [he, pow_add, pow_add]
        simp only [treeProfileMean, pow_one]
        ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetTreeData.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem RationalTreeData.exists_pair {U : Type*} [CommGroup U] {C : U}
    (T : RationalTreeData U 1 C) :
    ∃ s C₁ C₂ u s₁ s₂ : U, ∃ h : C₁ * C₂ = C,
      h ▸ RationalTreeData.node s C₁ C₂ u
        (.leaf s₁ (u * C₁)) (.leaf s₂ (u * C₂)) = T := by
  cases T with
  | node s C₁ C₂ u left right =>
    cases left with
    | leaf s₁ _ =>
      cases right with
      | leaf s₂ _ => exact ⟨s, C₁, C₂, u, s₁, s₂, rfl, rfl⟩

theorem RationalTreeData.exists_quartet {U : Type*} [CommGroup U] {C : U}
    (T : RationalTreeData U 2 C) :
    ∃ Q : RationalQuartetData U, ∃ h : Q.CL * Q.CR = C, h ▸ Q.tree = T := by
  cases T with
  | node s CL CR u left right =>
    obtain ⟨sL, C₁, C₂, uL, s₁, s₂, hL, eL⟩ := left.exists_pair
    obtain ⟨sR, C₃, C₄, uR, s₃, s₄, hR, eR⟩ := right.exists_pair
    rw [← eL, ← eR]
    exact ⟨⟨s, sL, sR, u, CL, CR, s₁, s₂, s₃, s₄, uL, uR,
      C₁, C₂, C₃, C₄, hL, hR⟩, rfl, rfl⟩

end Ostmann

end OAI

end
