import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PermutedAdditiveCancellation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetTreeData

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/CrossPairMajorant.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

theorem quartetParameterMoment_mean_le_fourier {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (left right : Bool) (ν : MulChar (ZMod p) ℂ) :
    (∑ y : (ZMod p)ˣ, quartetParameterMoment g h left right ν y) /
      (Fintype.card (ZMod p)ˣ : ℝ) ≤
        ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) *
          quartetFourierEnergy (pairAutocorrelation g) (pairAutocorrelation h) left right ν := by
  have hparse : (p : ℝ)⁻¹ *
      (∑ y : ZMod p, quartetParameterMoment g h left right ν y) =
        quartetFourierEnergy (pairAutocorrelation g) (pairAutocorrelation h) left right ν :=
    quartetParameterValue_parseval g h left right ν
  have hsum : (∑ y : (ZMod p)ˣ, quartetParameterMoment g h left right ν y) ≤
      ∑ y : ZMod p, quartetParameterMoment g h left right ν y := by
    apply Finset.sum_le_sum_of_injOn (fun y : (ZMod p)ˣ => (y : ZMod p))
      Units.val_injective.injOn (Finset.subset_univ _)
    · intro _ _
      exact le_rfl
    · intro y _ _
      exact quartetParameterMoment_nonneg g h left right ν y
  apply (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)).trans_eq
  rw [← hparse]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp

noncomputable def crossPairMajorant {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (left right : Bool) (ρ : MulChar (ZMod p) ℂ) (y : ZMod p) : ℝ :=
  squareCharacterMass (fun ν => quartetParameterMoment g h left right ν y) ρ

theorem crossPairMajorant_nonneg {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (left right : Bool) (ρ : MulChar (ZMod p) ℂ) (y : ZMod p) :
    0 ≤ crossPairMajorant g h left right ρ y :=
  squareCharacterMass_nonneg _ (fun ν => quartetParameterMoment_nonneg g h left right ν y) ρ

theorem crossPairMajorant_mean_eq {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (left right : Bool) (ρ : MulChar (ZMod p) ℂ) :
    (∑ y : (ZMod p)ˣ, crossPairMajorant g h left right ρ y) /
      (Fintype.card (ZMod p)ˣ : ℝ) =
        squareCharacterMass (fun ν =>
          (∑ y : (ZMod p)ˣ, quartetParameterMoment g h left right ν y) /
            (Fintype.card (ZMod p)ˣ : ℝ)) ρ := by
  unfold crossPairMajorant squareCharacterMass
  rw [Finset.sum_comm, Finset.sum_div]

theorem crossPairMajorant_mean_le {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (left right : Bool) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsmall : ∀ ν : MulChar (ZMod p) ℂ,
      quartetFourierEnergy (pairAutocorrelation g) (pairAutocorrelation h) left right ν ≤ δ)
    (ρ : MulChar (ZMod p) ℂ) :
    (∑ y : (ZMod p)ˣ, crossPairMajorant g h left right ρ y) /
      (Fintype.card (ZMod p)ˣ : ℝ) ≤
        2 * (((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) * δ) := by
  rw [crossPairMajorant_mean_eq]
  apply squareCharacterMass_le_twice _ _ (by positivity)
  intro ν
  exact (quartetParameterMoment_mean_le_fourier g h left right ν).trans
    (mul_le_mul_of_nonneg_left (hsmall ν) (by positivity))

theorem crossPairMajorant_total_mean_le {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (hg : g 0 = 0) (hh : h 0 = 0)
    (heg : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (heh : (∑ x : ZMod p, ‖h x‖ ^ 2) ≤ (p : ℝ)) (left right : Bool) :
    (∑ ρ : MulChar (ZMod p) ℂ, (∑ y : (ZMod p)ˣ,
      crossPairMajorant g h left right ρ y) / (Fintype.card (ZMod p)ˣ : ℝ)) ≤
        ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 := by
  simp_rw [crossPairMajorant_mean_eq]
  rw [sum_squareCharacterMass]
  exact quartetParameterMoment_total_mean_le g h hg hh heg heh left right

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/RationalTreeProfile.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def rationalProfileMoment {p : ℕ} [Fact p.Prime] (D : (ZMod p)ˣ) :
    {n : ℕ} → {C : (ZMod p)ˣ} → RationalTreeData (ZMod p)ˣ n C →
      TreeLeafTuple (ZMod p → ℝ) n → (ZMod p)ˣ → (ZMod p)ˣ → (ZMod p)ˣ → ℝ
  | _, _, .leaf s C, w, XL, XR, P => w (rationalTreeArgument s C D XL XR P)
  | _, _, .node s CL CR u left right, w, XL, XR, P =>
    (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ m : (ZMod p)ˣ,
      let HL : (ZMod p)ˣ := XL * CL * m
      let HR : (ZMod p)ˣ := XR * CR * (P / m)
      let v := reconstructedEntry (s : ZMod p) left.frequency right.frequency u HL HR
      if hv : v = 0 then 0 else
        rationalProfileMoment D left w.1 (Units.mk0 v hv) XL m *
          rationalProfileMoment D right w.2 (Units.mk0 v hv) XR (P / m)

noncomputable def rationalProfileLeafValue {p : ℕ} [Fact p.Prime] (D : (ZMod p)ˣ) :
    {n : ℕ} → {C : (ZMod p)ˣ} → RationalTreeData (ZMod p)ˣ n C →
      TreeLeafTuple (ZMod p → ℝ) n → (ZMod p)ˣ → (ZMod p)ˣ →
        TreeLeafTuple (ZMod p)ˣ n → ℝ
  | _, _, .leaf s C, w, XL, XR, m => w (rationalTreeArgument s C D XL XR m)
  | n + 1, _, .node s CL CR u left right, w, XL, XR, ab =>
    let HL : (ZMod p)ˣ := XL * CL * treeLeafProduct n ab.1
    let HR : (ZMod p)ˣ := XR * CR * treeLeafProduct n ab.2
    let v := reconstructedEntry (s : ZMod p) left.frequency right.frequency u HL HR
    if hv : v = 0 then 0 else
      rationalProfileLeafValue D left w.1 (Units.mk0 v hv) XL ab.1 *
        rationalProfileLeafValue D right w.2 (Units.mk0 v hv) XR ab.2

theorem rationalProfileMoment_nonneg {p : ℕ} [Fact p.Prime] (D : (ZMod p)ˣ)
    {n : ℕ} {C : (ZMod p)ˣ} (T : RationalTreeData (ZMod p)ˣ n C)
    (w : TreeLeafTuple (ZMod p → ℝ) n) (hw : treeWeightsNonneg n w)
    (XL XR P : (ZMod p)ˣ) : 0 ≤ rationalProfileMoment D T w XL XR P := by
  induction T generalizing XL XR P with
  | leaf s C => exact hw _
  | node s CL CR u left right ihL ihR =>
    simp only [rationalProfileMoment]
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro m _
    dsimp
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (ihL w.1 hw.1 _ _ _) (ihR w.2 hw.2 _ _ _)

theorem rationalProfileMoment_le_majorant {p : ℕ} [Fact p.Prime] (D : (ZMod p)ˣ)
    {n : ℕ} {C : (ZMod p)ˣ} (T : RationalTreeData (ZMod p)ˣ n C)
    (w : TreeLeafTuple (ZMod p → ℝ) n) (hw : treeWeightsNonneg n w)
    (XL XR P : (ZMod p)ˣ) :
    rationalProfileMoment D T w XL XR P ≤
      treeProfileMajorant n w (rationalTreeArgument T.frequency C D XL XR P) := by
  induction T generalizing XL XR P with
  | leaf s C =>
    simp only [rationalProfileMoment, RationalTreeData.frequency, treeProfileMajorant,
      Units.ne_zero, ite_false, le_refl]
  | @node n s CL CR u left right ihL ihR =>
    have harg := rationalTreeArgument_node s CL CR D XL XR P
    change _ ≤ treeProfileMajorant (n + 1) w (rationalTreeArgument s (CL * CR) D XL XR P)
    rw [harg]
    simp only [treeProfileMajorant, Units.ne_zero, ite_false]
    calc
      _ ≤ (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
          ∑ m : (ZMod p)ˣ, rationalNodeValue s left.frequency right.frequency D u XL XR CL CR P
            (treeProfileMajorant n w.1) (treeProfileMajorant n w.2) m := by
        unfold rationalProfileMoment
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro m _
        dsimp [rationalNodeValue]
        split_ifs with hv
        · exact le_rfl
        · have hL := ihL w.1 hw.1 (Units.mk0 _ hv) XL m
          have hR := ihR w.2 hw.2 (Units.mk0 _ hv) XR (P / m)
          rw [rationalTreeArgument_child] at hL hR
          exact mul_le_mul hL hR (rationalProfileMoment_nonneg D right w.2 hw.2 _ _ _)
            (treeProfileMajorant_nonneg n w.1 hw.1 _)
      _ ≤ (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
          (2 * ∑ x : ZMod p, treeProfileMajorant n w.1 x *
            treeProfileMajorant n w.2 (x - rationalNodeArgument s D XL XR CL CR P)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact rationalNodeValue_sum_le s left.frequency right.frequency D u XL XR CL CR P
          _ _ (treeProfileMajorant_zero n w.1) (treeProfileMajorant_zero n w.2)
          (treeProfileMajorant_nonneg n w.1 hw.1) (treeProfileMajorant_nonneg n w.2 hw.2)
      _ = _ := by unfold differenceMoment; ring

theorem rationalProfileMoment_mean_le {p : ℕ} [Fact p.Prime] (D : (ZMod p)ˣ)
    {n : ℕ} {C : (ZMod p)ˣ} (T : RationalTreeData (ZMod p)ˣ n C)
    (w : TreeLeafTuple (ZMod p → ℝ) n) (hw : treeWeightsNonneg n w)
    (XL XR : (ZMod p)ˣ) :
    (∑ P : (ZMod p)ˣ, rationalProfileMoment D T w XL XR P) /
      (Fintype.card (ZMod p)ˣ : ℝ) ≤ (2 : ℝ) ^ (2 ^ n - 1) * treeProfileMean n w := by
  calc
    _ ≤ (∑ P : (ZMod p)ˣ,
        treeProfileMajorant n w (rationalTreeArgument T.frequency C D XL XR P)) /
          (Fintype.card (ZMod p)ˣ : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum fun P _ => rationalProfileMoment_le_majorant D T w hw XL XR P
    _ = (∑ d : (ZMod p)ˣ, treeProfileMajorant n w d) /
          (Fintype.card (ZMod p)ˣ : ℝ) := by
      congr 1
      exact (rationalTreeArgumentEquiv T.frequency C D XL XR).sum_comp
        (fun d => treeProfileMajorant n w d)
    _ ≤ _ := treeProfileMajorant_mean_le n w hw

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/RationalProfileLeaves.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem rationalProfileLeafValue_fiber_sum {p : ℕ} [Fact p.Prime]
    (D : (ZMod p)ˣ) {n : ℕ} {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ n C)
    (w : TreeLeafTuple (ZMod p → ℝ) n) (XL XR P : (ZMod p)ˣ) :
    (∑ x : TreeLeafFiber (ZMod p)ˣ n P, rationalProfileLeafValue D T w XL XR x.1) =
      (Fintype.card (ZMod p)ˣ : ℝ) ^ (2 ^ n - 1) * rationalProfileMoment D T w XL XR P := by
  induction T generalizing XL XR P with
  | leaf s C =>
    have he : ∀ x : TreeLeafFiber (ZMod p)ˣ 0 P, (x.1 : (ZMod p)ˣ) = P :=
      fun x => x.property
    simp only [rationalProfileLeafValue, he, Finset.sum_const, Finset.card_univ,
      card_treeLeafFiber, pow_zero, Nat.sub_self, pow_zero, one_smul, one_mul,
      rationalProfileMoment]
  | @node n s CL CR u left right ihL ihR =>
    rw [sum_treeLeafFiber_succ]
    have hterm (m : (ZMod p)ˣ) :
        (∑ a : TreeLeafFiber (ZMod p)ˣ n m,
          ∑ b : TreeLeafFiber (ZMod p)ˣ n (P / m),
            rationalProfileLeafValue D (.node s CL CR u left right) w XL XR (a.1, b.1)) =
        ((Fintype.card (ZMod p)ˣ : ℝ) ^ (2 ^ n - 1)) ^ 2 *
          (let HL : (ZMod p)ˣ := XL * CL * m
           let HR : (ZMod p)ˣ := XR * CR * (P / m)
           let v := reconstructedEntry (s : ZMod p) left.frequency right.frequency u HL HR
           if hv : v = 0 then 0 else
             rationalProfileMoment D left w.1 (Units.mk0 v hv) XL m *
               rationalProfileMoment D right w.2 (Units.mk0 v hv) XR (P / m)) := by
      have hfib {Q : (ZMod p)ˣ} (x : TreeLeafFiber (ZMod p)ˣ n Q) :
          treeLeafProduct n x.1 = Q := x.property
      simp only [rationalProfileLeafValue, hfib]
      dsimp
      split_ifs with hv
      · simp
      · let v := reconstructedEntry (s : ZMod p) left.frequency right.frequency u
          ((XL : ZMod p) * CL * m) ((XR : ZMod p) * CR * (P / m : (ZMod p)ˣ))
        let V : (ZMod p)ˣ := Units.mk0 v hv
        change (∑ a : TreeLeafFiber (ZMod p)ˣ n m,
          ∑ b : TreeLeafFiber (ZMod p)ˣ n (P / m),
            rationalProfileLeafValue D left w.1 V XL a.1 *
            rationalProfileLeafValue D right w.2 V XR b.1) = _
        rw [← Fintype.sum_mul_sum
          (fun a : TreeLeafFiber (ZMod p)ˣ n m => rationalProfileLeafValue D left w.1 V XL a.1)
          (fun b : TreeLeafFiber (ZMod p)ˣ n (P / m) => rationalProfileLeafValue D right w.2 V XR b.1)]
        rw [ihL, ihR]
        ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    simp only [rationalProfileMoment]
    have hU : (Fintype.card (ZMod p)ˣ : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hn : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    have hexp : 2 ^ (n + 1) - 1 = (2 ^ n - 1) * 2 + 1 := by
      rw [pow_succ]
      omega
    rw [hexp]
    conv_rhs => arg 1; rw [pow_succ, pow_mul]
    field_simp

theorem rationalProfileLeafValue_mean_eq {p : ℕ} [Fact p.Prime]
    (D : (ZMod p)ˣ) {n : ℕ} {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ n C)
    (w : TreeLeafTuple (ZMod p → ℝ) n) (XL XR : (ZMod p)ˣ) :
    (∑ x : TreeLeafTuple (ZMod p)ˣ n, rationalProfileLeafValue D T w XL XR x) /
      (Fintype.card (TreeLeafTuple (ZMod p)ˣ n) : ℝ) =
    (∑ P : (ZMod p)ˣ, rationalProfileMoment D T w XL XR P) /
      (Fintype.card (ZMod p)ˣ : ℝ) := by
  rw [sum_treeLeafTuple_by_product]
  simp_rw [rationalProfileLeafValue_fiber_sum]
  rw [← Finset.mul_sum, card_treeLeafTuple, Nat.cast_pow]
  have hU : (Fintype.card (ZMod p)ˣ : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hn : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  conv_lhs => rhs; rw [← Nat.sub_add_cancel hn, pow_succ]
  field_simp

theorem rationalProfileLeafValue_mean_le {p : ℕ} [Fact p.Prime] (D : (ZMod p)ˣ)
    {n : ℕ} {C : (ZMod p)ˣ} (T : RationalTreeData (ZMod p)ˣ n C)
    (w : TreeLeafTuple (ZMod p → ℝ) n) (hw : treeWeightsNonneg n w)
    (XL XR : (ZMod p)ˣ) :
    (∑ x : TreeLeafTuple (ZMod p)ˣ n, rationalProfileLeafValue D T w XL XR x) /
      (Fintype.card (TreeLeafTuple (ZMod p)ˣ n) : ℝ) ≤
        (2 : ℝ) ^ (2 ^ n - 1) * treeProfileMean n w := by
  rw [rationalProfileLeafValue_mean_eq]
  exact rationalProfileMoment_mean_le D T w hw XL XR

end Ostmann

end OAI

end
