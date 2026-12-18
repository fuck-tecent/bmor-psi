import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PivotLossBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PermutedAdditiveCancellation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityKernelPacking
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AnchorMatchingCount
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingGiantSupportedTransfer

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/FriendlyQuartet.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

theorem left_friendly_fourier_sum_le {p : ℕ} [Fact p.Prime]
    (P Q : MulChar (ZMod p) ℂ → ZMod p → ℂ)
    (δ S : ℝ) (hδ : 0 ≤ δ)
    (hP : ∀ (η : MulChar (ZMod p) ℂ) (a : ZMod p),
      (∑ χ : MulChar (ZMod p) ℂ,
        ‖additiveFourier (fun x => P χ x * χ x * η x) a‖ ^ 2) ≤ δ)
    (hQ : (∑ ψ : MulChar (ZMod p) ℂ, ∑ a : ZMod p,
      ‖additiveFourier (Q ψ) a‖ ^ 2) ≤ S)
    (right : Bool) (ν : MulChar (ZMod p) ℂ) :
    (∑ χ : MulChar (ZMod p) ℂ, ∑ ψ : MulChar (ZMod p) ℂ, ∑ a : ZMod p,
      ‖additiveFourier (fun x => P χ x * quartetLeftTwist true right ν χ ψ x) a‖ ^ 2 *
      ‖additiveFourier (fun x => Q ψ x * quartetRightTwist true right ν χ ψ x) (-a)‖ ^ 2) ≤
        δ * S := by
  let η : MulChar (ZMod p) ℂ → MulChar (ZMod p) ℂ :=
    fun ψ => ν * (if right then 1 else ψ⁻¹)
  let Q' : MulChar (ZMod p) ℂ → ZMod p → ℂ :=
    fun ψ x => Q ψ x * (ν⁻¹ * (if right then ψ else 1)) x
  have hQ' : (∑ ψ : MulChar (ZMod p) ℂ, ∑ a : ZMod p,
      ‖additiveFourier (Q' ψ) a‖ ^ 2) ≤ S := by
    apply le_trans _ hQ
    exact Finset.sum_le_sum fun ψ _ =>
      additiveFourier_character_energy_le (Q ψ) (ν⁻¹ * (if right then ψ else 1))
  have hleft (χ ψ : MulChar (ZMod p) ℂ) :
      (fun x => P χ x * quartetLeftTwist true right ν χ ψ x) =
        (fun x => P χ x * χ x * η ψ x) := by
    funext x
    simp only [quartetLeftTwist, ite_true, η, MulChar.coeToFun_mul, Pi.mul_apply]
    ring
  have hright (χ ψ : MulChar (ZMod p) ℂ) :
      (fun x => Q ψ x * quartetRightTwist true right ν χ ψ x) = Q' ψ := by
    simp only [quartetRightTwist, ite_true, mul_one, Q']
  simp_rw [hleft, hright]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (MulChar (ZMod p) ℂ)))
    (t := (Finset.univ : Finset (ZMod p)))]
  exact friendly_fourier_sum_le P Q' δ S hδ hP hQ' η

theorem quartetParameterValue_left_friendly_bound {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (ε : ℝ) (hmixed : MixedFourierBound g ε) (S : ℝ)
    (hS : (∑ ψ : MulChar (ZMod p) ℂ, ∑ a : ZMod p,
      ‖additiveFourier (pairAutocorrelation h ψ) a‖ ^ 2) ≤ S)
    (right : Bool) (ν : MulChar (ZMod p) ℂ) :
    (p : ℝ)⁻¹ * (∑ y : ZMod p,
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * (∑ z : (ZMod p)ˣ,
        (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
          ∑ t : (ZMod p)ˣ, ‖quartetParameterValue g h true right ν y z t‖ ^ 2)) ≤
      (((p : ℝ) / ((p : ℝ) - 1)) * (ε ^ 4 + Real.sqrt (3 / (p : ℝ)))) * S := by
  rw [quartetParameterValue_parseval]
  apply left_friendly_fourier_sum_le _ _ _ _ _ _ hS right ν
  · have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    positivity
  · intro η a
    exact uniform_mellin_bound_of_fourier_bound g hg henergy ε hmixed η a

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/RationalTree.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

inductive RationalTreeData (U : Type*) [CommGroup U] : ℕ → U → Type _
  | leaf (s C : U) : RationalTreeData U 0 C
  | node {n : ℕ} (s CL CR u : U)
      (left : RationalTreeData U n (u * CL))
      (right : RationalTreeData U n (u * CR)) : RationalTreeData U (n + 1) (CL * CR)

abbrev RationalTreeData.frequency {U : Type*} [CommGroup U] {n : ℕ} {C : U} :
    RationalTreeData U n C → U
  | .leaf s _ => s
  | .node s _ _ _ _ _ => s

noncomputable def rationalTreeArgument {p : ℕ} [Fact p.Prime]
    (s C D XL XR P : (ZMod p)ˣ) : (ZMod p)ˣ := s / (D * XL * XR * C * P)

noncomputable def rationalTreeMoment {p : ℕ} [Fact p.Prime]
    (w : ZMod p → ℝ) (D : (ZMod p)ˣ) :
    {n : ℕ} → {C : (ZMod p)ˣ} → RationalTreeData (ZMod p)ˣ n C →
      (ZMod p)ˣ → (ZMod p)ˣ → (ZMod p)ˣ → ℝ
  | _, _, .leaf s C, XL, XR, P => w (rationalTreeArgument s C D XL XR P)
  | _, _, .node s CL CR u left right, XL, XR, P =>
    (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ m : (ZMod p)ˣ,
      let HL : (ZMod p)ˣ := XL * CL * m
      let HR : (ZMod p)ˣ := XR * CR * (P / m)
      let v := reconstructedEntry (s : ZMod p) left.frequency right.frequency u HL HR
      if hv : v = 0 then 0 else
        rationalTreeMoment w D left (Units.mk0 v hv) XL m *
          rationalTreeMoment w D right (Units.mk0 v hv) XR (P / m)

theorem rationalTreeArgument_child {p : ℕ} [Fact p.Prime]
    (s D u X C m v : (ZMod p)ˣ) :
    (rationalTreeArgument s (u * C) D v X m : ZMod p) =
      childArgument (s : ZMod p) D u ((X * C * m : (ZMod p)ˣ) : ZMod p) v := by
  simp only [rationalTreeArgument, childArgument, Units.val_div_eq_div_val, Units.val_mul]
  congr 1
  ring

theorem rationalTreeArgument_node {p : ℕ} [Fact p.Prime]
    (s CL CR D XL XR P : (ZMod p)ˣ) :
    rationalTreeArgument s (CL * CR) D XL XR P = rationalNodeArgument s D XL XR CL CR P := by
  unfold rationalTreeArgument rationalNodeArgument
  congr 1
  simp only [mul_left_comm, mul_comm]

theorem rationalTreeMoment_nonneg {p : ℕ} [Fact p.Prime]
    (w : ZMod p → ℝ) (hw : ∀ x, 0 ≤ w x) (D : (ZMod p)ˣ)
    {n : ℕ} {C : (ZMod p)ˣ} (T : RationalTreeData (ZMod p)ˣ n C)
    (XL XR P : (ZMod p)ˣ) : 0 ≤ rationalTreeMoment w D T XL XR P := by
  induction T generalizing XL XR P with
  | leaf s C => exact hw _
  | node s CL CR u left right ihL ihR =>
    simp only [rationalTreeMoment]
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro m _
    dsimp
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (ihL _ _ _) (ihR _ _ _)

theorem rationalTreeMoment_le_majorant {p : ℕ} [Fact p.Prime]
    (w : ZMod p → ℝ) (hw : ∀ x, 0 ≤ w x) (D : (ZMod p)ˣ)
    {n : ℕ} {C : (ZMod p)ˣ} (T : RationalTreeData (ZMod p)ˣ n C)
    (XL XR P : (ZMod p)ˣ) :
    rationalTreeMoment w D T XL XR P ≤
      treeDensityMajorant w n (rationalTreeArgument T.frequency C D XL XR P) := by
  induction T generalizing XL XR P with
  | leaf s C =>
    simp only [rationalTreeMoment, RationalTreeData.frequency, treeDensityMajorant,
      Units.ne_zero, ite_false, le_refl]
  | @node n s CL CR u left right ihL ihR =>
    have harg := rationalTreeArgument_node s CL CR D XL XR P
    change _ ≤ treeDensityMajorant w (n + 1) (rationalTreeArgument s (CL * CR) D XL XR P)
    rw [harg]
    simp only [treeDensityMajorant, Units.ne_zero, ite_false]
    calc
      _ ≤ (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
          ∑ m : (ZMod p)ˣ, rationalNodeValue s left.frequency right.frequency D u XL XR CL CR P
            (treeDensityMajorant w n) (treeDensityMajorant w n) m := by
        unfold rationalTreeMoment
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro m _
        dsimp [rationalNodeValue]
        split_ifs with hv
        · exact le_rfl
        · have hL := ihL (Units.mk0 _ hv) XL m
          have hR := ihR (Units.mk0 _ hv) XR (P / m)
          rw [rationalTreeArgument_child] at hL hR
          exact mul_le_mul hL hR (rationalTreeMoment_nonneg w hw D right _ _ _)
            (treeDensityMajorant_nonneg w hw n _)
      _ ≤ (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
          (2 * ∑ x : ZMod p, treeDensityMajorant w n x *
            treeDensityMajorant w n (x - rationalNodeArgument s D XL XR CL CR P)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact rationalNodeValue_sum_le s left.frequency right.frequency D u XL XR CL CR P
          _ _ (treeDensityMajorant_zero w n) (treeDensityMajorant_zero w n)
          (treeDensityMajorant_nonneg w hw n) (treeDensityMajorant_nonneg w hw n)
      _ = _ := by unfold differenceMoment; ring

noncomputable def rationalTreeArgumentEquiv {p : ℕ} [Fact p.Prime]
    (s C D XL XR : (ZMod p)ˣ) : (ZMod p)ˣ ≃ (ZMod p)ˣ where
  toFun P := rationalTreeArgument s C D XL XR P
  invFun y := s / (D * XL * XR * C * y)
  left_inv P := by simp [rationalTreeArgument, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  right_inv y := by simp [rationalTreeArgument, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

theorem rationalTreeMoment_mean_le {p : ℕ} [Fact p.Prime]
    (w : ZMod p → ℝ) (hw : ∀ x, 0 ≤ w x) (E : ℝ)
    (hE : (∑ d : (ZMod p)ˣ, w d) / (Fintype.card (ZMod p)ˣ : ℝ) ≤ E)
    (D : (ZMod p)ˣ) {n : ℕ} {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ n C) (XL XR : (ZMod p)ˣ) :
    (∑ P : (ZMod p)ˣ, rationalTreeMoment w D T XL XR P) /
      (Fintype.card (ZMod p)ˣ : ℝ) ≤ binaryMomentBound E n := by
  calc
    _ ≤ (∑ P : (ZMod p)ˣ,
        treeDensityMajorant w n (rationalTreeArgument T.frequency C D XL XR P)) /
          (Fintype.card (ZMod p)ˣ : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum fun P _ => rationalTreeMoment_le_majorant w hw D T XL XR P
    _ = (∑ d : (ZMod p)ˣ, treeDensityMajorant w n d) /
          (Fintype.card (ZMod p)ˣ : ℝ) := by
      congr 1
      exact (rationalTreeArgumentEquiv T.frequency C D XL XR).sum_comp
        (fun d => treeDensityMajorant w n d)
    _ ≤ _ := treeDensityMajorant_mean_le w hw E hE n

theorem rationalTreeMoment_l2_bound {p : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (D : (ZMod p)ˣ) {n : ℕ} {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ n C) (XL XR : (ZMod p)ˣ) :
    (∑ P : (ZMod p)ˣ, rationalTreeMoment (fun x => ‖g x‖ ^ 2) D T XL XR P) /
      (Fintype.card (ZMod p)ˣ : ℝ) ≤ (3 : ℝ) ^ (2 ^ n) := by
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hU : (Fintype.card (ZMod p)ˣ : ℝ) = (p : ℝ) - 1 := by
    rw [ZMod.card_units, Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one]
  have hsum := sum_units_eq_sum_of_zero (fun x => ‖g x‖ ^ 2) (by simp [hg])
  have hE : (∑ d : (ZMod p)ˣ, ‖g d‖ ^ 2) /
      (Fintype.card (ZMod p)ˣ : ℝ) ≤ 3 / 2 := by
    rw [hU, hsum]
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < p - 1)).mpr
    linarith
  have h := rationalTreeMoment_mean_le (fun x => ‖g x‖ ^ 2) (fun _ => sq_nonneg _)
    (3 / 2) hE D T XL XR
  rw [binaryMomentBound_eq] at h
  norm_num only [show (2 : ℝ) * (3 / 2) = 3 by norm_num] at h
  exact h.trans (by have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (2 ^ n); linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/RationalTreeLeaves.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def rationalTreeLeafValue {p : ℕ} [Fact p.Prime]
    (w : ZMod p → ℝ) (D : (ZMod p)ˣ) :
    {n : ℕ} → {C : (ZMod p)ˣ} → RationalTreeData (ZMod p)ˣ n C →
      (ZMod p)ˣ → (ZMod p)ˣ → TreeLeafTuple (ZMod p)ˣ n → ℝ
  | _, _, .leaf s C, XL, XR, m => w (rationalTreeArgument s C D XL XR m)
  | n + 1, _, .node s CL CR u left right, XL, XR, ab =>
    let HL : (ZMod p)ˣ := XL * CL * treeLeafProduct n ab.1
    let HR : (ZMod p)ˣ := XR * CR * treeLeafProduct n ab.2
    let v := reconstructedEntry (s : ZMod p) left.frequency right.frequency u HL HR
    if hv : v = 0 then 0 else
      rationalTreeLeafValue w D left (Units.mk0 v hv) XL ab.1 *
        rationalTreeLeafValue w D right (Units.mk0 v hv) XR ab.2

theorem rationalTreeLeafValue_fiber_sum {p : ℕ} [Fact p.Prime]
    (w : ZMod p → ℝ) (D : (ZMod p)ˣ) {n : ℕ} {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ n C) (XL XR P : (ZMod p)ˣ) :
    (∑ x : TreeLeafFiber (ZMod p)ˣ n P, rationalTreeLeafValue w D T XL XR x.1) =
      (Fintype.card (ZMod p)ˣ : ℝ) ^ (2 ^ n - 1) * rationalTreeMoment w D T XL XR P := by
  induction T generalizing XL XR P with
  | leaf s C =>
    have he : ∀ x : TreeLeafFiber (ZMod p)ˣ 0 P, (x.1 : (ZMod p)ˣ) = P :=
      fun x => x.property
    simp only [rationalTreeLeafValue, he, Finset.sum_const, Finset.card_univ,
      card_treeLeafFiber, pow_zero, Nat.sub_self, pow_zero, one_smul, one_mul,
      rationalTreeMoment]
  | @node n s CL CR u left right ihL ihR =>
    rw [sum_treeLeafFiber_succ]
    have hterm (m : (ZMod p)ˣ) :
        (∑ a : TreeLeafFiber (ZMod p)ˣ n m,
          ∑ b : TreeLeafFiber (ZMod p)ˣ n (P / m),
            rationalTreeLeafValue w D (.node s CL CR u left right) XL XR (a.1, b.1)) =
        ((Fintype.card (ZMod p)ˣ : ℝ) ^ (2 ^ n - 1)) ^ 2 *
          (let HL : (ZMod p)ˣ := XL * CL * m
           let HR : (ZMod p)ˣ := XR * CR * (P / m)
           let v := reconstructedEntry (s : ZMod p) left.frequency right.frequency u HL HR
           if hv : v = 0 then 0 else
             rationalTreeMoment w D left (Units.mk0 v hv) XL m *
               rationalTreeMoment w D right (Units.mk0 v hv) XR (P / m)) := by
      have hfib {Q : (ZMod p)ˣ} (x : TreeLeafFiber (ZMod p)ˣ n Q) :
          treeLeafProduct n x.1 = Q := x.property
      simp only [rationalTreeLeafValue, hfib]
      dsimp
      split_ifs with hv
      · simp
      · let v := reconstructedEntry (s : ZMod p) left.frequency right.frequency u
          ((XL : ZMod p) * CL * m) ((XR : ZMod p) * CR * (P / m : (ZMod p)ˣ))
        let V : (ZMod p)ˣ := Units.mk0 v hv
        change (∑ a : TreeLeafFiber (ZMod p)ˣ n m,
          ∑ b : TreeLeafFiber (ZMod p)ˣ n (P / m),
            rationalTreeLeafValue w D left V XL a.1 *
            rationalTreeLeafValue w D right V XR b.1) = _
        rw [← Fintype.sum_mul_sum
          (fun a : TreeLeafFiber (ZMod p)ˣ n m => rationalTreeLeafValue w D left V XL a.1)
          (fun b : TreeLeafFiber (ZMod p)ˣ n (P / m) => rationalTreeLeafValue w D right V XR b.1)]
        rw [ihL, ihR]
        ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    simp only [rationalTreeMoment]
    have hU : (Fintype.card (ZMod p)ˣ : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hn : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    have hexp : 2 ^ (n + 1) - 1 = (2 ^ n - 1) * 2 + 1 := by
      rw [pow_succ]
      omega
    rw [hexp]
    conv_rhs => arg 1; rw [pow_succ, pow_mul]
    field_simp

theorem rationalTreeLeafValue_mean_eq {p : ℕ} [Fact p.Prime]
    (w : ZMod p → ℝ) (D : (ZMod p)ˣ) {n : ℕ} {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ n C) (XL XR : (ZMod p)ˣ) :
    (∑ x : TreeLeafTuple (ZMod p)ˣ n, rationalTreeLeafValue w D T XL XR x) /
      (Fintype.card (TreeLeafTuple (ZMod p)ˣ n) : ℝ) =
    (∑ P : (ZMod p)ˣ, rationalTreeMoment w D T XL XR P) /
      (Fintype.card (ZMod p)ˣ : ℝ) := by
  rw [sum_treeLeafTuple_by_product]
  simp_rw [rationalTreeLeafValue_fiber_sum]
  rw [← Finset.mul_sum, card_treeLeafTuple, Nat.cast_pow]
  have hU : (Fintype.card (ZMod p)ˣ : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hn : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  conv_lhs => rhs; rw [← Nat.sub_add_cancel hn, pow_succ]
  field_simp

theorem rationalTreeLeafValue_l2_bound {p : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (D : (ZMod p)ˣ) {n : ℕ} {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ n C) (XL XR : (ZMod p)ˣ) :
    (∑ x : TreeLeafTuple (ZMod p)ˣ n,
      rationalTreeLeafValue (fun y => ‖g y‖ ^ 2) D T XL XR x) /
      (Fintype.card (TreeLeafTuple (ZMod p)ˣ n) : ℝ) ≤ (3 : ℝ) ^ (2 ^ n) := by
  rw [rationalTreeLeafValue_mean_eq]
  exact rationalTreeMoment_l2_bound hp g hg henergy D T XL XR

noncomputable def rationalTreeAmplitude {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) :
    {n : ℕ} → {C : (ZMod p)ˣ} → RationalTreeData (ZMod p)ˣ n C →
      (ZMod p)ˣ → (ZMod p)ˣ → TreeLeafTuple Bool n → TreeLeafTuple (ZMod p)ˣ n → ℂ
  | _, _, .leaf s C, XL, XR, c, m =>
    match (c : Bool) with
    | true => star (g (rationalTreeArgument s C D XL XR m))
    | false => g (rationalTreeArgument s C D XL XR m)
  | n + 1, _, .node s CL CR u left right, XL, XR, c, ab =>
    let HL : (ZMod p)ˣ := XL * CL * treeLeafProduct n ab.1
    let HR : (ZMod p)ˣ := XR * CR * treeLeafProduct n ab.2
    let v := reconstructedEntry (s : ZMod p) left.frequency right.frequency u HL HR
    if hv : v = 0 then 0 else
      rationalTreeAmplitude g D left (Units.mk0 v hv) XL c.1 ab.1 *
        rationalTreeAmplitude g D right (Units.mk0 v hv) XR c.2 ab.2

theorem norm_rationalTreeAmplitude_sq {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) {n : ℕ} {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ n C) (XL XR : (ZMod p)ˣ)
    (c : TreeLeafTuple Bool n) (m : TreeLeafTuple (ZMod p)ˣ n) :
    ‖rationalTreeAmplitude g D T XL XR c m‖ ^ 2 =
      rationalTreeLeafValue (fun y => ‖g y‖ ^ 2) D T XL XR m := by
  induction T generalizing XL XR with
  | leaf s C =>
    cases c <;> simp [rationalTreeAmplitude, rationalTreeLeafValue]
  | node s CL CR u left right ihL ihR =>
    simp only [rationalTreeAmplitude, rationalTreeLeafValue]
    split_ifs
    · simp
    · rw [norm_mul, mul_pow, ihL, ihR]

theorem rationalTreeAmplitude_l2_bound {p : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (D : (ZMod p)ˣ) {n : ℕ} {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ n C) (XL XR : (ZMod p)ˣ)
    (c : TreeLeafTuple Bool n) :
    (∑ m : TreeLeafTuple (ZMod p)ˣ n, ‖rationalTreeAmplitude g D T XL XR c m‖ ^ 2) /
      (Fintype.card (TreeLeafTuple (ZMod p)ˣ n) : ℝ) ≤ (3 : ℝ) ^ (2 ^ n) := by
  simp_rw [norm_rationalTreeAmplitude_sq]
  exact rationalTreeLeafValue_l2_bound hp g hg henergy D T XL XR

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/RationalPairValue.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped ComplexConjugate


theorem rationalTreeAmplitude_pair {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D s sL sR CL CR u XL XR mL mR : (ZMod p)ˣ) :
    rationalTreeAmplitude g D
      (.node s CL CR u (.leaf sL (u * CL)) (.leaf sR (u * CR)))
      XL XR (false, true) (mL, mR) =
      fieldBottomPairValue g
        (rationalTreeArgument s (CL * CR) D XL XR (mL * mR))
        (((sL / sR) * ((XR * CR * mR) / (XL * CL * mL)) : (ZMod p)ˣ) : ZMod p) := by
  let HL := XL * CL * mL
  let HR := XR * CR * mR
  let v := reconstructedEntry (s : ZMod p) sL sR u HL HR
  let d := rationalTreeArgument s (CL * CR) D XL XR (mL * mR)
  let t := (sL / sR) * (HR / HL)
  have hdiff : parentArgument (s : ZMod p) D HL HR = (d : ZMod p) := by
    simp only [parentArgument, d, rationalTreeArgument, HL, HR,
      Units.val_div_eq_div_val, Units.val_mul]
    congr 1
    ring
  have ht : ((sL : ZMod p) / sR) * ((HR : ZMod p) / HL) = (t : ZMod p) := by
    simp only [t, Units.val_mul, Units.val_div_eq_div_val]
  have hzero : v = 0 ↔ t = 1 := by
    have hz := reconstructedEntry_zero_iff_ratio_one (s : ZMod p) sL sR u HL HR
      (Units.ne_zero s) (Units.ne_zero sR) (Units.ne_zero u) (Units.ne_zero HL)
    rw [ht] at hz
    constructor
    · intro h
      exact Units.ext (hz.mp h)
    · intro h
      exact hz.mpr (congrArg (fun a : (ZMod p)ˣ => (a : ZMod p)) h)
  change (if hv : v = 0 then 0 else
    g (rationalTreeArgument sL (u * CL) D (Units.mk0 v hv) XL mL) *
      star (g (rationalTreeArgument sR (u * CR) D (Units.mk0 v hv) XR mR))) =
    fieldBottomPairValue g d t
  rw [fieldBottomPairValue_units]
  by_cases hv : v = 0
  · simp [hv, bottomPairValue, hzero.mp hv]
  · have ht1 : t ≠ 1 := fun h => hv (hzero.mpr h)
    simp only [hv, dite_false, bottomPairValue, ht1, ite_false]
    let V : (ZMod p)ˣ := Units.mk0 v hv
    have hc := tree_children_eq_pair_coordinates (s : ZMod p) sL sR D u HL HR V
      (Units.ne_zero s) (Units.ne_zero sR) (Units.ne_zero D) (Units.ne_zero u)
      (Units.ne_zero HL) (Units.ne_zero HR) (Units.ne_zero V)
      (reconstructedEntry_relation (s : ZMod p) sL sR u HL HR
        (Units.ne_zero s) (Units.ne_zero u))
    rw [hdiff, ht] at hc
    have hL : (rationalTreeArgument sL (u * CL) D V XL mL : ZMod p) =
        (d : ZMod p) * (t : ZMod p) / ((t : ZMod p) - 1) := by
      rw [rationalTreeArgument_child]
      exact congrArg Prod.fst hc
    have hR : (rationalTreeArgument sR (u * CR) D V XR mR : ZMod p) =
        (d : ZMod p) / ((t : ZMod p) - 1) := by
      rw [rationalTreeArgument_child]
      exact congrArg Prod.snd hc
    change g (rationalTreeArgument sL (u * CL) D V XL mL) *
      star (g (rationalTreeArgument sR (u * CR) D V XR mR)) = _
    rw [hL, hR]
    rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/RationalQuartetValue.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

@[simp] theorem rationalTreeFrequency_cast {U : Type*} [CommGroup U]
    {n : ℕ} {C C' : U} (h : C = C') (T : RationalTreeData U n C) :
    (h ▸ T).frequency = T.frequency := by
  cases h
  rfl

@[simp] theorem rationalTreeAmplitude_cast {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) {n : ℕ} {C C' : (ZMod p)ˣ}
    (h : C = C') (T : RationalTreeData (ZMod p)ˣ n C)
    (XL XR : (ZMod p)ˣ) (c : TreeLeafTuple Bool n) (m : TreeLeafTuple (ZMod p)ˣ n) :
    rationalTreeAmplitude g D (h ▸ T) XL XR c m =
      rationalTreeAmplitude g D T XL XR c m := by
  cases h
  rfl

structure RationalQuartetData (U : Type*) [CommGroup U] where
  s : U
  sL : U
  sR : U
  u : U
  CL : U
  CR : U
  s₁ : U
  s₂ : U
  s₃ : U
  s₄ : U
  uL : U
  uR : U
  C₁ : U
  C₂ : U
  C₃ : U
  C₄ : U
  left_product : C₁ * C₂ = u * CL
  right_product : C₃ * C₄ = u * CR

def RationalQuartetData.tree {U : Type*} [CommGroup U] (Q : RationalQuartetData U) :
    RationalTreeData U 2 (Q.CL * Q.CR) :=
  .node Q.s Q.CL Q.CR Q.u
    (Q.left_product ▸ (.node Q.sL Q.C₁ Q.C₂ Q.uL
      (.leaf Q.s₁ (Q.uL * Q.C₁)) (.leaf Q.s₂ (Q.uL * Q.C₂))))
    (Q.right_product ▸ (.node Q.sR Q.C₃ Q.C₄ Q.uR
      (.leaf Q.s₃ (Q.uR * Q.C₃)) (.leaf Q.s₄ (Q.uR * Q.C₄))))

noncomputable def rationalQuartetValue {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (XL XR m₁ m₂ m₃ m₄ : (ZMod p)ˣ) : ℂ :=
  let HL := XL * Q.CL * (m₁ * m₂)
  let HR := XR * Q.CR * (m₃ * m₄)
  let v := reconstructedEntry (Q.s : ZMod p) Q.sL Q.sR Q.u HL HR
  if hv : v = 0 then 0 else
    let V := Units.mk0 v hv
    fieldBottomPairValue g (rationalTreeArgument Q.sL (Q.u * Q.CL) D V XL (m₁ * m₂))
      (((Q.s₁ / Q.s₂) * ((XL * Q.C₂ * m₂) / (V * Q.C₁ * m₁)) : (ZMod p)ˣ) : ZMod p) *
    fieldBottomPairValue g (rationalTreeArgument Q.sR (Q.u * Q.CR) D V XR (m₃ * m₄))
      (((Q.s₃ / Q.s₄) * ((XR * Q.C₄ * m₄) / (V * Q.C₃ * m₃)) : (ZMod p)ˣ) : ZMod p)


theorem rationalTreeAmplitude_quartet {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (XL XR m₁ m₂ m₃ m₄ : (ZMod p)ˣ) :
    rationalTreeAmplitude g D Q.tree XL XR ((false, true), (false, true))
      ((m₁, m₂), (m₃, m₄)) = rationalQuartetValue g D Q XL XR m₁ m₂ m₃ m₄ := by
  unfold RationalQuartetData.tree
  simp only [rationalTreeAmplitude]
  simp only [rationalTreeFrequency_cast]
  simp only [RationalTreeData.frequency, treeLeafProduct]
  unfold rationalQuartetValue
  dsimp only
  by_cases hv : reconstructedEntry (Q.s : ZMod p) Q.sL Q.sR Q.u
      ((XL * Q.CL * (m₁ * m₂) : (ZMod p)ˣ) : ZMod p)
      ((XR * Q.CR * (m₃ * m₄) : (ZMod p)ˣ) : ZMod p) = 0
  · simp only [hv, dite_true]
  · simp only [hv, dite_false]
    let V : (ZMod p)ˣ := Units.mk0 _ hv
    have hL := rationalTreeAmplitude_cast g D Q.left_product
      (.node Q.sL Q.C₁ Q.C₂ Q.uL (.leaf Q.s₁ (Q.uL * Q.C₁))
        (.leaf Q.s₂ (Q.uL * Q.C₂))) V XL (false, true) (m₁, m₂)
    have hR := rationalTreeAmplitude_cast g D Q.right_product
      (.node Q.sR Q.C₃ Q.C₄ Q.uR (.leaf Q.s₃ (Q.uR * Q.C₃))
        (.leaf Q.s₄ (Q.uR * Q.C₄))) V XR (false, true) (m₃, m₄)
    change rationalTreeAmplitude g D (n := 1) _ V XL (false, true) (m₁, m₂) *
      rationalTreeAmplitude g D (n := 1) _ V XR (false, true) (m₃, m₄) = _
    rw [hL, hR, rationalTreeAmplitude_pair, rationalTreeAmplitude_pair]
    have hargL := congrArg
      (fun C => (rationalTreeArgument Q.sL C D V XL (m₁ * m₂) : ZMod p)) Q.left_product
    have hargR := congrArg
      (fun C => (rationalTreeArgument Q.sR C D V XR (m₃ * m₄) : ZMod p)) Q.right_product
    rw [hargL, hargR]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/PairOrientationValue.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped ComplexConjugate

theorem fieldBottomPairValue_formula {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (d t : ZMod p) (hd : d ≠ 0) (ht : t ≠ 0) :
    fieldBottomPairValue g d t = if t = 1 then 0 else
      g (d * t / (t - 1)) * conj (g (d / (t - 1))) := by
  have hi : (Units.mk0 t ht : (ZMod p)ˣ) = 1 ↔ t = 1 := by
    constructor
    · exact fun h => congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) h
    · exact fun h => Units.ext h
  simp only [fieldBottomPairValue, hd, ht, dite_false, bottomPairValue, hi, Units.val_mk0]


theorem fieldBottomPairValue_reverse {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (d t : ZMod p) :
    fieldBottomPairValue (fun x => conj (g x)) (-d) t⁻¹ = fieldBottomPairValue g d t := by
  by_cases hd : d = 0
  · simp [hd]
  by_cases ht : t = 0
  · simp [ht]
  rw [fieldBottomPairValue_formula _ _ _ (neg_ne_zero.mpr hd) (inv_ne_zero ht),
    fieldBottomPairValue_formula g d t hd ht]
  by_cases ht1 : t = 1
  · simp [ht1]
  have hi1 : t⁻¹ ≠ 1 := by
    intro h
    apply ht1
    simpa only [inv_inv, inv_one] using congrArg (fun x : ZMod p => x⁻¹) h
  simp only [ht1, hi1, ite_false, starRingEnd_apply, star_star]
  have hden : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have ha : -d * t⁻¹ / (t⁻¹ - 1) = d / (t - 1) := by field_simp; ring
  have hb : -d / (t⁻¹ - 1) = d * t / (t - 1) := by field_simp; ring
  rw [ha, hb]
  exact mul_comm _ _

theorem fieldBottomPairValue_negate {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (d t : ZMod p) :
    fieldBottomPairValue (fun x => g (-x)) d t = fieldBottomPairValue g (-d) t := by
  by_cases hd : d = 0
  · simp [hd]
  by_cases ht : t = 0
  · simp [ht]
  rw [fieldBottomPairValue_formula _ _ _ hd ht,
    fieldBottomPairValue_formula _ _ _ (neg_ne_zero.mpr hd) ht]
  split_ifs
  · rfl
  · simp only [neg_mul, neg_div]


theorem fieldBottomPairValue_reflect_reverse {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (d t : ZMod p) :
    fieldBottomPairValue (fun x => conj (g (-x))) d t⁻¹ = fieldBottomPairValue g d t := by
  rw [fieldBottomPairValue_negate (fun x => conj (g x)), fieldBottomPairValue_reverse]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/PairSquareMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

open scoped OAI.Ostmann.CharacterInstances

noncomputable def fieldPairCoefficientMoment {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (χ : MulChar (ZMod p) ℂ) (d : ZMod p) : ℝ :=
  ‖mellinCoefficient (fun t => fieldBottomPairValue g d t) χ‖ ^ 2

@[simp] theorem fieldPairCoefficientMoment_zero {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (χ : MulChar (ZMod p) ℂ) :
    fieldPairCoefficientMoment g χ 0 = 0 := by
  simp [fieldPairCoefficientMoment, mellinCoefficient]

theorem sum_fieldPairCoefficientMoment {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (d : ZMod p) :
    (∑ χ : MulChar (ZMod p) ℂ, fieldPairCoefficientMoment g χ d) = fieldPairMoment g d := by
  unfold fieldPairCoefficientMoment fieldPairMoment
  exact mellin_parseval (fun t : (ZMod p)ˣ => fieldBottomPairValue g d t)

theorem mellinCoefficient_mul_const {p : ℕ} [Fact p.Prime]
    (f : (ZMod p)ˣ → ℂ) (c : ℂ) (χ : MulChar (ZMod p) ℂ) :
    mellinCoefficient (fun t => f t * c) χ = mellinCoefficient f χ * c := by
  unfold mellinCoefficient
  have ht (t : (ZMod p)ˣ) : f t * c * conj (χ t) = (f t * conj (χ t)) * c := by ring
  simp_rw [ht]
  rw [← Finset.sum_mul]
  ring


theorem fieldPair_scaled_square_coefficient_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (d : ZMod p) (K : (ZMod p)ˣ) (ρ : MulChar (ZMod p) ℂ) :
    ‖mellinCoefficient (fun r : (ZMod p)ˣ =>
      fieldBottomPairValue g d ((K : ZMod p) * d * (r : ZMod p) ^ 2)) ρ‖ ^ 2 ≤
      2 * squareCharacterMass (fun χ => fieldPairCoefficientMoment g χ d) ρ := by
  classical
  by_cases hd : d = 0
  · simp [hd, mellinCoefficient, squareCharacterMass]
  · let k : (ZMod p)ˣ := K * Units.mk0 d hd
    have h := mellinCoefficient_square_pullback_bound Finset.univ
      (mellinCoefficient (fun t => fieldBottomPairValue g d t))
      (fun t => fieldBottomPairValue g d t)
      (fun t => (mellin_inversion (fun t => fieldBottomPairValue g d t) t).symm) k ρ
    simpa only [k, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0,
      fieldPairCoefficientMoment, squareCharacterMass] using h

theorem fieldPair_scaled_square_mean_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (d : ZMod p) (K : (ZMod p)ˣ) :
    (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
      (∑ b : (ZMod p)ˣ, ‖fieldBottomPairValue g d
        ((K : ZMod p) * d * (b : ZMod p) ^ 2)‖ ^ 2) ≤ 2 * fieldPairMoment g d := by
  by_cases hd : d = 0
  · simp [hd]
  · let k : (ZMod p)ˣ := K * Units.mk0 d hd
    have h := sum_square_coset_le_twice k
      (fun t => ‖fieldBottomPairValue g d t‖ ^ 2) (fun _ => sq_nonneg _)
    have h' := mul_le_mul_of_nonneg_left h
      (show 0 ≤ (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ by positivity)
    simpa only [k, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0,
      fieldPairMoment, mul_left_comm] using h'


theorem samePair_fixed_arguments_le {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (d e : ZMod p) (K L : (ZMod p)ˣ)
    (ρ : MulChar (ZMod p) ℂ) :
    (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * (∑ b : (ZMod p)ˣ,
      ‖mellinCoefficient (fun r : (ZMod p)ˣ =>
        fieldBottomPairValue g d ((K : ZMod p) * d * (r : ZMod p) ^ 2) *
        fieldBottomPairValue h e ((L : ZMod p) * e * (b : ZMod p) ^ 2)) ρ‖ ^ 2) ≤
      4 * squareCharacterMass (fun χ => fieldPairCoefficientMoment g χ d) ρ *
        fieldPairMoment h e := by
  let A := squareCharacterMass (fun χ => fieldPairCoefficientMoment g χ d) ρ
  have hA : 0 ≤ A := squareCharacterMass_nonneg _ (fun _ => sq_nonneg _) _
  simp_rw [mellinCoefficient_mul_const, norm_mul, mul_pow]
  calc
    _ ≤ (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * (∑ b : (ZMod p)ˣ,
        (2 * A) * ‖fieldBottomPairValue h e
          ((L : ZMod p) * e * (b : ZMod p) ^ 2)‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_right (fieldPair_scaled_square_coefficient_le g d K ρ)
          (sq_nonneg _)
    _ = (2 * A) * ((Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
        ∑ b : (ZMod p)ˣ, ‖fieldBottomPairValue h e
          ((L : ZMod p) * e * (b : ZMod p) ^ 2)‖ ^ 2) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ (2 * A) * (2 * fieldPairMoment h e) :=
      mul_le_mul_of_nonneg_left (fieldPair_scaled_square_mean_le h e L) (by positivity)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/PairCoefficientMeans.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

theorem autocorrelation_energy_le_fourier_sup {p : ℕ} [Fact p.Prime]
    (f : ZMod p → ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hflat : ∀ a, ‖additiveFourier f a‖ ≤ ε) :
    (∑ d : ZMod p, ‖additiveAutocorrelation f d‖ ^ 2) ≤
      ε ^ 2 * ∑ x : ZMod p, ‖f x‖ ^ 2 := by
  rw [additiveFourier_energy (additiveAutocorrelation f)]
  simp only [additiveFourier_autocorrelation, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ (p : ℝ) * ∑ a : ZMod p, ε ^ 2 * ‖additiveFourier f a‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro a _
      rw [pow_two (‖additiveFourier f a‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (norm_nonneg _) hε).mpr (hflat a)) (sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum, mul_left_comm, ← additiveFourier_energy f]

theorem fieldPairCoefficientMoment_le_autocorrelation {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (χ : MulChar (ZMod p) ℂ) (d : ZMod p) :
    fieldPairCoefficientMoment g χ d ≤
      ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 *
        ‖additiveAutocorrelation (characterTwist g χ) d‖ ^ 2 := by
  by_cases hd : d = 0
  · rw [hd, fieldPairCoefficientMoment_zero]
    positivity
  · let du : (ZMod p)ˣ := Units.mk0 d hd
    have he : (fun t : (ZMod p)ˣ => fieldBottomPairValue g d t) = bottomPairValue g du := by
      funext t
      simp only [fieldBottomPairValue, hd, Units.ne_zero, dite_false, Units.mk0_val, du]
    unfold fieldPairCoefficientMoment
    rw [he, bottomPair_mellin_autocorrelation]
    simp only [norm_mul, norm_div, Complex.norm_natCast, mul_pow, du, Units.val_mk0]
    exact le_rfl

theorem fieldPairCoefficientMoment_mean_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0) (χ : MulChar (ZMod p) ℂ)
    (ε : ℝ) (hε : 0 ≤ ε) (hflat : ∀ a, ‖additiveFourier (characterTwist g χ) a‖ ≤ ε)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ)) :
    (∑ d : ZMod p, fieldPairCoefficientMoment g χ d) / (Fintype.card (ZMod p)ˣ : ℝ) ≤
      ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 3 * ε ^ 2 := by
  have hnorm (x : ZMod p) : ‖characterTwist g χ x‖ = ‖g x‖ := by
    by_cases hx : x = 0
    · simp [hx, characterTwist, hg]
    · have hn := norm_mulChar_unit χ (Units.mk0 x hx)
      simpa only [characterTwist, norm_mul, Complex.norm_conj, Units.val_mk0, hn, mul_one]
        using congrArg (fun t : ℝ => ‖g x‖ * t) hn
  have hauto := autocorrelation_energy_le_fourier_sup (characterTwist g χ) ε hε hflat
  simp_rw [hnorm] at hauto
  have hsum := (Finset.sum_le_sum fun d (_ : d ∈ (Finset.univ : Finset (ZMod p))) =>
    fieldPairCoefficientMoment_le_autocorrelation g χ d)
  rw [← Finset.mul_sum] at hsum
  have hU : 0 ≤ (Fintype.card (ZMod p)ˣ : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ (((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 * (ε ^ 2 * p)) /
        (Fintype.card (ZMod p)ˣ : ℝ) := by
      apply div_le_div_of_nonneg_right _ hU
      exact hsum.trans (mul_le_mul_of_nonneg_left
        (hauto.trans (mul_le_mul_of_nonneg_left henergy (sq_nonneg _))) (sq_nonneg _))
    _ = _ := by ring

theorem fieldPairCoefficientMoment_total_mean_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ)) :
    (∑ χ : MulChar (ZMod p) ℂ,
      (∑ d : ZMod p, fieldPairCoefficientMoment g χ d) /
        (Fintype.card (ZMod p)ˣ : ℝ)) ≤
      ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 := by
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [sum_fieldPairCoefficientMoment]
  exact fieldPairMoment_mean_le g hg henergy

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/SamePairMeanBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

theorem concrete_samePairMajorant_mean_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0) (ε : ℝ) (hε : 0 ≤ ε)
    (hflat : ∀ χ a, ‖additiveFourier (characterTwist g χ) a‖ ≤ ε)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (ρ : MulChar (ZMod p) ℂ) :
    (∑ y : (ZMod p)ˣ,
      samePairMajorant (fieldPairCoefficientMoment g) (fieldPairMoment g) ρ y) /
        (Fintype.card (ZMod p)ˣ : ℝ) ≤
      2 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 5 * ε ^ 2 := by
  have h := samePairMajorant_mean_le (fieldPairCoefficientMoment g) (fieldPairMoment g)
    (fun _ _ => sq_nonneg _) (fieldPairMoment_nonneg g)
    (((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 3 * ε ^ 2)
    (((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2) (by positivity)
    (fun χ => fieldPairCoefficientMoment_mean_le g hg χ ε hε (hflat χ) henergy)
    (fieldPairMoment_mean_le g hg henergy) ρ
  convert h using 1
  ring

theorem concrete_samePairMajorant_total_mean_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ)) :
    (∑ ρ : MulChar (ZMod p) ℂ, (∑ y : (ZMod p)ˣ,
      samePairMajorant (fieldPairCoefficientMoment g) (fieldPairMoment g) ρ y) /
        (Fintype.card (ZMod p)ˣ : ℝ)) ≤
      ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 4 := by
  have h := samePairMajorant_total_mean_le (fieldPairCoefficientMoment g) (fieldPairMoment g)
    (fun _ _ => sq_nonneg _) (fieldPairMoment_nonneg g)
    (((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2)
    (((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2) (sq_nonneg _)
    (fieldPairCoefficientMoment_total_mean_le g hg henergy)
    (fieldPairMoment_mean_le g hg henergy)
  convert h using 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/PairedFrequencyProjection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def frequencyPairProjection (S : Finset ℤ) (n : ℕ) (b : Bool)
    (t : FrequencyTree (S × S) n) : FrequencyTree S n :=
  frequencyTreeMap (fun p => if b then p.2 else p.1) n t

theorem frequencySplitList_projection (S : Finset ℤ) (n : ℕ) (b : Bool)
    (t : FrequencyTree (S × S) n) :
    singleFrequencySplitList S n (frequencyPairProjection S n b t) =
      (frequencySplitList S n t).map (fun p => if b then p.2 else p.1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hl := ih t.2.1
    have hr := ih t.2.2
    dsimp only [frequencyPairProjection] at hl hr
    simp only [frequencyPairProjection, frequencyTreeMap, singleFrequencySplitList,
      frequencySplitList, List.map_cons, List.map_append, frequencyRoot_map,
      hl, hr]
    cases b <;> rfl

theorem treeNodeFrequencies_projection (S : Finset ℤ) (n : ℕ) (b : Bool)
    (t : FrequencyTree (S × S) n) (j : ℕ) :
    singleTreeNodeFrequencies S n (frequencyPairProjection S n b t) j =
      if b then (treeNodeFrequencies S n t j).2 else (treeNodeFrequencies S n t j).1 := by
  unfold singleTreeNodeFrequencies treeNodeFrequencies
  rw [frequencySplitList_projection]
  have h := List.getD_map (frequencySplitList S n t)
    (emptyNodeFrequencies, emptyNodeFrequencies) (fun p => if b then p.2 else p.1) (n := j)
  cases b <;> simpa only [Bool.false_eq_true, ite_false, ite_true] using h

end Ostmann

end OAI

end
