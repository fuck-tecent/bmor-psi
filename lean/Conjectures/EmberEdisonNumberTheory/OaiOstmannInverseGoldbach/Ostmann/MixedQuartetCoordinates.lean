import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PairedFrequencyProjection
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TwoVertexReindex

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetFriendlyCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem pair_ratio_friendly {p : ℕ} [Fact p.Prime]
    (D s s₁ s₂ C₁ C₂ V X m₁ m₂ : (ZMod p)ˣ) :
    (s₁ / s₂) * ((X * C₂ * m₂) / (V * C₁ * m₁)) =
      ((D * s₁ / (s₂ * s)) * (X * C₂) ^ 2 * m₂ ^ 2) *
        rationalTreeArgument s (C₁ * C₂) D V X (m₁ * m₂) := by
  unfold rationalTreeArgument
  apply Units.ext
  simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
  field_simp

noncomputable def quartetLeftHeld {p : ℕ} [Fact p.Prime]
    (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ) (XL : (ZMod p)ˣ) : (ZMod p)ˣ :=
  (D * Q.s₁ / (Q.s₂ * Q.sL)) * (XL * Q.C₂) ^ 2

noncomputable def quartetRightHeld {p : ℕ} [Fact p.Prime]
    (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ) (XR : (ZMod p)ˣ) : (ZMod p)ˣ :=
  (D * Q.s₃ / (Q.s₄ * Q.sR)) * (XR * Q.C₄) ^ 2

noncomputable def quartetMovingMultiplier {p : ℕ} [Fact p.Prime]
    (Q : RationalQuartetData (ZMod p)ˣ) (XL XR P a : (ZMod p)ˣ) : (ZMod p)ˣ :=
  (Q.sL / Q.sR) * (XR * Q.CR * P / (XL * Q.CL)) * (a⁻¹) ^ 2

theorem quartet_friendly_product {G : Type*} [CommGroup G] (P a b r : G) :
    (r⁻¹ * a) * (P * r / (a * b) * b) = P := by
  calc
    _ = P * (r⁻¹ * r) * (a * a⁻¹) * (b⁻¹ * b) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ac_rfl
    _ = P := by simp

theorem quartet_friendly_ratio {p : ℕ} [Fact p.Prime]
    (Q : RationalQuartetData (ZMod p)ˣ) (XL XR P a b r : (ZMod p)ˣ) :
    (Q.sL / Q.sR) * ((XR * Q.CR * (P * r / (a * b) * b)) /
      (XL * Q.CL * (r⁻¹ * a))) = quartetMovingMultiplier Q XL XR P a * r ^ 2 := by
  unfold quartetMovingMultiplier
  apply Units.ext
  simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val]
  field_simp


theorem rationalQuartetValue_friendly {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (XL XR P a b r : (ZMod p)ˣ) :
    rationalQuartetValue g D Q XL XR r⁻¹ a (P * r / (a * b)) b =
      quartetRatioValue g g true true
        (rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P)
        (quartetLeftHeld D Q XL * a ^ 2) (quartetRightHeld D Q XR * b ^ 2)
        (quartetMovingMultiplier Q XL XR P a * r ^ 2) := by
  let HL := XL * Q.CL * (r⁻¹ * a)
  let HR := XR * Q.CR * (P * r / (a * b) * b)
  let v := reconstructedEntry (Q.s : ZMod p) Q.sL Q.sR Q.u HL HR
  let y := rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P
  let t := quartetMovingMultiplier Q XL XR P a * r ^ 2
  have hratio : ((Q.sL : ZMod p) / Q.sR) * ((HR : ZMod p) / HL) = (t : ZMod p) := by
    rw [← Units.val_div_eq_div_val, ← Units.val_div_eq_div_val, ← Units.val_mul]
    exact congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) (quartet_friendly_ratio Q XL XR P a b r)
  have hparent : parentArgument (Q.s : ZMod p) D HL HR = (y : ZMod p) := by
    have hprod := quartet_friendly_product P a b r
    have hunit : Q.s / (D * HL * HR) = y := by
      dsimp [y, rationalTreeArgument, HL, HR]
      rw [show D * (XL * Q.CL * (r⁻¹ * a)) *
          (XR * Q.CR * (P * r / (a * b) * b)) =
          D * XL * XR * (Q.CL * Q.CR) * ((r⁻¹ * a) * (P * r / (a * b) * b)) by
        simp [mul_assoc, mul_left_comm, mul_comm]]
      rw [hprod]
    simpa only [parentArgument, Units.val_div_eq_div_val, Units.val_mul] using
      congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) hunit
  have hzero : v = 0 ↔ t = 1 := by
    have hz := reconstructedEntry_zero_iff_ratio_one (Q.s : ZMod p) Q.sL Q.sR Q.u HL HR
      (Units.ne_zero Q.s) (Units.ne_zero Q.sR) (Units.ne_zero Q.u) (Units.ne_zero HL)
    rw [hratio] at hz
    exact ⟨fun h => Units.ext (hz.mp h),
      fun h => hz.mpr (congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) h)⟩
  change (if hv : v = 0 then 0 else _) = quartetRatioValue g g true true y _ _ t
  by_cases hv : v = 0
  · simp [hv, quartetRatioValue, ratioTest, hzero.mp hv]
  · simp only [hv, dite_false]
    let V : (ZMod p)ˣ := Units.mk0 v hv
    let d := rationalTreeArgument Q.sL (Q.u * Q.CL) D V XL (r⁻¹ * a)
    let e := rationalTreeArgument Q.sR (Q.u * Q.CR) D V XR (P * r / (a * b) * b)
    have hdiff : (d : ZMod p) - e = y := by
      dsimp [d, e]
      rw [rationalTreeArgument_child, rationalTreeArgument_child]
      rw [tree_child_difference (Q.s : ZMod p) Q.sL Q.sR D Q.u HL HR V
        (Units.ne_zero D) (Units.ne_zero Q.u) (Units.ne_zero HL) (Units.ne_zero HR)
        (Units.ne_zero V) (reconstructedEntry_relation (Q.s : ZMod p) Q.sL Q.sR Q.u HL HR
          (Units.ne_zero Q.s) (Units.ne_zero Q.u))]
      exact hparent
    have hde : d / e = t := by
      apply Units.ext
      rw [Units.val_div_eq_div_val]
      dsimp [d, e]
      rw [rationalTreeArgument_child, rationalTreeArgument_child]
      exact (tree_child_ratio (Q.sL : ZMod p) Q.sR D Q.u HL HR V
        (Units.ne_zero Q.sR) (Units.ne_zero D) (Units.ne_zero Q.u) (Units.ne_zero HL)
        (Units.ne_zero HR) (Units.ne_zero V)).trans hratio
    have hleft := pair_ratio_friendly D Q.sL Q.s₁ Q.s₂ Q.C₁ Q.C₂ V XL r⁻¹ a
    have hright := pair_ratio_friendly D Q.sR Q.s₃ Q.s₄ Q.C₃ Q.C₄ V XR (P * r / (a * b)) b
    rw [Q.left_product] at hleft
    rw [Q.right_product] at hright
    have hh := quartetRatioValue_at_difference g g true true y d e
      (quartetLeftHeld D Q XL * a ^ 2) (quartetRightHeld D Q XR * b ^ 2) hdiff
    rw [hde] at hh
    rw [hh]
    change fieldBottomPairValue g d _ * fieldBottomPairValue g e _ = _
    rw [hleft, hright]
    rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetBadCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem pair_inverse_ratio_held {p : ℕ} [Fact p.Prime]
    (D s s₁ s₂ C₁ C₂ V X m₁ m₂ : (ZMod p)ˣ) :
    ((s₁ / s₂) * ((X * C₂ * m₂) / (V * C₁ * m₁)))⁻¹ =
      ((D * s₂ / (s₁ * s)) * (V * C₁) ^ 2 * m₁ ^ 2) *
        rationalTreeArgument s (C₁ * C₂) D V X (m₁ * m₂) := by
  unfold rationalTreeArgument
  apply Units.ext
  simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val]
  field_simp


theorem rationalQuartet_shared_square {p : ℕ} [Fact p.Prime]
    (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (V XL XR M N : (ZMod p)ˣ) :
    V ^ 2 = (Q.sL * Q.sR / (Q.s * D * Q.u ^ 2)) *
      rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR (M * N) /
        (rationalTreeArgument Q.sL (Q.u * Q.CL) D V XL M *
          rationalTreeArgument Q.sR (Q.u * Q.CR) D V XR N) := by
  unfold rationalTreeArgument
  apply Units.ext
  simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
  field_simp

theorem bad_ratio_of_shared_square {p : ℕ} [Fact p.Prime]
    (K C y V d e m : (ZMod p)ˣ) (hV : V ^ 2 = C * y / (d * e)) :
    (K * (V * m) ^ 2) * d = (K * C * y) * m ^ 2 / e := by
  rw [mul_pow, hV]
  apply Units.ext
  simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
  field_simp

theorem bad_ratio_of_shared_square_right {p : ℕ} [Fact p.Prime]
    (K C y V d e m : (ZMod p)ˣ) (hV : V ^ 2 = C * y / (d * e)) :
    (K * (V * m) ^ 2) * e = (K * C * y) * m ^ 2 / d := by
  apply bad_ratio_of_shared_square K C y V e d m
  simpa only [mul_comm] using hV

noncomputable def quartetSharedConstant {p : ℕ} [Fact p.Prime]
    (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ) : (ZMod p)ˣ :=
  Q.sL * Q.sR / (Q.s * D * Q.u ^ 2)

noncomputable def quartetLeftBadHeld {p : ℕ} [Fact p.Prime]
    (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ) (XL XR P : (ZMod p)ˣ) : (ZMod p)ˣ :=
  (D * Q.s₂ / (Q.s₁ * Q.sL) * Q.C₁ ^ 2) * quartetSharedConstant D Q *
    rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P

noncomputable def quartetRightBadHeld {p : ℕ} [Fact p.Prime]
    (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ) (XL XR P : (ZMod p)ˣ) : (ZMod p)ˣ :=
  (D * Q.s₄ / (Q.s₃ * Q.sR) * Q.C₃ ^ 2) * quartetSharedConstant D Q *
    rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P

theorem rationalQuartet_left_bad_ratio {p : ℕ} [Fact p.Prime]
    (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (V XL XR m₁ m₂ m₃ m₄ : (ZMod p)ˣ) :
    ((Q.s₁ / Q.s₂) * ((XL * Q.C₂ * m₂) / (V * Q.C₁ * m₁)))⁻¹ =
      (quartetLeftBadHeld D Q XL XR ((m₁ * m₂) * (m₃ * m₄)) * m₁ ^ 2) /
        rationalTreeArgument Q.sR (Q.u * Q.CR) D V XR (m₃ * m₄) := by
  rw [pair_inverse_ratio_held D Q.sL Q.s₁ Q.s₂ Q.C₁ Q.C₂ V XL m₁ m₂]
  rw [Q.left_product]
  have hreshape :
      ((D * Q.s₂ / (Q.s₁ * Q.sL)) * (V * Q.C₁) ^ 2 * m₁ ^ 2) =
        (D * Q.s₂ / (Q.s₁ * Q.sL) * Q.C₁ ^ 2) * (V * m₁) ^ 2 := by
    simp only [mul_pow, mul_assoc, mul_left_comm, mul_comm]
  rw [hreshape]
  exact bad_ratio_of_shared_square _ (quartetSharedConstant D Q) _ V _ _ m₁
    (rationalQuartet_shared_square D Q V XL XR (m₁ * m₂) (m₃ * m₄))

theorem rationalQuartet_right_bad_ratio {p : ℕ} [Fact p.Prime]
    (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (V XL XR m₁ m₂ m₃ m₄ : (ZMod p)ˣ) :
    ((Q.s₃ / Q.s₄) * ((XR * Q.C₄ * m₄) / (V * Q.C₃ * m₃)))⁻¹ =
      (quartetRightBadHeld D Q XL XR ((m₁ * m₂) * (m₃ * m₄)) * m₃ ^ 2) /
        rationalTreeArgument Q.sL (Q.u * Q.CL) D V XL (m₁ * m₂) := by
  rw [pair_inverse_ratio_held D Q.sR Q.s₃ Q.s₄ Q.C₃ Q.C₄ V XR m₃ m₄]
  rw [Q.right_product]
  have hreshape :
      ((D * Q.s₄ / (Q.s₃ * Q.sR)) * (V * Q.C₃) ^ 2 * m₃ ^ 2) =
        (D * Q.s₄ / (Q.s₃ * Q.sR) * Q.C₃ ^ 2) * (V * m₃) ^ 2 := by
    simp only [mul_pow, mul_assoc, mul_left_comm, mul_comm]
  rw [hreshape]
  exact bad_ratio_of_shared_square_right _ (quartetSharedConstant D Q) _ V _ _ m₃
    (rationalQuartet_shared_square D Q V XL XR (m₁ * m₂) (m₃ * m₄))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetOrientedValue.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped ComplexConjugate

noncomputable def orientedPairBase {p : ℕ} (g : ZMod p → ℂ) (friendly : Bool) : ZMod p → ℂ :=
  if friendly then g else fun x => conj (g (-x))

noncomputable def quartetLeftParameter {p : ℕ} [Fact p.Prime]
    (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ) (XL XR P : (ZMod p)ˣ)
    (friendly : Bool) (m₁ m₂ : (ZMod p)ˣ) : (ZMod p)ˣ :=
  if friendly then quartetLeftHeld D Q XL * m₂ ^ 2
  else quartetLeftBadHeld D Q XL XR P * m₁ ^ 2

noncomputable def quartetRightParameter {p : ℕ} [Fact p.Prime]
    (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ) (XL XR P : (ZMod p)ˣ)
    (friendly : Bool) (m₃ m₄ : (ZMod p)ˣ) : (ZMod p)ˣ :=
  if friendly then quartetRightHeld D Q XR * m₄ ^ 2
  else quartetRightBadHeld D Q XL XR P * m₃ ^ 2


theorem quartet_left_oriented_value {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (V XL XR m₁ m₂ m₃ m₄ : (ZMod p)ˣ) (friendly : Bool) :
    fieldBottomPairValue g (rationalTreeArgument Q.sL (Q.u * Q.CL) D V XL (m₁ * m₂))
      (((Q.s₁ / Q.s₂) * ((XL * Q.C₂ * m₂) / (V * Q.C₁ * m₁)) : (ZMod p)ˣ) : ZMod p) =
    fieldBottomPairValue (orientedPairBase g friendly)
      (rationalTreeArgument Q.sL (Q.u * Q.CL) D V XL (m₁ * m₂))
      (quartetLeftRatio friendly
        (quartetLeftParameter D Q XL XR ((m₁ * m₂) * (m₃ * m₄)) friendly m₁ m₂)
        (rationalTreeArgument Q.sL (Q.u * Q.CL) D V XL (m₁ * m₂))
        (rationalTreeArgument Q.sR (Q.u * Q.CR) D V XR (m₃ * m₄))) := by
  cases friendly
  · simp only [orientedPairBase, quartetLeftParameter, quartetLeftRatio, Bool.false_eq_true, ite_false]
    rw [← fieldBottomPairValue_reflect_reverse g]
    congr 1
    rw [← Units.val_inv_eq_inv_val, ← Units.val_div_eq_div_val]
    exact congrArg (fun x : (ZMod p)ˣ => (x : ZMod p))
      (rationalQuartet_left_bad_ratio D Q V XL XR m₁ m₂ m₃ m₄)
  · simp only [orientedPairBase, quartetLeftParameter, quartetLeftRatio, ite_true]
    have h := pair_ratio_friendly D Q.sL Q.s₁ Q.s₂ Q.C₁ Q.C₂ V XL m₁ m₂
    rw [Q.left_product] at h
    congr 1
    rw [← Units.val_mul]
    exact congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) h

theorem quartet_right_oriented_value {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (V XL XR m₁ m₂ m₃ m₄ : (ZMod p)ˣ) (friendly : Bool) :
    fieldBottomPairValue g (rationalTreeArgument Q.sR (Q.u * Q.CR) D V XR (m₃ * m₄))
      (((Q.s₃ / Q.s₄) * ((XR * Q.C₄ * m₄) / (V * Q.C₃ * m₃)) : (ZMod p)ˣ) : ZMod p) =
    fieldBottomPairValue (orientedPairBase g friendly)
      (rationalTreeArgument Q.sR (Q.u * Q.CR) D V XR (m₃ * m₄))
      (quartetRightRatio friendly
        (quartetRightParameter D Q XL XR ((m₁ * m₂) * (m₃ * m₄)) friendly m₃ m₄)
        (rationalTreeArgument Q.sL (Q.u * Q.CL) D V XL (m₁ * m₂))
        (rationalTreeArgument Q.sR (Q.u * Q.CR) D V XR (m₃ * m₄))) := by
  cases friendly
  · simp only [orientedPairBase, quartetRightParameter, quartetRightRatio, Bool.false_eq_true, ite_false]
    rw [← fieldBottomPairValue_reflect_reverse g]
    congr 1
    rw [← Units.val_inv_eq_inv_val, ← Units.val_div_eq_div_val]
    exact congrArg (fun x : (ZMod p)ˣ => (x : ZMod p))
      (rationalQuartet_right_bad_ratio D Q V XL XR m₁ m₂ m₃ m₄)
  · simp only [orientedPairBase, quartetRightParameter, quartetRightRatio, ite_true]
    have h := pair_ratio_friendly D Q.sR Q.s₃ Q.s₄ Q.C₃ Q.C₄ V XR m₃ m₄
    rw [Q.right_product] at h
    congr 1
    rw [← Units.val_mul]
    exact congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) h


theorem rationalQuartetValue_oriented {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (XL XR m₁ m₂ m₃ m₄ : (ZMod p)ˣ) (left right : Bool) :
    rationalQuartetValue g D Q XL XR m₁ m₂ m₃ m₄ =
      quartetRatioValue (orientedPairBase g left) (orientedPairBase g right) left right
        (rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR ((m₁ * m₂) * (m₃ * m₄)))
        (quartetLeftParameter D Q XL XR ((m₁ * m₂) * (m₃ * m₄)) left m₁ m₂)
        (quartetRightParameter D Q XL XR ((m₁ * m₂) * (m₃ * m₄)) right m₃ m₄)
        ((Q.sL / Q.sR) * ((XR * Q.CR * (m₃ * m₄)) / (XL * Q.CL * (m₁ * m₂)))) := by
  let HL := XL * Q.CL * (m₁ * m₂)
  let HR := XR * Q.CR * (m₃ * m₄)
  let v := reconstructedEntry (Q.s : ZMod p) Q.sL Q.sR Q.u HL HR
  let y := rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR ((m₁ * m₂) * (m₃ * m₄))
  let t := (Q.sL / Q.sR) * (HR / HL)
  have ht : ((Q.sL : ZMod p) / Q.sR) * ((HR : ZMod p) / HL) = (t : ZMod p) := by
    simp only [t, Units.val_mul, Units.val_div_eq_div_val]
  have hparent : parentArgument (Q.s : ZMod p) D HL HR = (y : ZMod p) := by
    simp only [parentArgument, y, rationalTreeArgument, HL, HR,
      Units.val_div_eq_div_val, Units.val_mul]
    congr 1
    ring
  have hzero : v = 0 ↔ t = 1 := by
    have hz := reconstructedEntry_zero_iff_ratio_one (Q.s : ZMod p) Q.sL Q.sR Q.u HL HR
      (Units.ne_zero Q.s) (Units.ne_zero Q.sR) (Units.ne_zero Q.u) (Units.ne_zero HL)
    rw [ht] at hz
    exact ⟨fun h => Units.ext (hz.mp h),
      fun h => hz.mpr (congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) h)⟩
  change (if hv : v = 0 then 0 else _) =
    quartetRatioValue (orientedPairBase g left) (orientedPairBase g right) left right y _ _ t
  by_cases hv : v = 0
  · simp [hv, quartetRatioValue, ratioTest, hzero.mp hv]
  · simp only [hv, dite_false]
    let V : (ZMod p)ˣ := Units.mk0 v hv
    let d := rationalTreeArgument Q.sL (Q.u * Q.CL) D V XL (m₁ * m₂)
    let e := rationalTreeArgument Q.sR (Q.u * Q.CR) D V XR (m₃ * m₄)
    have hdiff : (d : ZMod p) - e = y := by
      dsimp [d, e]
      rw [rationalTreeArgument_child, rationalTreeArgument_child]
      rw [tree_child_difference (Q.s : ZMod p) Q.sL Q.sR D Q.u HL HR V
        (Units.ne_zero D) (Units.ne_zero Q.u) (Units.ne_zero HL) (Units.ne_zero HR)
        (Units.ne_zero V) (reconstructedEntry_relation (Q.s : ZMod p) Q.sL Q.sR Q.u HL HR
          (Units.ne_zero Q.s) (Units.ne_zero Q.u))]
      exact hparent
    have hde : d / e = t := by
      apply Units.ext
      rw [Units.val_div_eq_div_val]
      dsimp [d, e]
      rw [rationalTreeArgument_child, rationalTreeArgument_child]
      exact (tree_child_ratio (Q.sL : ZMod p) Q.sR D Q.u HL HR V
        (Units.ne_zero Q.sR) (Units.ne_zero D) (Units.ne_zero Q.u) (Units.ne_zero HL)
        (Units.ne_zero HR) (Units.ne_zero V)).trans ht
    change fieldBottomPairValue g d _ * fieldBottomPairValue g e _ = _
    rw [quartet_left_oriented_value g D Q V XL XR m₁ m₂ m₃ m₄ left,
      quartet_right_oriented_value g D Q V XL XR m₁ m₂ m₃ m₄ right]
    have h := quartetRatioValue_at_difference (orientedPairBase g left) (orientedPairBase g right)
      left right y d e
      (quartetLeftParameter D Q XL XR ((m₁ * m₂) * (m₃ * m₄)) left m₁ m₂)
      (quartetRightParameter D Q XL XR ((m₁ * m₂) * (m₃ * m₄)) right m₃ m₄) hdiff
    rw [hde] at h
    exact h.symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetCrossBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def crossLeftLeaves {U : Type*} [CommGroup U]
    (friendly : Bool) (a r : U) : U × U := if friendly then (r⁻¹, a) else (a, r⁻¹)

noncomputable def crossRightLeaves {U : Type*} [CommGroup U]
    (friendly : Bool) (P a b r : U) : U × U :=
  if friendly then (P * r / (a * b), b) else (b, P * r / (a * b))

noncomputable def crossQuartetLeaves {U : Type*} [CommGroup U]
    (left right : Bool) (P a b r : U) : TreeLeafTuple U 2 :=
  ((crossLeftLeaves left a r : U × U), (crossRightLeaves right P a b r : U × U))

theorem crossLeftLeaves_product {U : Type*} [CommGroup U]
    (friendly : Bool) (a r : U) :
    (crossLeftLeaves friendly a r).1 * (crossLeftLeaves friendly a r).2 = r⁻¹ * a := by
  cases friendly <;> simp [crossLeftLeaves, mul_comm]

theorem crossRightLeaves_product {U : Type*} [CommGroup U]
    (friendly : Bool) (P a b r : U) :
    (crossRightLeaves friendly P a b r).1 * (crossRightLeaves friendly P a b r).2 =
      P * r / (a * b) * b := by
  cases friendly <;> simp [crossRightLeaves, mul_comm]

theorem crossLeftLeaves_parameter {p : ℕ} [Fact p.Prime]
    (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ) (XL XR P a r : (ZMod p)ˣ)
    (friendly : Bool) :
    quartetLeftParameter D Q XL XR P friendly
      (crossLeftLeaves friendly a r).1 (crossLeftLeaves friendly a r).2 =
      (if friendly then quartetLeftHeld D Q XL else quartetLeftBadHeld D Q XL XR P) * a ^ 2 := by
  cases friendly <;> rfl

theorem crossRightLeaves_parameter {p : ℕ} [Fact p.Prime]
    (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ) (XL XR P a b r : (ZMod p)ˣ)
    (friendly : Bool) :
    quartetRightParameter D Q XL XR P friendly
      (crossRightLeaves friendly P a b r).1 (crossRightLeaves friendly P a b r).2 =
      (if friendly then quartetRightHeld D Q XR else quartetRightBadHeld D Q XL XR P) * b ^ 2 := by
  cases friendly <;> rfl


theorem crossQuartetLeaves_amplitude {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (XL XR P a b r : (ZMod p)ˣ) (left right : Bool) :
    rationalTreeAmplitude g D Q.tree XL XR ((false, true), (false, true))
      (crossQuartetLeaves left right P a b r) =
    quartetRatioValue (orientedPairBase g left) (orientedPairBase g right) left right
      (rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P)
      ((if left then quartetLeftHeld D Q XL else quartetLeftBadHeld D Q XL XR P) * a ^ 2)
      ((if right then quartetRightHeld D Q XR else quartetRightBadHeld D Q XL XR P) * b ^ 2)
      (quartetMovingMultiplier Q XL XR P a * r ^ 2) := by
  change rationalTreeAmplitude g D Q.tree XL XR ((false, true), (false, true))
    (((crossLeftLeaves left a r).1, (crossLeftLeaves left a r).2),
      ((crossRightLeaves right P a b r).1, (crossRightLeaves right P a b r).2)) = _
  rw [rationalTreeAmplitude_quartet, rationalQuartetValue_oriented]
  rw [crossLeftLeaves_product, crossRightLeaves_product, quartet_friendly_product]
  rw [crossLeftLeaves_parameter, crossRightLeaves_parameter]
  rw [quartet_friendly_ratio]


theorem rationalQuartet_cross_held_bound {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (XL XR P : (ZMod p)ˣ) (left right : Bool) (ρ : MulChar (ZMod p) ℂ) :
    (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * (∑ a : (ZMod p)ˣ,
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ b : (ZMod p)ˣ,
        ‖mellinCoefficient (fun (r : (ZMod p)ˣ) =>
          rationalTreeAmplitude g D Q.tree XL XR ((false, true), (false, true))
            (crossQuartetLeaves left right P a b r)) ρ‖ ^ 2) ≤
    8 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 *
      crossPairMajorant (orientedPairBase g left) (orientedPairBase g right) left right ρ⁻¹
        (rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P) := by
  refine le_of_eq_of_le ?_ (crossPair_held_coefficient_le (orientedPairBase g left) (orientedPairBase g right) left right
    (rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P)
    (if left then quartetLeftHeld D Q XL else quartetLeftBadHeld D Q XL XR P)
    (if right then quartetRightHeld D Q XR else quartetRightBadHeld D Q XL XR P)
    (fun a _b => quartetMovingMultiplier Q XL XR P a) ρ)
  apply congrArg (fun x : ℝ => (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * x)
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg (fun x : ℝ => (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * x)
  apply Finset.sum_congr rfl
  intro b _
  exact congrArg (fun f : (ZMod p)ˣ → ℂ => ‖mellinCoefficient f ρ‖ ^ 2)
    (funext fun r => crossQuartetLeaves_amplitude g D Q XL XR P a b r left right)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetRatioSwap.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem quartetRatioValue_swap {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (y z t q : (ZMod p)ˣ) :
    quartetRatioValue g h true true y z t q =
      quartetRatioValue h g true true (-y) t z q⁻¹ := by
  by_cases hq : q = 1
  · simp [hq, quartetRatioValue, ratioTest]
  have hqi : q⁻¹ ≠ 1 := by simpa using hq
  have hqv : (q : ZMod p) ≠ 1 := fun h => hq (Units.ext h)
  have hden : (q : ZMod p) - 1 ≠ 0 := sub_ne_zero.mpr hqv
  have hi : (q : ZMod p)⁻¹ - 1 ≠ 0 := by
    intro he
    have he' : (q : ZMod p)⁻¹ = 1 := sub_eq_zero.mp he
    exact hqv (inv_eq_one.mp he')
  have hd : (-(y : ZMod p)) * (q : ZMod p)⁻¹ / ((q : ZMod p)⁻¹ - 1) =
      (y : ZMod p) * (q : ZMod p) / ((q : ZMod p) - 1) - y := by
    field_simp
    ring
  simp only [quartetRatioValue, ratioTest, hq, hqi, ite_false,
    Units.val_neg, Units.val_inv_eq_inv_val, hd,
    sub_neg_eq_add, sub_add_cancel, quartetLeftRatio, quartetRightRatio, ite_true]
  exact mul_comm _ _


theorem samePair_right_held_coefficient_le {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (y J K L : (ZMod p)ˣ) (ρ : MulChar (ZMod p) ℂ) :
    (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * (∑ a : (ZMod p)ˣ,
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ b : (ZMod p)ˣ,
        ‖mellinCoefficient (fun r : (ZMod p)ˣ =>
          quartetRatioValue g h true true y (K * b ^ 2) (L * r ^ 2) (J * a ^ 2)) ρ‖ ^ 2) ≤
      8 * samePairMajorant (fieldPairCoefficientMoment h) (fieldPairMoment g) ρ (-y) := by
  have hfun (a b : (ZMod p)ˣ) :
      (fun r : (ZMod p)ˣ =>
        quartetRatioValue g h true true y (K * b ^ 2) (L * r ^ 2) (J * a ^ 2)) =
      (fun r : (ZMod p)ˣ =>
        quartetRatioValue h g true true (-y) (L * r ^ 2) (K * b ^ 2) (J * a ^ 2)⁻¹) :=
    funext fun r => quartetRatioValue_swap g h y _ _ _
  simp only [hfun]
  have hinv := (Equiv.inv (ZMod p)ˣ).bijective.sum_comp
    (fun a => (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ b : (ZMod p)ˣ,
      ‖mellinCoefficient (fun r : (ZMod p)ˣ =>
        quartetRatioValue h g true true (-y) (L * r ^ 2) (K * b ^ 2) (J⁻¹ * a ^ 2)) ρ‖ ^ 2)
  change (∑ a : (ZMod p)ˣ, _) = _ at hinv
  have hb := samePair_held_coefficient_le h g (-y) J⁻¹ L K ρ
  rw [← hinv] at hb
  simpa only [Equiv.inv_apply, mul_inv_rev, inv_pow, mul_comm J⁻¹, Units.val_neg] using hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetSamePairBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def samePairLeftLeaves {U : Type*} [CommGroup U] (P a b r : U) :
    TreeLeafTuple U 2 := ((P / (a * r), r), (a / b, b))

theorem samePair_left_product {U : Type*} [CommGroup U] (P a r : U) :
    P / (a * r) * r = P / a := by
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

theorem samePair_total_product {U : Type*} [CommGroup U] (P a b r : U) :
    (P / (a * r) * r) * (a / b * b) = P := by
  rw [samePair_left_product, div_mul_cancel, div_mul_cancel]

noncomputable def samePairParentMultiplier {U : Type*} [CommGroup U]
    (Q : RationalQuartetData U) (XL XR P : U) : U :=
  (Q.sL / Q.sR) * (XR * Q.CR / (XL * Q.CL * P))

theorem samePair_parent_ratio {p : ℕ} [Fact p.Prime]
    (Q : RationalQuartetData (ZMod p)ˣ) (XL XR P a : (ZMod p)ˣ) :
    (Q.sL / Q.sR) * (XR * Q.CR * a / (XL * Q.CL * (P / a))) =
      samePairParentMultiplier Q XL XR P * a ^ 2 := by
  apply Units.ext
  simp only [samePairParentMultiplier, Units.val_mul, Units.val_div_eq_div_val,
    Units.val_pow_eq_pow_val]
  field_simp


theorem samePairLeftLeaves_amplitude {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (XL XR P a b r : (ZMod p)ˣ) :
    rationalTreeAmplitude g D Q.tree XL XR ((false, true), (false, true))
      (samePairLeftLeaves P a b r) =
    quartetRatioValue g g true true
      (rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P)
      (quartetLeftHeld D Q XL * r ^ 2) (quartetRightHeld D Q XR * b ^ 2)
      (samePairParentMultiplier Q XL XR P * a ^ 2) := by
  change rationalTreeAmplitude g D Q.tree XL XR ((false, true), (false, true))
    ((P / (a * r), r), (a / b, b)) = _
  rw [rationalTreeAmplitude_quartet, rationalQuartetValue_oriented g D Q _ _ _ _ _ _ true true]
  rw [samePair_total_product, samePair_left_product, div_mul_cancel, samePair_parent_ratio]
  rfl

theorem rationalQuartet_samePair_left_held_bound {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (XL XR P : (ZMod p)ˣ) (ρ : MulChar (ZMod p) ℂ) :
    (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * (∑ a : (ZMod p)ˣ,
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ b : (ZMod p)ˣ,
        ‖mellinCoefficient (fun r : (ZMod p)ˣ =>
          rationalTreeAmplitude g D Q.tree XL XR ((false, true), (false, true))
            (samePairLeftLeaves P a b r)) ρ‖ ^ 2) ≤
      8 * samePairMajorant (fieldPairCoefficientMoment g) (fieldPairMoment g) ρ
        (rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P) := by
  refine le_of_eq_of_le ?_ (samePair_held_coefficient_le g g (rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P)
    (samePairParentMultiplier Q XL XR P) (quartetLeftHeld D Q XL) (quartetRightHeld D Q XR) ρ)
  apply congrArg (fun x : ℝ => (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * x)
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg (fun x : ℝ => (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * x)
  apply Finset.sum_congr rfl
  intro b _
  exact congrArg (fun f : (ZMod p)ˣ → ℂ => ‖mellinCoefficient f ρ‖ ^ 2)
    (funext fun r => samePairLeftLeaves_amplitude g D Q XL XR P a b r)

noncomputable def samePairRightLeaves {U : Type*} [CommGroup U] (P a b r : U) :
    TreeLeafTuple U 2 := ((a⁻¹ / b, b), (P * a / r, r))

theorem samePair_right_total_product {U : Type*} [CommGroup U] (P a b r : U) :
    (a⁻¹ / b * b) * (P * a / r * r) = P := by
  rw [div_mul_cancel, div_mul_cancel]
  simp [mul_comm]

noncomputable def samePairRightParentMultiplier {U : Type*} [CommGroup U]
    (Q : RationalQuartetData U) (XL XR P : U) : U :=
  (Q.sL / Q.sR) * (XR * Q.CR * P / (XL * Q.CL))

theorem samePair_right_parent_ratio {p : ℕ} [Fact p.Prime]
    (Q : RationalQuartetData (ZMod p)ˣ) (XL XR P a : (ZMod p)ˣ) :
    (Q.sL / Q.sR) * (XR * Q.CR * (P * a) / (XL * Q.CL * a⁻¹)) =
      samePairRightParentMultiplier Q XL XR P * a ^ 2 := by
  apply Units.ext
  simp only [samePairRightParentMultiplier, Units.val_mul, Units.val_div_eq_div_val,
    Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
  field_simp

theorem samePairRightLeaves_amplitude {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (XL XR P a b r : (ZMod p)ˣ) :
    rationalTreeAmplitude g D Q.tree XL XR ((false, true), (false, true))
      (samePairRightLeaves P a b r) =
    quartetRatioValue g g true true
      (rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P)
      (quartetLeftHeld D Q XL * b ^ 2) (quartetRightHeld D Q XR * r ^ 2)
      (samePairRightParentMultiplier Q XL XR P * a ^ 2) := by
  change rationalTreeAmplitude g D Q.tree XL XR ((false, true), (false, true))
    ((a⁻¹ / b, b), (P * a / r, r)) = _
  rw [rationalTreeAmplitude_quartet, rationalQuartetValue_oriented g D Q _ _ _ _ _ _ true true]
  rw [samePair_right_total_product, div_mul_cancel, div_mul_cancel, samePair_right_parent_ratio]
  rfl

theorem rationalQuartet_samePair_right_held_bound {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (XL XR P : (ZMod p)ˣ) (ρ : MulChar (ZMod p) ℂ) :
    (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * (∑ a : (ZMod p)ˣ,
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ b : (ZMod p)ˣ,
        ‖mellinCoefficient (fun r : (ZMod p)ˣ =>
          rationalTreeAmplitude g D Q.tree XL XR ((false, true), (false, true))
            (samePairRightLeaves P a b r)) ρ‖ ^ 2) ≤
      8 * samePairMajorant (fieldPairCoefficientMoment g) (fieldPairMoment g) ρ
        (-rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P) := by
  refine le_of_eq_of_le ?_ (samePair_right_held_coefficient_le g g (rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P)
    (samePairRightParentMultiplier Q XL XR P) (quartetLeftHeld D Q XL) (quartetRightHeld D Q XR) ρ)
  apply congrArg (fun x : ℝ => (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * x)
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg (fun x : ℝ => (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * x)
  apply Finset.sum_congr rfl
  intro b _
  exact congrArg (fun f : (ZMod p)ˣ → ℂ => ‖mellinCoefficient f ρ‖ ^ 2)
    (funext fun r => samePairRightLeaves_amplitude g D Q XL XR P a b r)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetConjugation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped ComplexConjugate

noncomputable def pairConjugate {p : ℕ} (g : ZMod p → ℂ) (c : Bool) : ZMod p → ℂ :=
  if c then fun x => conj (g x) else g

theorem rationalTreeAmplitude_pair_conjugation {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D s sL sR CL CR u XL XR mL mR : (ZMod p)ˣ) (c : Bool) :
    rationalTreeAmplitude g D
      (.node s CL CR u (.leaf sL (u * CL)) (.leaf sR (u * CR)))
      XL XR (c, !c) (mL, mR) =
      fieldBottomPairValue (pairConjugate g c)
        (rationalTreeArgument s (CL * CR) D XL XR (mL * mR))
        (((sL / sR) * ((XR * CR * mR) / (XL * CL * mL)) : (ZMod p)ˣ) : ZMod p) := by
  cases c
  · exact rationalTreeAmplitude_pair g D s sL sR CL CR u XL XR mL mR
  · have h := rationalTreeAmplitude_pair (fun x => conj (g x)) D s sL sR CL CR u XL XR mL mR
    simp only [pairConjugate, ite_true, Bool.not_true]
    convert h using 1
    simp [rationalTreeAmplitude]

noncomputable def rationalQuartetPairsValue {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (XL XR m₁ m₂ m₃ m₄ : (ZMod p)ˣ) : ℂ :=
  let HL := XL * Q.CL * (m₁ * m₂)
  let HR := XR * Q.CR * (m₃ * m₄)
  let v := reconstructedEntry (Q.s : ZMod p) Q.sL Q.sR Q.u HL HR
  if hv : v = 0 then 0 else
    let V := Units.mk0 v hv
    fieldBottomPairValue g (rationalTreeArgument Q.sL (Q.u * Q.CL) D V XL (m₁ * m₂))
      (((Q.s₁ / Q.s₂) * ((XL * Q.C₂ * m₂) / (V * Q.C₁ * m₁)) : (ZMod p)ˣ) : ZMod p) *
    fieldBottomPairValue h (rationalTreeArgument Q.sR (Q.u * Q.CR) D V XR (m₃ * m₄))
      (((Q.s₃ / Q.s₄) * ((XR * Q.C₄ * m₄) / (V * Q.C₃ * m₃)) : (ZMod p)ˣ) : ZMod p)


theorem rationalTreeAmplitude_quartet_conjugation {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (XL XR m₁ m₂ m₃ m₄ : (ZMod p)ˣ) (cL cR : Bool) :
    rationalTreeAmplitude g D Q.tree XL XR ((cL, !cL), (cR, !cR))
      ((m₁, m₂), (m₃, m₄)) =
      rationalQuartetPairsValue (pairConjugate g cL) (pairConjugate g cR)
        D Q XL XR m₁ m₂ m₃ m₄ := by
  unfold RationalQuartetData.tree
  simp only [rationalTreeAmplitude]
  simp only [rationalTreeFrequency_cast]
  simp only [RationalTreeData.frequency, treeLeafProduct]
  unfold rationalQuartetPairsValue
  dsimp only
  by_cases hv : reconstructedEntry (Q.s : ZMod p) Q.sL Q.sR Q.u
      ((XL * Q.CL * (m₁ * m₂) : (ZMod p)ˣ) : ZMod p)
      ((XR * Q.CR * (m₃ * m₄) : (ZMod p)ˣ) : ZMod p) = 0
  · simp only [hv, dite_true]
  · simp only [hv, dite_false]
    let V : (ZMod p)ˣ := Units.mk0 _ hv
    have hL := rationalTreeAmplitude_cast g D Q.left_product
      (.node Q.sL Q.C₁ Q.C₂ Q.uL (.leaf Q.s₁ (Q.uL * Q.C₁))
        (.leaf Q.s₂ (Q.uL * Q.C₂))) V XL (cL, !cL) (m₁, m₂)
    have hR := rationalTreeAmplitude_cast g D Q.right_product
      (.node Q.sR Q.C₃ Q.C₄ Q.uR (.leaf Q.s₃ (Q.uR * Q.C₃))
        (.leaf Q.s₄ (Q.uR * Q.C₄))) V XR (cR, !cR) (m₃, m₄)
    change rationalTreeAmplitude g D (n := 1) _ V XL (cL, !cL) (m₁, m₂) *
      rationalTreeAmplitude g D (n := 1) _ V XR (cR, !cR) (m₃, m₄) = _
    rw [hL, hR, rationalTreeAmplitude_pair_conjugation, rationalTreeAmplitude_pair_conjugation]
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
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/MixedQuartetCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem rationalQuartetPairsValue_oriented {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (XL XR m₁ m₂ m₃ m₄ : (ZMod p)ˣ) (left right : Bool) :
    rationalQuartetPairsValue g h D Q XL XR m₁ m₂ m₃ m₄ =
      quartetRatioValue (orientedPairBase g left) (orientedPairBase h right) left right
        (rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR ((m₁ * m₂) * (m₃ * m₄)))
        (quartetLeftParameter D Q XL XR ((m₁ * m₂) * (m₃ * m₄)) left m₁ m₂)
        (quartetRightParameter D Q XL XR ((m₁ * m₂) * (m₃ * m₄)) right m₃ m₄)
        ((Q.sL / Q.sR) * ((XR * Q.CR * (m₃ * m₄)) / (XL * Q.CL * (m₁ * m₂)))) := by
  let HL := XL * Q.CL * (m₁ * m₂)
  let HR := XR * Q.CR * (m₃ * m₄)
  let v := reconstructedEntry (Q.s : ZMod p) Q.sL Q.sR Q.u HL HR
  let y := rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR ((m₁ * m₂) * (m₃ * m₄))
  let t := (Q.sL / Q.sR) * (HR / HL)
  have ht : ((Q.sL : ZMod p) / Q.sR) * ((HR : ZMod p) / HL) = (t : ZMod p) := by
    simp only [t, Units.val_mul, Units.val_div_eq_div_val]
  have hparent : parentArgument (Q.s : ZMod p) D HL HR = (y : ZMod p) := by
    simp only [parentArgument, y, rationalTreeArgument, HL, HR,
      Units.val_div_eq_div_val, Units.val_mul]
    congr 1
    ring
  have hzero : v = 0 ↔ t = 1 := by
    have hz := reconstructedEntry_zero_iff_ratio_one (Q.s : ZMod p) Q.sL Q.sR Q.u HL HR
      (Units.ne_zero Q.s) (Units.ne_zero Q.sR) (Units.ne_zero Q.u) (Units.ne_zero HL)
    rw [ht] at hz
    exact ⟨fun h => Units.ext (hz.mp h),
      fun h => hz.mpr (congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) h)⟩
  change (if hv : v = 0 then 0 else _) =
    quartetRatioValue (orientedPairBase g left) (orientedPairBase h right) left right y _ _ t
  by_cases hv : v = 0
  · simp [hv, quartetRatioValue, ratioTest, hzero.mp hv]
  · simp only [hv, dite_false]
    let V : (ZMod p)ˣ := Units.mk0 v hv
    let d := rationalTreeArgument Q.sL (Q.u * Q.CL) D V XL (m₁ * m₂)
    let e := rationalTreeArgument Q.sR (Q.u * Q.CR) D V XR (m₃ * m₄)
    have hdiff : (d : ZMod p) - e = y := by
      dsimp [d, e]
      rw [rationalTreeArgument_child, rationalTreeArgument_child]
      rw [tree_child_difference (Q.s : ZMod p) Q.sL Q.sR D Q.u HL HR V
        (Units.ne_zero D) (Units.ne_zero Q.u) (Units.ne_zero HL) (Units.ne_zero HR)
        (Units.ne_zero V) (reconstructedEntry_relation (Q.s : ZMod p) Q.sL Q.sR Q.u HL HR
          (Units.ne_zero Q.s) (Units.ne_zero Q.u))]
      exact hparent
    have hde : d / e = t := by
      apply Units.ext
      rw [Units.val_div_eq_div_val]
      dsimp [d, e]
      rw [rationalTreeArgument_child, rationalTreeArgument_child]
      exact (tree_child_ratio (Q.sL : ZMod p) Q.sR D Q.u HL HR V
        (Units.ne_zero Q.sR) (Units.ne_zero D) (Units.ne_zero Q.u) (Units.ne_zero HL)
        (Units.ne_zero HR) (Units.ne_zero V)).trans ht
    change fieldBottomPairValue g d _ * fieldBottomPairValue h e _ = _
    rw [quartet_left_oriented_value g D Q V XL XR m₁ m₂ m₃ m₄ left,
      quartet_right_oriented_value h D Q V XL XR m₁ m₂ m₃ m₄ right]
    have h := quartetRatioValue_at_difference (orientedPairBase g left) (orientedPairBase h right)
      left right y d e
      (quartetLeftParameter D Q XL XR ((m₁ * m₂) * (m₃ * m₄)) left m₁ m₂)
      (quartetRightParameter D Q XL XR ((m₁ * m₂) * (m₃ * m₄)) right m₃ m₄) hdiff
    rw [hde] at h
    exact h.symm

end Ostmann

end OAI

end
