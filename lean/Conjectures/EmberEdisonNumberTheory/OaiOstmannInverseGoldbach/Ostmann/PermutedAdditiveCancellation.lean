import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TwistCauchy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquareCharacterMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CosecantRowSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PivotLossBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SampleEqualityPatterns
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityKernelPacking
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterTargetGaps
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DirectedPrimePhase

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetFourier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

theorem weightedCharacterSum_norm_le {p : ℕ} [Fact p.Prime]
    (w : ZMod p → ℝ) (hw : ∀ b, 0 ≤ w b)
    (χ : MulChar (ZMod p) ℂ) (a : ZMod p) :
    ‖weightedCharacterSum w χ a‖ ≤ ∑ b : ZMod p, w b := by
  unfold weightedCharacterSum
  calc
    _ ≤ ∑ b : ZMod p, ‖(w b : ℂ) * χ (a - b)‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro b _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw b)]
      exact mul_le_of_le_one_right (hw b) (norm_mulChar_le_one χ (a - b))

theorem nonprincipal_fourier_norm_sq_le {p : ℕ} [Fact p.Prime]
    (f : ZMod p → ℂ) (w : ZMod p → ℝ)
    (hf : ∀ b, additiveFourier f b = (w b : ℂ)) (hw : ∀ b, 0 ≤ w b)
    (J : ℝ) (hJ : (∑ b : ZMod p, w b) ≤ J)
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (a : ZMod p) :
    ‖additiveFourier (fun x => f x * χ x) a‖ ^ 2 ≤ (p : ℝ)⁻¹ * J ^ 2 := by
  have hm := (weightedCharacterSum_norm_le w hw χ⁻¹ a).trans hJ
  have hfour : ‖additiveFourier (fun x => f x * χ x) a‖ ^ 4 ≤
      ((p : ℝ)⁻¹) ^ 2 * J ^ 4 := by
    rw [additiveFourier_character_norm_four f w hf χ hχ a]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm 4) (sq_nonneg _)
  have hp : 0 ≤ (p : ℝ)⁻¹ * J ^ 2 := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) (sq_nonneg J)
  apply (sq_le_sq₀ (sq_nonneg _) hp).mp
  convert hfour using 1 <;> ring

theorem friendly_fourier_sum_le {p : ℕ} [Fact p.Prime]
    (P Q : MulChar (ZMod p) ℂ → ZMod p → ℂ)
    (δ C : ℝ) (hδ : 0 ≤ δ)
    (hP : ∀ (η : MulChar (ZMod p) ℂ) (a : ZMod p),
      (∑ χ : MulChar (ZMod p) ℂ,
        ‖additiveFourier (fun x => P χ x * χ x * η x) a‖ ^ 2) ≤ δ)
    (hQ : (∑ ψ : MulChar (ZMod p) ℂ, ∑ a : ZMod p, ‖additiveFourier (Q ψ) a‖ ^ 2) ≤ C)
    (η : MulChar (ZMod p) ℂ → MulChar (ZMod p) ℂ) :
    (∑ a : ZMod p, ∑ ψ : MulChar (ZMod p) ℂ, ∑ χ : MulChar (ZMod p) ℂ,
      ‖additiveFourier (fun x => P χ x * χ x * η ψ x) a‖ ^ 2 *
        ‖additiveFourier (Q ψ) (-a)‖ ^ 2) ≤ δ * C := by
  have hneg (ψ : MulChar (ZMod p) ℂ) :
      (∑ a : ZMod p, ‖additiveFourier (Q ψ) (-a)‖ ^ 2) =
        ∑ a : ZMod p, ‖additiveFourier (Q ψ) a‖ ^ 2 :=
    (Equiv.neg (ZMod p)).bijective.sum_comp (fun a => ‖additiveFourier (Q ψ) a‖ ^ 2)
  calc
    _ ≤ ∑ a : ZMod p, ∑ ψ : MulChar (ZMod p) ℂ,
        δ * ‖additiveFourier (Q ψ) (-a)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro ψ _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hP (η ψ) a) (sq_nonneg _)
    _ = δ * (∑ ψ : MulChar (ZMod p) ℂ, ∑ a : ZMod p,
        ‖additiveFourier (Q ψ) a‖ ^ 2) := by
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [hneg]
    _ ≤ δ * C := mul_le_mul_of_nonneg_left hQ hδ

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/FieldPairMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

@[simp] theorem fieldBottomPairValue_zero_difference {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (t : ZMod p) : fieldBottomPairValue g 0 t = 0 := by
  simp [fieldBottomPairValue]

@[simp] theorem fieldBottomPairValue_zero_ratio {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (d : ZMod p) : fieldBottomPairValue g d 0 = 0 := by
  by_cases hd : d = 0 <;> simp [fieldBottomPairValue, hd]

theorem fieldBottomPairValue_units {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (d t : (ZMod p)ˣ) :
    fieldBottomPairValue g d t = bottomPairValue g d t := by
  simp [fieldBottomPairValue, Units.ne_zero, Units.mk0_val]

noncomputable def fieldPairMoment {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (d : ZMod p) : ℝ :=
  (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
    ∑ t : (ZMod p)ˣ, ‖fieldBottomPairValue g d t‖ ^ 2

@[simp] theorem fieldPairMoment_zero {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) : fieldPairMoment g 0 = 0 := by
  simp [fieldPairMoment]

theorem fieldPairMoment_nonneg {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (d : ZMod p) : 0 ≤ fieldPairMoment g d := by
  unfold fieldPairMoment
  positivity

theorem fieldPairMoment_eq_difference {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0) (d : (ZMod p)ˣ) :
    fieldPairMoment g d =
      differenceMajorant (fun x => ‖g x‖ ^ 2) (fun x => ‖g x‖ ^ 2) d := by
  unfold fieldPairMoment differenceMajorant differenceMoment
  simp_rw [fieldBottomPairValue_units]
  congr 1
  have h := pair_ratio_sum_eq d (fun x => ‖g x‖ ^ 2) (fun x => ‖g x‖ ^ 2)
    (by simp [hg]) (by simp [hg])
  convert h using 1
  apply Finset.sum_congr rfl
  intro t _
  unfold bottomPairValue
  split_ifs <;> simp [mul_pow]

theorem fieldPairMoment_mean_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ)) :
    (∑ d : ZMod p, fieldPairMoment g d) / (Fintype.card (ZMod p)ˣ : ℝ) ≤
      ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 := by
  rw [← sum_units_eq_sum_of_zero _ (fieldPairMoment_zero g)]
  simp_rw [fieldPairMoment_eq_difference g hg]
  apply (mean_differenceMajorant_le (fun x => ‖g x‖ ^ 2) (fun x => ‖g x‖ ^ 2)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)).trans
  rw [← pow_two]
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_right henergy (Nat.cast_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/RatioParseval.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

open scoped OAI.Ostmann.CharacterInstances

noncomputable def ratioTest {p : ℕ} [Fact p.Prime]
    (F : ZMod p → ℂ) (y : (ZMod p)ˣ) (t : (ZMod p)ˣ) : ℂ :=
  if t = 1 then 0 else F ((y : ZMod p) * (t : ZMod p) / ((t : ZMod p) - 1))

noncomputable def ratioDifferenceTransform {p : ℕ} [Fact p.Prime]
    (F : ZMod p → ℂ) (y : (ZMod p)ˣ) (ν : MulChar (ZMod p) ℂ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ d : ZMod p, F d * ν (d / (d - y))

theorem ratioTest_sum {p : ℕ} [Fact p.Prime]
    {R : Type*} [AddCommMonoid R] (F : ZMod p → R)
    (y : (ZMod p)ˣ) (h0 : F 0 = 0) (hy : F y = 0) :
    (∑ t : (ZMod p)ˣ, if t = 1 then 0 else
      F ((y : ZMod p) * (t : ZMod p) / ((t : ZMod p) - 1))) = ∑ d : ZMod p, F d := by
  let e : ZMod p ≃ ZMod p :=
    (Function.Involutive.toPerm _ ratioInvolution_involutive).trans
      (Equiv.mulLeft₀ (y : ZMod p) (Units.ne_zero y))
  have he (t : (ZMod p)ˣ) : (if t = 1 then 0 else
      F ((y : ZMod p) * (t : ZMod p) / ((t : ZMod p) - 1))) = F (e t) := by
    by_cases ht : t = 1
    · simp [ht, e, ratioInvolution, hy]
    · have ht' : (t : ZMod p) ≠ 1 := fun h => ht (Units.ext h)
      simp [ht, ht', e, ratioInvolution, mul_div_assoc]
  simp_rw [he]
  have he0 : F (e 0) = 0 := by simp [e, ratioInvolution, h0]
  rw [sum_units_eq_sum_of_zero (fun t => F (e t)) he0]
  exact e.sum_comp F

theorem ratioDifferenceTransform_eq_mellin {p : ℕ} [Fact p.Prime]
    (F : ZMod p → ℂ) (y : (ZMod p)ˣ) (h0 : F 0 = 0) (hy : F y = 0)
    (ν : MulChar (ZMod p) ℂ) :
    ratioDifferenceTransform F y ν =
      ((Fintype.card (ZMod p)ˣ : ℂ) / (p : ℂ)) *
        mellinCoefficient (ratioTest F y) ν⁻¹ := by
  have hsum := ratioTest_sum (fun d => F d * ν (d / (d - y))) y
    (by simp [h0]) (by simp [hy])
  have hterm (t : (ZMod p)ˣ) : (if t = 1 then 0 else
      F ((y : ZMod p) * (t : ZMod p) / ((t : ZMod p) - 1)) *
        ν (((y : ZMod p) * (t : ZMod p) / ((t : ZMod p) - 1)) /
          ((y : ZMod p) * (t : ZMod p) / ((t : ZMod p) - 1) - y))) =
      ratioTest F y t * conj (ν⁻¹ t) := by
    by_cases ht : t = 1
    · simp [ht, ratioTest]
    · have ht' : (t : ZMod p) ≠ 1 := fun h => ht (Units.ext h)
      have hden : (t : ZMod p) - 1 ≠ 0 := sub_ne_zero.mpr ht'
      have he : ((y : ZMod p) * (t : ZMod p) / ((t : ZMod p) - 1)) /
          ((y : ZMod p) * (t : ZMod p) / ((t : ZMod p) - 1) - y) = t := by
        have hd := pair_coordinate_difference (y : ZMod p) (t : ZMod p) ht'
        rw [show (y : ZMod p) * (t : ZMod p) / ((t : ZMod p) - 1) - y =
          (y : ZMod p) / ((t : ZMod p) - 1) by linear_combination hd]
        field_simp
      have hn : conj (ν⁻¹ t) = ν t := by
        rw [MulChar.inv_apply_eq_inv', Complex.inv_eq_conj (norm_mulChar_unit ν t)]
        simp
      simp only [ht, ite_false, ratioTest, he, hn]
  simp_rw [hterm] at hsum
  unfold ratioDifferenceTransform mellinCoefficient
  rw [← hsum]
  have hU : (Fintype.card (ZMod p)ˣ : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem ratioDifferenceTransform_parseval {p : ℕ} [Fact p.Prime]
    (F : ZMod p → ℂ) (y : (ZMod p)ˣ) (h0 : F 0 = 0) (hy : F y = 0) :
    (∑ ν : MulChar (ZMod p) ℂ, ‖ratioDifferenceTransform F y ν‖ ^ 2) =
      (Fintype.card (ZMod p)ˣ : ℝ) / (p : ℝ) ^ 2 * ∑ d : ZMod p, ‖F d‖ ^ 2 := by
  simp_rw [ratioDifferenceTransform_eq_mellin F y h0 hy, norm_mul, norm_div,
    Complex.norm_natCast, mul_pow]
  rw [← Finset.mul_sum]
  have hinv := (Equiv.inv (MulChar (ZMod p) ℂ)).bijective.sum_comp
    (fun ν => ‖mellinCoefficient (ratioTest F y) ν‖ ^ 2)
  change (∑ ν : MulChar (ZMod p) ℂ, ‖mellinCoefficient (ratioTest F y) ν⁻¹‖ ^ 2) =
    ∑ ν : MulChar (ZMod p) ℂ, ‖mellinCoefficient (ratioTest F y) ν‖ ^ 2 at hinv
  rw [hinv, mellin_parseval]
  have hsum := ratioTest_sum (fun d => ‖F d‖ ^ 2) y (by simp [h0]) (by simp [hy])
  have hnorm (t : (ZMod p)ˣ) : ‖ratioTest F y t‖ ^ 2 =
      if t = 1 then 0 else ‖F ((y : ZMod p) * (t : ZMod p) / ((t : ZMod p) - 1))‖ ^ 2 := by
    unfold ratioTest
    split_ifs <;> simp
  simp_rw [hnorm]
  rw [hsum]
  have hU : (Fintype.card (ZMod p)ˣ : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetTotalMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

theorem quartetParameterValue_sum_characters {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (left right : Bool) (y : (ZMod p)ˣ) (z t : (ZMod p)ˣ) :
    (∑ ν : MulChar (ZMod p) ℂ, ‖quartetParameterValue g h left right ν y z t‖ ^ 2) =
      (Fintype.card (ZMod p)ˣ : ℝ) / (p : ℝ) ^ 2 *
        ∑ d : ZMod p,
          ‖fieldBottomPairValue g d (quartetLeftRatio left z d (d - y))‖ ^ 2 *
          ‖fieldBottomPairValue h (d - y) (quartetRightRatio right t d (d - y))‖ ^ 2 := by
  have hh := ratioDifferenceTransform_parseval
    (fun d => fieldBottomPairValue g d (quartetLeftRatio left z d (d - y)) *
      fieldBottomPairValue h (d - y) (quartetRightRatio right t d (d - y)))
      y (by simp) (by simp)
  simpa only [quartetParameterValue, ratioDifferenceTransform, norm_mul, mul_pow] using hh

theorem fieldPairMoment_parameter_average {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (friendly : Bool) (d e : (ZMod p)ˣ) :
    (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
      (∑ z : (ZMod p)ˣ,
        ‖fieldBottomPairValue g d (quartetLeftRatio friendly z d e)‖ ^ 2) =
      fieldPairMoment g d := by
  let a := if friendly then d else e⁻¹
  have he (z : (ZMod p)ˣ) : quartetLeftRatio friendly z d e = ((z * a : (ZMod p)ˣ) : ZMod p) := by
    cases friendly
    · change (z : ZMod p) / e = ((z * e⁻¹ : (ZMod p)ˣ) : ZMod p)
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
    · rfl
  simp_rw [he]
  unfold fieldPairMoment
  congr 1
  exact (Equiv.mulRight a).bijective.sum_comp (fun z => ‖fieldBottomPairValue g d z‖ ^ 2)

theorem quartet_pair_parameter_average {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (left right : Bool) (d e : ZMod p) :
    (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
      (∑ z : (ZMod p)ˣ, (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
        ∑ t : (ZMod p)ˣ,
          ‖fieldBottomPairValue g d (quartetLeftRatio left z d e)‖ ^ 2 *
          ‖fieldBottomPairValue h e (quartetRightRatio right t d e)‖ ^ 2) =
      fieldPairMoment g d * fieldPairMoment h e := by
  by_cases hd : d = 0
  · simp [hd]
  by_cases he : e = 0
  · simp [he]
  let D : (ZMod p)ˣ := Units.mk0 d hd
  let E : (ZMod p)ˣ := Units.mk0 e he
  have hL := fieldPairMoment_parameter_average g left D E
  have hR := fieldPairMoment_parameter_average h right E D
  change (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
      (∑ z : (ZMod p)ˣ, (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
        ∑ t : (ZMod p)ˣ,
          ‖fieldBottomPairValue g D (quartetLeftRatio left z D E)‖ ^ 2 *
          ‖fieldBottomPairValue h E (quartetLeftRatio right t E D)‖ ^ 2) =
      fieldPairMoment g D * fieldPairMoment h E
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  rw [← hL, ← hR]
  ring

noncomputable def quartetParameterMoment {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (left right : Bool) (ν : MulChar (ZMod p) ℂ) (y : ZMod p) : ℝ :=
  (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
    (∑ z : (ZMod p)ˣ, (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
      ∑ t : (ZMod p)ˣ, ‖quartetParameterValue g h left right ν y z t‖ ^ 2)

theorem quartetParameterMoment_nonneg {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (left right : Bool) (ν : MulChar (ZMod p) ℂ) (y : ZMod p) :
    0 ≤ quartetParameterMoment g h left right ν y := by
  unfold quartetParameterMoment
  positivity

theorem sum_quartetParameterMoment {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (left right : Bool) (y : (ZMod p)ˣ) :
    (∑ ν : MulChar (ZMod p) ℂ, quartetParameterMoment g h left right ν y) =
      (Fintype.card (ZMod p)ˣ : ℝ) / (p : ℝ) ^ 2 *
        differenceMoment (fieldPairMoment g) (fieldPairMoment h) y := by
  let U : ℝ := Fintype.card (ZMod p)ˣ
  let K : ℝ := U / (p : ℝ) ^ 2
  let A (ν : MulChar (ZMod p) ℂ) (z t : (ZMod p)ˣ) :=
    ‖quartetParameterValue g h left right ν y z t‖ ^ 2
  let B (d : ZMod p) (z t : (ZMod p)ˣ) :=
    ‖fieldBottomPairValue g d (quartetLeftRatio left z d (d - y))‖ ^ 2 *
      ‖fieldBottomPairValue h (d - y) (quartetRightRatio right t d (d - y))‖ ^ 2
  change (∑ ν, U⁻¹ * ∑ z, U⁻¹ * ∑ t, A ν z t) = _
  calc
    _ = U⁻¹ * ∑ z, U⁻¹ * ∑ t, ∑ ν, A ν z t := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_comm]
    _ = U⁻¹ * ∑ z, U⁻¹ * ∑ t, K * ∑ d, B d z t := by
      congr 1
      apply Finset.sum_congr rfl
      intro z _
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      exact quartetParameterValue_sum_characters g h left right y z t
    _ = K * ∑ d, U⁻¹ * ∑ z, U⁻¹ * ∑ t, B d z t := by
      simp only [Finset.mul_sum]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod p)ˣ))
        (t := (Finset.univ : Finset (ZMod p)))]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      exact quartet_pair_parameter_average g h left right d (d - y)

theorem quartetParameterMoment_total_mean_le {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (hg : g 0 = 0) (hh : h 0 = 0)
    (heg : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (heh : (∑ x : ZMod p, ‖h x‖ ^ 2) ≤ (p : ℝ)) (left right : Bool) :
    (∑ ν : MulChar (ZMod p) ℂ, (∑ y : (ZMod p)ˣ,
      quartetParameterMoment g h left right ν y) / (Fintype.card (ZMod p)ˣ : ℝ)) ≤
        ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 := by
  let U : ℝ := Fintype.card (ZMod p)ˣ
  have hU : 0 < U := by dsimp [U]; exact_mod_cast Fintype.card_pos
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hmean := mean_differenceMajorant_le (fieldPairMoment g) (fieldPairMoment h)
    (fieldPairMoment_nonneg g) (fieldPairMoment_nonneg h)
  have hgm := fieldPairMoment_mean_le g hg heg
  have hhm := fieldPairMoment_mean_le h hh heh
  calc
    _ = (U ^ 2 / (p : ℝ) ^ 2) *
        ((∑ y : (ZMod p)ˣ,
          differenceMajorant (fieldPairMoment g) (fieldPairMoment h) y) / U) := by
      simp only [Finset.sum_div]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_div, sum_quartetParameterMoment]
      simp only [differenceMajorant, ← Finset.mul_sum]
      change _ = U ^ 2 / (p : ℝ) ^ 2 * ((U⁻¹ * _) / U)
      field_simp
    _ ≤ (U ^ 2 / (p : ℝ) ^ 2) *
        (((∑ d : ZMod p, fieldPairMoment g d) / U) *
          ((∑ d : ZMod p, fieldPairMoment h d) / U)) :=
      mul_le_mul_of_nonneg_left hmean (by positivity)
    _ ≤ (U ^ 2 / (p : ℝ) ^ 2) * (((p : ℝ) / U) ^ 2 * ((p : ℝ) / U) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hgm hhm
        (div_nonneg (Finset.sum_nonneg fun d _ => fieldPairMoment_nonneg h d) hU.le)
        (sq_nonneg _)
    _ = _ := by dsimp [U]; field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/AnchorOneSidedEdge.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem changed_anchor_code_one_sided (ε ε' c c' : ℤ)
    (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1)
    (hc : c = 1 ∨ c = -1) (hc' : c' = 1 ∨ c' = -1) (hne : c ≠ c') :
    ((ε * c - ε' * c' = 2 ∨ ε * c - ε' * c' = -2) ∧ ε - ε' = 0) ∨
      (ε * c - ε' * c' = 0 ∧ (ε - ε' = 2 ∨ ε - ε' = -2)) := by
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;> norm_num at *

theorem signed_square_nonprincipal {p : ℕ} (χ : DirichletCharacter ℂ p)
    (hχ : χ ^ 2 ≠ 1) (e : ℤ) (he : e = 2 ∨ e = -2) : χ ^ e ≠ 1 := by
  rcases he with rfl | rfl
  · simpa only [zpow_ofNat] using hχ
  · intro h
    have hinv := congrArg Inv.inv h
    simp only [zpow_neg, inv_inv, inv_one, zpow_ofNat] at hinv
    exact hχ hinv


theorem changed_anchor_code_characters {p q : ℕ}
    (χanchor : DirichletCharacter ℂ p) (χbulk : DirichletCharacter ℂ q)
    (hanchor : χanchor ^ 2 ≠ 1) (hbulk : χbulk ^ 2 ≠ 1)
    (ε ε' c c' : ℤ) (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1)
    (hc : c = 1 ∨ c = -1) (hc' : c' = 1 ∨ c' = -1) (hne : c ≠ c') :
    (χanchor ^ (ε * c - ε' * c') ≠ 1 ∧ ε - ε' = 0) ∨
      (ε * c - ε' * c' = 0 ∧ χbulk ^ (ε - ε') ≠ 1) := by
  rcases changed_anchor_code_one_sided ε ε' c c' hε hε' hc hc' hne with h | h
  · exact Or.inl ⟨signed_square_nonprincipal χanchor hanchor _ h.1, h.2⟩
  · exact Or.inr ⟨h.1, signed_square_nonprincipal χbulk hbulk _ h.2⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PermutedAdditiveCancellation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

theorem tupleCofactor_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (p : J → ℕ) (hp : ∀ j, p j ≠ 0) (i : I) :
    tupleCofactor (fun i => p (e i)) i = tupleCofactor p (e i) := by
  apply mul_left_cancel₀ (hp (e i))
  calc
    _ = ∏ j, p (e j) := tupleCofactor_mul _ i
    _ = ∏ j, p j := e.prod_comp p
    _ = _ := (tupleCofactor_mul p (e i)).symm

noncomputable def primeTupleAdditivePhase {I : Type*} [Fintype I]
    (p : I → ℕ) (hp : ∀ i, p i ≠ 0) (t : ∀ p : ℕ, ZMod p) (v : ℤ) : ℂ := by
  let : ∀ i, NeZero (p i) := fun i => ⟨hp i⟩
  exact ∏ i, ZMod.stdAddChar (t (p i) * ((tupleCofactor p i : ZMod (p i))⁻¹ * (v : ZMod (p i))))

theorem primeTupleAdditivePhase_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (p : J → ℕ) (hp : ∀ j, p j ≠ 0) (t : ∀ p : ℕ, ZMod p) (v : ℤ) :
    primeTupleAdditivePhase (fun i => p (e i)) (fun i => hp (e i)) t v =
      primeTupleAdditivePhase p hp t v := by
  let : ∀ j, NeZero (p j) := fun j => ⟨hp j⟩
  unfold primeTupleAdditivePhase
  simp_rw [tupleCofactor_equiv e p hp]
  exact e.prod_comp (fun j => (ZMod.stdAddChar
    (t (p j) * ((tupleCofactor p j : ZMod (p j))⁻¹ * (v : ZMod (p j)))) : ℂ))

theorem primeTupleAdditivePhase_norm {I : Type*} [Fintype I]
    (p : I → ℕ) (hp : ∀ i, p i ≠ 0) (t : ∀ p : ℕ, ZMod p) (v : ℤ) :
    ‖primeTupleAdditivePhase p hp t v‖ = 1 := by
  unfold primeTupleAdditivePhase
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro i _
  simp only [ZMod.stdAddChar_apply, Circle.norm_coe]


theorem permuted_additive_phase_cancel {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (p : J → ℕ) (hp : ∀ j, p j ≠ 0) (t : ∀ p : ℕ, ZMod p) (v : ℤ)
    (W₁ W₂ : ℂ) :
    (primeTupleAdditivePhase (fun i => p (e i)) (fun i => hp (e i)) t v * W₁) *
      conj (primeTupleAdditivePhase p hp t v * W₂) = W₁ * conj W₂ := by
  rw [primeTupleAdditivePhase_equiv, map_mul]
  have he : primeTupleAdditivePhase p hp t v * conj (primeTupleAdditivePhase p hp t v) = 1 := by
    rw [Complex.mul_conj', primeTupleAdditivePhase_norm]
    norm_num
  calc
    _ = (primeTupleAdditivePhase p hp t v * conj (primeTupleAdditivePhase p hp t v)) *
      (W₁ * conj W₂) := by ring
    _ = _ := by rw [he, one_mul]

end Ostmann

end OAI

end
