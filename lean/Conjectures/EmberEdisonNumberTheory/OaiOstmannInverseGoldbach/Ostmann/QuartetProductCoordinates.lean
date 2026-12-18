import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiberProjection
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetTreeData
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.UntouchedQuartetBound
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteActionAverage
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetCutConjugations

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/ConcreteQuartetFourier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

noncomputable def twoBadQuartetError (p : ℕ) [Fact p.Prime] (ε : ℝ) : ℝ :=
  let U : ℝ := Fintype.card (ZMod p)ˣ
  let C : ℝ := p / U
  (2 * (U / p) * (C ^ 2 * ε ^ 2) * (2 * C) + 3 * (U / (p : ℝ) ^ 2) * C ^ 4) +
    2 * ((p : ℝ)⁻¹ * C ^ 2) * (2 * C) +
      (C * ε ^ 2 + (p : ℝ)⁻¹ * C) ^ 2 * (C ^ 2 * ε ^ 2)

theorem twoBadQuartetError_nonneg (p : ℕ) [Fact p.Prime] (ε : ℝ) :
    0 ≤ twoBadQuartetError p ε := by unfold twoBadQuartetError; positivity

theorem concrete_two_bad_fourier_le {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (hg : g 0 = 0) (hh : h 0 = 0)
    (heg : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (heh : (∑ x : ZMod p, ‖h x‖ ^ 2) ≤ (p : ℝ))
    (ε : ℝ) (hε : 0 ≤ ε) (hfg : MixedFourierBound g ε) (hfh : MixedFourierBound h ε)
    (ν : MulChar (ZMod p) ℂ) :
    quartetFourierEnergy (pairAutocorrelation g) (pairAutocorrelation h) false false ν ≤
      twoBadQuartetError p ε := by
  let U : ℝ := Fintype.card (ZMod p)ˣ
  let C : ℝ := p / U
  let w (f : ZMod p → ℂ) (χ : MulChar (ZMod p) ℂ) (a : ZMod p) : ℝ :=
    C * ‖additiveFourier (characterTwist f χ) a‖ ^ 2
  have hweight (f : ZMod p → ℂ) (χ : MulChar (ZMod p) ℂ) (a : ZMod p) :
      additiveFourier (pairAutocorrelation f χ) a = (w f χ a : ℂ) :=
    pairAutocorrelation_fourier_formula f χ a
  have hn (f : ZMod p → ℂ) (χ : MulChar (ZMod p) ℂ) (a : ZMod p) : 0 ≤ w f χ a := by
    dsimp [w, C, U]
    positivity
  have hmass (f : ZMod p → ℂ) (he : (∑ x : ZMod p, ‖f x‖ ^ 2) ≤ (p : ℝ))
      (χ : MulChar (ZMod p) ℂ) : (∑ a : ZMod p, w f χ a) ≤ C :=
    pairAutocorrelation_weight_mass_le f χ he
  have hmax (χ : MulChar (ZMod p) ℂ) (a : ZMod p) : w g χ a ≤ C * ε ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by dsimp [C, U]; positivity)
    exact (sq_le_sq₀ (norm_nonneg _) hε).mpr (hfg.characterTwist χ a)
  have hrow (f : ZMod p → ℂ) (he : (∑ x : ZMod p, ‖f x‖ ^ 2) ≤ (p : ℝ))
      (hf : MixedFourierBound f ε) (χ : MulChar (ZMod p) ℂ) :
      (∑ a : ZMod p, w f χ a ^ 2) ≤ C ^ 2 * ε ^ 2 := by
    have hb := pairAutocorrelation_fourier_energy_le f χ ε hε hf he
    simpa only [hweight, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hb
  have htotal (f : ZMod p → ℂ) (hf : f 0 = 0)
      (he : (∑ x : ZMod p, ‖f x‖ ^ 2) ≤ (p : ℝ)) :
      (∑ χ : MulChar (ZMod p) ℂ, ∑ a : ZMod p, w f χ a ^ 2) ≤ 2 * C := by
    have hb := pairAutocorrelation_total_fourier_energy_le f hf he
    simpa only [hweight, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hb
  have hb := two_bad_spectrum_sum_le (pairAutocorrelation g) (pairAutocorrelation h)
    (w g) (w h) (hweight g) (hweight h) (hn g) (hn h)
    C (C * ε ^ 2) (C ^ 2 * ε ^ 2) (2 * C) (by positivity)
    (hmass g heg) (hmass h heh) hmax (hrow g heg hfg) (hrow h heh hfh)
    (htotal g hg heg) (htotal h hh heh) ν
  simpa only [quartetFourierEnergy, quartetLeftTwist, quartetRightTwist,
    Bool.false_eq_true, ite_false, mul_one, twoBadQuartetError] using hb

noncomputable def friendlyQuartetError (p : ℕ) [Fact p.Prime] (ε : ℝ) : ℝ :=
  2 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 *
    (ε ^ 4 + Real.sqrt (3 / (p : ℝ)))

theorem friendlyQuartetError_nonneg (p : ℕ) [Fact p.Prime] (ε : ℝ) :
    0 ≤ friendlyQuartetError p ε := by unfold friendlyQuartetError; positivity

theorem concrete_left_friendly_fourier_le {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (hg : g 0 = 0) (hh : h 0 = 0)
    (heg : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (heh : (∑ x : ZMod p, ‖h x‖ ^ 2) ≤ (p : ℝ))
    (ε : ℝ) (hfg : MixedFourierBound g ε) (right : Bool) (ν : MulChar (ZMod p) ℂ) :
    quartetFourierEnergy (pairAutocorrelation g) (pairAutocorrelation h) true right ν ≤
      friendlyQuartetError p ε := by
  have hU : (Fintype.card (ZMod p)ˣ : ℝ) = (p : ℝ) - 1 := by
    rw [ZMod.card_units, Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one]
  have hb := left_friendly_fourier_sum_le (pairAutocorrelation g) (pairAutocorrelation h)
    (((p : ℝ) / ((p : ℝ) - 1)) * (ε ^ 4 + Real.sqrt (3 / (p : ℝ))))
    (2 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)))
    (by rw [← hU]; positivity)
    (fun η a => uniform_mellin_bound_of_fourier_bound g hg heg ε hfg η a)
    (pairAutocorrelation_total_fourier_energy_le h hh heh) right ν
  apply hb.trans_eq
  dsimp [friendlyQuartetError]
  rw [hU]
  ring

theorem concrete_quartet_fourier_le {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (hg : g 0 = 0) (hh : h 0 = 0)
    (heg : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (heh : (∑ x : ZMod p, ‖h x‖ ^ 2) ≤ (p : ℝ))
    (ε : ℝ) (hε : 0 ≤ ε) (hfg : MixedFourierBound g ε) (hfh : MixedFourierBound h ε)
    (left right : Bool) (ν : MulChar (ZMod p) ℂ) :
    quartetFourierEnergy (pairAutocorrelation g) (pairAutocorrelation h) left right ν ≤
      friendlyQuartetError p ε + twoBadQuartetError p ε := by
  cases left
  · cases right
    · exact (concrete_two_bad_fourier_le g h hg hh heg heh ε hε hfg hfh ν).trans
        (le_add_of_nonneg_left (friendlyQuartetError_nonneg p ε))
    · rw [quartetFourierEnergy_swap]
      exact (concrete_left_friendly_fourier_le h g hh hg heh heg ε hfh false ν⁻¹).trans
        (le_add_of_nonneg_right (twoBadQuartetError_nonneg p ε))
  · exact (concrete_left_friendly_fourier_le g h hg hh heg heh ε hfg right ν).trans
      (le_add_of_nonneg_right (twoBadQuartetError_nonneg p ε))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetTestSymmetries.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

open scoped OAI.Ostmann.CharacterInstances

theorem orientedPairBase_zero {p : ℕ} (g : ZMod p → ℂ) (hg : g 0 = 0) (friendly : Bool) :
    orientedPairBase g friendly 0 = 0 := by
  cases friendly <;> simp [orientedPairBase, hg]

theorem orientedPairBase_energy {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (friendly : Bool) :
    (∑ x : ZMod p, ‖orientedPairBase g friendly x‖ ^ 2) = ∑ x : ZMod p, ‖g x‖ ^ 2 := by
  cases friendly
  · simp only [orientedPairBase, Bool.false_eq_true, ite_false, Complex.norm_conj]
    exact (Equiv.neg (ZMod p)).bijective.sum_comp (fun x => ‖g x‖ ^ 2)
  · rfl

theorem MixedFourierBound.orientedPairBase {p : ℕ} [Fact p.Prime]
    {g : ZMod p → ℂ} {ε : ℝ} (hg : MixedFourierBound g ε) (friendly : Bool) :
    MixedFourierBound (orientedPairBase g friendly) ε := by
  cases friendly
  · simpa only [Ostmann.orientedPairBase, Bool.false_eq_true, ite_false,
      Units.val_neg, Units.val_one, neg_one_mul] using hg.conj.unit_mul (-1)
  · exact hg

theorem sum_units_neg {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) :
    (∑ y : (ZMod p)ˣ, f (-(y : ZMod p))) = ∑ y : (ZMod p)ˣ, f y := by
  simpa only [Equiv.neg_apply, Units.val_neg] using
    (Equiv.neg (ZMod p)ˣ).bijective.sum_comp (fun y => f y)

theorem conjugated_crossPairMajorant_mean_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (ε : ℝ) (hε : 0 ≤ ε) (hflat : MixedFourierBound g ε)
    (cL cR left right : Bool) (ρ : MulChar (ZMod p) ℂ) :
    (∑ y : (ZMod p)ˣ,
      crossPairMajorant (orientedPairBase (pairConjugate g cL) left)
        (orientedPairBase (pairConjugate g cR) right) left right ρ y) /
          (Fintype.card (ZMod p)ˣ : ℝ) ≤
      2 * (((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) *
        (friendlyQuartetError p ε + twoBadQuartetError p ε)) := by
  have he (c friendly : Bool) :
      (∑ x : ZMod p, ‖orientedPairBase (pairConjugate g c) friendly x‖ ^ 2) ≤ (p : ℝ) := by
    rw [orientedPairBase_energy]
    simpa only [norm_pairConjugate] using henergy
  apply crossPairMajorant_mean_le _ _ left right _
    (add_nonneg (friendlyQuartetError_nonneg p ε) (twoBadQuartetError_nonneg p ε))
  intro ν
  exact concrete_quartet_fourier_le _ _
    (orientedPairBase_zero _ (pairConjugate_zero g hg cL) left)
    (orientedPairBase_zero _ (pairConjugate_zero g hg cR) right)
    (he cL left) (he cR right) ε hε
    ((hflat.pairConjugate cL).orientedPairBase left)
    ((hflat.pairConjugate cR).orientedPairBase right) left right ν

theorem conjugated_crossPairMajorant_total_mean_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ)) (cL cR left right : Bool) :
    (∑ ρ : MulChar (ZMod p) ℂ, (∑ y : (ZMod p)ˣ,
      crossPairMajorant (orientedPairBase (pairConjugate g cL) left)
        (orientedPairBase (pairConjugate g cR) right) left right ρ y) /
          (Fintype.card (ZMod p)ˣ : ℝ)) ≤
      ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 := by
  have he (c friendly : Bool) :
      (∑ x : ZMod p, ‖orientedPairBase (pairConjugate g c) friendly x‖ ^ 2) ≤ (p : ℝ) := by
    rw [orientedPairBase_energy]
    simpa only [norm_pairConjugate] using henergy
  exact crossPairMajorant_total_mean_le _ _
    (orientedPairBase_zero _ (pairConjugate_zero g hg cL) left)
    (orientedPairBase_zero _ (pairConjugate_zero g hg cR) right)
    (he cL left) (he cR right) left right

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetLocalBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

inductive QuartetMovingCase where
  | cross (left right : Bool)
  | leftPair
  | rightPair

noncomputable def quartetMovingLeaves {U : Type*} [CommGroup U]
    (choice : QuartetMovingCase) (P a b r : U) : TreeLeafTuple U 2 :=
  match choice with
  | .cross left right => crossQuartetLeaves left right P a b r
  | .leftPair => samePairLeftLeaves P a b r
  | .rightPair => samePairRightLeaves P a b r

noncomputable def quartetMovingMajorant {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (cL cR : Bool) (choice : QuartetMovingCase)
    (ρ : MulChar (ZMod p) ℂ) (y : ZMod p) : ℝ :=
  match choice with
  | .cross left right =>
    8 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 *
      crossPairMajorant (orientedPairBase (pairConjugate g cL) left)
        (orientedPairBase (pairConjugate g cR) right) left right ρ⁻¹ y
  | .leftPair => 8 * samePairMajorant (fieldPairCoefficientMoment (pairConjugate g cL))
      (fieldPairMoment (pairConjugate g cR)) ρ y
  | .rightPair => 8 * samePairMajorant (fieldPairCoefficientMoment (pairConjugate g cR))
      (fieldPairMoment (pairConjugate g cL)) ρ (-y)

theorem quartetMovingMajorant_nonneg {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (cL cR : Bool) (choice : QuartetMovingCase)
    (ρ : MulChar (ZMod p) ℂ) (y : ZMod p) :
    0 ≤ quartetMovingMajorant g cL cR choice ρ y := by
  cases choice with
  | cross left right => exact mul_nonneg (by positivity) (crossPairMajorant_nonneg _ _ _ _ _ _)
  | leftPair =>
    exact mul_nonneg (by norm_num)
      (samePairMajorant_nonneg _ _ (fun _ _ => sq_nonneg _) (fieldPairMoment_nonneg _) _ _)
  | rightPair =>
    exact mul_nonneg (by norm_num)
      (samePairMajorant_nonneg _ _ (fun _ _ => sq_nonneg _) (fieldPairMoment_nonneg _) _ _)


theorem quartetMoving_coefficient_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (XL XR P : (ZMod p)ˣ) (cL cR : Bool) (choice : QuartetMovingCase)
    (ρ : MulChar (ZMod p) ℂ) :
    (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * (∑ a : (ZMod p)ˣ,
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ b : (ZMod p)ˣ,
        ‖mellinCoefficient (fun r : (ZMod p)ˣ =>
          rationalTreeAmplitude g D Q.tree XL XR ((cL, !cL), (cR, !cR))
            (quartetMovingLeaves choice P a b r)) ρ‖ ^ 2) ≤
      quartetMovingMajorant g cL cR choice ρ
        (rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P) := by
  cases choice with
  | cross left right => exact rationalQuartet_cross_held_bound_conjugation g D Q XL XR P cL cR left right ρ
  | leftPair => exact rationalQuartet_samePair_left_held_bound_conjugation g D Q XL XR P cL cR ρ
  | rightPair => exact rationalQuartet_samePair_right_held_bound_conjugation g D Q XL XR P cL cR ρ

noncomputable def quartetLocalMeanError (p : ℕ) [Fact p.Prime] (ε : ℝ) : ℝ :=
  16 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 5 * ε ^ 2 +
    16 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 3 *
      (friendlyQuartetError p ε + twoBadQuartetError p ε)

theorem quartetMovingMajorant_mean_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (ε : ℝ) (hε : 0 ≤ ε) (hflat : MixedFourierBound g ε)
    (cL cR : Bool) (choice : QuartetMovingCase) (ρ : MulChar (ZMod p) ℂ) :
    (∑ y : (ZMod p)ˣ, quartetMovingMajorant g cL cR choice ρ y) /
      (Fintype.card (ZMod p)ˣ : ℝ) ≤ quartetLocalMeanError p ε := by
  have hfirst : 0 ≤ 16 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 5 * ε ^ 2 := by positivity
  have hsecond : 0 ≤ 16 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 3 *
      (friendlyQuartetError p ε + twoBadQuartetError p ε) := by
    exact mul_nonneg (by positivity)
      (add_nonneg (friendlyQuartetError_nonneg p ε) (twoBadQuartetError_nonneg p ε))
  cases choice with
  | cross left right =>
    simp only [quartetMovingMajorant, ← Finset.mul_sum, mul_div_assoc]
    have h := mul_le_mul_of_nonneg_left
      (conjugated_crossPairMajorant_mean_le g hg henergy ε hε hflat cL cR left right ρ⁻¹)
      (show 0 ≤ 8 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 by positivity)
    apply h.trans
    dsimp [quartetLocalMeanError]
    nlinarith
  | leftPair =>
    simp only [quartetMovingMajorant, ← Finset.mul_sum, mul_div_assoc]
    have h := mul_le_mul_of_nonneg_left
      (conjugated_samePairMajorant_mean_le g hg ε hε hflat henergy cL cR ρ)
      (show (0 : ℝ) ≤ 8 by norm_num)
    apply h.trans
    dsimp [quartetLocalMeanError]
    nlinarith
  | rightPair =>
    simp only [quartetMovingMajorant, ← Finset.mul_sum, mul_div_assoc, sum_units_neg]
    have h := mul_le_mul_of_nonneg_left
      (conjugated_samePairMajorant_mean_le g hg ε hε hflat henergy cR cL ρ)
      (show (0 : ℝ) ≤ 8 by norm_num)
    apply h.trans
    dsimp [quartetLocalMeanError]
    nlinarith

theorem quartetMovingMajorant_total_mean_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (cL cR : Bool) (choice : QuartetMovingCase) :
    (∑ ρ : MulChar (ZMod p) ℂ, (∑ y : (ZMod p)ˣ,
      quartetMovingMajorant g cL cR choice ρ y) / (Fintype.card (ZMod p)ˣ : ℝ)) ≤
      8 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 4 := by
  cases choice with
  | cross left right =>
    let F (ρ : MulChar (ZMod p) ℂ) := (∑ y : (ZMod p)ˣ,
      crossPairMajorant (orientedPairBase (pairConjugate g cL) left)
        (orientedPairBase (pairConjugate g cR) right) left right ρ y) /
          (Fintype.card (ZMod p)ˣ : ℝ)
    have hinv := (Equiv.inv (MulChar (ZMod p) ℂ)).bijective.sum_comp F
    change (∑ ρ : MulChar (ZMod p) ℂ, F ρ⁻¹) = ∑ ρ : MulChar (ZMod p) ℂ, F ρ at hinv
    have h := conjugated_crossPairMajorant_total_mean_le g hg henergy cL cR left right
    change (∑ ρ : MulChar (ZMod p) ℂ, F ρ) ≤ _ at h
    simp only [quartetMovingMajorant, ← Finset.mul_sum, mul_div_assoc]
    change (8 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2) *
      (∑ ρ : MulChar (ZMod p) ℂ, F ρ⁻¹) ≤ _
    rw [hinv]
    apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
    ring
  | leftPair =>
    simp only [quartetMovingMajorant, ← Finset.mul_sum, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (conjugated_samePairMajorant_total_mean_le g hg henergy cL cR) (by norm_num)
  | rightPair =>
    simp only [quartetMovingMajorant, ← Finset.mul_sum, mul_div_assoc, sum_units_neg]
    exact mul_le_mul_of_nonneg_left
      (conjugated_samePairMajorant_total_mean_le g hg henergy cR cL) (by norm_num)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetStateBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem rationalTree_quartet_coefficient_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ 2 C) (XL XR P : (ZMod p)ˣ)
    (cL cR : Bool) (choice : QuartetMovingCase) (ρ : MulChar (ZMod p) ℂ) :
    (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * (∑ a : (ZMod p)ˣ,
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ b : (ZMod p)ˣ,
        ‖mellinCoefficient (fun r : (ZMod p)ˣ =>
          rationalTreeAmplitude g D T XL XR ((cL, !cL), (cR, !cR))
            (quartetMovingLeaves choice P a b r)) ρ‖ ^ 2) ≤
      quartetMovingMajorant g cL cR choice ρ (rationalTreeArgument T.frequency C D XL XR P) := by
  obtain ⟨Q, rfl, rfl⟩ := T.exists_quartet
  exact quartetMoving_coefficient_le g D Q XL XR P cL cR choice ρ

theorem rationalTree_quartet_secondMoment_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ 2 C) (XL XR P : (ZMod p)ˣ)
    (c : TreeLeafTuple Bool 2) :
    (Fintype.card (TreeLeafFiber (ZMod p)ˣ 2 P) : ℝ)⁻¹ *
      (∑ m : TreeLeafFiber (ZMod p)ˣ 2 P,
        ‖rationalTreeAmplitude g D T XL XR c m.1‖ ^ 2) ≤
      8 * differenceMajorant (fieldPairMoment g) (fieldPairMoment g)
        (rationalTreeArgument T.frequency C D XL XR P) := by
  obtain ⟨Q, rfl, rfl⟩ := T.exists_quartet
  exact rationalQuartet_fiber_secondMoment_le_any_conjugation g D Q XL XR P c

theorem rationalQuartetState_secondMoment_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (S : RationalQuartetState p) (P : (ZMod p)ˣ) :
    (Fintype.card (TreeLeafFiber (ZMod p)ˣ 2 P) : ℝ)⁻¹ *
      (∑ m : TreeLeafFiber (ZMod p)ˣ 2 P, ‖rationalQuartetStateAmplitude g D S m.1‖ ^ 2) ≤
      8 * differenceMajorant (fieldPairMoment g) (fieldPairMoment g)
        (rationalQuartetStateArgument D S P) :=
  rationalTree_quartet_secondMoment_le g D S.tree S.XL S.XR P S.conjugations

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CycleAction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

def cycleMultiply {I G : Type*} [CommGroup G] (sign : I → ℤ) (z : G) (m : I → G) : I → G :=
  fun i => z ^ sign i * m i

abbrev leafCycleAction {I G : Type*} [CommGroup G] (sign : I → ℤ) : MulAction G (I → G) where
  smul := cycleMultiply sign
  one_smul m := by
    change cycleMultiply sign 1 m = m
    funext i
    change (1 : G) ^ sign i * m i = m i
    simp
  mul_smul z w m := by
    change cycleMultiply sign (z * w) m = cycleMultiply sign z (cycleMultiply sign w m)
    funext i
    change (z * w) ^ sign i * m i = z ^ sign i * (w ^ sign i * m i)
    rw [mul_zpow, mul_assoc]

theorem cycleMultiply_product {I G : Type*} [CommGroup G]
    (s : Finset I) (sign : I → ℤ) (z : G) (m : I → G) :
    (∏ i ∈ s, cycleMultiply sign z m i) = z ^ (∑ i ∈ s, sign i) * ∏ i ∈ s, m i := by
  classical
  have hp : (∏ i ∈ s, z ^ sign i) = z ^ (∑ i ∈ s, sign i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [hi, ih, zpow_add]
  simp only [cycleMultiply, Finset.prod_mul_distrib, hp]

theorem cycleMultiply_preserves_product {I G : Type*} [CommGroup G]
    (s : Finset I) (sign : I → ℤ) (hs : ∑ i ∈ s, sign i = 0) (z : G) (m : I → G) :
    (∏ i ∈ s, cycleMultiply sign z m i) = ∏ i ∈ s, m i := by
  rw [cycleMultiply_product, hs, zpow_zero, one_mul]

noncomputable def cycleAverage {I G : Type*} [CommGroup G] [Fintype G]
    (sign : I → ℤ) (f : (I → G) → ℂ) (m : I → G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ z : G, f (cycleMultiply sign z m)

theorem cycleAverage_energy_le {I G : Type*} [CommGroup G] [Fintype G] [Fintype I] [DecidableEq I]
    (sign : I → ℤ) (f : (I → G) → ℂ) :
    (∑ m : I → G, ‖cycleAverage sign f m‖ ^ 2) ≤ ∑ m : I → G, ‖f m‖ ^ 2 := by
  let := leafCycleAction (G := G) sign
  exact finiteActionAverage_energy_le (G := G) f

theorem cycleAverage_block_correlation {I J G : Type*} [CommGroup G]
    [Fintype G] [Fintype I] [DecidableEq I]
    (blocks : J → Finset I) (sign : I → ℤ)
    (hs : ∀ j, ∑ i ∈ blocks j, sign i = 0)
    (f : (I → G) → ℂ) (h : (J → G) → ℂ) :
    (∑ m : I → G, cycleAverage sign f m * conj (h (fun j => ∏ i ∈ blocks j, m i))) =
      ∑ m : I → G, f m * conj (h (fun j => ∏ i ∈ blocks j, m i)) := by
  let := leafCycleAction (G := G) sign
  apply finiteActionAverage_correlation (G := G)
  intro z m
  congr 1
  funext j
  exact cycleMultiply_preserves_product (blocks j) sign (hs j) z m

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetMovingAction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

def scaleOneLeaf {U : Type*} [CommGroup U] (s : ℤ) (z m : U) : U := z ^ s * m

theorem scaleOneLeaf_mul {U : Type*} [CommGroup U] (δ s : ℤ) (z m : U) :
    scaleOneLeaf (δ * s) z m = scaleOneLeaf s (z ^ δ) m := by
  simp only [scaleOneLeaf, zpow_mul]

abbrev treeLeafScale {U : Type*} [CommGroup U] : (n : ℕ) →
    TreeLeafTuple ℤ n → U → TreeLeafTuple U n → TreeLeafTuple U n
  | 0, s, z, m => scaleOneLeaf (U := U) s z m
  | n + 1, s, z, m => (treeLeafScale n s.1 z m.1, treeLeafScale n s.2 z m.2)

def quartetMovingSign : QuartetMovingCase → TreeLeafTuple ℤ 2
  | .cross left right =>
      (((if left then (-1, 0) else (0, -1)), (if right then (1, 0) else (0, 1))) :
        (ℤ × ℤ) × (ℤ × ℤ))
  | .leftPair => (((-1, 1), (0, 0)) : (ℤ × ℤ) × (ℤ × ℤ))
  | .rightPair => (((0, 0), (-1, 1)) : (ℤ × ℤ) × (ℤ × ℤ))

theorem treeLeafTupleEquiv_scale {U : Type*} [CommGroup U] (n : ℕ)
    (s : TreeLeafTuple ℤ n) (z : U) (m : TreeLeafTuple U n) :
    treeLeafTupleEquiv U n (treeLeafScale n s z m) =
      cycleMultiply (treeLeafTupleEquiv ℤ n s) z (treeLeafTupleEquiv U n m) := by
  funext i
  induction n with
  | zero => rfl
  | succ n ih =>
    cases i with
    | inl i => exact ih s.1 m.1 i
    | inr i => exact ih s.2 m.2 i

theorem quartetMovingLeaves_scale {U : Type*} [CommGroup U]
    (choice : QuartetMovingCase) (P a b r z : U) :
    treeLeafScale 2 (quartetMovingSign choice) z (quartetMovingLeaves choice P a b r) =
      quartetMovingLeaves choice P a b (z * r) := by
  cases choice with
  | cross left right =>
    cases left <;> cases right <;>
      simp [treeLeafScale, scaleOneLeaf, quartetMovingSign, quartetMovingLeaves, crossQuartetLeaves,
        crossLeftLeaves, crossRightLeaves, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  | leftPair =>
    simp [treeLeafScale, scaleOneLeaf, quartetMovingSign, quartetMovingLeaves, samePairLeftLeaves,
      div_eq_mul_inv, mul_assoc, mul_comm]
  | rightPair =>
    simp [treeLeafScale, scaleOneLeaf, quartetMovingSign, quartetMovingLeaves, samePairRightLeaves,
      div_eq_mul_inv, mul_assoc, mul_comm]

theorem treeLeafScale_map_mul {U : Type*} [CommGroup U] (n : ℕ)
    (δ : ℤ) (s : TreeLeafTuple ℤ n) (z : U) (m : TreeLeafTuple U n) :
    treeLeafScale n (treeLeafMap (fun a : ℤ => δ * a) n s) z m =
      treeLeafScale n s (z ^ δ) m := by
  induction n with
  | zero => exact scaleOneLeaf_mul (U := U) δ s z m
  | succ n ih => exact Prod.ext (ih s.1 m.1) (ih s.2 m.2)

theorem quartetMovingLeaves_scaled_sign {U : Type*} [CommGroup U]
    (choice : QuartetMovingCase) (δ : ℤ) (P a b r z : U) :
    treeLeafScale 2 (treeLeafMap (fun s : ℤ => δ * s) 2 (quartetMovingSign choice)) z
      (quartetMovingLeaves choice P a b r) =
      quartetMovingLeaves choice P a b (z ^ δ * r) := by
  rw [treeLeafScale_map_mul, quartetMovingLeaves_scale]

noncomputable def quartetMovingFiberEquiv {U : Type*} [CommGroup U]
    (choice : QuartetMovingCase) (P : U) : TreeLeafFiber U 2 P ≃ U × (U × U) :=
  match choice with
  | .cross left right => crossQuartetFiberEquiv left right P
  | .leftPair => samePairLeftFiberEquiv P
  | .rightPair => samePairRightFiberEquiv P

theorem quartetMovingFiberEquiv_symm {U : Type*} [CommGroup U]
    (choice : QuartetMovingCase) (P a b r : U) :
    ((quartetMovingFiberEquiv choice P).symm (a, b, r)).1 =
      quartetMovingLeaves choice P a b r := by
  cases choice with
  | cross left right => exact crossQuartetFiberEquiv_symm left right P a b r
  | leftPair => rfl
  | rightPair => rfl

theorem sum_quartetMovingFiber {U R : Type*} [CommGroup U] [Fintype U] [AddCommMonoid R]
    (choice : QuartetMovingCase) (P : U) (f : TreeLeafTuple U 2 → R) :
    (∑ m : TreeLeafFiber U 2 P, f m.1) =
      ∑ a : U, ∑ b : U, ∑ r : U, f (quartetMovingLeaves choice P a b r) := by
  have h := (quartetMovingFiberEquiv choice P).symm.bijective.sum_comp
    (fun m : TreeLeafFiber U 2 P => f m.1)
  simpa only [Fintype.sum_prod_type, quartetMovingFiberEquiv_symm] using h.symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetSignClassification.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quartetSign_classification (a b c d : ℤ)
    (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1)
    (hc : c = 0 ∨ c = 1 ∨ c = -1) (hd : d = 0 ∨ d = 1 ∨ d = -1)
    (hsum : a + b + c + d = 0)
    (hcard : (if a = 0 then (0 : ℕ) else 1) + (if b = 0 then 0 else 1) +
      (if c = 0 then 0 else 1) + (if d = 0 then 0 else 1) ≤ 2) :
    ∃ choice : QuartetMovingCase, ∃ δ : ℤ,
      (δ = 0 ∨ δ = 1 ∨ δ = -1) ∧
      (((a, b), (c, d)) : (ℤ × ℤ) × (ℤ × ℤ)) =
        treeLeafMap (fun s : ℤ => δ * s) 2 (quartetMovingSign choice) := by
  rcases ha with ha | ha | ha
  all_goals rcases hb with hb | hb | hb
  all_goals rcases hc with hc | hc | hc
  all_goals rcases hd with hd | hd | hd
  all_goals simp only [ha, hb, hc, hd] at hsum hcard ⊢
  all_goals norm_num at hsum
  all_goals norm_num at hcard
  all_goals first
    | exact ⟨.leftPair, 0, by decide, by decide⟩
    | exact ⟨.leftPair, 1, by decide, by decide⟩
    | exact ⟨.leftPair, -1, by decide, by decide⟩
    | exact ⟨.rightPair, 1, by decide, by decide⟩
    | exact ⟨.rightPair, -1, by decide, by decide⟩
    | exact ⟨.cross true true, 1, by decide, by decide⟩
    | exact ⟨.cross true true, -1, by decide, by decide⟩
    | exact ⟨.cross true false, 1, by decide, by decide⟩
    | exact ⟨.cross true false, -1, by decide, by decide⟩
    | exact ⟨.cross false true, 1, by decide, by decide⟩
    | exact ⟨.cross false true, -1, by decide, by decide⟩
    | exact ⟨.cross false false, 1, by decide, by decide⟩
    | exact ⟨.cross false false, -1, by decide, by decide⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetProductCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def quartetProductCoordinates {I U : Type*} [CommGroup U]
    (choice : I → QuartetMovingCase) (P : I → U) :
    ((i : I) → TreeLeafFiber U 2 (P i)) ≃ (I → U × U) × (I → U) :=
  (Equiv.piCongrRight (fun i =>
    (quartetMovingFiberEquiv (choice i) (P i)).trans (Equiv.prodAssoc U U U).symm)).trans
    (Equiv.arrowProdEquivProdArrow I (fun _ => U × U) (fun _ => U))

theorem quartetProductCoordinates_symm {I U : Type*} [CommGroup U]
    (choice : I → QuartetMovingCase) (P : I → U)
    (h : I → U × U) (r : I → U) (i : I) :
    (((quartetProductCoordinates choice P).symm (h, r)) i).1 =
      quartetMovingLeaves (choice i) (P i) (h i).1 (h i).2 (r i) := by
  exact quartetMovingFiberEquiv_symm (choice i) (P i) (h i).1 (h i).2 (r i)

theorem sum_quartetProductCoordinates {I U R : Type*} [Fintype I] [DecidableEq I] [CommGroup U]
    [Fintype U] [AddCommMonoid R] (choice : I → QuartetMovingCase) (P : I → U)
    (f : ((i : I) → TreeLeafFiber U 2 (P i)) → R) :
    (∑ m, f m) = ∑ h : I → U × U, ∑ r : I → U,
      f ((quartetProductCoordinates choice P).symm (h, r)) := by
  have h := (quartetProductCoordinates choice P).symm.bijective.sum_comp f
  simpa only [Fintype.sum_prod_type] using h.symm

theorem mean_quartetProductCoordinates {I U : Type*} [Fintype I] [DecidableEq I] [CommGroup U]
    [Fintype U] (choice : I → QuartetMovingCase) (P : I → U)
    (f : ((i : I) → TreeLeafFiber U 2 (P i)) → ℝ) :
    (Fintype.card ((i : I) → TreeLeafFiber U 2 (P i)) : ℝ)⁻¹ * (∑ m, f m) =
      ((Fintype.card (U × U) : ℝ) ^ Fintype.card I)⁻¹ *
        (∑ h : I → U × U, ((Fintype.card U : ℝ) ^ Fintype.card I)⁻¹ *
          ∑ r : I → U, f ((quartetProductCoordinates choice P).symm (h, r))) := by
  rw [sum_quartetProductCoordinates choice P,
    Fintype.card_congr (quartetProductCoordinates choice P), Fintype.card_prod]
  simp only [Fintype.card_fun, Nat.cast_mul, Nat.cast_pow, mul_inv_rev, Finset.mul_sum]
  congr 1
  ext h
  congr 1
  ext r
  ring

end Ostmann

end OAI

end
