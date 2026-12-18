import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CellGroupExponentialCost
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquareCharacterMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrincipalFourthMoment
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalAveragedTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLaplaceDensity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/UniformMellin.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

noncomputable def pairAutocorrelation {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (χ : MulChar (ZMod p) ℂ) (d : ZMod p) : ℂ :=
  (p : ℂ) / (Fintype.card (ZMod p)ˣ : ℂ) *
    additiveAutocorrelation (characterTwist g χ) d

theorem mellinDiagonalCoefficient_eq_fourier {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (η χ : MulChar (ZMod p) ℂ) (a : ZMod p) :
    mellinDiagonalCoefficient (bottomPairValue g)
      (fun d : (ZMod p)ˣ => η d * ZMod.stdAddChar (-(a * (d : ZMod p)))) χ =
        additiveFourier (fun d => pairAutocorrelation g χ d * χ d * η d) a := by
  let F : ZMod p → ℂ := fun d =>
    pairAutocorrelation g χ d * χ d * η d * ZMod.stdAddChar (-(a * d))
  have hF0 : F 0 = 0 := by simp only [F, MulChar.map_zero, mul_zero, zero_mul]
  unfold mellinDiagonalCoefficient
  calc
    _ = (p : ℂ)⁻¹ * ∑ d : (ZMod p)ˣ, F d := by
      apply congrArg (fun w : ℂ => (p : ℂ)⁻¹ * w)
      apply Finset.sum_congr rfl
      intro d _
      rw [bottomPair_mellin_autocorrelation]
      dsimp [F, pairAutocorrelation]
      ring
    _ = (p : ℂ)⁻¹ * ∑ d : ZMod p, F d := by
      rw [sum_units_eq_sum_of_zero F hF0]
    _ = _ := by simp only [F, additiveFourier_apply, mul_comm a]

theorem bottomPair_diagonal_norm_bound {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (η : MulChar (ZMod p) ℂ) (a : ZMod p) :
    (∑ χ : MulChar (ZMod p) ℂ,
      ‖mellinDiagonalCoefficient (bottomPairValue g)
        (fun d : (ZMod p)ˣ => η d * ZMod.stdAddChar (-(a * (d : ZMod p)))) χ‖ ^ 2) ≤
      ((p : ℝ) / ((p : ℝ) - 1)) *
        (‖additiveFourier (fun x => g x * η x) a‖ ^ 4 + Real.sqrt (3 / (p : ℝ))) := by
  let G := reciprocalTwist g η a
  have hG0 : G 0 = 0 := reciprocalTwist_zero g hg η a
  have hG : (∑ x : ZMod p, ‖G x‖ ^ 2) ≤ (p : ℝ) := by
    rw [show (∑ x : ZMod p, ‖G x‖ ^ 2) = ∑ x : ZMod p, ‖g x‖ ^ 2 from
      reciprocalTwist_energy g hg η a]
    exact henergy
  have hc : (Fintype.card (ZMod p)ˣ : ℝ) = (p : ℝ) - 1 := by
    rw [ZMod.card_units, Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one]
  rw [mellinDiagonal_parseval]
  simp_rw [mellinDiagonal_reciprocal g hg, norm_mul, Complex.norm_conj,
    norm_mulChar_unit, one_mul]
  have hinv : (∑ t : (ZMod p)ˣ,
      ‖affineAverage (fun r : (ZMod p)ˣ => starRingEnd ℂ (G r)) G ((t : ZMod p)⁻¹)‖ ^ 2) =
      ∑ t : (ZMod p)ˣ, ‖affineAverage (fun r : (ZMod p)ˣ => starRingEnd ℂ (G r)) G t‖ ^ 2 := by
    have h := (Equiv.inv (ZMod p)ˣ).bijective.sum_comp
      (fun t : (ZMod p)ˣ => ‖affineAverage (fun r : (ZMod p)ˣ => starRingEnd ℂ (G r)) G t‖ ^ 2)
    change (∑ t : (ZMod p)ˣ,
      ‖affineAverage (fun r : (ZMod p)ˣ => starRingEnd ℂ (G r)) G ((t⁻¹ : (ZMod p)ˣ) : ZMod p)‖ ^ 2) = _ at h
    simpa only [Units.val_inv_eq_inv_val] using h
  change (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
    (∑ t : (ZMod p)ˣ, ‖affineAverage (fun r : (ZMod p)ˣ => starRingEnd ℂ (G r)) G
      ((t : ZMod p)⁻¹)‖ ^ 2) ≤ _
  rw [hinv, hc]
  have h := affineAverage_self_correlation_unit_bound G hG0 hG
  rw [show fieldMean G = additiveFourier (fun x => g x * η x) a from
    reciprocalTwist_mean g η a] at h
  simpa only [div_eq_mul_inv, mul_comm] using h

theorem uniform_mellin_bound {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (η : MulChar (ZMod p) ℂ) (a : ZMod p) :
    (∑ χ : MulChar (ZMod p) ℂ,
      ‖additiveFourier (fun d => pairAutocorrelation g χ d * χ d * η d) a‖ ^ 2) ≤
      ((p : ℝ) / ((p : ℝ) - 1)) *
        (‖additiveFourier (fun x => g x * η x) a‖ ^ 4 + Real.sqrt (3 / (p : ℝ))) := by
  simpa only [mellinDiagonalCoefficient_eq_fourier] using
    bottomPair_diagonal_norm_bound g hg henergy η a

theorem uniform_mellin_bound_of_fourier_bound {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (ε : ℝ) (hε : ∀ (χ : MulChar (ZMod p) ℂ) (a : ZMod p),
      ‖additiveFourier (fun x => g x * χ x) a‖ ≤ ε)
    (η : MulChar (ZMod p) ℂ) (a : ZMod p) :
    (∑ χ : MulChar (ZMod p) ℂ,
      ‖additiveFourier (fun d => pairAutocorrelation g χ d * χ d * η d) a‖ ^ 2) ≤
      ((p : ℝ) / ((p : ℝ) - 1)) * (ε ^ 4 + Real.sqrt (3 / (p : ℝ))) := by
  have hden : 0 ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    linarith
  exact (uniform_mellin_bound g hg henergy η a).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hε η a) 4) le_rfl)
      (div_nonneg (Nat.cast_nonneg p) hden))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/MixedFourier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

def MixedFourierBound {p : ℕ} [Fact p.Prime] (g : ZMod p → ℂ) (ε : ℝ) : Prop :=
  ∀ (χ : MulChar (ZMod p) ℂ) (a : ZMod p),
    ‖additiveFourier (fun x => g x * χ x) a‖ ≤ ε

theorem MixedFourierBound.conj {p : ℕ} [Fact p.Prime]
    {g : ZMod p → ℂ} {ε : ℝ} (h : MixedFourierBound g ε) :
    MixedFourierBound (fun x => conj (g x)) ε := by
  intro χ a
  have hfun : (fun x => conj (g x) * χ x) =
      (fun x => conj (g x * χ⁻¹ x)) := by
    funext x
    have hc := MulChar.star_apply' χ⁻¹ x
    change conj (χ⁻¹ x) = _ at hc
    simp only [inv_inv] at hc
    rw [map_mul, hc]
  rw [hfun, additiveFourier_conj, Complex.norm_conj]
  exact h χ⁻¹ (-a)

theorem MixedFourierBound.unit_mul {p : ℕ} [Fact p.Prime]
    {g : ZMod p → ℂ} {ε : ℝ} (h : MixedFourierBound g ε) (u : (ZMod p)ˣ) :
    MixedFourierBound (fun x => g ((u : ZMod p) * x)) ε := by
  intro χ a
  have hunit : χ ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * χ (u : ZMod p) = 1 := by
    rw [← map_mul, ← Units.val_mul]
    simp only [inv_mul_cancel, Units.val_one, map_one]
  have hfun : (fun x => g ((u : ZMod p) * x) * χ x) =
      (fun x => χ ((u⁻¹ : (ZMod p)ˣ) : ZMod p) *
        ((g ((u : ZMod p) * x)) * χ ((u : ZMod p) * x))) := by
    funext x
    rw [map_mul]
    calc
      _ = (χ ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * χ (u : ZMod p)) *
          (g ((u : ZMod p) * x) * χ x) := by rw [hunit, one_mul]
      _ = _ := by ring
  rw [hfun, additiveFourier_const_mul,
    additiveFourier_unit_mul (fun x => g x * χ x), norm_mul,
    norm_mulChar_unit χ u⁻¹, one_mul]
  exact h χ _

theorem unit_mul_energy {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (u : (ZMod p)ˣ) :
    (∑ x : ZMod p, ‖g ((u : ZMod p) * x)‖ ^ 2) = ∑ x : ZMod p, ‖g x‖ ^ 2 :=
  (Equiv.mulLeft₀ (u : ZMod p) (Units.ne_zero u)).bijective.sum_comp (fun x => ‖g x‖ ^ 2)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetParseval.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

noncomputable def additiveDifferenceConvolution {p : ℕ} [NeZero p]
    (f g : ZMod p → ℂ) (y : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ d : ZMod p, f d * g (d - y)

theorem additiveFourier_reflection {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ) (a : ZMod p) :
    additiveFourier (fun x => f (-x)) a = additiveFourier f (-a) := by
  rw [additiveFourier_apply, additiveFourier_apply]
  apply congrArg (fun w : ℂ => (p : ℂ)⁻¹ * w)
  calc
    _ = ∑ x : ZMod p, f (-(-x)) * ZMod.stdAddChar (-((-x) * a)) :=
      ((Equiv.neg (ZMod p)).bijective.sum_comp
        (fun x => f (-x) * ZMod.stdAddChar (-(x * a)))).symm
    _ = _ := by simp

theorem additiveFourier_differenceConvolution {p : ℕ} [NeZero p]
    (f g : ZMod p → ℂ) (a : ZMod p) :
    additiveFourier (additiveDifferenceConvolution f g) a =
      additiveFourier f a * additiveFourier g (-a) := by
  have heq : additiveDifferenceConvolution f g =
      additiveConvolution f (fun x => g (-x)) := by
    funext y
    simp only [additiveDifferenceConvolution, additiveConvolution, neg_sub]
  rw [heq, additiveFourier_convolution, additiveFourier_reflection]

theorem differenceConvolution_parseval {p : ℕ} [NeZero p]
    (f g : ZMod p → ℂ) :
    (p : ℝ)⁻¹ * (∑ y : ZMod p, ‖additiveDifferenceConvolution f g y‖ ^ 2) =
      ∑ a : ZMod p, ‖additiveFourier f a‖ ^ 2 * ‖additiveFourier g (-a)‖ ^ 2 := by
  rw [← additiveFourier_parseval]
  simp only [additiveFourier_differenceConvolution, norm_mul, mul_pow]

theorem mellin_synthesis_parseval {p : ℕ} [Fact p.Prime]
    (c : MulChar (ZMod p) ℂ → ℂ) :
    (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
      (∑ z : (ZMod p)ˣ, ‖∑ χ : MulChar (ZMod p) ℂ, c χ * χ z‖ ^ 2) =
        ∑ χ : MulChar (ZMod p) ℂ, ‖c χ‖ ^ 2 := by
  rw [← mellin_parseval]
  congr 1
  funext χ
  rw [mellinCoefficient_of_expansion c _ (fun _ => rfl)]

theorem mellin_product_synthesis_parseval {p : ℕ} [Fact p.Prime]
    (c : MulChar (ZMod p) ℂ → MulChar (ZMod p) ℂ → ℂ) :
    (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
      (∑ z : (ZMod p)ˣ, (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
        ∑ t : (ZMod p)ˣ,
          ‖∑ χ : MulChar (ZMod p) ℂ, ∑ ψ : MulChar (ZMod p) ℂ,
            c χ ψ * χ z * ψ t‖ ^ 2) =
      ∑ χ : MulChar (ZMod p) ℂ, ∑ ψ : MulChar (ZMod p) ℂ, ‖c χ ψ‖ ^ 2 := by
  have hexp (z t : (ZMod p)ˣ) :
      (∑ χ : MulChar (ZMod p) ℂ, ∑ ψ : MulChar (ZMod p) ℂ, c χ ψ * χ z * ψ t) =
        ∑ ψ : MulChar (ZMod p) ℂ, (∑ χ : MulChar (ZMod p) ℂ, c χ ψ * χ z) * ψ t := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  simp_rw [hexp, mellin_synthesis_parseval]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [mellin_synthesis_parseval]
  rw [Finset.sum_comm]

noncomputable def quartetSynthesis {p : ℕ} [Fact p.Prime]
    (f g : MulChar (ZMod p) ℂ → ZMod p → ℂ)
    (α β : MulChar (ZMod p) ℂ → MulChar (ZMod p) ℂ → MulChar (ZMod p) ℂ)
    (y : ZMod p) (z t : (ZMod p)ˣ) : ℂ :=
  ∑ χ : MulChar (ZMod p) ℂ, ∑ ψ : MulChar (ZMod p) ℂ,
    additiveDifferenceConvolution (fun d => f χ d * α χ ψ d)
      (fun e => g ψ e * β χ ψ e) y * χ z * ψ t

theorem quartetSynthesis_parseval {p : ℕ} [Fact p.Prime]
    (f g : MulChar (ZMod p) ℂ → ZMod p → ℂ)
    (α β : MulChar (ZMod p) ℂ → MulChar (ZMod p) ℂ → MulChar (ZMod p) ℂ) :
    (p : ℝ)⁻¹ * (∑ y : ZMod p,
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * (∑ z : (ZMod p)ˣ,
        (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
          ∑ t : (ZMod p)ˣ, ‖quartetSynthesis f g α β y z t‖ ^ 2)) =
      ∑ χ : MulChar (ZMod p) ℂ, ∑ ψ : MulChar (ZMod p) ℂ, ∑ a : ZMod p,
        ‖additiveFourier (fun d => f χ d * α χ ψ d) a‖ ^ 2 *
          ‖additiveFourier (fun e => g ψ e * β χ ψ e) (-a)‖ ^ 2 := by
  simp only [quartetSynthesis, mellin_product_synthesis_parseval]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ψ _
  exact differenceConvolution_parseval _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

noncomputable def fieldBottomPairValue {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (d t : ZMod p) : ℂ :=
  if hd : d = 0 then 0 else if ht : t = 0 then 0 else
    bottomPairValue g (Units.mk0 d hd) (Units.mk0 t ht)

theorem fieldBottomPairValue_expansion {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (d t : ZMod p) (hd : d ≠ 0) :
    fieldBottomPairValue g d t =
      ∑ χ : MulChar (ZMod p) ℂ, pairAutocorrelation g χ d * χ t := by
  classical
  by_cases ht : t = 0
  · simp [fieldBottomPairValue, ht, MulChar.map_zero]
  · have h := mellin_inversion (bottomPairValue g (Units.mk0 d hd)) (Units.mk0 t ht)
    simp only [bottomPair_mellin_autocorrelation, Units.val_mk0] at h
    simpa only [fieldBottomPairValue, hd, ht, dite_false, pairAutocorrelation] using h.symm

noncomputable def twoBadQuartetValue {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (ν : MulChar (ZMod p) ℂ)
    (y : ZMod p) (z t : (ZMod p)ˣ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ d : ZMod p,
    fieldBottomPairValue g d ((z : ZMod p) / (d - y)) *
      fieldBottomPairValue h (d - y) ((t : ZMod p) / d) * ν (d / (d - y))

theorem twoBadQuartetValue_eq_synthesis {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (ν : MulChar (ZMod p) ℂ)
    (y : ZMod p) (z t : (ZMod p)ˣ) :
    twoBadQuartetValue g h ν y z t =
      quartetSynthesis (pairAutocorrelation g) (pairAutocorrelation h)
        (fun _ ψ => ν * ψ⁻¹) (fun χ _ => ν⁻¹ * χ⁻¹) y z t := by
  classical
  unfold twoBadQuartetValue quartetSynthesis additiveDifferenceConvolution
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (MulChar (ZMod p) ℂ)))
    (t := (Finset.univ : Finset (ZMod p)))]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d = 0
  · simp [hd, fieldBottomPairValue, MulChar.map_zero]
  by_cases he : d - y = 0
  · simp [he, fieldBottomPairValue, MulChar.map_zero]
  rw [fieldBottomPairValue_expansion g d _ hd,
    fieldBottomPairValue_expansion h (d - y) _ he]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  apply Finset.sum_congr rfl
  intro ψ _
  simp only [div_eq_mul_inv, map_mul, ← MulChar.inv_apply',
    MulChar.coeToFun_mul, Pi.mul_apply]
  ring

theorem twoBadQuartetValue_parseval {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (ν : MulChar (ZMod p) ℂ) :
    (p : ℝ)⁻¹ * (∑ y : ZMod p,
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * (∑ z : (ZMod p)ˣ,
        (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
          ∑ t : (ZMod p)ˣ, ‖twoBadQuartetValue g h ν y z t‖ ^ 2)) =
      ∑ χ : MulChar (ZMod p) ℂ, ∑ ψ : MulChar (ZMod p) ℂ, ∑ a : ZMod p,
        ‖additiveFourier (fun d => pairAutocorrelation g χ d * (ν * ψ⁻¹) d) a‖ ^ 2 *
          ‖additiveFourier (fun e => pairAutocorrelation h ψ e * (ν⁻¹ * χ⁻¹) e) (-a)‖ ^ 2 := by
  simp_rw [twoBadQuartetValue_eq_synthesis]
  exact quartetSynthesis_parseval _ _ _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetOrientations.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

noncomputable def quartetLeftRatio {p : ℕ} [Fact p.Prime] (friendly : Bool) (z d e : ZMod p) : ZMod p :=
  if friendly then z * d else z / e

noncomputable def quartetRightRatio {p : ℕ} [Fact p.Prime] (friendly : Bool) (t d e : ZMod p) : ZMod p :=
  if friendly then t * e else t / d

noncomputable def quartetLeftTwist {p : ℕ} [Fact p.Prime] (left right : Bool)
    (ν χ ψ : MulChar (ZMod p) ℂ) : MulChar (ZMod p) ℂ :=
  ν * (if left then χ else 1) * (if right then 1 else ψ⁻¹)

noncomputable def quartetRightTwist {p : ℕ} [Fact p.Prime] (left right : Bool)
    (ν χ ψ : MulChar (ZMod p) ℂ) : MulChar (ZMod p) ℂ :=
  ν⁻¹ * (if left then 1 else χ⁻¹) * (if right then ψ else 1)

noncomputable def quartetParameterValue {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (left right : Bool) (ν : MulChar (ZMod p) ℂ)
    (y : ZMod p) (z t : (ZMod p)ˣ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ d : ZMod p,
    fieldBottomPairValue g d (quartetLeftRatio left z d (d - y)) *
      fieldBottomPairValue h (d - y) (quartetRightRatio right t d (d - y)) *
        ν (d / (d - y))

theorem quartetParameterValue_eq_synthesis {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (left right : Bool) (ν : MulChar (ZMod p) ℂ)
    (y : ZMod p) (z t : (ZMod p)ˣ) :
    quartetParameterValue g h left right ν y z t =
      quartetSynthesis (pairAutocorrelation g) (pairAutocorrelation h)
        (quartetLeftTwist left right ν) (quartetRightTwist left right ν) y z t := by
  classical
  unfold quartetParameterValue quartetSynthesis additiveDifferenceConvolution
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (MulChar (ZMod p) ℂ)))
    (t := (Finset.univ : Finset (ZMod p)))]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d = 0
  · simp [hd, fieldBottomPairValue, quartetLeftTwist, MulChar.map_zero]
  by_cases he : d - y = 0
  · simp [he, fieldBottomPairValue, quartetRightTwist, MulChar.map_zero]
  rw [fieldBottomPairValue_expansion g d _ hd,
    fieldBottomPairValue_expansion h (d - y) _ he]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  apply Finset.sum_congr rfl
  intro ψ _
  cases left <;> cases right <;>
    simp only [quartetLeftRatio, quartetRightRatio, quartetLeftTwist, quartetRightTwist,
      Bool.false_eq_true, ite_false, ite_true, mul_one,
      div_eq_mul_inv, map_mul, ← MulChar.inv_apply', MulChar.coeToFun_mul, Pi.mul_apply] <;> ring

theorem quartetParameterValue_parseval {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (left right : Bool) (ν : MulChar (ZMod p) ℂ) :
    (p : ℝ)⁻¹ * (∑ y : ZMod p,
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * (∑ z : (ZMod p)ˣ,
        (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
          ∑ t : (ZMod p)ˣ, ‖quartetParameterValue g h left right ν y z t‖ ^ 2)) =
      ∑ χ : MulChar (ZMod p) ℂ, ∑ ψ : MulChar (ZMod p) ℂ, ∑ a : ZMod p,
        ‖additiveFourier (fun d => pairAutocorrelation g χ d *
          quartetLeftTwist left right ν χ ψ d) a‖ ^ 2 *
        ‖additiveFourier (fun e => pairAutocorrelation h ψ e *
          quartetRightTwist left right ν χ ψ e) (-a)‖ ^ 2 := by
  simp_rw [quartetParameterValue_eq_synthesis]
  exact quartetSynthesis_parseval _ _ _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/GaussFourthMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

noncomputable local instance gaussFourthDecidableEq {p : ℕ} : DecidableEq (MulChar (ZMod p) ℂ) := Classical.decEq _

theorem normalizedGauss_norm_sq {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) :
    ‖(p : ℂ)⁻¹ * gaussSum χ (ZMod.stdAddChar (N := p))‖ ^ 2 = (p : ℝ)⁻¹ := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [norm_mul, mul_pow, norm_inv, Complex.norm_natCast, gaussSum_norm_sq χ hχ]
  field_simp

theorem additiveFourier_character_norm_four {p : ℕ} [Fact p.Prime]
    (f : ZMod p → ℂ) (w : ZMod p → ℝ)
    (hf : ∀ b, additiveFourier f b = (w b : ℂ))
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (a : ZMod p) :
    ‖additiveFourier (fun x => f x * χ x) a‖ ^ 4 =
      ((p : ℝ)⁻¹) ^ 2 * ‖weightedCharacterSum w χ⁻¹ a‖ ^ 4 := by
  have hphase (b : ZMod p) : χ⁻¹ (-(a - b)) = χ⁻¹ (-1) * χ⁻¹ (a - b) := by
    rw [← map_mul]
    congr 1
    ring
  have hsum : (∑ b : ZMod p, additiveFourier f b * χ⁻¹ (-(a - b))) =
      χ⁻¹ (-1) * weightedCharacterSum w χ⁻¹ a := by
    simp only [hf, weightedCharacterSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [hphase]
    ring
  rw [additiveFourier_mul_character f χ hχ, hsum, norm_mul,
    norm_mul (χ⁻¹ (-1)) (weightedCharacterSum w χ⁻¹ a),
    show ‖χ⁻¹ (-1)‖ = 1 from norm_mulChar_unit χ⁻¹ (-1), one_mul, mul_pow]
  have hfour : ‖(p : ℂ)⁻¹ * gaussSum χ (ZMod.stdAddChar (N := p))‖ ^ 4 =
      ((p : ℝ)⁻¹) ^ 2 := by
    calc
      _ = (‖(p : ℂ)⁻¹ * gaussSum χ (ZMod.stdAddChar (N := p))‖ ^ 2) ^ 2 := by ring
      _ = _ := by rw [normalizedGauss_norm_sq χ hχ]
  rw [hfour]

theorem nonprincipal_fourier_fourth_bound {p : ℕ} [Fact p.Prime]
    (f : ZMod p → ℂ) (w : ZMod p → ℝ)
    (hf : ∀ b, additiveFourier f b = (w b : ℂ)) (hw : ∀ b, 0 ≤ w b) :
    (∑ χ ∈ (Finset.univ : Finset (MulChar (ZMod p) ℂ)).erase 1,
      ∑ a : ZMod p, ‖additiveFourier (fun x => f x * χ x) a‖ ^ 4) ≤
      ((p : ℝ)⁻¹) ^ 2 *
        (2 * (p : ℝ) * (Fintype.card (ZMod p)ˣ : ℝ) *
          (∑ b : ZMod p, w b ^ 2) ^ 2 + 3 * (∑ b : ZMod p, w b) ^ 4) := by
  classical
  let S : Finset (MulChar (ZMod p) ℂ) := Finset.univ.erase 1
  have hinv : (∑ χ ∈ S, ∑ a : ZMod p, ‖weightedCharacterSum w χ⁻¹ a‖ ^ 4) =
      ∑ χ ∈ S, ∑ a : ZMod p, ‖weightedCharacterSum w χ a‖ ^ 4 := by
    apply Finset.sum_bij (fun χ _ => χ⁻¹)
    · intro χ hχ
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h
      exact (Finset.mem_erase.mp hχ).1 (inv_injective (by simpa only [inv_one] using h))
    · intro χ _ ψ _ h
      exact inv_injective h
    · intro χ hχ
      refine ⟨χ⁻¹, ?_, inv_inv χ⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h
      exact (Finset.mem_erase.mp hχ).1 (inv_injective (by simpa only [inv_one] using h))
    · intro χ _
      rfl
  calc
    _ = ((p : ℝ)⁻¹) ^ 2 *
        (∑ χ ∈ S, ∑ a : ZMod p, ‖weightedCharacterSum w χ⁻¹ a‖ ^ 4) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      exact additiveFourier_character_norm_four f w hf χ (Finset.mem_erase.mp hχ).1 a
    _ = ((p : ℝ)⁻¹) ^ 2 *
        (∑ χ ∈ S, ∑ a : ZMod p, ‖weightedCharacterSum w χ a‖ ^ 4) := by rw [hinv]
    _ ≤ _ := mul_le_mul_of_nonneg_left (nonprincipal_fourth_moment_bound w hw) (sq_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PivotKeyReduction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem pivotResidueKey_val (M : ℕ) [NeZero M] (L : ℕ) (v : ℤ) :
    ((pivotResidueKey M L v).val : ZMod M) = (v : ZMod M) * (L : ZMod M)⁻¹ := by
  cases M with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ M =>
    change (((v : ZMod (M + 1)) * (L : ZMod (M + 1))⁻¹).val : ZMod (M + 1)) = _
    exact ZMod.natCast_zmod_val _

theorem pivotResidueKey_mul (M : ℕ) [NeZero M] (L : ℕ) (v : ℤ)
    (hL : L.Coprime M) :
    ((pivotResidueKey M L v).val : ZMod M) * (L : ZMod M) = (v : ZMod M) := by
  rw [pivotResidueKey_val, mul_assoc,
    ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime L M).mpr hL), mul_one]


theorem pivotResidueKey_mul_at_divisor (M : ℕ) [NeZero M] (L : ℕ) (v : ℤ)
    {p : ℕ} (hp : p ∣ M) (hL : L.Coprime M) :
    ((pivotResidueKey M L v).val : ZMod p) * (L : ZMod p) = (v : ZMod p) := by
  have he := congrArg (ZMod.castHom hp (ZMod p)) (pivotResidueKey_mul M L v hL)
  simpa only [map_mul, map_natCast, map_intCast] using he

theorem positiveIntegerPivotKey_mul_at_divisor (M : ℕ) (hM : 0 < M)
    (L : ℕ) (v : ℤ) {p : ℕ} (hp : p ∣ M) (hL : L.Coprime M) :
    ((positiveIntegerPivotKey M hM L v).val : ZMod p) * (L : ZMod p) = (v : ZMod p) := by
  let : NeZero M := ⟨hM.ne'⟩
  exact pivotResidueKey_mul_at_divisor M L v hp hL

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/NormalizedResidueIndicator.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical ComplexConjugate

noncomputable def residueDensity {p : ℕ} (S : Finset (ZMod p)) : ℝ := (S.card : ℝ) / p

noncomputable def residueVariance {p : ℕ} (S : Finset (ZMod p)) : ℝ :=
  residueDensity S * (1 - residueDensity S)

noncomputable def normalizedResidueIndicator {p : ℕ} (S : Finset (ZMod p)) (x : ZMod p) : ℂ :=
  ((centeredDensity S x / Real.sqrt (residueVariance S) : ℝ) : ℂ)

noncomputable def normalizedResidueTransform {p : ℕ} [NeZero p] (S : Finset (ZMod p)) : ZMod p → ℂ :=
  densityFourier (normalizedResidueIndicator S)

theorem residueVariance_pos {p : ℕ} [NeZero p] (S : Finset (ZMod p))
    (hS : S.Nonempty) (hSp : S.card < p) : 0 < residueVariance S := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hd : 0 < residueDensity S := div_pos (by exact_mod_cast hS.card_pos) hp
  have hd1 : residueDensity S < 1 := (div_lt_one hp).mpr (by exact_mod_cast hSp)
  exact mul_pos hd (sub_pos.mpr hd1)

theorem centeredDensity_sq_sum {p : ℕ} [NeZero p] (S : Finset (ZMod p)) :
    (∑ x : ZMod p, centeredDensity S x ^ 2) = (p : ℝ) * residueVariance S := by
  let σ := residueDensity S
  have hsq (x : ZMod p) : centeredDensity S x ^ 2 =
      (if x ∈ S then 1 - 2 * σ else 0) + σ ^ 2 := by
    dsimp [centeredDensity, σ, residueDensity]
    split <;> ring
  simp_rw [hsq]
  rw [Finset.sum_add_distrib]
  have hsum : (∑ x : ZMod p, if x ∈ S then (1 - 2 * σ) else 0) = S.card * (1 - 2 * σ) := by simp; ring
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hσ : (p : ℝ) * σ = S.card := by dsimp [σ, residueDensity]; field_simp
  change _ = (p : ℝ) * (σ * (1 - σ))
  rw [← hσ]
  ring

theorem normalizedResidueIndicator_sum {p : ℕ} [NeZero p] (S : Finset (ZMod p)) :
    (∑ x : ZMod p, normalizedResidueIndicator S x) = 0 := by
  simp only [normalizedResidueIndicator, ← Complex.ofReal_sum, ← Finset.sum_div,
    centeredDensity_sum, zero_div, Complex.ofReal_zero]

theorem normalizedResidueIndicator_energy {p : ℕ} [NeZero p] (S : Finset (ZMod p))
    (hS : S.Nonempty) (hSp : S.card < p) :
    (∑ x : ZMod p, ‖normalizedResidueIndicator S x‖ ^ 2) = p := by
  have hv := residueVariance_pos S hS hSp
  simp only [normalizedResidueIndicator, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    div_pow, ← Finset.sum_div, Real.sq_sqrt hv.le, centeredDensity_sq_sum]
  exact mul_div_cancel_right₀ (p : ℝ) hv.ne'

theorem normalizedResidueTransform_zero {p : ℕ} [NeZero p] (S : Finset (ZMod p)) :
    normalizedResidueTransform S 0 = 0 := by
  simp only [normalizedResidueTransform, densityFourier, additiveFourier_apply,
    mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one, normalizedResidueIndicator_sum]

theorem normalizedResidueTransform_energy {p : ℕ} [NeZero p] (S : Finset (ZMod p))
    (hS : S.Nonempty) (hSp : S.card < p) :
    (∑ x : ZMod p, ‖normalizedResidueTransform S x‖ ^ 2) = p := by
  rw [normalizedResidueTransform, densityFourier_energy, normalizedResidueIndicator_energy S hS hSp]

theorem normalizedResidueTransform_neg {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (x : ZMod p) :
    normalizedResidueTransform S (-x) = conj (normalizedResidueTransform S x) := by
  have hreal : (fun y => conj (normalizedResidueIndicator S y)) = normalizedResidueIndicator S := by
    funext y
    simp only [normalizedResidueIndicator, Complex.conj_ofReal]
  have hh := additiveFourier_conj (normalizedResidueIndicator S) (-x)
  rw [hreal, neg_neg] at hh
  simp only [normalizedResidueTransform, densityFourier, map_mul, Complex.conj_ofReal]
  rw [hh]


theorem normalizedResidueIndicator_norm_le_three {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (hlo : (1 / 3 : ℝ) ≤ residueDensity S)
    (hhi : residueDensity S ≤ 2 / 3) (x : ZMod p) :
    ‖normalizedResidueIndicator S x‖ ≤ 3 := by
  have hv : (1 / 9 : ℝ) ≤ residueVariance S := by
    dsimp [residueVariance]
    nlinarith
  have hs : (1 / 3 : ℝ) ≤ Real.sqrt (residueVariance S) := by
    have hh := Real.sq_sqrt (show 0 ≤ residueVariance S by linarith)
    nlinarith [Real.sqrt_nonneg (residueVariance S)]
  have hsp : 0 < Real.sqrt (residueVariance S) := by linarith
  simp only [normalizedResidueIndicator, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos hsp]
  apply (div_le_iff₀ hsp).mpr
  have hb := centeredDensity_abs_le S x
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseTransformSpectrum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

noncomputable def largeTransformSpectrum {p : ℕ} [NeZero p]
    (g : ZMod p → ℂ) : Finset (ZMod p) := Finset.univ.filter fun b => 1 < ‖g b‖

theorem largeTransformSpectrum_zero_not_mem {p : ℕ} [NeZero p]
    (g : ZMod p → ℂ) (hg : g 0 = 0) : 0 ∉ largeTransformSpectrum g := by
  simp [largeTransformSpectrum, hg]

theorem largeTransformSpectrum_neg {p : ℕ} [NeZero p]
    (g : ZMod p → ℂ) (hg : ∀ b, g (-b) = conj (g b)) (b : ZMod p) :
    -b ∈ largeTransformSpectrum g ↔ b ∈ largeTransformSpectrum g := by
  simp only [largeTransformSpectrum, Finset.mem_filter, Finset.mem_univ, true_and,
    hg, Complex.norm_conj]

theorem largeTransformSpectrum_bounds {p : ℕ} [NeZero p]
    (g : ZMod p → ℂ) (δ : ℝ)
    (hL1 : (∑ b, ‖g b‖) ≤ δ * p) (hL2 : (∑ b, ‖g b‖ ^ 2) = p) :
    ((largeTransformSpectrum g).card : ℝ) ≤ δ * p ∧
      (1 - δ) * p ≤ ∑ b ∈ largeTransformSpectrum g, ‖g b‖ ^ 2 := by
  let E := largeTransformSpectrum g
  have hcard : (E.card : ℝ) ≤ ∑ b ∈ E, ‖g b‖ := by
    calc
      _ = ∑ _b ∈ E, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun b hb =>
        (Finset.mem_filter.mp hb).2.le
  have hL1E : (∑ b ∈ E, ‖g b‖) ≤ ∑ b, ‖g b‖ :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => norm_nonneg _)
  refine ⟨hcard.trans (hL1E.trans hL1), ?_⟩
  have hsmall : (∑ b ∈ Finset.univ \ E, ‖g b‖ ^ 2) ≤ δ * p := by
    calc
      _ ≤ ∑ b ∈ Finset.univ \ E, ‖g b‖ := by
        apply Finset.sum_le_sum
        intro b hb
        have hn : ‖g b‖ ≤ 1 := by
          have hnot := (Finset.mem_sdiff.mp hb).2
          simpa only [E, largeTransformSpectrum, Finset.mem_filter, Finset.mem_univ,
            true_and, not_lt] using hnot
        nlinarith [norm_nonneg (g b)]
      _ ≤ ∑ b, ‖g b‖ := Finset.sum_le_univ_sum_of_nonneg (fun _ => norm_nonneg _)
      _ ≤ _ := hL1
  have hsplit : (∑ b ∈ E, ‖g b‖ ^ 2) +
      (∑ b ∈ Finset.univ \ E, ‖g b‖ ^ 2) = p := by
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ E), hL2]
    ring
  linarith


theorem normalizedResidueTransform_sparse {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p)
    (ε δ : ℝ) (hδ : δ ≤ ε) (hδsq : δ ≤ ε ^ 2)
    (hL1 : (p : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform S b‖ ≤ δ) :
    let E := largeTransformSpectrum (normalizedResidueTransform S)
    0 ∉ E ∧ (∀ b, -b ∈ E ↔ b ∈ E) ∧
      (E.card : ℝ) ≤ ε * p ∧
      (1 - ε ^ 2) * p ≤ ∑ b ∈ E, ‖normalizedResidueTransform S b‖ ^ 2 := by
  intro E
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hmass : (∑ b, ‖normalizedResidueTransform S b‖) ≤ δ * p := by
    have hh := mul_le_mul_of_nonneg_left hL1 hp.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul, mul_comm (p : ℝ) δ] using hh
  obtain ⟨hc, he⟩ := largeTransformSpectrum_bounds _ δ hmass
    (normalizedResidueTransform_energy S hS hSp)
  refine ⟨largeTransformSpectrum_zero_not_mem _ (normalizedResidueTransform_zero S),
    largeTransformSpectrum_neg _ (normalizedResidueTransform_neg S),
    hc.trans (mul_le_mul_of_nonneg_right hδ hp.le), ?_⟩
  exact (mul_le_mul_of_nonneg_right (by linarith : 1 - ε ^ 2 ≤ 1 - δ) hp.le).trans he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/TreeAncestorScheme.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

open scoped Classical

def ancestorNodeIndex (n : ℕ) (j : Fin (2 ^ n - 1))
    (i : Fin (preorderNodePath n j).length) : Fin (2 ^ n - 1) :=
  ⟨nodePathIndex n ((preorderNodePath n j).take i.val), nodePathIndex_lt n _ (by
    have h := preorderNodePath_length n j
    rw [List.length_take]
    exact (min_le_right _ _).trans_lt h)⟩

theorem ancestorNodeIndex_path (n : ℕ) (j : Fin (2 ^ n - 1))
    (i : Fin (preorderNodePath n j).length) :
    preorderNodePath n (ancestorNodeIndex n j i) = (preorderNodePath n j).take i.val :=
  preorderNodePath_nodePathIndex n _ (by
    rw [List.length_take]
    exact (min_le_right _ _).trans_lt (preorderNodePath_length n j))

theorem ancestorNodeIndex_earlier (n : ℕ) (j : Fin (2 ^ n - 1))
    (i : Fin (preorderNodePath n j).length) :
    (ancestorNodeIndex n j i).val < j.val ∧
      (preorderNodePath n (ancestorNodeIndex n j i)).length < (preorderNodePath n j).length := by
  have hsplit := List.take_append_drop i.val (preorderNodePath n j)
  have hdrop : (preorderNodePath n j).drop i.val ≠ [] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_drop, List.length_nil] at hl
    omega
  constructor
  · change nodePathIndex n ((preorderNodePath n j).take i.val) < j.val
    rw [← nodePathIndex_preorderNodePath n j]
    conv_rhs => rw [← hsplit]
    apply nodePathIndex_proper_prefix n _ _ _ hdrop
    rw [hsplit]
    exact preorderNodePath_length n j
  · rw [ancestorNodeIndex_path, List.length_take, min_eq_left (Nat.le_of_lt i.isLt)]
    exact i.isLt


noncomputable def treeAncestorScheme (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (CL CR : List Bool → ℤ)
    (AL AR : (p : List Bool) → Finset (Fin p.length)) : PivotDependencyScheme (2 ^ n - 1) where
  frequencies j := singleTreeNodeFrequencies S n t j.val
  depth j := (preorderNodePath n j).length
  fixedLeft j := CL (preorderNodePath n j)
  fixedRight j := CR (preorderNodePath n j)
  ancestorsLeft j := (AL (preorderNodePath n j)).image (ancestorNodeIndex n j)
  ancestorsRight j := (AR (preorderNodePath n j)).image (ancestorNodeIndex n j)
  earlierLeft j i hi := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    exact ancestorNodeIndex_earlier n j a
  earlierRight j i hi := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    exact ancestorNodeIndex_earlier n j a

theorem treeAncestorScheme_depth (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (CL CR : List Bool → ℤ) (AL AR : (p : List Bool) → Finset (Fin p.length))
    (j : Fin (2 ^ n - 1)) : (treeAncestorScheme S n t CL CR AL AR).depth j < n :=
  preorderNodePath_length n j

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/NormalizedMixedFourier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

theorem additiveFourier_densityFourier {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ) (a : ZMod p) :
    additiveFourier (densityFourier f) a =
      (Real.sqrt (p : ℝ) : ℂ) * (p : ℂ)⁻¹ * f (-a) := by
  change additiveFourier (fun x => (Real.sqrt (p : ℝ) : ℂ) * additiveFourier f x) a = _
  rw [additiveFourier_const_mul, additiveFourier_twice]
  ring

theorem normalizedResidueTransform_principal {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p)) (a : ZMod p) :
    ‖additiveFourier (fun x => normalizedResidueTransform S x * (1 : MulChar (ZMod p) ℂ) x) a‖ =
      ‖normalizedResidueIndicator S (-a)‖ / Real.sqrt (p : ℝ) := by
  have he : (fun x => normalizedResidueTransform S x * (1 : MulChar (ZMod p) ℂ) x) =
      normalizedResidueTransform S := by
    funext x
    by_cases hx : x = 0
    · simp [hx, normalizedResidueTransform_zero]
    · rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hx), mul_one]
  rw [he, normalizedResidueTransform, additiveFourier_densityFourier,
    norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp
  have hs2 := Real.sq_sqrt hp.le
  field_simp
  rw [hs2]

theorem densityFourier_mixed_character {p : ℕ} [Fact p.Prime]
    (f : ZMod p → ℂ) (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (a : ZMod p) :
    additiveFourier (fun x => densityFourier f x * χ x) a =
      ((Real.sqrt (p : ℝ) : ℂ) * (p : ℂ)⁻¹ ^ 2 * gaussSum χ ZMod.stdAddChar) *
        ∑ x : ZMod p, f x * χ⁻¹ (-a - x) := by
  rw [additiveFourier_mul_character _ χ hχ]
  simp_rw [additiveFourier_densityFourier]
  have he : (∑ b : ZMod p, f (-b) * χ⁻¹ (-(a - b))) =
      ∑ x : ZMod p, f x * χ⁻¹ (-a - x) := by
    have hh := (Equiv.neg (ZMod p)).bijective.sum_comp (fun x => f x * χ⁻¹ (-a - x))
    simpa only [Equiv.neg_apply, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm] using hh
  calc
    _ = ((Real.sqrt (p : ℝ) : ℂ) * (p : ℂ)⁻¹ ^ 2 * gaussSum χ ZMod.stdAddChar) *
        ∑ b : ZMod p, f (-b) * χ⁻¹ (-(a - b)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by rw [he]

theorem normalizedResidueIndicator_character_sum {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p)) (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (a : ZMod p) :
    (∑ x : ZMod p, normalizedResidueIndicator S x * χ⁻¹ (-a - x)) =
      (Real.sqrt (residueVariance S) : ℂ)⁻¹ * ∑ x ∈ S, χ⁻¹ (-a - x) := by
  have hsum : (∑ x : ZMod p, χ⁻¹ (-a - x)) = 0 := by
    have hh := (Equiv.subLeft (-a)).bijective.sum_comp (fun x => χ⁻¹ x)
    change (∑ x : ZMod p, χ⁻¹ (-a - x)) = ∑ x : ZMod p, χ⁻¹ x at hh
    rw [hh]
    exact MulChar.sum_eq_zero_of_ne_one (inv_ne_one.mpr hχ)
  have hf (x : ZMod p) : normalizedResidueIndicator S x =
      (Real.sqrt (residueVariance S) : ℂ)⁻¹ *
        ((if x ∈ S then 1 else 0) - (residueDensity S : ℂ)) := by
    simp only [normalizedResidueIndicator, centeredDensity, residueDensity,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast]
    split <;> push_cast <;> ring
  simp_rw [hf, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero]
  simp

theorem normalizedResidueTransform_nonprincipal {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p)) (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (a : ZMod p)
    (hS : S.Nonempty) (hSp : S.card < p) :
    ‖additiveFourier (fun x => normalizedResidueTransform S x * χ x) a‖ =
      residueDensity S / Real.sqrt (residueVariance S) *
        ‖(S.card : ℂ)⁻¹ * ∑ x ∈ S, χ⁻¹ (-a - x)‖ := by
  rw [normalizedResidueTransform, densityFourier_mixed_character _ χ hχ,
    normalizedResidueIndicator_character_sum S χ hχ a]
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hv := residueVariance_pos S hS hSp
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp
  have hsv : 0 < Real.sqrt (residueVariance S) := Real.sqrt_pos.mpr hv
  have hgauss : ‖gaussSum χ (ZMod.stdAddChar (N := p))‖ = Real.sqrt (p : ℝ) := by
    have hh := gaussSum_norm_sq χ hχ
    have he := Real.sq_sqrt hp.le
    nlinarith [norm_nonneg (gaussSum χ (ZMod.stdAddChar (N := p))), Real.sqrt_nonneg (p : ℝ)]
  simp only [norm_mul, norm_pow, norm_inv, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hs, abs_of_pos hsv, hgauss, residueDensity]
  have hs2 := Real.sq_sqrt hp.le
  field_simp
  rw [hs2]


theorem normalizedResidueTransform_mixedBound {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p)) (hlo : (1 / 3 : ℝ) ≤ residueDensity S)
    (hhi : residueDensity S ≤ 2 / 3) (β : ℝ)
    (hbias : ∀ (χ : MulChar (ZMod p) ℂ), χ ≠ 1 → ∀ a : ZMod p,
      ‖(S.card : ℂ)⁻¹ * ∑ x ∈ S, χ⁻¹ (-a - x)‖ ≤ β) :
    MixedFourierBound (normalizedResidueTransform S)
      (max (3 / Real.sqrt (p : ℝ)) (2 * β)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hS : S.Nonempty := by
    apply Finset.card_pos.mp
    have hpos : (0 : ℝ) < S.card := by
      have hh : 0 < residueDensity S := by linarith
      exact (div_pos_iff_of_pos_right hp).mp hh
    exact_mod_cast hpos
  have hSp : S.card < p := by
    have hh : residueDensity S < 1 := by linarith
    exact_mod_cast (div_lt_one hp).mp hh
  have hv : (1 / 9 : ℝ) ≤ residueVariance S := by
    dsimp [residueVariance]
    nlinarith
  have hs : (1 / 3 : ℝ) ≤ Real.sqrt (residueVariance S) := by
    have hh := Real.sq_sqrt (show 0 ≤ residueVariance S by linarith)
    nlinarith [Real.sqrt_nonneg (residueVariance S)]
  have hsv : 0 < Real.sqrt (residueVariance S) := by linarith
  have hratio : residueDensity S / Real.sqrt (residueVariance S) ≤ 2 :=
    (div_le_iff₀ hsv).mpr (by linarith)
  intro χ a
  by_cases hχ : χ = 1
  · subst χ
    rw [normalizedResidueTransform_principal]
    exact (div_le_div_of_nonneg_right (normalizedResidueIndicator_norm_le_three S hlo hhi (-a))
      (Real.sqrt_nonneg _)).trans (le_max_left _ _)
  · rw [normalizedResidueTransform_nonprincipal S χ hχ a hS hSp]
    exact (mul_le_mul hratio (hbias χ hχ a) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).trans
      (le_max_right _ _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/NormalizedResidueFamily.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


noncomputable def normalizedResidueFamily (sets : ∀ q : ℕ, Finset (ZMod q))
    (q : ℕ) : ZMod q → ℂ :=
  if h : q = 0 then fun _ => 0 else
    letI : NeZero q := ⟨h⟩
    normalizedResidueTransform (sets q)

theorem normalizedResidueFamily_eq (sets : ∀ q : ℕ, Finset (ZMod q))
    (q : ℕ) [NeZero q] :
    normalizedResidueFamily sets q = normalizedResidueTransform (sets q) := by
  simp only [normalizedResidueFamily, dite_eq_right (NeZero.ne q)]

theorem normalizedResidueFamily_zero (sets : ∀ q : ℕ, Finset (ZMod q))
    (q : ℕ) [NeZero q] : normalizedResidueFamily sets q 0 = 0 := by
  rw [normalizedResidueFamily_eq]
  exact normalizedResidueTransform_zero _

theorem normalizedResidueFamily_energy (sets : ∀ q : ℕ, Finset (ZMod q))
    (q : ℕ) [NeZero q] (h : (sets q).Nonempty) (hcard : (sets q).card < q) :
    (∑ z : ZMod q, ‖normalizedResidueFamily sets q z‖ ^ 2) = q := by
  rw [normalizedResidueFamily_eq]
  exact normalizedResidueTransform_energy _ h hcard

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PivotLossBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical
open Filter

noncomputable def pivotLogLoss (n : ℕ) (C L : ℝ) : ℝ :=
  Real.log (n.factorial : ℝ) + (n : ℝ) * C * L

theorem pivotLogLoss_nonneg (n : ℕ) (C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    0 ≤ pivotLogLoss n C L := by
  have hn : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact add_nonneg (Real.log_nonneg hn) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) hL)

theorem harmonic_pivot_loss_le {n : ℕ} (Q : Fin n → Finset ℕ) (C L : ℝ)
    (hmass : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (C * L)) :
    ((n.factorial : ℝ) * ∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) ≤
      Real.exp (pivotLogLoss n C L) := by
  have hprod : (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) ≤ Real.exp ((n : ℝ) * C * L) := by
    calc
      _ ≤ ∏ _i : Fin n, Real.exp (C * L) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hmass i)
      _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_nat_mul]; congr 1; ring
  calc
    _ ≤ (n.factorial : ℝ) * Real.exp ((n : ℝ) * C * L) :=
      mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
    _ = _ := by
      rw [pivotLogLoss, Real.exp_add, Real.exp_log (by exact_mod_cast Nat.factorial_pos n)]


theorem eventual_pivot_loss_budget (k : ℕ) (r : Fin k → ℕ) (C z : ℝ)
    (hC : 0 ≤ C) (hz : 0 < z) (hsmall : C * (∑ j, (r j : ℝ)) ≤ z / 4) :
    ∀ᶠ L : ℝ in atTop,
      (∀ j, 0 ≤ pivotLogLoss (r j) C L) ∧
      (∑ j, (pivotLogLoss (r j) C L + Real.log 2)) ≤ (⌊z * L⌋₊ : ℝ) := by
  let F := ∑ j, (Real.log ((r j).factorial : ℝ) + Real.log 2)
  filter_upwards [eventually_ge_atTop (max 0 (max (4 * F / z) (2 / z)))] with L hL
  have hL0 : 0 ≤ L := (le_max_left _ _).trans hL
  have hF : 4 * F / z ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have htwo : 2 / z ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hFL : F ≤ z * L / 4 := by
    have hh := (div_le_iff₀ hz).mp hF
    nlinarith
  have hzL : 2 ≤ z * L := by
    have hh := (div_le_iff₀ hz).mp htwo
    nlinarith
  refine ⟨fun j => pivotLogLoss_nonneg (r j) C L hC hL0, ?_⟩
  have hs : (∑ j, (pivotLogLoss (r j) C L + Real.log 2)) =
      C * (∑ j, (r j : ℝ)) * L + F := by
    dsimp [pivotLogLoss, F]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  rw [hs]
  have hc := mul_le_mul_of_nonneg_right hsmall hL0
  have hfloor := Nat.lt_floor_add_one (z * L)
  nlinarith

end Ostmann

end OAI

end
