import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeSetDivisorSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingHarmonicKeyMass
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PivotProductPrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DiagonalTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PhysicalAmplification.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

noncomputable def physicalWeight (Q : Finset ℕ) (D : ∀ p : ℕ, Finset (ZMod p))
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (n : ℤ) : ℝ :=
  (ψ ((n : ℝ) / X)).re * amplificationWeight Q D n

noncomputable def orientedQuadraticValue (ε : ℕ → ℝ) (t : ℕ → ℤ) (n : ℤ) (p : ℕ) : ℝ :=
  ε p * (jacobiSym (n - t p) p : ℝ)

theorem orientedQuadraticValue_ternary (ε : ℕ → ℝ) (t : ℕ → ℤ) (n : ℤ) (p : ℕ)
    (hε : ε p = 1 ∨ ε p = -1) :
    orientedQuadraticValue ε t n p = 0 ∨ orientedQuadraticValue ε t n p = 1 ∨
      orientedQuadraticValue ε t n p = -1 := by
  rcases hε with h | h <;>
    rcases jacobiSym.trichotomy (n - t p) p with hχ | hχ | hχ <;>
    simp [orientedQuadraticValue, h, hχ]

theorem physicalWeight_nonneg (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (ψ : 𝓢(ℝ, ℂ)) (hψ : ∀ x, 0 ≤ (ψ x).re)
    (X : ℝ) (n : ℤ) : 0 ≤ physicalWeight Q D ψ X n :=
  mul_nonneg (hψ _) (amplificationWeight_pos Q hQ D n).le

theorem physicalWeight_summable (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X) :
    Summable (physicalWeight Q D ψ X) := by
  have hsn : Summable (fun n : ℤ => ‖ψ ((n : ℝ) / X)‖) := by
    simpa only [positiveDilate_apply, div_eq_mul_inv, mul_comm] using
      schwartz_int_norm_summable (positiveDilate ψ X⁻¹ (inv_pos.mpr hX))
  apply Summable.of_norm_bounded (hsn.mul_right ((17 / 16 : ℝ) ^ Q.card))
  intro n
  rw [physicalWeight, Real.norm_eq_abs, abs_mul,
    abs_of_pos (amplificationWeight_pos Q hQ D n)]
  exact mul_le_mul (Complex.abs_re_le_norm _) (amplificationWeight_le Q hQ D n)
    (amplificationWeight_pos Q hQ D n).le (norm_nonneg _)

theorem physicalWeight_lower (Q : Finset ℕ)
    (D : ∀ p : ℕ, Finset (ZMod p)) (ψ : 𝓢(ℝ, ℂ)) (X cψ : ℝ)
    (hX : 0 < X) (hcψ : 0 ≤ cψ) (hψ : ∀ x ∈ Set.Icc (0 : ℝ) 1, cψ ≤ (ψ x).re)
    (n : ℤ) (hn0 : 0 ≤ (n : ℝ)) (hnX : (n : ℝ) ≤ X)
    (hD : ∀ p ∈ Q, (D p).card / (p : ℝ) ≤ 2 / 3)
    (hn : ∀ p ∈ Q, (n : ZMod p) ∈ D p) :
    cψ * Real.exp ((Q.card : ℝ) / 50) ≤ physicalWeight Q D ψ X n := by
  have hψ' := hψ ((n : ℝ) / X) ⟨div_nonneg hn0 hX.le, (div_le_one hX).mpr hnX⟩
  exact mul_le_mul hψ' (exp_le_amplificationWeight Q D n hD hn)
    (Real.exp_nonneg _) (hcψ.trans hψ')

theorem physical_moment_from_tail_bias
    (Q P : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (hP : 0 < P.card)
    (D : ∀ p : ℕ, Finset (ZMod p)) (ψ : 𝓢(ℝ, ℂ)) (X cψ c : ℝ)
    (hX : 0 < X) (hcψ : 0 ≤ cψ) (hc : 0 ≤ c)
    (hψ0 : ∀ x, 0 ≤ (ψ x).re)
    (hψ1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, cψ ≤ (ψ x).re)
    (S : Finset ℤ) (hS : ∀ n ∈ S, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ X)
    (hD : ∀ p ∈ Q, (D p).card / (p : ℝ) ≤ 2 / 3)
    (hSD : ∀ n ∈ S, ∀ p ∈ Q, (n : ZMod p) ∈ D p)
    (ε : ℕ → ℝ) (t : ℕ → ℤ) (hε : ∀ p ∈ P, ε p = 1 ∨ ε p = -1)
    (hbias : ∀ p ∈ P, (S.card : ℝ) * c ≤ ∑ n ∈ S, orientedQuadraticValue ε t n p)
    (k : ℕ) (heven : Even k) :
    (cψ * Real.exp ((Q.card : ℝ) / 50)) * S.card * c ^ k ≤
      ∑' n : ℤ, physicalWeight Q D ψ X n *
        ternaryMean (fun p : P => orientedQuadraticValue ε t n p) ^ k := by
  apply weighted_finite_bias_moment S (physicalWeight Q D ψ X)
    (fun n (p : P) => orientedQuadraticValue ε t n p) c
    (cψ * Real.exp ((Q.card : ℝ) / 50)) k heven (by simpa using hP) hc (by positivity)
    (physicalWeight_nonneg Q hQ D ψ hψ0 X)
    (fun n hn => physicalWeight_lower Q D ψ X cψ hX hcψ hψ1 n
      (hS n hn).1 (hS n hn).2 hD (hSD n hn))
    (physicalWeight_summable Q hQ D ψ X hX)
    (fun n p => orientedQuadraticValue_ternary ε t n p (hε p p.property))
    (fun p => hbias p p.property)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PhysicalAmplificationBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter Asymptotics

theorem eventual_amplification_log_loss (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ k K : ℝ,
      0 ≤ k → k ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ K →
      C * (1 + k) + 6 * Real.log T ≤ ε * K := by
  let D := 3 * C + 6
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hl := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 3 / 5 by norm_num)).bound zero_lt_one
  have hp := (tendsto_rpow_atTop
    (show (0 : ℝ) < 9999999 / 10000000 - 3 / 5 by norm_num)).eventually_ge_atTop
    (1000 * D / ε)
  filter_upwards [hl, hp, eventually_ge_atTop (1 : ℝ)] with T hlog hpow hT k K hk hkU hK
  have hTpos : 0 < T := by linarith
  have hlog' : Real.log T ≤ T ^ (3 / 5 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hT),
      abs_of_nonneg (Real.rpow_nonneg hTpos.le _), one_mul] using hlog
  have h1 : (1 : ℝ) ≤ T ^ (3 / 5 : ℝ) := Real.one_le_rpow hT (by norm_num)
  have hb : C * (1 + k) + 6 * Real.log T ≤ D * T ^ (3 / 5 : ℝ) := by
    have hc := mul_le_mul_of_nonneg_left h1 hC
    have hkc := mul_le_mul_of_nonneg_left hkU hC
    dsimp [D]
    nlinarith only [hc, hkc, hlog']
  have hp' := (div_le_iff₀ hε).mp hpow
  have hh := mul_le_mul_of_nonneg_right hp' (Real.rpow_nonneg hTpos.le (3 / 5 : ℝ))
  have he : (T ^ (9999999 / 10000000 - 3 / 5 : ℝ) * ε) * T ^ (3 / 5 : ℝ) =
      ε * T ^ (9999999 / 10000000 : ℝ) := by
    rw [mul_right_comm, ← Real.rpow_add hTpos]
    norm_num
    ring
  rw [he] at hh
  have hK' := mul_le_mul_of_nonneg_left hK hε.le
  have hb' : D * T ^ (3 / 5 : ℝ) ≤ ε * K := by nlinarith only [hh, hK']
  exact hb.trans hb'

theorem eventual_physical_amplification_factor (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, ∀ (k : ℕ) (K : ℝ),
      (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ K →
      Real.exp ((2 / 125 : ℝ) * K) ≤ a * Real.exp (K / 50) * c ^ k / T ^ 6 := by
  let C := |Real.log a| + |Real.log c|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  filter_upwards [eventual_amplification_log_loss C (1 / 250) hC (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with T hbudget hT k K hk hK
  have hTpos : 0 < T := by linarith
  have hb := hbudget k K (Nat.cast_nonneg _) hk hK
  have hl : -(K / 250) ≤ Real.log a + (k : ℝ) * Real.log c - 6 * Real.log T := by
    have ha' := neg_abs_le (Real.log a)
    have hc' := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log c)) (Nat.cast_nonneg k)
    have hka := mul_nonneg (abs_nonneg (Real.log a)) (Nat.cast_nonneg (α := ℝ) k)
    dsimp [C] at hb
    nlinarith only [hb, ha', hc', hka, abs_nonneg (Real.log c)]
  have he := Real.exp_le_exp.mpr hl
  have hid : Real.exp (Real.log a + (k : ℝ) * Real.log c - 6 * Real.log T) =
      a * c ^ k / T ^ 6 := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_log ha, Real.exp_nat_mul,
      Real.exp_log hc]
    have hden : Real.exp (6 * Real.log T) = T ^ 6 := by
      simpa only [Nat.cast_ofNat, Real.exp_log hTpos] using Real.exp_nat_mul (Real.log T) 6
    rw [hden]
  rw [hid] at he
  have hm := mul_le_mul_of_nonneg_left he (Real.exp_nonneg (K / 50))
  have hleft : Real.exp (K / 50) * Real.exp (-(K / 250)) =
      Real.exp ((2 / 125 : ℝ) * K) := by rw [← Real.exp_add]; congr 1; ring
  rw [hleft] at hm
  convert hm using 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HistoryCoefficientData.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap Classical

structure HistoryCoefficientData (σ : Type*) where
  leafCount : ℕ
  rangeCount : ℕ
  steps : List (HistoryPivotStep σ)
  units : Fin steps.length → ℕ
  leaves : Fin leafCount → HistoryFormula σ
  ranges : Fin rangeCount → HistoryFormula σ
  scale : Fin leafCount → ℝ
  fourier : 𝓢(ℝ, ℂ)
  frequency : Fin leafCount → ℝ
  lower : Fin leafCount → ℝ
  upper : Fin leafCount → ℝ
  lower_one : ∀ i, 1 ≤ lower i
  lower_upper : ∀ i, lower i ≤ upper i
  rangeLower : Fin rangeCount → ℝ
  rangeUpper : Fin rangeCount → ℝ

namespace HistoryCoefficientData

variable {σ : Type*}

noncomputable def value (d : HistoryCoefficientData σ) (x : σ → ℤ) : ℂ :=
  globalHistoryCoefficient d.steps d.units d.leaves d.ranges d.scale d.fourier
    d.frequency d.lower d.upper d.rangeLower d.rangeUpper x

noncomputable def factors (d : HistoryCoefficientData σ) (a : σ → ℤ) (coord : σ) :
    Fin d.leafCount → ClippedPolynomialFactor :=
  formulaFourierFactors d.leaves (fun i => (a i : ℝ)) coord d.scale d.fourier
    d.frequency d.lower d.upper d.lower_one d.lower_upper

noncomputable def polynomials (d : HistoryCoefficientData σ) (a : σ → ℤ) (coord : σ) :
    Fin ((d.leafCount + d.leafCount) + (d.rangeCount + d.rangeCount)) → Polynomial ℝ :=
  fullHistoryPolynomials (d.factors a coord)
    (formulaRangePolynomials d.ranges (fun i => (a i : ℝ)) coord d.rangeLower d.rangeUpper)

noncomputable def keep (d : HistoryCoefficientData σ) :
    (Fin ((d.leafCount + d.leafCount) + (d.rangeCount + d.rangeCount)) → Bool) → Bool :=
  fullHistoryKeep (polynomialRangeKeep d.rangeCount)

noncomputable def budget (d : HistoryCoefficientData σ) : ℝ :=
  formulaFourierBudget d.fourier d.frequency d.lower d.upper

def complexity (d : HistoryCoefficientData σ) : ℕ :=
  3 * (∑ j, (d.leaves j).cost) + 2 * ∑ j, (d.ranges j).cost

theorem budget_nonneg (d : HistoryCoefficientData σ) : 0 ≤ d.budget :=
  formulaFourierBudget_nonneg d.fourier d.frequency d.lower d.upper d.lower_upper

theorem factors_budget (d : HistoryCoefficientData σ) (a : σ → ℤ) (coord : σ) :
    smoothPolynomialBudget (d.factors a coord) = d.budget := rfl

theorem polynomials_complexity (d : HistoryCoefficientData σ) (a : σ → ℤ) (coord : σ) :
    polynomialWeightComplexity (d.factors a coord) (d.polynomials a coord) ≤ d.complexity :=
  formulaFourier_full_complexity d.leaves d.ranges (fun i => (a i : ℝ)) coord
    d.scale d.fourier d.frequency d.lower d.upper d.lower_one d.lower_upper d.rangeLower d.rangeUpper

theorem value_local (d : HistoryCoefficientData σ) (a : σ → ℤ) (coord : σ) (z : ℤ) :
    d.value (Function.update a coord z) =
      reconstructedHistoryAmplitude d.steps d.units a coord (d.factors a coord)
        (d.polynomials a coord) d.keep z :=
  globalHistoryCoefficient_local d.steps d.units d.leaves d.ranges d.scale d.fourier
    d.frequency d.lower d.upper d.lower_one d.lower_upper d.rangeLower d.rangeUpper a coord z

end HistoryCoefficientData
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordHistoryCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap Classical

theorem reconstructedWordFormula_realValue {σ : Type*} (steps : List (HistoryPivotStep σ))
    (stage : ℕ) (word : List σ) (x : σ → ℤ) (hx : ValidIntegerReconstruction steps x) :
    (reconstructedWordFormula steps stage word).realValue x =
      ((word.map (reconstructIntegers (steps.take stage) x)).prod : ℤ) :=
  (reconstructedWordFormula steps stage word).cleared.real_value_of_integer x _
    (reconstructedWordFormula_value steps stage word x hx)

noncomputable def HistoryCoefficientData.ofWords {σ : Type*} {n t : ℕ}
    (steps : List (HistoryPivotStep σ)) (units : Fin steps.length → ℕ)
    (leafStage : Fin n → ℕ) (leafWord : Fin n → List σ)
    (rangeStage : Fin t → ℕ) (rangeWord : Fin t → List σ)
    (X : Fin n → ℝ) (ψ : 𝓢(ℝ, ℂ)) (v lo hi : Fin n → ℝ)
    (hlo : ∀ j, 1 ≤ lo j) (hhi : ∀ j, lo j ≤ hi j) (glo ghi : Fin t → ℝ) :
    HistoryCoefficientData σ where
  leafCount := n
  rangeCount := t
  steps := steps
  units := units
  leaves := fun j => reconstructedWordFormula steps (leafStage j) (leafWord j)
  ranges := fun j => reconstructedWordFormula steps (rangeStage j) (rangeWord j)
  scale := X
  fourier := ψ
  frequency := v
  lower := lo
  upper := hi
  lower_one := hlo
  lower_upper := hhi
  rangeLower := glo
  rangeUpper := ghi

theorem HistoryCoefficientData.ofWords_complexity {σ : Type*} {n t : ℕ}
    (steps : List (HistoryPivotStep σ)) (units : Fin steps.length → ℕ)
    (leafStage : Fin n → ℕ) (leafWord : Fin n → List σ)
    (rangeStage : Fin t → ℕ) (rangeWord : Fin t → List σ)
    (X : Fin n → ℝ) (ψ : 𝓢(ℝ, ℂ)) (v lo hi : Fin n → ℝ)
    (hlo : ∀ j, 1 ≤ lo j) (hhi : ∀ j, lo j ≤ hi j) (glo ghi : Fin t → ℝ)
    (C W : ℕ) (hC : 1 ≤ C)
    (hsize : ∀ step ∈ steps, step.left.length + step.right.length + 4 ≤ C)
    (hleaf : ∀ j, (leafWord j).length ≤ W) (hrange : ∀ j, (rangeWord j).length ≤ W) :
    (HistoryCoefficientData.ofWords steps units leafStage leafWord rangeStage rangeWord
      X ψ v lo hi hlo hhi glo ghi).complexity ≤
        (3 * n + 2 * t) * (W * C ^ steps.length + 1) := by
  have hb (stage : ℕ) (word : List σ) (hw : word.length ≤ W) :
      (reconstructedWordFormula steps stage word).cost ≤ W * C ^ steps.length + 1 :=
    (reconstructedWordFormula_cost steps stage word C hC hsize).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hw) 1)
  have hl : (∑ j : Fin n, (reconstructedWordFormula steps (leafStage j) (leafWord j)).cost) ≤
      n * (W * C ^ steps.length + 1) := by
    calc
      _ ≤ ∑ _j : Fin n, (W * C ^ steps.length + 1) :=
        Finset.sum_le_sum fun j _ => hb _ _ (hleaf j)
      _ = _ := by simp
  have hr : (∑ j : Fin t, (reconstructedWordFormula steps (rangeStage j) (rangeWord j)).cost) ≤
      t * (W * C ^ steps.length + 1) := by
    calc
      _ ≤ ∑ _j : Fin t, (W * C ^ steps.length + 1) :=
        Finset.sum_le_sum fun j _ => hb _ _ (hrange j)
      _ = _ := by simp
  dsimp only [HistoryCoefficientData.complexity, HistoryCoefficientData.ofWords]
  nlinarith


theorem HistoryCoefficientData.ofWords_value {σ : Type*} {n t : ℕ}
    (steps : List (HistoryPivotStep σ)) (units : Fin steps.length → ℕ)
    (leafStage : Fin n → ℕ) (leafWord : Fin n → List σ)
    (rangeStage : Fin t → ℕ) (rangeWord : Fin t → List σ)
    (X : Fin n → ℝ) (ψ : 𝓢(ℝ, ℂ)) (v lo hi : Fin n → ℝ)
    (hlo : ∀ j, 1 ≤ lo j) (hhi : ∀ j, lo j ≤ hi j) (glo ghi : Fin t → ℝ)
    (x : σ → ℤ) (hx : ValidIntegerReconstruction steps x) :
    (HistoryCoefficientData.ofWords steps units leafStage leafWord rangeStage rangeWord
      X ψ v lo hi hlo hhi glo ghi).value x =
      (if ∀ i, IsUnit ((reconstructedPivotAt steps x i : ℤ) : ZMod (units i)) then 1 else 0) *
      (if (∀ j, ((((rangeWord j).map (reconstructIntegers (steps.take (rangeStage j)) x)).prod : ℤ) : ℝ)
          ∈ Set.Icc (glo j) (ghi j)) ∧
        (∀ j, ((((leafWord j).map (reconstructIntegers (steps.take (leafStage j)) x)).prod : ℤ) : ℝ) / X j
          ∈ Set.Icc (lo j) (hi j)) then 1 else 0) *
      ∏ j, normalizedFourierProfile ψ (v j)
        (((((leafWord j).map (reconstructIntegers (steps.take (leafStage j)) x)).prod : ℤ) : ℝ) / X j) := by
  simp only [HistoryCoefficientData.value, HistoryCoefficientData.ofWords,
    globalHistoryCoefficient, globalHistoryArchCoefficient, hx, true_and,
    reconstructedWordFormula_realValue steps _ _ x hx]
  simp only [mul_assoc]
  rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HistoryFourierConjugation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped FourierTransform SchwartzMap ComplexConjugate
open MeasureTheory

theorem real_schwartz_fourier_conj (ψ : 𝓢(ℝ, ℂ))
    (hreal : ∀ x, conj (ψ x) = ψ x) (t : ℝ) :
    conj (𝓕 ψ t) = 𝓕 ψ (-t) := by
  change conj (𝓕 (ψ : ℝ → ℂ) t) = 𝓕 (ψ : ℝ → ℂ) (-t)
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [smul_eq_mul, map_mul, hreal, ← Complex.exp_conj]
  congr 2
  norm_num [inner]
  exact Or.inl (map_natCast (starRingEnd ℂ) 2)

theorem normalizedFourierProfile_conj (ψ : ℝ → ℂ)
    (hψ : ∀ x, conj (ψ x) = ψ (-x)) (v z : ℝ) :
    conj (normalizedFourierProfile ψ v z) = normalizedFourierProfile ψ (-v) z := by
  simp only [normalizedFourierProfile, map_mul, Complex.conj_ofReal, hψ]
  congr 1
  congr 1
  ring


theorem normalizedFourierProfile_fourier_conj (ψ : 𝓢(ℝ, ℂ))
    (hreal : ∀ x, conj (ψ x) = ψ x) (v z : ℝ) :
    conj (normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v z) =
      normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) (-v) z :=
  normalizedFourierProfile_conj (𝓕 ψ : 𝓢(ℝ, ℂ)) (real_schwartz_fourier_conj ψ hreal) v z


theorem signedFourierLeaves {n : ℕ} (ψ : 𝓢(ℝ, ℂ))
    (hreal : ∀ x, conj (ψ x) = ψ x) (v z : Fin n → ℝ) (sign : Fin n → Bool) :
    (∏ j, if sign j then normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) (v j) (z j)
      else conj (normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) (v j) (z j))) =
      ∏ j, normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) (if sign j then v j else -v j) (z j) := by
  apply Finset.prod_congr rfl
  intro j _
  cases hs : sign j
  · exact normalizedFourierProfile_fourier_conj ψ hreal (v j) (z j)
  · rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/MatchedHarmonicPrior.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def counterpartRoleFactor {n : ℕ} (P : Finset ℕ)
    (Q : Fin n → Finset ℕ) (e : Equiv.Perm (Fin n)) (i : Fin n) (p : P) : ℝ :=
  if (p : ℕ) ∈ Q (e.symm i) then 1 else 0

theorem counterpartRoleFactor_mem_Icc {n : ℕ} (P : Finset ℕ)
    (Q : Fin n → Finset ℕ) (e : Equiv.Perm (Fin n)) (i : Fin n) (p : P) :
    counterpartRoleFactor P Q e i p ∈ Set.Icc (0 : ℝ) 1 := by
  unfold counterpartRoleFactor
  split_ifs <;> constructor <;> norm_num


theorem matched_harmonic_prior {n : ℕ} (P : Finset ℕ)
    (Q : Fin n → Finset ℕ) (e : Equiv.Perm (Fin n)) (x : Fin n → P) :
    productPrior (fun i => primeSubsetPrior P (Q i)) (fun i => x (e i)) =
      (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * (∏ i, (x i : ℝ))⁻¹ *
        ∏ i, counterpartRoleFactor P Q e i (x i) := by
  have hatom (i : Fin n) : primeSubsetPrior P (Q i) (x (e i)) =
      (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹ * (x (e i) : ℝ)⁻¹ *
        counterpartRoleFactor P Q e (e i) (x (e i)) := by
    simp only [primeSubsetPrior, counterpartRoleFactor, Equiv.symm_apply_apply]
    split_ifs <;> simp only [mul_one, mul_zero]
    ring
  unfold productPrior
  simp_rw [hatom]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Equiv.prod_comp e (fun i => (x i : ℝ)⁻¹),
    Equiv.prod_comp e (fun i => counterpartRoleFactor P Q e i (x i))]
  simp only [Finset.prod_inv_distrib]

theorem counterpartRoleFactor_norm {n : ℕ} (P : Finset ℕ)
    (Q : Fin n → Finset ℕ) (e : Equiv.Perm (Fin n)) (i : Fin n) (p : P) :
    ‖(counterpartRoleFactor P Q e i p : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (counterpartRoleFactor_mem_Icc P Q e i p).1]
  exact (counterpartRoleFactor_mem_Icc P Q e i p).2


theorem matched_harmonic_prior_normalized {n : ℕ} (P : Finset ℕ)
    (Q : Fin n → Finset ℕ) (e : Equiv.Perm (Fin n)) (x : Fin n → P)
    (X : ℝ) (hX : 0 < X) (hprod : X ≤ ∏ i, (x i : ℝ)) :
    ∃ U : ℝ, U ∈ Set.Icc 0 1 ∧
      productPrior (fun i => primeSubsetPrior P (Q i)) (fun i => x (e i)) =
        (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * X⁻¹ * U ∧
      U = (X / (∏ i, (x i : ℝ))) * ∏ i, counterpartRoleFactor P Q e i (x i) := by
  let R := ∏ i, counterpartRoleFactor P Q e i (x i)
  have hR0 : 0 ≤ R := Finset.prod_nonneg (fun i _ => (counterpartRoleFactor_mem_Icc P Q e i (x i)).1)
  have hR1 : R ≤ 1 := Finset.prod_le_one₀
    (fun i _ => (counterpartRoleFactor_mem_Icc P Q e i (x i)).1)
    (fun i _ => (counterpartRoleFactor_mem_Icc P Q e i (x i)).2)
  have hprodpos : 0 < ∏ i, (x i : ℝ) := hX.trans_le hprod
  refine ⟨X / (∏ i, (x i : ℝ)) * R, ⟨by positivity, ?_⟩, ?_, rfl⟩
  · exact (mul_le_mul (div_le_one_of_le₀ hprod hprodpos.le) hR1 hR0 (by norm_num)).trans
      (by norm_num)
  · rw [matched_harmonic_prior]
    dsimp only [R]
    field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PositiveWordStatistic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

noncomputable def wordStatisticTerm {m : ℕ} (ψ : 𝓢(ℝ, ℂ)) (X : ℝ)
    (G : ℤ → ℂ) (R : Fin m → ℤ → ℂ) (a : ℤ) : ℝ :=
  (ψ ((a : ℝ) / X)).re * ‖G a‖ ^ 2 * ∏ i, ‖R i a‖ ^ 2

theorem wordStatisticTerm_nonneg {m : ℕ} (ψ : 𝓢(ℝ, ℂ)) (X : ℝ)
    (G : ℤ → ℂ) (R : Fin m → ℤ → ℂ) (hψ : ∀ x, 0 ≤ (ψ x).re) (a : ℤ) :
    0 ≤ wordStatisticTerm ψ X G R a := by
  unfold wordStatisticTerm
  have hψa := hψ ((a : ℝ) / X)
  positivity

theorem wordStatisticTerm_summable {m : ℕ} (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X)
    (G : ℤ → ℂ) (R : Fin m → ℤ → ℂ) (hψ : ∀ x, 0 ≤ (ψ x).re)
    (hG : ∀ a, ‖G a‖ ≤ 1) (hR : ∀ i a, ‖R i a‖ ≤ 1) :
    Summable (wordStatisticTerm ψ X G R) := by
  have hsum : Summable (fun a : ℤ => ‖ψ ((a : ℝ) / X)‖) := by
    simpa only [positiveDilate_apply, div_eq_mul_inv, mul_comm] using
      schwartz_int_norm_summable (positiveDilate ψ X⁻¹ (inv_pos.mpr hX))
  apply Summable.of_norm_bounded hsum
  intro a
  rw [Real.norm_eq_abs, abs_of_nonneg (wordStatisticTerm_nonneg ψ X G R hψ a)]
  have hg : ‖G a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (G a), hG a]
  have hr : (∏ i, ‖R i a‖ ^ 2) ≤ 1 := Finset.prod_le_one₀
    (fun i _ => sq_nonneg _) (fun i _ => by nlinarith [norm_nonneg (R i a), hR i a])
  calc
    wordStatisticTerm ψ X G R a ≤ (ψ ((a : ℝ) / X)).re := by
      unfold wordStatisticTerm
      exact (mul_le_of_le_one_right (mul_nonneg (hψ _) (sq_nonneg _)) hr).trans
        (mul_le_of_le_one_right (hψ _) hg)
    _ ≤ ‖ψ ((a : ℝ) / X)‖ := Complex.re_le_norm _


theorem wordStatistic_lower {m : ℕ} (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X)
    (G : ℤ → ℂ) (R : Fin m → ℤ → ℂ) (S : Finset ℤ)
    (hψ : ∀ x, 0 ≤ (ψ x).re) (hG : ∀ a, ‖G a‖ ≤ 1) (hR : ∀ i a, ‖R i a‖ ≤ 1)
    (c u δ : ℝ) (hu : 0 ≤ u) (hδ : 0 ≤ δ)
    (hcS : ∀ a ∈ S, c ≤ (ψ ((a : ℝ) / X)).re)
    (huS : ∀ a ∈ S, u ≤ ‖G a‖) (hδS : ∀ a ∈ S, ∀ i, δ ≤ ‖R i a‖) :
    S.card * (c * u ^ 2 * δ ^ (2 * m)) ≤ ∑' a : ℤ, wordStatisticTerm ψ X G R a := by
  have hpoint : ∀ a ∈ S, c * u ^ 2 * δ ^ (2 * m) ≤ wordStatisticTerm ψ X G R a := by
    intro a ha
    have hψa := hψ ((a : ℝ) / X)
    have hg : u ^ 2 ≤ ‖G a‖ ^ 2 := pow_le_pow_left₀ hu (huS a ha) _
    have hr : δ ^ (2 * m) ≤ ∏ i, ‖R i a‖ ^ 2 := by
      rw [pow_mul]
      calc
        (δ ^ 2) ^ m = ∏ _i : Fin m, δ ^ 2 := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
          (fun i _ => pow_le_pow_left₀ hδ (hδS a ha i) _)
    exact mul_le_mul (mul_le_mul (hcS a ha) hg (sq_nonneg _) (hψ _)) hr
      (by positivity) (by positivity)
  have hfinite := Finset.sum_le_sum hpoint
  simp only [Finset.sum_const, nsmul_eq_mul] at hfinite
  exact hfinite.trans ((wordStatisticTerm_summable ψ X hX G R hψ hG hR).sum_le_tsum S
    (fun a _ => wordStatisticTerm_nonneg ψ X G R hψ a))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/DoubledWordExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate SchwartzMap Classical

theorem weighted_mean_norm_sq {A : Type*} [Fintype A] (w : A → ℝ) (F : A → ℂ) :
    ‖∑ x, (w x : ℂ) * F x‖ ^ 2 =
      ∑ x, ∑ y, w x * w y * (F x * conj (F y)).re := by
  have he : (∑ x, (w x : ℂ) * F x) * conj (∑ x, (w x : ℂ) * F x) =
      ∑ x, ∑ y, ((w x * w y : ℝ) : ℂ) * (F x * conj (F y)) := by
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [Complex.mul_conj'] at he
  have hr := congrArg Complex.re he
  simpa only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] using hr

noncomputable def jointWordPrior {A : Type*} {k m : ℕ}
    (μ : Fin k → A → ℝ) (ν : Fin m → A → ℝ)
    (z : (Fin k → A) × (Fin m → A)) : ℝ := productPrior μ z.1 * productPrior ν z.2

noncomputable def jointWordAmplitude {A B : Type*} {k m : ℕ}
    (F : Fin k → A → ℂ) (R : Fin m → A → ℂ) (bin : (Fin k → A) → B) (b : B)
    (z : (Fin k → A) × (Fin m → A)) : ℂ :=
  if bin z.1 = b then (∏ i, F i (z.1 i)) * ∏ i, R i (z.2 i) else 0

theorem joint_word_mean {A B : Type*} [Fintype A] {k m : ℕ}
    (μ : Fin k → A → ℝ) (ν : Fin m → A → ℝ)
    (F : Fin k → A → ℂ) (R : Fin m → A → ℂ) (bin : (Fin k → A) → B) (b : B) :
    (∑ z, (jointWordPrior μ ν z : ℂ) * jointWordAmplitude F R bin b z) =
      binnedWordAverage μ F bin b * ∏ i, ∑ x, (ν i x : ℂ) * R i x := by
  classical
  have hcell : (∑ y : Fin m → A, (productPrior ν y : ℂ) * ∏ i, R i (y i)) =
      ∏ i, ∑ x, (ν i x : ℂ) * R i x := by
    simp_rw [productPrior, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun (i : Fin m) (x : A) => (ν i x : ℂ) * R i x)).symm
  rw [← hcell, binnedWordAverage, Finset.sum_mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : bin x = b
  · simp only [jointWordPrior, jointWordAmplitude, h, ite_true, Complex.ofReal_mul]
    ring
  · simp [jointWordPrior, jointWordAmplitude, h]

theorem jointWordAmplitude_norm_le_one {A B : Type*} {k m : ℕ}
    (F : Fin k → A → ℂ) (R : Fin m → A → ℂ) (bin : (Fin k → A) → B) (b : B)
    (hF : ∀ i x, ‖F i x‖ ≤ 1) (hR : ∀ i x, ‖R i x‖ ≤ 1)
    (z : (Fin k → A) × (Fin m → A)) :
    ‖jointWordAmplitude F R bin b z‖ ≤ 1 := by
  unfold jointWordAmplitude
  split_ifs
  · rw [norm_mul, norm_prod, norm_prod]
    have hf := Finset.prod_le_one₀ (s := Finset.univ) (fun i _ => norm_nonneg (F i (z.1 i)))
      (fun i _ => hF i (z.1 i))
    have hr := Finset.prod_le_one₀ (s := Finset.univ) (fun i _ => norm_nonneg (R i (z.2 i)))
      (fun i _ => hR i (z.2 i))
    exact (mul_le_mul_of_nonneg_left hr (Finset.prod_nonneg (fun i _ => norm_nonneg _))).trans
      (by simpa only [mul_one] using hf)
  · simp

theorem bounded_schwartz_real_correlation_summable (ψ : 𝓢(ℝ, ℂ)) (X : ℝ)
    (hX : 0 < X) (F G : ℤ → ℂ) (hF : ∀ a, ‖F a‖ ≤ 1) (hG : ∀ a, ‖G a‖ ≤ 1) :
    Summable (fun a : ℤ => (ψ ((a : ℝ) / X)).re * (F a * conj (G a)).re) := by
  have hs : Summable (fun a : ℤ => ‖ψ ((a : ℝ) / X)‖) := by
    simpa only [positiveDilate_apply, div_eq_mul_inv, mul_comm] using
      schwartz_int_norm_summable (positiveDilate ψ X⁻¹ (inv_pos.mpr hX))
  apply Summable.of_norm_bounded hs
  intro a
  rw [Real.norm_eq_abs, abs_mul]
  have hc : |(F a * conj (G a)).re| ≤ 1 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_left (hG a) (norm_nonneg _)).trans
      (by simpa only [mul_one] using hF a)
  exact (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans
    (by simpa only [mul_one] using Complex.abs_re_le_norm (ψ ((a : ℝ) / X)))


theorem word_statistic_double_expansion {A B : Type*} [Fintype A] {k m : ℕ}
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (μ : Fin k → A → ℝ) (ν : Fin m → A → ℝ)
    (F : ℤ → Fin k → A → ℂ) (R : ℤ → Fin m → A → ℂ)
    (bin : (Fin k → A) → B) (b : B) (a : ℤ) :
    wordStatisticTerm ψ X (fun a => binnedWordAverage μ (F a) bin b)
      (fun i a => ∑ x, (ν i x : ℂ) * R a i x) a =
      (ψ ((a : ℝ) / X)).re *
        ∑ z, ∑ z', jointWordPrior μ ν z * jointWordPrior μ ν z' *
          (jointWordAmplitude (F a) (R a) bin b z *
            conj (jointWordAmplitude (F a) (R a) bin b z')).re := by
  calc
    _ = (ψ ((a : ℝ) / X)).re *
        ‖binnedWordAverage μ (F a) bin b * ∏ i, ∑ x, (ν i x : ℂ) * R a i x‖ ^ 2 := by
      simp only [wordStatisticTerm, norm_mul, norm_prod, mul_pow, Finset.prod_pow]
      ring
    _ = (ψ ((a : ℝ) / X)).re *
        ‖∑ z, (jointWordPrior μ ν z : ℂ) * jointWordAmplitude (F a) (R a) bin b z‖ ^ 2 := by
      rw [joint_word_mean]
    _ = _ := congrArg (fun t => (ψ ((a : ℝ) / X)).re * t)
      (weighted_mean_norm_sq (jointWordPrior μ ν) (jointWordAmplitude (F a) (R a) bin b))


theorem word_statistic_tsum_double_expansion {A B : Type*} [Fintype A] {k m : ℕ}
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X)
    (μ : Fin k → A → ℝ) (ν : Fin m → A → ℝ)
    (F : ℤ → Fin k → A → ℂ) (R : ℤ → Fin m → A → ℂ)
    (hF : ∀ a i x, ‖F a i x‖ ≤ 1) (hR : ∀ a i x, ‖R a i x‖ ≤ 1)
    (bin : (Fin k → A) → B) (b : B) :
    (∑' a : ℤ, wordStatisticTerm ψ X (fun a => binnedWordAverage μ (F a) bin b)
      (fun i a => ∑ x, (ν i x : ℂ) * R a i x) a) =
      ∑ z, ∑ z', jointWordPrior μ ν z * jointWordPrior μ ν z' *
        ∑' a : ℤ, (ψ ((a : ℝ) / X)).re *
          (jointWordAmplitude (F a) (R a) bin b z *
            conj (jointWordAmplitude (F a) (R a) bin b z')).re := by
  let C (a : ℤ) (z z' : (Fin k → A) × (Fin m → A)) : ℝ :=
    (ψ ((a : ℝ) / X)).re * (jointWordAmplitude (F a) (R a) bin b z *
      conj (jointWordAmplitude (F a) (R a) bin b z')).re
  have hC (z z' : (Fin k → A) × (Fin m → A)) : Summable (fun a => C a z z') :=
    bounded_schwartz_real_correlation_summable ψ X hX _ _
      (fun a => jointWordAmplitude_norm_le_one (F a) (R a) bin b (hF a) (hR a) z)
      (fun a => jointWordAmplitude_norm_le_one (F a) (R a) bin b (hF a) (hR a) z')
  have hs (z z') : Summable (fun a => jointWordPrior μ ν z * jointWordPrior μ ν z' * C a z z') :=
    (hC z z').mul_left _
  have he (a : ℤ) : wordStatisticTerm ψ X (fun a => binnedWordAverage μ (F a) bin b)
      (fun i a => ∑ x, (ν i x : ℂ) * R a i x) a =
      ∑ z, ∑ z', jointWordPrior μ ν z * jointWordPrior μ ν z' * C a z z' := by
    rw [word_statistic_double_expansion]
    simp only [Finset.mul_sum, C]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro z' _
    ring
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun z _ => summable_sum (fun z' _ => hs z z'))]
  apply Finset.sum_congr rfl
  intro z _
  rw [Summable.tsum_finsetSum (fun z' _ => hs z z')]
  simp only [tsum_mul_left, C]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeTupleFiber.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem prime_tuple_prior_point_bound {n : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (μ : Fin n → P → ℝ) (C : Fin n → ℝ)
    (hμ : ∀ i p, 0 ≤ μ i p) (hbound : ∀ i (p : P), (p : ℝ) * μ i p ≤ C i)
    (x : Fin n → P) :
    productPrior μ x ≤ (∏ i, C i) * (∏ i, (x i : ℝ))⁻¹ := by
  have hi (i : Fin n) : μ i (x i) ≤ C i * (x i : ℝ)⁻¹ := by
    have hp : 0 < (x i : ℝ) := Nat.cast_pos.mpr (hP (x i) (x i).property).pos
    exact (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hbound i (x i))
  have h := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => hμ i (x i)) (fun i _ => hi i)
  simpa only [productPrior, Finset.prod_mul_distrib, Finset.prod_inv_distrib] using h

theorem prime_tuple_prior_product_mass {n : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (μ : Fin n → P → ℝ) (C : Fin n → ℝ)
    (hμ : ∀ i p, 0 ≤ μ i p) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i (p : P), (p : ℝ) * μ i p ≤ C i) (M : ℕ) :
    (∑ x : Fin n → P, if Function.Injective x ∧ (∏ i, (x i : ℕ)) = M then
      productPrior μ x else 0) ≤ (n.factorial : ℝ) * (∏ i, C i) * (M : ℝ)⁻¹ := by
  let S := (Finset.univ : Finset (Fin n → P)).filter
    (fun x : Fin n → P => Function.Injective x ∧ (∏ i, (x i : ℕ)) = M)
  have hc := card_distinct_prime_product_fiber P hP n M
  calc
    _ = ∑ x ∈ S, productPrior μ x := (Finset.sum_filter ..).symm
    _ ≤ ∑ _x ∈ S, (∏ i, C i) * (M : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro x hx
      have he : (∏ i, (x i : ℝ)) = (M : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hx).2.2
      simpa only [he] using prime_tuple_prior_point_bound P hP μ C hμ hbound x
    _ = (S.card : ℝ) * ((∏ i, C i) * (M : ℝ)⁻¹) := by simp
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hc : (S.card : ℝ) ≤ n.factorial)
        (mul_nonneg (Finset.prod_nonneg (fun i _ => hC i)) (by positivity))


theorem prime_tuple_prior_frequency_mass {n : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (μ : Fin n → P → ℝ) (C : Fin n → ℝ)
    (hμ : ∀ i p, 0 ≤ μ i p) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i (p : P), (p : ℝ) * μ i p ≤ C i) (V M : ℕ) (s : ℤ) :
    (∑ x : Fin n → P, ∑ v : transferFrequencyRange V,
      if Function.Injective x ∧ (∏ i, (x i : ℕ)) = M ∧ (v : ℤ) = s then
        productPrior μ x else 0) ≤
      (n.factorial : ℝ) * (∏ i, C i) * (M : ℝ)⁻¹ := by
  apply le_trans _ (prime_tuple_prior_product_mass P hP μ C hμ hC hbound M)
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : Function.Injective x ∧ (∏ i, (x i : ℕ)) = M
  · have he : (∑ v : transferFrequencyRange V, if (v : ℤ) = s then productPrior μ x else 0) =
        if s ∈ transferFrequencyRange V then productPrior μ x else 0 := by
      rw [Finset.sum_coe_sort (transferFrequencyRange V)
        (fun v : ℤ => if v = s then productPrior μ x else 0)]
      simp only [Finset.sum_ite_eq']
    have hi : (∑ v : transferFrequencyRange V,
        if Function.Injective x ∧ (∏ i, (x i : ℕ)) = M ∧ (v : ℤ) = s then
          productPrior μ x else 0) =
        ∑ v : transferFrequencyRange V, if (v : ℤ) = s then productPrior μ x else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [hx.1, hx.2, true_and]
    rw [hi, he, ite_eq_left hx]
    split_ifs
    · rfl
    · exact productPrior_nonneg μ hμ x
  · have hi : ∀ v : transferFrequencyRange V,
        ¬ (Function.Injective x ∧ (∏ i, (x i : ℕ)) = M ∧ (v : ℤ) = s) :=
      fun _ h => hx ⟨h.1, h.2.1⟩
    simp only [hi, ite_false, Finset.sum_const_zero, hx]
    exact le_rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/BoundedWordStatistic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators SchwartzMap


theorem wordStatisticTerm_summable_of_bounded {m : ℕ}
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X)
    (G : ℤ → ℂ) (R : Fin m → ℤ → ℂ) (CG : ℝ) (CR : Fin m → ℝ)
    (hψ : ∀ x, 0 ≤ (ψ x).re)
    (hG : ∀ a, ‖G a‖ ≤ CG) (hR : ∀ i a, ‖R i a‖ ≤ CR i) :
    Summable (wordStatisticTerm ψ X G R) := by
  have hsum : Summable (fun a : ℤ => ‖ψ ((a : ℝ) / X)‖) := by
    simpa only [positiveDilate_apply, div_eq_mul_inv, mul_comm] using
      schwartz_int_norm_summable (positiveDilate ψ X⁻¹ (inv_pos.mpr hX))
  apply Summable.of_norm_bounded (hsum.mul_right (CG ^ 2 * ∏ i, CR i ^ 2))
  intro a
  rw [Real.norm_eq_abs, abs_of_nonneg (wordStatisticTerm_nonneg ψ X G R hψ a)]
  have hg : ‖G a‖ ^ 2 ≤ CG ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hG a) 2
  have hr : (∏ i, ‖R i a‖ ^ 2) ≤ ∏ i, CR i ^ 2 :=
    Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hR i a) 2)
  calc
    wordStatisticTerm ψ X G R a ≤
        ‖ψ ((a : ℝ) / X)‖ * (CG ^ 2 * ∏ i, CR i ^ 2) := by
      unfold wordStatisticTerm
      rw [← mul_assoc]
      exact mul_le_mul (mul_le_mul (Complex.re_le_norm _) hg
        (sq_nonneg _) (norm_nonneg _)) hr (by positivity) (by positivity)
    _ = _ := rfl


theorem endpoint_mean_sq_le {ι : Type*} (E : Finset ι) (G : ι → ℂ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hmean : (E.card : ℝ) * δ ≤ ∑ a ∈ E, (G a).re) :
    (E.card : ℝ) * δ ^ 2 ≤ ∑ a ∈ E, ‖G a‖ ^ 2 := by
  by_cases hE : E.card = 0
  · have he : E = ∅ := Finset.card_eq_zero.mp hE
    simp only [he, Finset.card_empty, Nat.cast_zero, zero_mul, Finset.sum_empty, le_refl]
  have hc : (0 : ℝ) < E.card := by exact_mod_cast Nat.pos_of_ne_zero hE
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) (fun a => (G a).re)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hre : (∑ a ∈ E, (G a).re ^ 2) ≤ ∑ a ∈ E, ‖G a‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro a _
    simpa only [Complex.normSq_eq_norm_sq, pow_two] using Complex.re_sq_le_normSq (G a)
  have hlow : ((E.card : ℝ) * δ) ^ 2 ≤ (∑ a ∈ E, (G a).re) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hc.le hδ) hmean 2
  have hupper := hcs.trans (mul_le_mul_of_nonneg_left hre hc.le)
  nlinarith


theorem wordStatistic_lower_of_endpoint_mean {m : ℕ}
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X)
    (G : ℤ → ℂ) (R : Fin m → ℤ → ℂ) (E : Finset ℤ)
    (CG : ℝ) (CR : Fin m → ℝ)
    (hψ : ∀ x, 0 ≤ (ψ x).re)
    (hG : ∀ a, ‖G a‖ ≤ CG) (hR : ∀ i a, ‖R i a‖ ≤ CR i)
    (c δ γ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hcE : ∀ a ∈ E, c ≤ (ψ ((a : ℝ) / X)).re)
    (hmean : (E.card : ℝ) * δ ≤ ∑ a ∈ E, (G a).re)
    (hγE : ∀ a ∈ E, ∀ i, γ ≤ ‖R i a‖) :
    (E.card : ℝ) * (c * δ ^ 2 * γ ^ (2 * m)) ≤
      ∑' a : ℤ, wordStatisticTerm ψ X G R a := by
  have hm := endpoint_mean_sq_le E G δ hδ hmean
  have hfinite : c * γ ^ (2 * m) * (∑ a ∈ E, ‖G a‖ ^ 2) ≤
      ∑ a ∈ E, wordStatisticTerm ψ X G R a := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    have hr : γ ^ (2 * m) ≤ ∏ i, ‖R i a‖ ^ 2 := by
      rw [pow_mul]
      calc
        (γ ^ 2) ^ m = ∏ _i : Fin m, γ ^ 2 := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
          (fun i _ => pow_le_pow_left₀ hγ (hγE a ha i) 2)
    unfold wordStatisticTerm
    calc
      c * γ ^ (2 * m) * ‖G a‖ ^ 2 = c * ‖G a‖ ^ 2 * γ ^ (2 * m) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (hcE a ha) (sq_nonneg _)) hr
        (by positivity) (mul_nonneg (hψ _) (sq_nonneg _))
  calc
    _ = c * γ ^ (2 * m) * ((E.card : ℝ) * δ ^ 2) := by ring
    _ ≤ c * γ ^ (2 * m) * (∑ a ∈ E, ‖G a‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ ∑ a ∈ E, wordStatisticTerm ψ X G R a := hfinite
    _ ≤ _ := (wordStatisticTerm_summable_of_bounded ψ X hX G R CG CR hψ hG hR).sum_le_tsum E
      (fun a _ => wordStatisticTerm_nonneg ψ X G R hψ a)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialWordLowerBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap


theorem initial_word_lower_bound {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    {k m : ℕ} (E : Finset ℕ) (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X)
    (μ : Fin k → A → ℝ) (F : ℤ → Fin k → A → ℂ)
    (bin : (Fin k → A) → B) (R : Fin m → ℤ → ℂ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, ∑ x, μ i x = 1)
    (hF : ∀ a i x, ‖F a i x‖ ≤ 1) (hR : ∀ i a, ‖R i a‖ ≤ 1)
    (c δ γ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hψ : ∀ x, 0 ≤ (ψ x).re)
    (hcE : ∀ a ∈ E, c ≤ (ψ ((a : ℝ) / X)).re)
    (hmean : ∀ a ∈ E, ∀ i, δ ≤ (∑ x, (μ i x : ℂ) * F a i x).re)
    (hcell : ∀ a ∈ E, ∀ i, γ ≤ (R i a).re) :
    ∃ b : B,
      (E.card : ℝ) / Fintype.card B *
        (c * (δ ^ k / Fintype.card B) ^ 2 * γ ^ (2 * m)) ≤
      ∑' a : ℤ, wordStatisticTerm ψ X (fun a => binnedWordAverage μ (F a) bin b) R a := by
  let v : ℕ → B → ℂ := fun a => binnedWordAverage μ (F a) bin
  obtain ⟨b, S, hSE, hcard, hbin⟩ := common_large_bin E v (δ ^ k) (by
    intro a ha
    exact binnedWordAverage_total_lower μ (F a) bin δ hδ (hmean a ha))
  let S' := S.image (fun a : ℕ => (a : ℤ))
  have hS' : S'.card = S.card := Finset.card_image_of_injective _ (by
    intro a b h
    change (a : ℤ) = (b : ℤ) at h
    exact_mod_cast h)
  have hcardB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hpop : (E.card : ℝ) / Fintype.card B ≤ S'.card := by
    apply (div_le_iff₀ hcardB).mpr
    rw [hS']
    have hh : (E.card : ℝ) ≤ (Fintype.card B : ℝ) * S.card := by exact_mod_cast hcard
    nlinarith
  have hlow := wordStatistic_lower ψ X hX
    (fun a => binnedWordAverage μ (F a) bin b) R S' hψ
    (fun a => binnedWordAverage_norm_le_one μ (F a) bin b hμ hmass (hF a)) hR
    c (δ ^ k / Fintype.card B) γ (by positivity) hγ
    (by
      intro a ha
      change a ∈ S.image (fun a : ℕ => (a : ℤ)) at ha
      obtain ⟨z, hz, hza⟩ := Finset.mem_image.mp ha
      subst a
      simpa only [Int.cast_natCast] using hcE z (hSE hz))
    (by
      intro a ha
      change a ∈ S.image (fun a : ℕ => (a : ℤ)) at ha
      obtain ⟨z, hz, hza⟩ := Finset.mem_image.mp ha
      subst a
      apply (div_le_iff₀ hcardB).mpr
      have hh := hbin z hz
      simpa [v, mul_comm] using hh)
    (by
      intro a ha i
      change a ∈ S.image (fun a : ℕ => (a : ℤ)) at ha
      obtain ⟨z, hz, hza⟩ := Finset.mem_image.mp ha
      subst a
      exact (hcell z (hSE hz) i).trans (Complex.re_le_norm _))
  exact ⟨b, (mul_le_mul_of_nonneg_right hpop (by positivity)).trans hlow⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HarmonicInitialStatistic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

theorem harmonic_initial_statistic {B : Type*} [Fintype B] [Nonempty B]
    (P : Finset ℕ) {k m : ℕ} (Q : Fin k → Finset ℕ) (H : Fin m → Finset ℕ)
    (hQ : ∀ i, Q i ⊆ P) (hH : ∀ i, H i ⊆ P)
    (hQmass : ∀ i, 0 < ∑ p ∈ Q i, (p : ℝ)⁻¹)
    (hHmass : ∀ i, 0 < ∑ p ∈ H i, (p : ℝ)⁻¹)
    (F : ℤ → ℕ → ℂ) (hF : ∀ a p, p ∈ P → ‖F a p‖ ≤ 1)
    (E : Finset ℕ) (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X)
    (bin : (Fin k → P) → B) (c δ γ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hψ : ∀ x, 0 ≤ (ψ x).re) (hcE : ∀ a ∈ E, c ≤ (ψ ((a : ℝ) / X)).re)
    (hword : ∀ a ∈ E, ∀ i,
      δ * (∑ p ∈ Q i, (p : ℝ)⁻¹) ≤ ∑ p ∈ Q i, (p : ℝ)⁻¹ * (F a p).re)
    (hcells : ∀ a ∈ E, ∀ i,
      γ * (∑ p ∈ H i, (p : ℝ)⁻¹) ≤ ∑ p ∈ H i, (p : ℝ)⁻¹ * (F a p).re) :
    let μ := fun i => primeSubsetPrior P (Q i)
    let R := fun i a => ∑ p : P, (primeSubsetPrior P (H i) p : ℂ) * F a p
    ∃ b : B, (E.card : ℝ) / Fintype.card B *
        (c * (δ ^ k / Fintype.card B) ^ 2 * γ ^ (2 * m)) ≤
      ∑' a : ℤ, wordStatisticTerm ψ X
        (fun a => binnedWordAverage μ (fun _ p => F a p) bin b) R a := by
  apply initial_word_lower_bound E ψ X hX
    (fun i => primeSubsetPrior P (Q i)) (fun a _ p => F a p) bin
    (fun i a => ∑ p : P, (primeSubsetPrior P (H i) p : ℂ) * F a p)
  · exact fun i p => primeSubsetPrior_nonneg P (Q i) p
  · exact fun i => primeSubsetPrior_mass P (Q i) (hQ i) (hQmass i).ne'
  · exact fun a _ p => hF a p p.property
  · exact fun i a => primeSubsetPrior_mean_norm P (H i) (hH i) (hHmass i).ne' (F a) (hF a)
  · exact hc
  · exact hδ
  · exact hγ
  · exact hψ
  · exact hcE
  · exact fun a ha i => primeSubsetPrior_mean_positive P (Q i) (hQ i) (hQmass i) (F a) δ (hword a ha i)
  · exact fun a ha i => primeSubsetPrior_mean_positive P (H i) (hH i) (hHmass i) (F a) γ (hcells a ha i)

end Ostmann

end OAI

end
