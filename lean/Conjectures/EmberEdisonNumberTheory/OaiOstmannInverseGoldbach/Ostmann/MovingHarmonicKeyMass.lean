import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TranslatedCharacterPoisson
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ModularCompensatedPrecision
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WholePrimeGrid
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WholeShellGeometry
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PivotProductPrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ScaledPoisson.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators FourierTransform SchwartzMap
open MeasureTheory

theorem fourier_comp_positive_mul (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun x => f (a * x)) ξ = (a : ℂ)⁻¹ * 𝓕 f (ξ / a) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  let g : ℝ → ℂ := fun y => Complex.exp (((-2 * Real.pi * y * (ξ / a) : ℝ) : ℂ) * Complex.I) • f y
  have hi : (∫ x : ℝ, Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) • f (a * x)) =
      ∫ x : ℝ, g (a * x) := by
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp [g]
    have he : (-2 * Real.pi * (a * x) * (ξ / a) : ℝ) = -2 * Real.pi * x * ξ := by
      field_simp
    rw [he]
  rw [hi, Measure.integral_comp_mul_left]
  simp only [abs_of_pos (inv_pos.mpr ha), Complex.real_smul, Complex.ofReal_inv]
  rfl

noncomputable def positiveDilate (f : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 0 < a) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLM ℂ (g := fun x : ℝ => a * x) (by fun_prop)
    ⟨1, a⁻¹, fun x => by
      simp only [pow_one, norm_mul, Real.norm_eq_abs, abs_of_pos ha]
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      simpa only [mul_one] using le_add_of_nonneg_left (a := |x|) (inv_nonneg.mpr ha.le)⟩ f

theorem positiveDilate_apply (f : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 0 < a) (x : ℝ) :
    positiveDilate f a ha x = f (a * x) := rfl

theorem positiveDilate_fourier (f : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 0 < a) (ξ : ℝ) :
    𝓕 (positiveDilate f a ha) ξ = (a : ℂ)⁻¹ * 𝓕 f (ξ / a) := by
  change 𝓕 (fun x : ℝ => f (a * x)) ξ = (a : ℂ)⁻¹ * 𝓕 (f : ℝ → ℂ) (ξ / a)
  exact fourier_comp_positive_mul f ha ξ

theorem scaled_quadratic_character_poisson {d M : ℕ} [NeZero d] [NeZero M]
    (h : d.Coprime M) (f : ZMod d → ℂ) (χ : DirichletCharacter ℂ M)
    (hχ : χ.IsPrimitive) (hq : χ.IsQuadratic) (t : ZMod M) (ψ : 𝓢(ℝ, ℂ))
    (X : ℝ) (hX : 0 < X) :
    (∑' n : ℤ, f (n : ZMod d) * χ ((n : ZMod M) - t) * ψ ((n : ℝ) / X)) =
      (X : ℂ) / M * gaussSum χ ZMod.stdAddChar * ∑' n : ℤ,
        𝓕 ψ ((n : ℝ) * X / (d * M : ℕ)) *
        additiveFourier f (-((M : ZMod d)⁻¹ * (n : ZMod d))) *
        ZMod.stdAddChar (t * ((d : ZMod M)⁻¹ * (n : ZMod M))) *
        χ (d : ZMod M) * χ (n : ZMod M) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have ha : 0 < (d * M : ℕ) / X := div_pos (by rw [Nat.cast_mul]; exact mul_pos hd hM) hX
  have hp := quadratic_character_poisson h f χ hχ hq t
    (positiveDilate ψ ((d * M : ℕ) / X) ha)
  have harg (n : ℤ) : ((d * M : ℕ) : ℝ) / X * ((n : ℝ) / (d * M : ℕ)) = n / X := by
    field_simp
  simp_rw [positiveDilate_apply, harg, positiveDilate_fourier] at hp
  have hfreq (n : ℤ) : (n : ℝ) / ((d * M : ℕ) / X) = (n : ℝ) * X / (d * M : ℕ) := by rw [div_div_eq_mul_div]
  simp_rw [hfreq] at hp
  rw [hp]
  simp_rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  push_cast
  field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/GlobalHistoryCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap Classical

noncomputable def HistoryFormula.realValue {σ : Type*} (F : HistoryFormula σ) (x : σ → ℤ) : ℝ :=
  MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => (x i : ℝ)) F.cleared.numerator /
    F.cleared.denominator

theorem formulaPolynomial_eval_update {σ : Type*} (F : HistoryFormula σ)
    (a : σ → ℤ) (coord : σ) (z : ℤ) :
    (formulaPolynomial F (fun j => (a j : ℝ)) coord).eval (z : ℝ) =
      F.realValue (Function.update a coord z) := by
  rw [formulaPolynomial, normalizedHistoryPolynomial_eval]
  unfold HistoryFormula.realValue
  congr 2
  funext j
  by_cases hj : j = coord
  · subst j; simp only [Function.update_self]
  · simp only [Function.update_of_ne hj]

theorem formulaFourier_polynomial_eval {σ : Type*} {n : ℕ}
    (F : Fin n → HistoryFormula σ) (a : σ → ℤ) (coord : σ)
    (X : Fin n → ℝ) (ψ : 𝓢(ℝ, ℂ)) (v lo hi : Fin n → ℝ)
    (hlo : ∀ j, 1 ≤ lo j) (hhi : ∀ j, lo j ≤ hi j) (j : Fin n) (z : ℤ) :
    ((formulaFourierFactors F (fun i => (a i : ℝ)) coord X ψ v lo hi hlo hhi) j).polynomial.eval (z : ℝ) =
      (F j).realValue (Function.update a coord z) / X j := by
  change (normalizedHistoryPolynomial _ _ _ ((F j).cleared.denominator * X j)).eval (z : ℝ) = _
  rw [normalizedHistoryPolynomial_eval, ← div_div]
  have he := formulaPolynomial_eval_update (F j) a coord z
  rw [formulaPolynomial, normalizedHistoryPolynomial_eval] at he
  rw [he]

noncomputable def globalHistoryArchCoefficient {σ : Type*} {n t : ℕ}
    (F : Fin n → HistoryFormula σ) (G : Fin t → HistoryFormula σ)
    (X : Fin n → ℝ) (ψ : 𝓢(ℝ, ℂ)) (v lo hi : Fin n → ℝ)
    (glo ghi : Fin t → ℝ) (x : σ → ℤ) : ℂ :=
  (if (∀ j, (G j).realValue x ∈ Set.Icc (glo j) (ghi j)) ∧
      (∀ j, (F j).realValue x / X j ∈ Set.Icc (lo j) (hi j)) then 1 else 0) *
    ∏ j, normalizedFourierProfile ψ (v j) ((F j).realValue x / X j)

theorem globalHistoryArchCoefficient_local {σ : Type*} {n t : ℕ}
    (F : Fin n → HistoryFormula σ) (G : Fin t → HistoryFormula σ)
    (X : Fin n → ℝ) (ψ : 𝓢(ℝ, ℂ)) (v lo hi : Fin n → ℝ)
    (hlo : ∀ j, 1 ≤ lo j) (hhi : ∀ j, lo j ≤ hi j) (glo ghi : Fin t → ℝ)
    (a : σ → ℤ) (coord : σ) (z : ℤ) :
    globalHistoryArchCoefficient F G X ψ v lo hi glo ghi (Function.update a coord z) =
      polynomialAmplitude (formulaFourierFactors F (fun j => (a j : ℝ)) coord X ψ v lo hi hlo hhi)
        (fullHistoryPolynomials (formulaFourierFactors F (fun j => (a j : ℝ)) coord X ψ v lo hi hlo hhi)
          (formulaRangePolynomials G (fun j => (a j : ℝ)) coord glo ghi))
        (fullHistoryKeep (polynomialRangeKeep t)) z := by
  rw [fullHistoryAmplitude_exact]
  simp only [formulaRangePolynomials_iff, formulaPolynomial_eval_update, formulaFourier_polynomial_eval]
  rfl

noncomputable def globalHistoryCoefficient {σ : Type*} {n t : ℕ}
    (steps : List (HistoryPivotStep σ)) (units : Fin steps.length → ℕ)
    (F : Fin n → HistoryFormula σ) (G : Fin t → HistoryFormula σ)
    (X : Fin n → ℝ) (ψ : 𝓢(ℝ, ℂ)) (v lo hi : Fin n → ℝ)
    (glo ghi : Fin t → ℝ) (x : σ → ℤ) : ℂ :=
  (if ValidIntegerReconstruction steps x ∧
      ∀ i, IsUnit ((reconstructedPivotAt steps x i : ℤ) : ZMod (units i)) then 1 else 0) *
    globalHistoryArchCoefficient F G X ψ v lo hi glo ghi x


theorem globalHistoryCoefficient_local {σ : Type*} {n t : ℕ}
    (steps : List (HistoryPivotStep σ)) (units : Fin steps.length → ℕ)
    (F : Fin n → HistoryFormula σ) (G : Fin t → HistoryFormula σ)
    (X : Fin n → ℝ) (ψ : 𝓢(ℝ, ℂ)) (v lo hi : Fin n → ℝ)
    (hlo : ∀ j, 1 ≤ lo j) (hhi : ∀ j, lo j ≤ hi j) (glo ghi : Fin t → ℝ)
    (a : σ → ℤ) (coord : σ) (z : ℤ) :
    globalHistoryCoefficient steps units F G X ψ v lo hi glo ghi (Function.update a coord z) =
      reconstructedHistoryAmplitude steps units a coord
        (formulaFourierFactors F (fun j => (a j : ℝ)) coord X ψ v lo hi hlo hhi)
        (fullHistoryPolynomials (formulaFourierFactors F (fun j => (a j : ℝ)) coord X ψ v lo hi hlo hhi)
          (formulaRangePolynomials G (fun j => (a j : ℝ)) coord glo ghi))
        (fullHistoryKeep (polynomialRangeKeep t)) z := by
  unfold globalHistoryCoefficient reconstructedHistoryAmplitude
  rw [globalHistoryArchCoefficient_local F G X ψ v lo hi hlo hhi glo ghi a coord z]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ReconstructedWordQueries.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem ValidIntegerReconstruction.take {σ : Type*} {steps : List (HistoryPivotStep σ)}
    {x : σ → ℤ} (h : ValidIntegerReconstruction steps x) (n : ℕ) :
    ValidIntegerReconstruction (steps.take n) x := by
  induction n generalizing steps x with
  | zero => trivial
  | succ n ih =>
    cases steps with
    | nil => trivial
    | cons step rest => exact ⟨h.1, ih h.2⟩

noncomputable def reconstructedWordFormula {σ : Type*} (steps : List (HistoryPivotStep σ))
    (stage : ℕ) (word : List σ) : HistoryFormula σ :=
  .listProduct (word.map (integerReconstructionFormulas (steps.take stage)))

theorem reconstructedWordFormula_value {σ : Type*} (steps : List (HistoryPivotStep σ))
    (stage : ℕ) (word : List σ) (x : σ → ℤ) (hx : ValidIntegerReconstruction steps x) :
    (reconstructedWordFormula steps stage word).value (fun i => (x i : ℚ)) =
      ((word.map (reconstructIntegers (steps.take stage) x)).prod : ℤ) := by
  simp only [reconstructedWordFormula, HistoryFormula.value_listProduct, List.map_map,
    Function.comp_def, integerReconstructionFormulas_value _ _ (hx.take stage)]
  induction word with
  | nil => simp
  | cons i word ih => simp only [List.map_cons, List.prod_cons, Int.cast_mul, ih]

theorem reconstructedWordFormula_cost {σ : Type*} (steps : List (HistoryPivotStep σ))
    (stage : ℕ) (word : List σ) (C : ℕ) (hC : 1 ≤ C)
    (hsize : ∀ step ∈ steps, step.left.length + step.right.length + 4 ≤ C) :
    (reconstructedWordFormula steps stage word).cost ≤ word.length * C ^ steps.length + 1 := by
  have hc (i : σ) : (integerReconstructionFormulas (steps.take stage) i).cost ≤ C ^ steps.length := by
    have h := HistoryFormula.reconstructedFormulas_cost
      ((steps.take stage).map fun step => (step.target, step.formula)) C hC
      (by
        intro a ha
        obtain ⟨step, hstep, rfl⟩ := List.mem_map.mp ha
        simpa only [step.formula_cost] using hsize step (List.mem_of_mem_take hstep)) i
    simp only [List.length_map] at h
    exact h.trans (pow_le_pow_right₀ hC (by
      simp only [List.length_take]
      exact Nat.min_le_right _ _))
  induction word with
  | nil => simp [reconstructedWordFormula, HistoryFormula.listProduct, HistoryFormula.cost]
  | cons i word ih =>
    change (integerReconstructionFormulas (steps.take stage) i).cost +
      (reconstructedWordFormula steps stage word).cost ≤ _
    simp only [List.length_cons]
    nlinarith [hc i]

theorem HistoryFormula.inputsBounded_listProduct {σ : Type*} (fs : List (HistoryFormula σ))
    (R : ℝ) (hR : 1 ≤ R) (h : ∀ F ∈ fs, F.InputsBounded R) :
    (HistoryFormula.listProduct fs).InputsBounded R := by
  induction fs with
  | nil => simpa only [listProduct, InputsBounded, Int.cast_one, abs_one] using hR
  | cons F fs ih => exact ⟨h F (by simp), ih (fun G hG => h G (by simp [hG]))⟩

theorem HistoryPivotStep.formula_inputsBounded {σ : Type*} (step : HistoryPivotStep σ)
    (R : ℝ) (hR : 1 ≤ R) (hv : |(step.v : ℝ)| ≤ R)
    (hw : |(step.w : ℝ)| ≤ R) (hs : |(step.s : ℝ)| ≤ R) : step.formula.InputsBounded R := by
  have hp (l : List σ) : (HistoryFormula.listProduct (l.map .prime)).InputsBounded R := by
    apply HistoryFormula.inputsBounded_listProduct _ R hR
    intro F hF
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hF
    trivial
  exact ⟨hp _, hp _, hv, hw, hs⟩

theorem reconstructedWordFormula_inputsBounded {σ : Type*} (steps : List (HistoryPivotStep σ))
    (stage : ℕ) (word : List σ) (R : ℝ) (hR : 1 ≤ R)
    (hsize : ∀ step ∈ steps,
      |(step.v : ℝ)| ≤ R ∧ |(step.w : ℝ)| ≤ R ∧ |(step.s : ℝ)| ≤ R) :
    (reconstructedWordFormula steps stage word).InputsBounded R := by
  apply HistoryFormula.inputsBounded_listProduct _ R hR
  intro F hF
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hF
  apply HistoryFormula.replayFormulas_inputs
  · intro j; trivial
  · intro a ha
    obtain ⟨step, hstep, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hv, hw, hs⟩ := hsize step (List.mem_of_mem_take hstep)
    exact step.formula_inputsBounded R hR hv hw hs

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ReconstructedWordCoprimality.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem HistoryFormula.prime_denominator_unit {σ : Type*} (F : HistoryFormula σ)
    (M p : ℕ) (hp : p.Prime) (hM : p.Coprime M)
    (hF : ∀ s ∈ F.frequencies, s ∣ (M : ℤ)) : ¬p ∣ F.cleared.denominator.natAbs := by
  have habs (l : List ℤ) : l.prod.natAbs = (l.map Int.natAbs).prod := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.prod_cons, List.map_cons, Int.natAbs_mul, ih]
  apply hp.coprime_iff_not_dvd.mp
  rw [F.denominator_eq_frequency_product, habs]
  apply Nat.coprime_list_prod_right_iff.mpr
  intro n hn
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hn
  exact hM.of_dvd_right (Int.dvd_natCast.mp (hF s hs))

theorem reconstructedWordFormula_frequencies_dvd {σ : Type*} (steps : List (HistoryPivotStep σ))
    (stage : ℕ) (word : List σ) (M : ℤ) (hsteps : ∀ step ∈ steps, step.s ∣ M) :
    ∀ s ∈ (reconstructedWordFormula steps stage word).frequencies, s ∣ M := by
  apply HistoryFormula.frequencies_listProduct_dvd
  intro F hF
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hF
  exact integerReconstructionFormulas_frequencies_dvd (steps.take stage) M
    (fun step hstep => hsteps step (List.mem_of_mem_take hstep)) i

theorem reconstructed_word_coprimality {σ : Type*} (steps : List (HistoryPivotStep σ))
    (stage : ℕ) (word : List σ) (x : σ → ℤ) (hx : ValidIntegerReconstruction steps x)
    (M p : ℕ) (hp : p.Prime) (hM : p.Coprime M)
    (hsteps : ∀ step ∈ steps, step.s ∣ (M : ℤ)) :
    p.Coprime ((word.map (reconstructIntegers (steps.take stage) x)).prod).natAbs ↔
      ¬p ∣ (MvPolynomial.eval₂Hom (RingHom.id ℤ) x
        (reconstructedWordFormula steps stage word).cleared.numerator).natAbs := by
  let F := reconstructedWordFormula steps stage word
  have hd := F.prime_denominator_unit M p hp hM
    (reconstructedWordFormula_frequencies_dvd steps stage word M hsteps)
  exact F.cleared.prime_coprime_integer_value x p hp hd _
    (reconstructedWordFormula_value steps stage word x hx)

theorem zero_reconstructed_word_support {σ : Type*} (steps : List (HistoryPivotStep σ))
    (stage : ℕ) (word : List σ) (coord : σ)
    (hzero : zeroHistoryVariable coord (reconstructedWordFormula steps stage word).cleared.numerator = 0)
    (x : σ → ℤ) (hx : ValidIntegerReconstruction steps x)
    (M p : ℕ) (hp : p.Prime) (hM : p.Coprime M)
    (hsteps : ∀ step ∈ steps, step.s ∣ (M : ℤ)) (hcoord : x coord = p) :
    ¬p.Coprime ((word.map (reconstructIntegers (steps.take stage) x)).prod).natAbs := by
  rw [reconstructed_word_coprimality steps stage word x hx M p hp hM hsteps, not_not]
  exact zeroHistoryVariable_identically_bad coord _ hzero x p hcoord

theorem reconstructed_word_coprimality_removal {A I : Type*}
    [Fintype A] [Nonempty A] [Fintype I] {n : ℕ}
    (prime : A → ℕ) (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (steps : I → List (HistoryPivotStep (Fin (n + 1)))) (stage : I → ℕ)
    (word : I → List (Fin (n + 1))) (coord : I → Fin (n + 1))
    (C : ℕ) (hC : 1 ≤ C)
    (hsize : ∀ j step, step ∈ steps j → step.left.length + step.right.length + 4 ≤ C)
    (hzero : ∀ j, zeroHistoryVariable (coord j)
      (reconstructedWordFormula (steps j) (stage j) (word j)).cleared.numerator ≠ 0)
    (μ : Fin (n + 1) → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (hmass : ∀ i, ∑ a, μ i a = 1)
    (α V R : ℝ) (β : I → ℝ) (hα : 0 ≤ α) (hβ : ∀ j, 0 ≤ β j) (hV : 0 < V) (hR : 3 ≤ R)
    (hmax : ∀ i a, μ i a ≤ α) (hpmax : ∀ j a, μ (coord j) a ≤ β j)
    (hlower : ∀ a, V ≤ Real.log (prime a : ℝ)) (hupper : ∀ a, (prime a : ℝ) ≤ R)
    (hfreq : ∀ j step, step ∈ steps j →
      |(step.v : ℝ)| ≤ R ∧ |(step.w : ℝ)| ≤ R ∧ |(step.s : ℝ)| ≤ R)
    (W : (Fin (n + 1) → A) → ℂ) (B : ℝ) (hB : 0 ≤ B) (hW : ∀ x, ‖W x‖ ≤ B) :
    ‖(∑ x, (productPrior μ x : ℂ) *
        (if ∀ j, ¬prime (x (coord j)) ∣
          (integerTestValue (fun a => (prime a : ℤ))
            (reconstructedWordFormula (steps j) (stage j) (word j)).cleared.numerator x).natAbs
          then W x else 0)) - ∑ x, (productPrior μ x : ℂ) * W x‖ ≤
      B * ∑ j, ((word j).length * C ^ (steps j).length + 1 : ℕ) *
        (α + Real.log R / V * β j) := by
  apply (formula_coprimality_removal prime hpInj hprime
    (fun j => reconstructedWordFormula (steps j) (stage j) (word j)) coord hzero
    μ hμ hmass α V R β hα hβ hV hR hmax hpmax hlower hupper
    (fun j => reconstructedWordFormula_inputsBounded _ _ _ R (by linarith) (hfreq j))
    W B hB hW).trans
  apply mul_le_mul_of_nonneg_left _ hB
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast reconstructedWordFormula_cost (steps j) (stage j) (word j) C hC (hsize j)
  · exact add_nonneg hα (mul_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hV.le) (hβ j))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/GuardedHistoryPair.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

theorem guardedHistoryAmplitude_pair {σ : Type*} {r s n m t u : ℕ}
    (N : Fin r → MvPolynomial σ ℤ) (d : Fin r → ℤ) (v : Fin r → ℕ)
    (N' : Fin s → MvPolynomial σ ℤ) (d' : Fin s → ℤ) (v' : Fin s → ℕ)
    (a : σ → ℤ) (coord : σ)
    (F : Fin n → ClippedPolynomialFactor) (G : Fin m → ClippedPolynomialFactor)
    (H : Fin t → Polynomial ℝ) (J : Fin u → Polynomial ℝ)
    (keep : (Fin t → Bool) → Bool) (keep' : (Fin u → Bool) → Bool) (x : ℤ) :
    guardedHistoryAmplitude (Fin.append N N') (Fin.append d d') (Fin.append v v')
      a coord (pairedPolynomialFactors F G) (Fin.append H J) (pairedPolynomialKeep keep keep') x =
    guardedHistoryAmplitude N d v a coord F H keep x *
      conj (guardedHistoryAmplitude N' d' v' a coord G J keep' x) := by
  unfold guardedHistoryAmplitude
  rw [pairedPolynomialAmplitude]
  simp only [Fin.forall_fin_add, Fin.append_left, Fin.append_right, map_mul]
  split_ifs <;> simp_all

theorem reconstructedHistoryAmplitude_pair {σ : Type*} {n m t u : ℕ}
    (steps steps' : List (HistoryPivotStep σ))
    (v : Fin steps.length → ℕ) (v' : Fin steps'.length → ℕ)
    (a : σ → ℤ) (coord : σ)
    (F : Fin n → ClippedPolynomialFactor) (G : Fin m → ClippedPolynomialFactor)
    (H : Fin t → Polynomial ℝ) (J : Fin u → Polynomial ℝ)
    (keep : (Fin t → Bool) → Bool) (keep' : (Fin u → Bool) → Bool) (x : ℤ) :
    reconstructedHistoryAmplitude steps v a coord F H keep x *
      conj (reconstructedHistoryAmplitude steps' v' a coord G J keep' x) =
    guardedHistoryAmplitude
      (Fin.append (fun i => (reconstructionFormulaAt steps .prime i).cleared.numerator)
        (fun i => (reconstructionFormulaAt steps' .prime i).cleared.numerator))
      (Fin.append (fun i => (reconstructionFormulaAt steps .prime i).cleared.denominator)
        (fun i => (reconstructionFormulaAt steps' .prime i).cleared.denominator))
      (Fin.append v v') a coord (pairedPolynomialFactors F G) (Fin.append H J)
      (pairedPolynomialKeep keep keep') x := by
  rw [reconstructedHistoryAmplitude_exact, reconstructedHistoryAmplitude_exact]
  exact (guardedHistoryAmplitude_pair _ _ _ _ _ _ a coord F G H J keep keep' x).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/OpenCellPrimeComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical
open MeasureTheory

theorem complexPrimeInterval_open_cell_bound (q a : ℕ) (u v : ℝ)
    (W w : ℝ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ y ∈ Set.Ioc u v, ‖W y - w y‖ ≤ B)
    (heq : ∀ y ∈ Set.Ioo u v, W y = w y) :
    ‖complexPrimeInterval q a u v W - complexPrimeInterval q a u v w‖ ≤
      B * Real.exp (-u) := by
  have h := complexPrimeInterval_exceptional_bound q a u v W w {⌊Real.exp v⌋₊} B hB
    (fun p hp _ _ => hbound _ (log_mem_of_mem_exp_interval hp)) (by
      intro p hp hprime _ hnot
      have hlog := log_mem_of_mem_exp_interval hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      have hne : Real.log p ≠ v := by
        intro he
        apply hnot
        simp only [Finset.mem_singleton]
        rw [← he, Real.exp_log hp0, Nat.floor_natCast]
      exact heq _ ⟨hlog.1, lt_of_le_of_ne hlog.2 hne⟩)
  simpa only [Finset.card_singleton, Nat.cast_one, one_mul] using h


theorem PublishedProgressionInput.open_cell_prime_comparison (P : PublishedProgressionInput)
    {Q q a : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) (hshort : v ≤ u + 1)
    (W w : ℝ → ℂ) (hwc : ContinuousOn w (Set.Icc u v)) (V B : ℝ)
    (hV : ∀ s : ℕ → ℝ, Monotone s → ∀ N, s 0 = u → s N = v →
      discreteVariation (fun j => w (s j)) N ≤ V)
    (hB : 0 ≤ B) (hbound : ∀ y ∈ Set.Ioc u v, ‖W y - w y‖ ≤ B)
    (heq : ∀ y ∈ Set.Ioo u v, W y = w y) :
    ‖complexPrimeInterval q a u v W -
      ∫ y in Set.Ioc u v, w y * (selectedPrimeLogDensity P Q q a y : ℂ)‖ ≤
      V * (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt u) +
        Real.exp (-P.kappa * u / Real.log (4 * (Q : ℝ)))) + B * Real.exp (-u) := by
  have h1 := complexPrimeInterval_open_cell_bound q a u v W w B hB hbound heq
  have h2 := P.continuous_prime_comparison hQ hq hqQ ha u v hu huv hshort w hwc V hV
  exact (norm_sub_le_norm_sub_add_norm_sub _ (complexPrimeInterval q a u v w) _).trans
    (by linarith)


theorem PublishedProgressionInput.piecewise_prime_comparison (P : PublishedProgressionInput)
    {Q q a : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    (s : ℕ → ℝ) (hs : Monotone s) (N : ℕ) (hs0 : 1 ≤ s 0) (hshort : s N ≤ s 0 + 1)
    (W : ℝ → ℂ) (w : ℕ → ℝ → ℂ) (V B : ℕ → ℝ)
    (hwc : ∀ j < N, ContinuousOn (w j) (Set.Icc (s j) (s (j + 1))))
    (hV : ∀ j < N, ∀ r : ℕ → ℝ, Monotone r → ∀ M,
      r 0 = s j → r M = s (j + 1) → discreteVariation (fun k => w j (r k)) M ≤ V j)
    (hB : ∀ j < N, 0 ≤ B j)
    (hbound : ∀ j < N, ∀ y ∈ Set.Ioc (s j) (s (j + 1)), ‖W y - w j y‖ ≤ B j)
    (heq : ∀ j < N, ∀ y ∈ Set.Ioo (s j) (s (j + 1)), W y = w j y) :
    ‖complexPrimeInterval q a (s 0) (s N) W -
      ∑ j ∈ Finset.range N, ∫ y in Set.Ioc (s j) (s (j + 1)),
        w j y * (selectedPrimeLogDensity P Q q a y : ℂ)‖ ≤
      ∑ j ∈ Finset.range N, (V j *
        (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt (s j)) +
          Real.exp (-P.kappa * s j / Real.log (4 * (Q : ℝ)))) + B j * Real.exp (-(s j))) := by
  rw [← complexPrimeInterval_partition q a s hs W N, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  have hjN : j < N := Finset.mem_range.mp hj
  apply P.open_cell_prime_comparison hQ hq hqQ ha _ _
    (hs0.trans (hs (Nat.zero_le _))) (hs (Nat.le_succ _))
  · have h1 := hs (by omega : j + 1 ≤ N)
    have h0 := hs (Nat.zero_le j)
    linarith
  · exact hwc j hjN
  · exact hV j hjN
  · exact hB j hjN
  · exact hbound j hjN
  · exact heq j hjN

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingHarmonicProductFiber.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem card_indexed_distinct_prime_product_fiber {I : Type*} [Fintype I]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (M : ℕ) :
    ((Finset.univ : Finset (I → P)).filter
      (fun x : I → P => Function.Injective x ∧ (∏ i, (x i : ℕ)) = M)).card ≤
        (Fintype.card I).factorial := by
  let S := (Finset.univ : Finset (I → P)).filter
    (fun x : I → P => Function.Injective x ∧ (∏ i, (x i : ℕ)) = M)
  by_cases hS : S.Nonempty
  · obtain ⟨x, hx⟩ := hS
    have hx' := (Finset.mem_filter.mp hx).2
    have hex (y : S) : ∃ e : Equiv.Perm I, ∀ i, (x i : ℕ) = (y.val (e i) : ℕ) := by
      have hy := (Finset.mem_filter.mp y.property).2
      obtain ⟨e, he, _⟩ := prime_product_matching_exists_unique
        (fun i => (x i : ℕ)) (fun i => (y.val i : ℕ))
        (fun i => hP _ (x i).property) (fun i => hP _ (y.val i).property)
        (fun i j h => hx'.1 (Subtype.ext h))
        (fun i j h => hy.1 (Subtype.ext h)) (hx'.2.trans hy.2.symm)
      exact ⟨e, he⟩
    let f : S → Equiv.Perm I := fun y => Classical.choose (hex y)
    have hf (y : S) (i : I) : (x i : ℕ) = (y.val (f y i) : ℕ) :=
      Classical.choose_spec (hex y) i
    have hinj : Function.Injective f := by
      intro y z he
      apply Subtype.ext
      funext j
      obtain ⟨i, rfl⟩ := (f y).surjective j
      apply Subtype.ext
      rw [← hf y i, he]
      exact hf z i
    have hc := Fintype.card_le_of_injective f hinj
    simpa only [S, Fintype.card_coe, Fintype.card_perm] using hc
  · change S.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

theorem indexed_harmonic_product_point_bound {I : Type*} [Fintype I]
    (P : Finset ℕ) (Q : I → Finset ℕ) (x : I → P) :
    (∏ i, primeSubsetPrior P (Q i) (x i)) ≤
      (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * (∏ i, (x i : ℝ))⁻¹ := by
  have hi (i : I) : primeSubsetPrior P (Q i) (x i) ≤
      (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹ * (x i : ℝ)⁻¹ := by
    unfold primeSubsetPrior
    split_ifs
    · rw [div_eq_mul_inv, mul_comm]
    · positivity
  have h : (∏ i, primeSubsetPrior P (Q i) (x i)) ≤
      ∏ i, ((∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹ * (x i : ℝ)⁻¹) :=
    Finset.prod_le_prod₀ (fun i _ => primeSubsetPrior_nonneg P (Q i) (x i))
    (fun i _ => hi i)
  simpa only [Finset.prod_mul_distrib, Finset.prod_inv_distrib] using h


theorem indexed_harmonic_distinct_product_mass {I : Type*} [Fintype I]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : I → Finset ℕ)
    (S : Finset (I → P)) (hS : ∀ x ∈ S, Function.Injective x) (M : ℕ) :
    (∑ x ∈ S.filter (fun x : I → P => (∏ i, (x i : ℕ)) = M),
      (∏ i, primeSubsetPrior P (Q i) (x i))) ≤
      ((Fintype.card I).factorial : ℝ) *
        (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * (M : ℝ)⁻¹ := by
  let T := S.filter (fun x : I → P => (∏ i, (x i : ℕ)) = M)
  have hc : T.card ≤ (Fintype.card I).factorial := by
    apply (Finset.card_le_card (show T ⊆ (Finset.univ : Finset (I → P)).filter
      (fun x : I → P => Function.Injective x ∧ (∏ i, (x i : ℕ)) = M) from ?_)).trans
      (card_indexed_distinct_prime_product_fiber P hP M)
    intro x hx
    obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hS x hxS, hxM⟩
  calc
    _ ≤ ∑ _x ∈ T, (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * (M : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro x hx
      have he : (∏ i, (x i : ℝ)) = (M : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hx).2
      simpa only [he] using indexed_harmonic_product_point_bound P Q x
    _ = (T.card : ℝ) * ((∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * (M : ℝ)⁻¹) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hc' : (T.card : ℝ) ≤ (Fintype.card I).factorial := by exact_mod_cast hc
      calc
        _ ≤ ((Fintype.card I).factorial : ℝ) *
            ((∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * (M : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right hc' (by positivity)
        _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingHarmonicKeyMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem indexed_harmonic_key_mass {A I : Type*} [Fintype A] [Fintype I]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : I → Finset ℕ)
    (X : A → ℕ) (y : A → I → P) (v : A → ℤ) (μ : A → ℝ)
    (g : ℕ → ℝ) (hg : ∀ q, 0 ≤ g q)
    (hrow : ∀ a b, X a = X b → y a = y b → v a = v b → a = b)
    (hinj : ∀ a, μ a ≠ 0 → Function.Injective (y a))
    (hpoint : ∀ a, μ a ≠ 0 →
      μ a ≤ g (X a) * ∏ i, primeSubsetPrior P (Q i) (y a i))
    (k : ℕ × ℕ × ℤ) :
    (∑ a, if (X a, (∏ i, (y a i : ℕ)), v a) = k then μ a else 0) ≤
      g k.1 * ((Fintype.card I).factorial : ℝ) *
        (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * (k.2.1 : ℝ)⁻¹ := by
  let S := Finset.univ.filter (fun a =>
    (X a, (∏ i, (y a i : ℕ)), v a) = k ∧ μ a ≠ 0)
  let T := (Finset.univ : Finset (I → P)).filter
    (fun z : I → P => Function.Injective z)
  let U := T.filter (fun z : I → P => (∏ i, (z i : ℕ)) = k.2.1)
  have hs : (∑ a, if (X a, (∏ i, (y a i : ℕ)), v a) = k then μ a else 0) =
      ∑ a ∈ S, μ a := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hk : (X a, (∏ i, (y a i : ℕ)), v a) = k <;>
      by_cases hm : μ a = 0 <;> simp [hk, hm]
  have hkey a (ha : a ∈ S) :
      X a = k.1 ∧ (∏ i, (y a i : ℕ)) = k.2.1 ∧ v a = k.2.2 := by
    have h := (Finset.mem_filter.mp ha).2.1
    simpa only [Prod.ext_iff] using h
  have hm a (ha : a ∈ S) : μ a ≠ 0 := (Finset.mem_filter.mp ha).2.2
  have hmap : Set.InjOn y S := by
    intro a ha b hb hab
    exact hrow a b ((hkey a ha).1.trans (hkey b hb).1.symm) hab
      ((hkey a ha).2.2.trans (hkey b hb).2.2.symm)
  have hmem : Set.MapsTo y S U := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hinj a (hm a ha)⟩, (hkey a ha).2.1⟩
  calc
    _ = ∑ a ∈ S, μ a := hs
    _ ≤ ∑ z ∈ U, g k.1 * ∏ i, primeSubsetPrior P (Q i) (z i) := by
      apply Finset.sum_le_sum_of_injOn y hmap (by
        intro z hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        exact hmem ha)
      · intro a ha
        simpa only [(hkey a ha).1] using hpoint a (hm a ha)
      · intro z _ _
        exact mul_nonneg (hg _) (Finset.prod_nonneg
          (fun i _ => primeSubsetPrior_nonneg P (Q i) (z i)))
    _ = g k.1 * ∑ z ∈ U, ∏ i, primeSubsetPrior P (Q i) (z i) := by
      rw [Finset.mul_sum]
    _ ≤ g k.1 * (((Fintype.card I).factorial : ℝ) *
        (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * (k.2.1 : ℝ)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (hg _)
      exact indexed_harmonic_distinct_product_mass P hP Q T
        (fun z hz => (Finset.mem_filter.mp hz).2) k.2.1
    _ = _ := by ring

end Ostmann

end OAI

end
