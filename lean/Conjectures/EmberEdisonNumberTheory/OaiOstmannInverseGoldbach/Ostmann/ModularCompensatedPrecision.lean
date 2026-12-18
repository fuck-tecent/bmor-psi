import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WholeShellGeometry
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkBoxReassembly
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WholePrimeGrid
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ComplexPrimeWeights

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FullHistoryGuards.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def fullHistoryPolynomials {n t : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (H : Fin t → Polynomial ℝ) : Fin ((n + n) + t) → Polynomial ℝ :=
  Fin.append (polynomialRangeBounds F) H

noncomputable def fullHistoryKeep {n t : ℕ} (keep : (Fin t → Bool) → Bool) :
    (Fin ((n + n) + t) → Bool) → Bool :=
  pairedPolynomialKeep (polynomialRangeKeep n) keep

theorem fullHistoryAmplitude_factor {n t : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (H : Fin t → Polynomial ℝ) (keep : (Fin t → Bool) → Bool) (x : ℝ) :
    polynomialAmplitude F (fullHistoryPolynomials F H) (fullHistoryKeep keep) x =
      (if keep (polynomialSupportCode H x) = true then (1 : ℂ) else 0) *
        polynomialAmplitude F (polynomialRangeBounds F) (polynomialRangeKeep n) x := by
  have hl : (fun i : Fin (n + n) => polynomialSupportCode (fullHistoryPolynomials F H) x
      (Fin.castAdd t i)) = polynomialSupportCode (polynomialRangeBounds F) x := by
    funext i
    simp only [fullHistoryPolynomials, polynomialSupportCode, Fin.append_left]
  have hr : (fun i : Fin t => polynomialSupportCode (fullHistoryPolynomials F H) x
      (Fin.natAdd (n + n) i)) = polynomialSupportCode H x := by
    funext i
    simp only [fullHistoryPolynomials, polynomialSupportCode, Fin.append_right]
  simp only [polynomialAmplitude, fullHistoryKeep, pairedPolynomialKeep, hl, hr, Bool.and_eq_true]
  split_ifs <;> simp_all


theorem fullHistoryAmplitude_exact {n t : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (H : Fin t → Polynomial ℝ) (keep : (Fin t → Bool) → Bool) (x : ℝ) :
    polynomialAmplitude F (fullHistoryPolynomials F H) (fullHistoryKeep keep) x =
      (if keep (polynomialSupportCode H x) = true ∧
        ∀ i, (F i).polynomial.eval x ∈ Set.Icc (F i).lo (F i).hi then (1 : ℂ) else 0) *
        ∏ i, (F i).profile ((F i).polynomial.eval x) := by
  rw [fullHistoryAmplitude_factor, polynomialAmplitude_range]
  split_ifs <;> simp_all

theorem fullHistoryPolynomials_complexity {n t : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (H : Fin t → Polynomial ℝ) :
    polynomialWeightComplexity F (fullHistoryPolynomials F H) ≤
      3 * (∑ i, (F i).polynomial.natDegree) + ∑ j, (H j).natDegree := by
  have hbase := polynomialRange_complexity F
  simp only [polynomialWeightComplexity, fullHistoryPolynomials, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right] at *
  omega

theorem guardedHistoryAmplitude_norm {σ I : Type*} [Fintype I] {n t : ℕ}
    (N : I → MvPolynomial σ ℤ) (d : I → ℤ) (s : I → ℕ) (a : σ → ℤ) (i : σ)
    (F : Fin n → ClippedPolynomialFactor) (H : Fin t → Polynomial ℝ)
    (keep : (Fin t → Bool) → Bool) (x : ℤ) :
    ‖guardedHistoryAmplitude N d s a i F H keep x‖ ≤ smoothPolynomialBudget F := by
  unfold guardedHistoryAmplitude
  split_ifs
  · simpa only [one_mul] using polynomialAmplitude_norm F H keep (x : ℝ)
  · simpa only [zero_mul, norm_zero] using smoothPolynomialBudget_nonneg F

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstructedHistoryGuards.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def formulaPolynomial {σ : Type*} (F : HistoryFormula σ)
    (a : σ → ℝ) (coord : σ) : Polynomial ℝ :=
  normalizedHistoryPolynomial F.cleared.numerator a coord F.cleared.denominator

theorem formulaPolynomial_degree {σ : Type*} (F : HistoryFormula σ)
    (a : σ → ℝ) (coord : σ) : (formulaPolynomial F a coord).natDegree ≤ F.cost :=
  (normalizedHistoryPolynomial_natDegree _ _ _ _).trans F.degree_le_cost

noncomputable def formulaRangePolynomials {σ : Type*} {n : ℕ}
    (F : Fin n → HistoryFormula σ) (a : σ → ℝ) (coord : σ) (lo hi : Fin n → ℝ) :
    Fin (n + n) → Polynomial ℝ :=
  Fin.append (fun i => formulaPolynomial (F i) a coord - Polynomial.C (lo i))
    (fun i => Polynomial.C (hi i) - formulaPolynomial (F i) a coord)

theorem formulaRangePolynomials_iff {σ : Type*} {n : ℕ}
    (F : Fin n → HistoryFormula σ) (a : σ → ℝ) (coord : σ) (lo hi : Fin n → ℝ) (x : ℝ) :
    polynomialRangeKeep n (polynomialSupportCode (formulaRangePolynomials F a coord lo hi) x) = true ↔
      ∀ i, (formulaPolynomial (F i) a coord).eval x ∈ Set.Icc (lo i) (hi i) := by
  simp only [polynomialRangeKeep, decide_eq_true_eq, polynomialSupportCode,
    formulaRangePolynomials, Fin.append_left, Fin.append_right,
    Polynomial.eval_sub, Polynomial.eval_C, sub_nonneg, Set.mem_Icc]

theorem formulaRangePolynomials_degree {σ : Type*} {n : ℕ}
    (F : Fin n → HistoryFormula σ) (a : σ → ℝ) (coord : σ) (lo hi : Fin n → ℝ) :
    (∑ i, (formulaRangePolynomials F a coord lo hi i).natDegree) ≤ 2 * ∑ i, (F i).cost := by
  simp only [formulaRangePolynomials, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have hl : (∑ i, (formulaPolynomial (F i) a coord - Polynomial.C (lo i)).natDegree) ≤
      ∑ i, (F i).cost := by
    apply Finset.sum_le_sum
    intro i _
    apply (Polynomial.natDegree_sub_le _ _).trans
    simp only [Polynomial.natDegree_C, max_eq_left (Nat.zero_le _)]
    exact formulaPolynomial_degree _ _ _
  have hu : (∑ i, (Polynomial.C (hi i) - formulaPolynomial (F i) a coord).natDegree) ≤
      ∑ i, (F i).cost := by
    apply Finset.sum_le_sum
    intro i _
    apply (Polynomial.natDegree_sub_le _ _).trans
    simp only [Polynomial.natDegree_C, max_eq_right (Nat.zero_le _)]
    exact formulaPolynomial_degree _ _ _
  omega

theorem formulaPolynomial_integer_value {σ : Type*} (F : HistoryFormula σ)
    (a : σ → ℤ) (coord : σ) (z y : ℤ)
    (hy : F.value (fun j => (Function.update a coord z j : ℚ)) = y) :
    (formulaPolynomial F (fun j => (a j : ℝ)) coord).eval (z : ℝ) = (y : ℝ) := by
  rw [formulaPolynomial, normalizedHistoryPolynomial_eval]
  have hupdate : Function.update (fun j => (a j : ℝ)) coord (z : ℝ) =
      fun j => (Function.update a coord z j : ℝ) := by
    funext j
    by_cases hj : j = coord
    · subst j; simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
  rw [hupdate]
  exact F.cleared.real_value_of_integer _ y hy

theorem reconstructedPivot_ranges {σ : Type*} (steps : List (HistoryPivotStep σ))
    (a : σ → ℤ) (coord : σ) (lo hi : Fin steps.length → ℝ) (z : ℤ)
    (hz : ValidIntegerReconstruction steps (Function.update a coord z)) :
    polynomialRangeKeep steps.length (polynomialSupportCode
      (formulaRangePolynomials (reconstructionFormulaAt steps .prime)
        (fun j => (a j : ℝ)) coord lo hi) z) = true ↔
      ∀ i, (reconstructedPivotAt steps (Function.update a coord z) i : ℝ) ∈ Set.Icc (lo i) (hi i) := by
  rw [formulaRangePolynomials_iff]
  apply forall_congr'
  intro i
  rw [formulaPolynomial_integer_value _ a coord z _
    (reconstructionFormulaAt_value steps .prime _ _
      (fun j => HistoryFormula.value_prime j _) hz i)]

noncomputable def reconstructedHistoryAmplitude {σ : Type*} {n t : ℕ}
    (steps : List (HistoryPivotStep σ)) (s : Fin steps.length → ℕ)
    (a : σ → ℤ) (coord : σ) (F : Fin n → ClippedPolynomialFactor)
    (H : Fin t → Polynomial ℝ) (keep : (Fin t → Bool) → Bool) (z : ℤ) : ℂ :=
  (if ValidIntegerReconstruction steps (Function.update a coord z) ∧
      ∀ i, IsUnit ((reconstructedPivotAt steps (Function.update a coord z) i : ℤ) : ZMod (s i))
    then 1 else 0) * polynomialAmplitude F H keep z

theorem reconstructedHistoryAmplitude_exact {σ : Type*} {n t : ℕ}
    (steps : List (HistoryPivotStep σ)) (s : Fin steps.length → ℕ)
    (a : σ → ℤ) (coord : σ) (F : Fin n → ClippedPolynomialFactor)
    (H : Fin t → Polynomial ℝ) (keep : (Fin t → Bool) → Bool) (z : ℤ) :
    reconstructedHistoryAmplitude steps s a coord F H keep z =
      guardedHistoryAmplitude
        (fun i => (reconstructionFormulaAt steps .prime i).cleared.numerator)
        (fun i => (reconstructionFormulaAt steps .prime i).cleared.denominator)
        s a coord F H keep z := by
  have ht := reconstruction_small_tests_iff steps (Function.update a coord z) s
  simp only [MvPolynomial.coe_eval₂Hom] at ht
  simp only [reconstructedHistoryAmplitude, guardedHistoryAmplitude, ht]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HistoryFormulaFourier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap Classical

noncomputable def formulaFourierFactors {σ : Type*} {n : ℕ}
    (F : Fin n → HistoryFormula σ) (a : σ → ℝ) (coord : σ)
    (X : Fin n → ℝ) (ψ : 𝓢(ℝ, ℂ)) (v lo hi : Fin n → ℝ)
    (hlo : ∀ j, 1 ≤ lo j) (hhi : ∀ j, lo j ≤ hi j) : Fin n → ClippedPolynomialFactor :=
  fun j => historyFourierFactor (F j).cleared.numerator a coord
    (F j).cleared.denominator (X j) ψ (v j) (lo j) (hi j) (hlo j) (hhi j)

noncomputable def formulaFourierBudget {n : ℕ} (ψ : 𝓢(ℝ, ℂ)) (v lo hi : Fin n → ℝ) : ℝ :=
  ∏ j, (2 * SchwartzMap.seminorm ℝ 0 0 ψ +
    (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ 0 1 ψ * |v j|) * (hi j - lo j))

theorem formulaFourierFactors_budget {σ : Type*} {n : ℕ}
    (F : Fin n → HistoryFormula σ) (a : σ → ℝ) (coord : σ)
    (X : Fin n → ℝ) (ψ : 𝓢(ℝ, ℂ)) (v lo hi : Fin n → ℝ)
    (hlo : ∀ j, 1 ≤ lo j) (hhi : ∀ j, lo j ≤ hi j) :
    smoothPolynomialBudget (formulaFourierFactors F a coord X ψ v lo hi hlo hhi) =
      formulaFourierBudget ψ v lo hi := rfl

theorem formulaFourierBudget_nonneg {n : ℕ} (ψ : 𝓢(ℝ, ℂ)) (v lo hi : Fin n → ℝ)
    (hhi : ∀ j, lo j ≤ hi j) : 0 ≤ formulaFourierBudget ψ v lo hi := by
  have hψ : 0 ≤ SchwartzMap.seminorm ℝ 0 0 ψ :=
    (norm_nonneg (ψ 0)).trans (ψ.norm_le_seminorm ℝ 0)
  exact Finset.prod_nonneg fun j _ => add_nonneg (mul_nonneg (by norm_num) hψ)
    (mul_nonneg (add_nonneg hψ (mul_nonneg (schwartz_profile_lip_nonneg ψ) (abs_nonneg _)))
      (sub_nonneg.mpr (hhi j)))

theorem formulaFourierFactors_degree {σ : Type*} {n : ℕ}
    (F : Fin n → HistoryFormula σ) (a : σ → ℝ) (coord : σ)
    (X : Fin n → ℝ) (ψ : 𝓢(ℝ, ℂ)) (v lo hi : Fin n → ℝ)
    (hlo : ∀ j, 1 ≤ lo j) (hhi : ∀ j, lo j ≤ hi j) (j : Fin n) :
    ((formulaFourierFactors F a coord X ψ v lo hi hlo hhi) j).polynomial.natDegree ≤
      (F j).cost :=
  (normalizedHistoryPolynomial_natDegree _ _ _ _).trans (F j).degree_le_cost


theorem formulaFourier_full_complexity {σ : Type*} {n t : ℕ}
    (F : Fin n → HistoryFormula σ) (G : Fin t → HistoryFormula σ)
    (a : σ → ℝ) (coord : σ) (X : Fin n → ℝ) (ψ : 𝓢(ℝ, ℂ))
    (v lo hi : Fin n → ℝ) (hlo : ∀ j, 1 ≤ lo j) (hhi : ∀ j, lo j ≤ hi j)
    (glo ghi : Fin t → ℝ) :
    let factors := formulaFourierFactors F a coord X ψ v lo hi hlo hhi
    let ranges := formulaRangePolynomials G a coord glo ghi
    polynomialWeightComplexity factors (fullHistoryPolynomials factors ranges) ≤
      3 * (∑ j, (F j).cost) + 2 * ∑ j, (G j).cost := by
  apply (fullHistoryPolynomials_complexity _ _).trans
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    exact Finset.sum_le_sum fun j _ => formulaFourierFactors_degree F a coord X ψ v lo hi hlo hhi j
  · exact formulaRangePolynomials_degree G a coord glo ghi

theorem formulaFourierFactor_integer_value {σ : Type*}
    (F : HistoryFormula σ) (a : σ → ℤ) (coord : σ) (z M : ℤ)
    (hy : F.value (fun j => (Function.update a coord z j : ℚ)) = M)
    (X : ℝ) (ψ : 𝓢(ℝ, ℂ)) (v lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hX : X ≠ 0) (hM : M ≠ 0) (hrange : (M : ℝ) / X ∈ Set.Icc lo hi) :
    (historyFourierFactor F.cleared.numerator (fun j => (a j : ℝ)) coord
      F.cleared.denominator X ψ v lo hi hlo hhi).value (z : ℝ) =
      archimedeanLeafFactor X M v 1 ψ := by
  apply fourierPolynomialFactor_original _ ψ v lo hi hlo hhi z X M hX
    (Int.cast_ne_zero.mpr hM)
  · rw [normalizedHistoryPolynomial_eval, ← div_div]
    have he := formulaPolynomial_integer_value F a coord z M hy
    rw [formulaPolynomial, normalizedHistoryPolynomial_eval] at he
    rw [he]
  · rw [normalizedHistoryPolynomial_eval, ← div_div]
    have he := formulaPolynomial_integer_value F a coord z M hy
    rw [formulaPolynomial, normalizedHistoryPolynomial_eval] at he
    rwa [he]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/DyadicSupportedHistory.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

def boundedDyadicIndex (E p : ℕ) : Fin (Nat.log 2 E + 1) :=
  ⟨min (Nat.log 2 p) (Nat.log 2 E), by omega⟩

theorem boundedDyadicIndex_eq (E p : ℕ) (hp : p ≤ E) :
    (boundedDyadicIndex E p : ℕ) = Nat.log 2 p :=
  min_eq_left (Nat.log_mono_right hp)

theorem dyadic_progression_padding (a M : ℕ) (ha : 0 < a) (hM : 0 < M) (hMa : M ≤ a) :
    a < (a / M + 1) * M ∧ (((a / M + 1) * M : ℕ) : ℝ) / a ≤ 2 := by
  have hdiv := Nat.mod_add_div a M
  have hmod := Nat.mod_lt a hM
  have hmul := Nat.div_mul_le_self a M
  constructor
  · nlinarith
  · apply (div_le_iff₀ (by exact_mod_cast ha : (0 : ℝ) < a)).mpr
    have hn : (a / M + 1) * M ≤ 2 * a := by nlinarith
    exact_mod_cast hn


theorem dyadic_supported_history_bound {σ I : Type*} [Fintype I] {n : ℕ}
    (P Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime)
    (χ : ∀ q : Q, DirichletCharacter ℂ (q : ℕ)) (hnonprincipal : ∀ q, χ q ≠ 1)
    (A E M : ℕ) [NeZero M] (hA : 0 < A) (hMA : M ≤ A)
    (hM : ∀ q : Q, M.Coprime (q : ℕ))
    (hlow : ∀ p ∈ P, 2 * A ≤ p) (hhigh : ∀ p ∈ P, p ≤ E)
    (b : ℝ) (hb : 0 < b) (hbQ : ∀ q ∈ Q, b ≤ (q : ℝ))
    (hPmass : 0 < ∑ p ∈ P, (p : ℝ)⁻¹) (hQmass : 0 < ∑ q ∈ Q, (q : ℝ)⁻¹)
    (N : Q → I → MvPolynomial σ ℤ) (d : Q → I → ℤ) (s : Q → I → ℕ)
    (fixed : Q → σ → ℤ) (coord : σ)
    (hd : ∀ q j, d q j ≠ 0) (hdiv : ∀ q j, d q j * s q j ∣ (M : ℤ))
    (F : Q → Fin n → ClippedPolynomialFactor) (B : ℝ) (D Bq : ℕ)
    (hB : 0 ≤ B) (hbudget : ∀ q, smoothPolynomialBudget (F q) ≤ B)
    (hdegree : ∀ q, (∑ j, (F q j).polynomial.natDegree) ≤ D)
    (hBq : ∀ q : Q, (q : ℕ) ≤ Bq)
    (U : ℕ → ℂ) (V : Q → ℂ) (hU : ∀ p ∈ P, ‖U p‖ ≤ 1) (hV : ∀ q, ‖V q‖ ≤ 1) :
    ‖∑ p : P, (primeSubsetPrior P P p : ℂ) *
      (U p * ∑ q : Q, (primeSubsetPrior Q Q q : ℂ) * V q *
        (χ q ((p : ℕ) : ZMod (q : ℕ)) *
          supportedHistoryAmplitude (N q) (d q) (s q) (fixed q) coord (F q) (p : ℕ)))‖ ^ 2 ≤
      ((Nat.log 2 E + 1 : ℕ) : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹)⁻¹ *
        (((∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * b⁻¹) * (2 * B ^ 2) +
          (M : ℝ) * ((3 ^ (2 * (3 * D)) : ℕ) * (2 * (A : ℝ)⁻¹ * B ^ 2)) * (Bq : ℝ) ^ 2) := by
  classical
  let G (p : ℕ) : ℂ := U p * ∑ q : Q, (primeSubsetPrior Q Q q : ℂ) * V q *
    (χ q (p : ZMod (q : ℕ)) *
      supportedHistoryAmplitude (N q) (d q) (s q) (fixed q) coord (F q) p)
  have hc := harmonic_partition_bound P (boundedDyadicIndex E) G
      (((∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * b⁻¹) * (2 * B ^ 2) +
        (M : ℝ) * ((3 ^ (2 * (3 * D)) : ℕ) * (2 * (A : ℝ)⁻¹ * B ^ 2)) * (Bq : ℝ) ^ 2)
      hPmass
  simp only [Fintype.card_fin] at hc
  apply hc
  intro j
  let S : Finset ℕ := @Finset.filter ℕ (fun p => boundedDyadicIndex E p = j)
    (fun _ => Classical.propDecidable _) P
  have hmem (p : ℕ) : p ∈ S ↔ p ∈ P ∧ boundedDyadicIndex E p = j := by
    simp only [S, Finset.mem_filter]
  change ‖∑ p ∈ S, ((p : ℝ)⁻¹ : ℂ) * G p‖ ^ 2 ≤
    (∑ p ∈ S, (p : ℝ)⁻¹) *
      (((∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * b⁻¹) * (2 * B ^ 2) +
        (M : ℝ) * ((3 ^ (2 * (3 * D)) : ℕ) * (2 * (A : ℝ)⁻¹ * B ^ 2)) * (Bq : ℝ) ^ 2)
  by_cases hS : S.Nonempty
  · have hpos (p : ℕ) (hp : p ∈ S) : 0 < p := by
      have := hlow p ((hmem p).mp hp).1
      omega
    have hm : 0 < ∑ p ∈ S, (p : ℝ)⁻¹ := by
      apply Finset.sum_pos (fun p hp => inv_pos.mpr (by exact_mod_cast hpos p hp)) hS
    let a : ℕ := 2 ^ (j : ℕ)
    have ha : 0 < a := pow_pos (by norm_num) _
    have hr (p : ℕ) (hp : p ∈ S) : a ≤ p ∧ p < 2 * a := by
      have hmp := (hmem p).mp hp
      have he : Nat.log 2 p = (j : ℕ) := by
        rw [← boundedDyadicIndex_eq E p (hhigh p hmp.1), hmp.2]
      constructor
      · simpa only [he] using Nat.pow_log_le_self 2 (Nat.ne_of_gt (hpos p hp))
      · simpa only [he, pow_succ, mul_comm] using
          Nat.lt_pow_succ_log_self (b := 2) (by norm_num) p
    have hAa : A ≤ a := by
      obtain ⟨p, hp⟩ := hS
      have := (hr p hp).2
      have := hlow p ((hmem p).mp hp).1
      omega
    have hpad := dyadic_progression_padding a M ha (NeZero.pos M) (hMA.trans hAa)
    have hlocal := harmonic_supported_history_bound S Q hprime χ hnonprincipal
      a M (a / M + 1) ha hM (fun p hp => (hr p hp).1)
      (fun p hp => by have := (hr p hp).2; omega)
      b hb hbQ hm hQmass N d s fixed coord hd hdiv F B D Bq hB hbudget hdegree hBq
      (fun p => U p) V (fun p => hU p ((hmem p).mp p.property).1) hV
    apply harmonic_raw_of_mean_bound S G _ hm
    apply hlocal.trans
    have hi : (a : ℝ)⁻¹ ≤ (A : ℝ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast hA) (by exact_mod_cast hAa)
    gcongr
    exact hpad.2
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp only [he, Finset.sum_empty, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact le_rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/DyadicGuardedHistory.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


theorem dyadic_guarded_history_bound {σ I : Type*} [Fintype I] {n t : ℕ}
    (P Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime)
    (χ : ∀ q : Q, DirichletCharacter ℂ (q : ℕ)) (hnonprincipal : ∀ q, χ q ≠ 1)
    (A E M : ℕ) [NeZero M] (hA : 0 < A) (hMA : M ≤ A)
    (hM : ∀ q : Q, M.Coprime (q : ℕ))
    (hlow : ∀ p ∈ P, 2 * A ≤ p) (hhigh : ∀ p ∈ P, p ≤ E)
    (b : ℝ) (hb : 0 < b) (hbQ : ∀ q ∈ Q, b ≤ (q : ℝ))
    (hPmass : 0 < ∑ p ∈ P, (p : ℝ)⁻¹) (hQmass : 0 < ∑ q ∈ Q, (q : ℝ)⁻¹)
    (N : Q → I → MvPolynomial σ ℤ) (d : Q → I → ℤ) (s : Q → I → ℕ)
    (fixed : Q → σ → ℤ) (coord : σ)
    (hd : ∀ q j, d q j ≠ 0) (hdiv : ∀ q j, d q j * s q j ∣ (M : ℤ))
    (F : Q → Fin n → ClippedPolynomialFactor) (H : Q → Fin t → Polynomial ℝ)
    (keep : Q → (Fin t → Bool) → Bool) (B : ℝ) (R Bq : ℕ)
    (hB : 0 ≤ B) (hbudget : ∀ q, smoothPolynomialBudget (F q) ≤ B)
    (hcomplexity : ∀ q, polynomialWeightComplexity (F q) (H q) ≤ R)
    (hBq : ∀ q : Q, (q : ℕ) ≤ Bq)
    (U : ℕ → ℂ) (V : Q → ℂ) (hU : ∀ p ∈ P, ‖U p‖ ≤ 1) (hV : ∀ q, ‖V q‖ ≤ 1) :
    ‖∑ p : P, (primeSubsetPrior P P p : ℂ) *
      (U p * ∑ q : Q, (primeSubsetPrior Q Q q : ℂ) * V q *
        (χ q ((p : ℕ) : ZMod (q : ℕ)) *
          guardedHistoryAmplitude (N q) (d q) (s q) (fixed q) coord (F q) (H q) (keep q) (p : ℕ)))‖ ^ 2 ≤
      ((Nat.log 2 E + 1 : ℕ) : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹)⁻¹ *
        (((∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * b⁻¹) * (2 * B ^ 2) +
          (M : ℝ) * ((3 ^ (2 * R) : ℕ) * (2 * (A : ℝ)⁻¹ * B ^ 2)) * (Bq : ℝ) ^ 2) := by
  classical
  let G (p : ℕ) : ℂ := U p * ∑ q : Q, (primeSubsetPrior Q Q q : ℂ) * V q *
    (χ q (p : ZMod (q : ℕ)) *
      guardedHistoryAmplitude (N q) (d q) (s q) (fixed q) coord (F q) (H q) (keep q) p)
  have hc := harmonic_partition_bound P (boundedDyadicIndex E) G
      (((∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * b⁻¹) * (2 * B ^ 2) +
        (M : ℝ) * ((3 ^ (2 * R) : ℕ) * (2 * (A : ℝ)⁻¹ * B ^ 2)) * (Bq : ℝ) ^ 2)
      hPmass
  simp only [Fintype.card_fin] at hc
  apply hc
  intro j
  let S : Finset ℕ := @Finset.filter ℕ (fun p => boundedDyadicIndex E p = j)
    (fun _ => Classical.propDecidable _) P
  have hmem (p : ℕ) : p ∈ S ↔ p ∈ P ∧ boundedDyadicIndex E p = j := by
    simp only [S, Finset.mem_filter]
  change ‖∑ p ∈ S, ((p : ℝ)⁻¹ : ℂ) * G p‖ ^ 2 ≤
    (∑ p ∈ S, (p : ℝ)⁻¹) *
      (((∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * b⁻¹) * (2 * B ^ 2) +
        (M : ℝ) * ((3 ^ (2 * R) : ℕ) * (2 * (A : ℝ)⁻¹ * B ^ 2)) * (Bq : ℝ) ^ 2)
  by_cases hS : S.Nonempty
  · have hpos (p : ℕ) (hp : p ∈ S) : 0 < p := by
      have := hlow p ((hmem p).mp hp).1
      omega
    have hm : 0 < ∑ p ∈ S, (p : ℝ)⁻¹ := by
      apply Finset.sum_pos (fun p hp => inv_pos.mpr (by exact_mod_cast hpos p hp)) hS
    let a : ℕ := 2 ^ (j : ℕ)
    have ha : 0 < a := pow_pos (by norm_num) _
    have hr (p : ℕ) (hp : p ∈ S) : a ≤ p ∧ p < 2 * a := by
      have hmp := (hmem p).mp hp
      have he : Nat.log 2 p = (j : ℕ) := by
        rw [← boundedDyadicIndex_eq E p (hhigh p hmp.1), hmp.2]
      constructor
      · simpa only [he] using Nat.pow_log_le_self 2 (Nat.ne_of_gt (hpos p hp))
      · simpa only [he, pow_succ, mul_comm] using
          Nat.lt_pow_succ_log_self (b := 2) (by norm_num) p
    have hAa : A ≤ a := by
      obtain ⟨p, hp⟩ := hS
      have := (hr p hp).2
      have := hlow p ((hmem p).mp hp).1
      omega
    have hpad := dyadic_progression_padding a M ha (NeZero.pos M) (hMA.trans hAa)
    have hlocal := harmonic_guarded_history_bound S Q hprime χ hnonprincipal
      a M (a / M + 1) ha hM (fun p hp => (hr p hp).1)
      (fun p hp => by have := (hr p hp).2; omega)
      b hb hbQ hm hQmass N d s fixed coord hd hdiv F H keep B R Bq hB hbudget hcomplexity hBq
      (fun p => U p) V (fun p => hU p ((hmem p).mp p.property).1) hV
    apply harmonic_raw_of_mean_bound S G _ hm
    apply hlocal.trans
    have hi : (a : ℝ)⁻¹ ≤ (A : ℝ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast hA) (by exact_mod_cast hAa)
    gcongr
    exact hpad.2
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp only [he, Finset.sum_empty, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact le_rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeExceptionalPoints.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical


theorem complexPrimeInterval_exceptional_bound (q a : ℕ) (u v : ℝ)
    (w g : ℝ → ℂ) (S : Finset ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ p ∈ Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊,
      p.Prime → Nat.ModEq q p a → ‖w (Real.log p) - g (Real.log p)‖ ≤ B)
    (heq : ∀ p ∈ Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊,
      p.Prime → Nat.ModEq q p a → p ∉ S → w (Real.log p) = g (Real.log p)) :
    ‖complexPrimeInterval q a u v w - complexPrimeInterval q a u v g‖ ≤
      (S.card : ℝ) * B * Real.exp (-u) := by
  let T := Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊
  have he : complexPrimeInterval q a u v w - complexPrimeInterval q a u v g =
      ∑ p ∈ T, if p.Prime ∧ Nat.ModEq q p a then
        (w (Real.log p) - g (Real.log p)) * ((p : ℝ)⁻¹ : ℂ) else 0 := by
    simp only [complexPrimeInterval, ← Finset.sum_sub_distrib, T]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp [sub_mul]
  have hC : 0 ≤ B * Real.exp (-u) := mul_nonneg hB (Real.exp_pos _).le
  have hpoint (p : ℕ) (hp : p ∈ T) :
      ‖(if p.Prime ∧ Nat.ModEq q p a then
        (w (Real.log p) - g (Real.log p)) * ((p : ℝ)⁻¹ : ℂ) else 0)‖ ≤
        if p ∈ S then B * Real.exp (-u) else 0 := by
    by_cases hs : p ∈ S
    · rw [ite_eq_left hs]
      by_cases hc : p.Prime ∧ Nat.ModEq q p a
      · rw [ite_eq_left hc, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg p)]
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hc.1.pos
        have hlog := log_mem_of_mem_exp_interval hp
        have hexp : Real.exp u ≤ (p : ℝ) := by
          calc
            Real.exp u ≤ Real.exp (Real.log p) := Real.exp_le_exp.mpr hlog.1.le
            _ = _ := Real.exp_log hp0
        have hinv : (p : ℝ)⁻¹ ≤ Real.exp (-u) := by
          rw [Real.exp_neg]
          exact inv_anti₀ (Real.exp_pos _) hexp
        exact mul_le_mul (hbound p hp hc.1 hc.2) hinv (inv_nonneg.mpr hp0.le) hB
      · simpa only [ite_eq_right hc, norm_zero] using hC
    · rw [ite_eq_right hs]
      by_cases hc : p.Prime ∧ Nat.ModEq q p a
      · simp only [ite_eq_left hc, heq p hp hc.1 hc.2 hs, sub_self, zero_mul, norm_zero, le_refl]
      · simp only [ite_eq_right hc, norm_zero, le_refl]
  rw [he]
  calc
    _ ≤ ∑ p ∈ T, ‖(if p.Prime ∧ Nat.ModEq q p a then
      (w (Real.log p) - g (Real.log p)) * ((p : ℝ)⁻¹ : ℂ) else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ T, if p ∈ S then B * Real.exp (-u) else 0 :=
      Finset.sum_le_sum hpoint
    _ = ((T.filter (· ∈ S)).card : ℝ) * (B * Real.exp (-u)) := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ (S.card : ℝ) * (B * Real.exp (-u)) := by
      apply mul_le_mul_of_nonneg_right _ hC
      exact_mod_cast Finset.card_le_card (show T.filter (· ∈ S) ⊆ S from
        fun _ h => (Finset.mem_filter.mp h).2)
    _ = _ := by ring


theorem prime_boundary_card_le (T : Finset ℕ) (S : Finset ℝ) :
    (T.filter (fun p : ℕ => (p : ℝ) ∈ S)).card ≤ S.card := by
  exact Finset.card_le_card_of_injOn (fun p : ℕ => (p : ℝ))
    (fun _ h => (Finset.mem_filter.mp h).2)
    (fun _ _ _ _ h => Nat.cast_injective h)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ModularCompensatedPrecision.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators


def PivotDependencyScheme.modularCompensatedEquations {N : ℕ} (D : PivotDependencyScheme N)
    (M : ℤ) (k : ℕ) (U L R p : Fin N → ℤ) : Prop :=
  ∀ j, (D.frequencies j).left * D.leftCoefficient p j * R j -
    (D.frequencies j).right * D.rightCoefficient p j * L j ≡
      (D.frequencies j).root * U j * p j [ZMOD M ^ (k + 1 - D.depth j)]

theorem PivotDependencyScheme.modular_compensated_pivot_prefix_precision {N : ℕ} (D : PivotDependencyScheme N)
    (R k J : ℕ) (U : Fin N → ℤ) (hU : ∀ j, IsCoprime (U j) (R : ℤ)) (hdepth : ∀ j, D.depth j ≤ k)
    (hs : ∀ j, (D.frequencies j).root ≠ 0)
    (hsR : ∀ j, (D.frequencies j).root.natAbs ∣ R)
    (L₁ R₁ p₁ L₂ R₂ p₂ : Fin N → ℤ)
    (heq₁ : D.modularCompensatedEquations R k U L₁ R₁ p₁) (heq₂ : D.modularCompensatedEquations R k U L₂ R₂ p₂)
    (hL : ∀ j, j.val < J → L₁ j ≡ L₂ j [ZMOD (R : ℤ) ^ (k + 2)])
    (hR : ∀ j, j.val < J → R₁ j ≡ R₂ j [ZMOD (R : ℤ) ^ (k + 2)]) :
    ∀ j, j.val < J → p₁ j ≡ p₂ j [ZMOD (R : ℤ) ^ (k - D.depth j)] := by
  intro j hj
  have hall : ∀ a : ℕ, ∀ j : Fin N, j.val = a → j.val < J →
      p₁ j ≡ p₂ j [ZMOD (R : ℤ) ^ (k - D.depth j)] := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro j hja hj
      have hcoeff (C : ℤ) (A : Finset (Fin N))
          (hA : ∀ i ∈ A, i.val < j.val ∧ D.depth i < D.depth j) :
          ancestorCoefficient C A p₁ ≡ ancestorCoefficient C A p₂
            [ZMOD (R : ℤ) ^ (k + 1 - D.depth j)] := by
        apply ancestorCoefficient_modEq
        intro i hi
        obtain ⟨hij, hdij⟩ := hA i hi
        have hp := ih i.val (by omega) i rfl (by omega)
        exact hp.of_dvd (pow_dvd_pow (R : ℤ) (by have := hdepth i; have := hdepth j; omega))
      have hcL := hcoeff (D.fixedLeft j) (D.ancestorsLeft j) (D.earlierLeft j)
      have hcR := hcoeff (D.fixedRight j) (D.ancestorsRight j) (D.earlierRight j)
      have hlj := (hL j hj).of_dvd (pow_dvd_pow (R : ℤ) (by omega : k + 1 - D.depth j ≤ k + 2))
      have hrj := (hR j hj).of_dvd (pow_dvd_pow (R : ℤ) (by omega : k + 1 - D.depth j ≤ k + 2))
      have hnum := ((hcL.mul_left (D.frequencies j).left).mul hrj).sub
        ((hcR.mul_left (D.frequencies j).right).mul hlj)
      have hroot : (D.frequencies j).root ∣ (R : ℤ) :=
        Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr (hsR j))
      have hproducts := (heq₁ j).symm.trans (hnum.trans (heq₂ j))
      have hx := reversal_residue_precision (R : ℤ) (D.frequencies j).root (U j) (U j)
        ((D.frequencies j).root * U j * p₁ j)
        ((D.frequencies j).root * U j * p₂ j)
        (p₁ j) (p₂ j) (k - D.depth j) (hs j) hroot (hU j) rfl rfl
        (by
          have he : k - D.depth j + 1 = k + 1 - D.depth j := by
            have := hdepth j
            omega
          rw [he]
          exact hproducts) (.refl (U j))
      exact hx
  exact hall j.val j rfl hj


theorem PivotDependencyScheme.modular_compensated_coefficients_prefix_precision {N : ℕ}
    (D : PivotDependencyScheme N) (R k : ℕ) (U : Fin N → ℤ)
    (hU : ∀ i, IsCoprime (U i) (R : ℤ)) (j : Fin N)
    (hdepth : ∀ i, D.depth i ≤ k) (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (L₁ R₁ p₁ L₂ R₂ p₂ : Fin N → ℤ)
    (heq₁ : D.modularCompensatedEquations R k U L₁ R₁ p₁) (heq₂ : D.modularCompensatedEquations R k U L₂ R₂ p₂)
    (hL : ∀ i, i.val < j.val → L₁ i ≡ L₂ i [ZMOD (R : ℤ) ^ (k + 2)])
    (hR : ∀ i, i.val < j.val → R₁ i ≡ R₂ i [ZMOD (R : ℤ) ^ (k + 2)]) :
    D.leftCoefficient p₁ j ≡ D.leftCoefficient p₂ j [ZMOD (D.frequencies j).root.natAbs] ∧
      D.rightCoefficient p₁ j ≡ D.rightCoefficient p₂ j [ZMOD (D.frequencies j).root.natAbs] := by
  have hp := D.modular_compensated_pivot_prefix_precision R k j.val U hU hdepth hs hsR L₁ R₁ p₁ L₂ R₂ p₂ heq₁ heq₂ hL hR
  have hcoeff (C : ℤ) (A : Finset (Fin N))
      (hA : ∀ i ∈ A, i.val < j.val ∧ D.depth i < D.depth j) :
      ancestorCoefficient C A p₁ ≡ ancestorCoefficient C A p₂
        [ZMOD (D.frequencies j).root.natAbs] := by
    apply ancestorCoefficient_modEq
    intro i hi
    obtain ⟨hij, hdij⟩ := hA i hi
    apply (hp i hij).of_dvd
    exact (Int.natCast_dvd_natCast.mpr (hsR j)).trans
      (dvd_pow_self (R : ℤ) (by have := hdepth j; omega))
  exact ⟨hcoeff _ _ (D.earlierLeft j), hcoeff _ _ (D.earlierRight j)⟩

end Ostmann

end OAI

end
