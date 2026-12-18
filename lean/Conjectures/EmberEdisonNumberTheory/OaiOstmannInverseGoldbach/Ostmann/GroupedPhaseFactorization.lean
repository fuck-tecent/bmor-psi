import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PermutedAdditiveCancellation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WordTransferArrays
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingGiantSupportedTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityKernelPacking
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ModularCompensatedPrecision
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingHarmonicKeyMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DirectedPrimePhase
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalAveragedTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PivotLossBudget

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FinalReassignmentInteraction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def anchorCodeEntry {n : ℕ} (α : Fin n → ℤ) (t : Fin n → Bool)
    (j : Fin n) (positive : Bool) : ℤ :=
  if positive then (finiteAnchorCode α t j).1 else (finiteAnchorCode α t j).2

theorem anchorCodeEntry_sign {n : ℕ} (α : Fin n → ℤ)
    (hα : ∀ j, α j = 1 ∨ α j = -1) (t : Fin n → Bool) (j : Fin n) (b : Bool) :
    anchorCodeEntry α t j b = 1 ∨ anchorCodeEntry α t j b = -1 := by
  have hp := copyPathParity_sign (finiteCopyPath t) j
  rcases hα j with ha | ha <;> rcases hp with hp | hp <;>
    cases hb : t j <;> cases b <;>
    simp [anchorCodeEntry, finiteAnchorCode, anchorSignPair, ha, hp, hb]

theorem distinct_anchor_code_entry {n : ℕ} (α : Fin n → ℤ) (t u : Fin n → Bool)
    (hne : finiteAnchorCode α t ≠ finiteAnchorCode α u) :
    ∃ j b, anchorCodeEntry α t j b ≠ anchorCodeEntry α u j b := by
  by_contra h
  push Not at h
  apply hne
  funext j
  apply Prod.ext
  · exact h j true
  · exact h j false


theorem final_reassignment_interaction {n m : ℕ}
    (α : Fin (n + 1) → ℤ) (hα : ∀ j, α j = 1 ∨ α j = -1)
    (e f : FinalParityReassignments n m) (hef : e ≠ f) :
    ∃ (x : ParityPathSum n × Fin m) (j : Fin (n + 1)) (b : Bool),
      let t := parityPathValue (paritySlotPerm e x).1
      let u := parityPathValue (paritySlotPerm f x).1
      let forward := finalCopyParity t * anchorCodeEntry α t j b -
        finalCopyParity u * anchorCodeEntry α u j b
      (forward = 2 ∨ forward = -2) ∧ finalCopyParity t - finalCopyParity u = 0 := by
  obtain ⟨x, hx⟩ := distinct_reassignments_change_code α hα e f hef
  obtain ⟨j, b, hj⟩ := distinct_anchor_code_entry α _ _ hx
  refine ⟨x, j, b, ?_⟩
  dsimp only
  have he := (paritySlotPerm_preserves_parity e x).trans (paritySlotPerm_preserves_parity f x).symm
  have hp := copyPathParity_sign (finiteCopyPath (parityPathValue (paritySlotPerm e x).1)) (n + 1)
  change finalCopyParity (parityPathValue (paritySlotPerm e x).1) = 1 ∨
    finalCopyParity (parityPathValue (paritySlotPerm e x).1) = -1 at hp
  have hc := anchorCodeEntry_sign α hα (parityPathValue (paritySlotPerm e x).1) j b
  have hc' := anchorCodeEntry_sign α hα (parityPathValue (paritySlotPerm f x).1) j b
  rcases hp with hp | hp
  · have hpu := he.symm.trans hp
    rcases hc with hc | hc <;> rcases hc' with hc' | hc' <;>
      simp only [hc, hc', ne_eq, not_true_eq_false] at hj <;>
      norm_num [hp, hpu, hc, hc']
  · have hpu := he.symm.trans hp
    rcases hc with hc | hc <;> rcases hc' with hc' | hc' <;>
      simp only [hc, hc', ne_eq, not_true_eq_false] at hj <;>
      norm_num [hp, hpu, hc, hc']

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordTransferCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap Classical

structure WordFourierParameters (n : ℕ) where
  scale : Fin (2 ^ n) → ℝ
  profile : 𝓢(ℝ, ℂ)
  lower : Fin (2 ^ n) → ℝ
  upper : Fin (2 ^ n) → ℝ
  lower_one : ∀ i, 1 ≤ lower i
  lower_upper : ∀ i, lower i ≤ upper i

namespace WordFourierParameters

variable {σ : Type*} {n : ℕ}

noncomputable def frequency (_p : WordFourierParameters n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (hn : NonzeroInternalFrequencies n t) (i : Fin (2 ^ n)) : ℝ :=
  let z := template.leafAt t hn i
  if z.positive then (z.frequency : ℝ) else -(z.frequency : ℝ)

noncomputable def factors (p : WordFourierParameters n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (hn : NonzeroInternalFrequencies n t) (a : σ → ℤ) (coord : σ) :
    Fin (2 ^ n) → ClippedPolynomialFactor :=
  formulaFourierFactors (fun i => (template.leafAt t hn i).formula) (fun i => (a i : ℝ)) coord
    p.scale p.profile (p.frequency template t hn) p.lower p.upper p.lower_one p.lower_upper

noncomputable def polynomials (p : WordFourierParameters n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (hn : NonzeroInternalFrequencies n t) (a : σ → ℤ) (coord : σ) :=
  fullHistoryPolynomials (p.factors template t hn a coord)
    (wordGuardPolynomials (template.guardAt t hn) a coord)

noncomputable def keep (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (hn : NonzeroInternalFrequencies n t) :=
  fullHistoryKeep (n := 2 ^ n) (wordGuardKeep (template.guardAt t hn))

noncomputable def budget (p : WordFourierParameters n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (hn : NonzeroInternalFrequencies n t) : ℝ :=
  formulaFourierBudget p.profile (p.frequency template t hn) p.lower p.upper

noncomputable def coefficient (p : WordFourierParameters n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (hn : NonzeroInternalFrequencies n t) (x : σ → ℤ) : ℂ :=
  (if (∀ i, (template.guardAt t hn i).ValidAt x) ∧
      (∀ j, (template.leafAt t hn j).formula.realValue x / p.scale j ∈ Set.Icc (p.lower j) (p.upper j))
    then 1 else 0) *
      ∏ j, normalizedFourierProfile p.profile (p.frequency template t hn j)
        ((template.leafAt t hn j).formula.realValue x / p.scale j)


theorem coefficient_local (p : WordFourierParameters n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (hn : NonzeroInternalFrequencies n t) (a : σ → ℤ) (coord : σ) (z : ℤ) :
    p.coefficient template t hn (Function.update a coord z) =
      guardedHistoryAmplitude (wordGuardNumerators (template.guardAt t hn))
        (wordGuardDenominators (template.guardAt t hn)) (wordGuardModuli (template.guardAt t hn))
        a coord (p.factors template t hn a coord) (p.polynomials template t hn a coord)
        (keep template t hn) z := by
  have hs := wordGuard_family_support (template.guardAt t hn) a coord z
  simp only [coefficient, factors, polynomials, keep, guardedHistoryAmplitude,
    fullHistoryAmplitude_exact, formulaFourier_polynomial_eval]
  have he : (∏ j, ((formulaFourierFactors (fun i => (template.leafAt t hn i).formula)
      (fun i => (a i : ℝ)) coord p.scale p.profile (p.frequency template t hn) p.lower p.upper
      p.lower_one p.lower_upper) j).profile
        ((template.leafAt t hn j).formula.realValue (Function.update a coord z) / p.scale j)) =
      ∏ j, normalizedFourierProfile p.profile (p.frequency template t hn j)
        ((template.leafAt t hn j).formula.realValue (Function.update a coord z) / p.scale j) := rfl
  rw [he]
  simp only [formulaFourierFactors, historyFourierFactor, fourierPolynomialFactor]
  split_ifs <;> simp_all

theorem factors_budget (p : WordFourierParameters n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (hn : NonzeroInternalFrequencies n t) (a : σ → ℤ) (coord : σ) :
    smoothPolynomialBudget (p.factors template t hn a coord) = p.budget template t hn := rfl

theorem budget_nonneg (p : WordFourierParameters n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (hn : NonzeroInternalFrequencies n t) :
    0 ≤ p.budget template t hn :=
  formulaFourierBudget_nonneg _ _ _ _ p.lower_upper


theorem complexity_bound (p : WordFourierParameters n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (hn : NonzeroInternalFrequencies n t) (a : σ → ℤ) (coord : σ)
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) :
    polynomialWeightComplexity (p.factors template t hn a coord) (p.polynomials template t hn a coord) ≤
      (3 * 2 ^ n + 3 * (2 ^ n - 1)) * B ^ (n + 1) := by
  have hl : (∑ i, ((p.factors template t hn a coord) i).polynomial.natDegree) ≤
      2 ^ n * B ^ (n + 1) := by
    calc
      _ ≤ ∑ _i : Fin (2 ^ n), B ^ (n + 1) := by
        apply Finset.sum_le_sum
        intro i _
        exact (formulaFourierFactors_degree _ _ _ _ _ _ _ _ _ _ i).trans
          (template.leafAt_cost t hn B hB hwords i)
      _ = _ := by simp
  have hg : (∑ i, max (template.guardAt t hn i).pivot.cost
      (template.guardAt t hn i).rightProduct.cost) ≤ (2 ^ n - 1) * B ^ (n + 1) := by
    calc
      _ ≤ ∑ _i : Fin (2 ^ n - 1), B ^ (n + 1) :=
        Finset.sum_le_sum fun i _ => template.guardAt_cost t hn B hB hwords i
      _ = _ := by simp
  have hguard := wordGuard_family_degree (template.guardAt t hn) a coord
  apply (fullHistoryPolynomials_complexity (p.factors template t hn a coord)
    (wordGuardPolynomials (template.guardAt t hn) a coord)).trans
  nlinarith

end WordFourierParameters
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordTransferWeightIdentity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap FourierTransform ComplexConjugate Classical

theorem recursiveTransferWeight_flat {State : Type*} (sys : TransferHistorySystem State)
    (leaf : State → ℤ → ℂ) (n : ℕ) (x : State) (t : FrequencyTree ℤ n) :
    recursiveTransferWeight sys leaf (fun _ _ _ _ => 1) n x t =
      if ValidTransferHistory sys n x t then
        ((transferLeafList sys n x t).map (signedLeafValue leaf)).prod else 0 := by
  have he := recursiveTransferWeight_leaf_expansion sys leaf (fun _ _ => 1) (fun _ _ _ _ => 1) n x t
  simp only [Complex.ofReal_one, one_mul] at he
  rw [recursiveSupportFactor_product] at he
  have hnode : transferNodeCutoff (fun (_ : State) (_ _ _ : ℤ) => (1 : ℝ)) = fun _ => (1 : ℝ) := rfl
  have hleaf : transferLeafCutoff (fun (_ : State) (_ : ℤ) => (1 : ℝ)) = fun _ => (1 : ℝ) := rfl
  rw [hnode, hleaf] at he
  simp only [List.map_const', List.prod_replicate, one_pow, mul_one] at he
  by_cases hv : ValidTransferHistory sys n x t
  · simpa only [hv, ite_true, Complex.ofReal_one, one_mul] using he
  · simpa only [hv, ite_false, Complex.ofReal_zero, zero_mul] using he


theorem WordTransferTemplate.leaf_product_value {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (x : σ → ℕ) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t)
    (hv : ValidTransferHistory (wordTransferSystem σ) n (template.state x) t)
    (F : Bool → ℤ → ℝ → ℂ) :
    ((template.weightedLeaves t hn .prime).map (fun z =>
      F z.positive z.frequency (z.formula.realValue (fun i => (x i : ℤ))))).prod =
    ((transferLeafList (wordTransferSystem σ) n (template.state x) t).map (fun z =>
      F z.2 z.1.2 (wordTransferLeafValue z.1.1))).prod := by
  have he := template.weightedLeaves_value x t hn .prime (fun i => (x i : ℚ))
    (by intro i; simp only [HistoryFormula.value_prime]) hv
  have hh := congrArg (fun l => (l.map (fun z : Bool × ℤ × ℚ => F z.1 z.2.1 z.2.2)).prod) he
  simp only [List.map_map, Function.comp_def, WeightedWordLeaf.evaluate,
    evaluatedTransferLeaf, Rat.cast_natCast] at hh
  simpa only [HistoryFormula.realValue_ratCast, Int.cast_natCast] using hh

noncomputable def polynomialLeafProduct {σ : Type*}
    (leaves : List (WeightedWordLeaf σ)) (ψ : ℝ → ℂ) (X lo hi : ℝ) (x : σ → ℤ) : ℂ :=
  (leaves.map (fun z =>
    (if z.formula.realValue x / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
      normalizedFourierProfile ψ (if z.positive then (z.frequency : ℝ) else -(z.frequency : ℝ))
        (z.formula.realValue x / X))).prod


theorem WordTransferTemplate.recursive_weight_polynomial_leaves {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (x : σ → ℕ) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t)
    (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ y, conj (ψ y) = ψ y) (X lo hi : ℝ) :
    recursiveTransferWeight (wordTransferSystem σ)
      (fun τ v => (if (wordTransferLeafValue τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
        normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((wordTransferLeafValue τ : ℝ) / X))
      (fun _ _ _ _ => 1) n (template.state x) t =
      if ValidTransferHistory (wordTransferSystem σ) n (template.state x) t then
        polynomialLeafProduct (template.weightedLeaves t hn .prime) (𝓕 ψ : 𝓢(ℝ, ℂ))
          X lo hi (fun i => (x i : ℤ)) else 0 := by
  rw [recursiveTransferWeight_flat]
  split_ifs with hv
  · rw [polynomialLeafProduct, template.leaf_product_value x t hn hv
      (fun b v r => (if r / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
        normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) (if b then (v : ℝ) else -(v : ℝ)) (r / X))]
    apply congrArg List.prod
    apply List.map_congr_left
    intro z _
    rcases z with ⟨⟨τ, v⟩, flag⟩
    cases flag
    · simp only [signedLeafValue, Bool.false_eq_true, ite_false, map_mul]
      rw [normalizedFourierProfile_fourier_conj ψ hreal]
      split_ifs <;> simp
    · rfl
  · rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordTransferUniformCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap FourierTransform ComplexConjugate Classical

theorem list_prod_complex_gate {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] (F : α → ℂ) :
    (l.map (fun a => (if P a then (1 : ℂ) else 0) * F a)).prod =
      (if ∀ a ∈ l, P a then 1 else 0) * (l.map F).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.mem_cons, forall_eq_or_imp]
    split_ifs <;> simp_all

theorem list_prod_getElem_of_length {α : Type*} (l : List α) (m : ℕ) (hl : l.length = m)
    (F : α → ℂ) :
    (l.map F).prod = ∏ i : Fin m, F (l[i.val]'(by rw [hl]; exact i.isLt)) := by
  subst m
  exact (Fin.prod_univ_fun_getElem l F).symm

theorem list_forall_getElem_of_length {α : Type*} (l : List α) (m : ℕ) (hl : l.length = m)
    (P : α → Prop) :
    (∀ a ∈ l, P a) ↔ ∀ i : Fin m, P (l[i.val]'(by rw [hl]; exact i.isLt)) := by
  constructor
  · intro h i
    exact h _ (List.getElem_mem _)
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hm : i < m := by rwa [hl] at hi
    exact h ⟨i, hm⟩

noncomputable def WordFourierParameters.uniform (n : ℕ) (profile : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) : WordFourierParameters n where
  scale := fun _ => X
  profile := profile
  lower := fun _ => lo
  upper := fun _ => hi
  lower_one := fun _ => hlo
  lower_upper := fun _ => hhi

theorem polynomialLeafProduct_indexed {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (ψ : ℝ → ℂ) (X lo hi : ℝ) (x : σ → ℤ) :
    polynomialLeafProduct (template.weightedLeaves t hn .prime) ψ X lo hi x =
      (if ∀ i, (template.leafAt t hn i).formula.realValue x / X ∈ Set.Icc lo hi then 1 else 0) *
        ∏ i, normalizedFourierProfile ψ
          (if (template.leafAt t hn i).positive then ((template.leafAt t hn i).frequency : ℝ)
            else -((template.leafAt t hn i).frequency : ℝ))
          ((template.leafAt t hn i).formula.realValue x / X) := by
  rw [polynomialLeafProduct, list_prod_complex_gate (template.weightedLeaves t hn .prime)
    (fun z : WeightedWordLeaf σ => z.formula.realValue x / X ∈ Set.Icc lo hi)
    (fun z => normalizedFourierProfile ψ (if z.positive then (z.frequency : ℝ) else -(z.frequency : ℝ))
      (z.formula.realValue x / X))]
  simp only [list_forall_getElem_of_length _ (2 ^ n) (template.weightedLeaves_length t hn .prime)]
  rw [list_prod_getElem_of_length _ (2 ^ n) (template.weightedLeaves_length t hn .prime)]
  rfl


theorem WordFourierParameters.uniform_coefficient {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (profile : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (x : σ → ℕ) :
    (WordFourierParameters.uniform n profile X lo hi hlo hhi).coefficient
      template t hn (fun i => (x i : ℤ)) =
      if ValidTransferHistory (wordTransferSystem σ) n (template.state x) t then
        polynomialLeafProduct (template.weightedLeaves t hn .prime) profile X lo hi (fun i => (x i : ℤ))
      else 0 := by
  rw [polynomialLeafProduct_indexed]
  simp only [coefficient, uniform, frequency, template.guardAt_valid_iff t hn x]
  split_ifs <;> simp_all

theorem WordTransferTemplate.recursive_weight_coefficient {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (x : σ → ℕ) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t)
    (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ y, conj (ψ y) = ψ y) (X lo hi : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) :
    recursiveTransferWeight (wordTransferSystem σ)
      (fun τ v => (if (wordTransferLeafValue τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
        normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((wordTransferLeafValue τ : ℝ) / X))
      (fun _ _ _ _ => 1) n (template.state x) t =
      (WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi).coefficient
        template t hn (fun i => (x i : ℤ)) := by
  rw [WordFourierParameters.uniform_coefficient,
    template.recursive_weight_polynomial_leaves x t hn ψ hreal X lo hi]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordFourierBudgetBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical SchwartzMap

theorem WordTransferTemplate.weightedLeaves_frequency_mem {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (ht : NonzeroInternalFrequencies n t) (env : σ → HistoryFormula σ)
    (z : WeightedWordLeaf σ) (hz : z ∈ template.weightedLeaves t ht env) :
    z.frequency ∈ allFrequencyList n t := by
  induction template generalizing env z with
  | leaf word =>
    have he : z = ⟨true, t, HistoryFormula.listProduct (word.map env)⟩ :=
      List.mem_singleton.mp hz
    subst z
    exact List.mem_singleton_self _
  | @node n d l r ihl ihr =>
    rcases List.mem_append.mp hz with hz | hz
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihl _ _ _ _ hz))
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihr _ _ _ a ha))

theorem WordFourierParameters.frequency_abs_le {σ : Type*} {n : ℕ}
    (p : WordFourierParameters n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
    (V : ℝ) (hV : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ V)
    (i : Fin (2 ^ n)) : |p.frequency template t ht i| ≤ V := by
  have hh := hV _ (template.weightedLeaves_frequency_mem t ht .prime _
    (template.leafAt_mem t ht i))
  dsimp only [frequency]
  split_ifs <;> simpa only [abs_neg] using hh

theorem WordFourierParameters.budget_le {σ : Type*} {n : ℕ}
    (p : WordFourierParameters n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
    (V H : ℝ) (hV : 0 ≤ V)
    (hf : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ V)
    (hr : ∀ i, p.upper i - p.lower i ≤ H) :
    p.budget template t ht ≤
      (2 * SchwartzMap.seminorm ℝ 0 0 p.profile +
        (SchwartzMap.seminorm ℝ 0 0 p.profile +
          SchwartzMap.seminorm ℝ 0 1 p.profile * V) * H) ^ (2 ^ n) := by
  unfold budget formulaFourierBudget
  have he : (∏ _i : Fin (2 ^ n),
      (2 * SchwartzMap.seminorm ℝ 0 0 p.profile +
        (SchwartzMap.seminorm ℝ 0 0 p.profile +
          SchwartzMap.seminorm ℝ 0 1 p.profile * V) * H)) =
      (2 * SchwartzMap.seminorm ℝ 0 0 p.profile +
        (SchwartzMap.seminorm ℝ 0 0 p.profile +
          SchwartzMap.seminorm ℝ 0 1 p.profile * V) * H) ^ (2 ^ n) := by simp
  rw [← he]
  apply Finset.prod_le_prod₀
  · intro i _
    exact add_nonneg (by positivity) (mul_nonneg (by positivity)
      (sub_nonneg.mpr (p.lower_upper i)))
  · intro i _
    apply add_le_add le_rfl
    apply mul_le_mul _ (hr i) (sub_nonneg.mpr (p.lower_upper i))
      (by positivity)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (p.frequency_abs_le template t ht V hf i) (apply_nonneg _ _))


theorem WordFourierParameters.budget_le_exp {σ : Type*} {n : ℕ}
    (p : WordFourierParameters n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
    (S C m : ℝ) (hS : 1 ≤ S) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hS₀ : SchwartzMap.seminorm ℝ 0 0 p.profile ≤ S)
    (hS₁ : SchwartzMap.seminorm ℝ 0 1 p.profile ≤ S)
    (hf : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ Real.exp (C * (1 + m)))
    (hr : ∀ i, p.upper i - p.lower i ≤ Real.exp (C * (1 + m))) :
    p.budget template t ht ≤ Real.exp (((4 * S + 2 * C) * (2 ^ n : ℕ)) * (1 + m)) := by
  let T := Real.exp (C * (1 + m))
  have hT : 1 ≤ T := Real.one_le_exp_iff.mpr (by positivity)
  have hT0 : 0 ≤ T := (by positivity : 0 ≤ Real.exp (C * (1 + m)))
  have hS0 : 0 ≤ S := by linarith
  have hbase : 2 * SchwartzMap.seminorm ℝ 0 0 p.profile +
      (SchwartzMap.seminorm ℝ 0 0 p.profile +
        SchwartzMap.seminorm ℝ 0 1 p.profile * T) * T ≤ 4 * S * T ^ 2 := by
    have h₁ : 2 * SchwartzMap.seminorm ℝ 0 0 p.profile ≤ 2 * S := by linarith
    have h₂ : (SchwartzMap.seminorm ℝ 0 0 p.profile +
        SchwartzMap.seminorm ℝ 0 1 p.profile * T) * T ≤ (S + S * T) * T := by
      gcongr
    have h₃ : S ≤ S * T := le_mul_of_one_le_right hS0 hT
    have h₄ : S * T ≤ S * T ^ 2 := by nlinarith
    nlinarith
  have hexp : 4 * S * T ^ 2 ≤ Real.exp ((4 * S + 2 * C) * (1 + m)) := by
    have hs : 4 * S ≤ Real.exp (4 * S) := (by linarith [Real.add_one_le_exp (4 * S)])
    calc
      _ ≤ Real.exp (4 * S) * T ^ 2 := mul_le_mul_of_nonneg_right hs (sq_nonneg T)
      _ = Real.exp (4 * S + 2 * (C * (1 + m))) := by
        dsimp [T]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  calc
    _ ≤ (2 * SchwartzMap.seminorm ℝ 0 0 p.profile +
        (SchwartzMap.seminorm ℝ 0 0 p.profile +
          SchwartzMap.seminorm ℝ 0 1 p.profile * T) * T) ^ (2 ^ n) :=
      p.budget_le template t ht T T hT0 hf hr
    _ ≤ (Real.exp ((4 * S + 2 * C) * (1 + m))) ^ (2 ^ n) :=
      pow_le_pow_left₀ (by positivity) (hbase.trans hexp) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/MatchedGraphQuotient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

def graphDifference {I : Type*} (b c : I → I → ℤ) (i j : I) : ℤ := b i j - c i j

theorem finiteEdgeWeight_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (E : J → J → ℕ → ℕ → ℂ) (ν : J → ℕ → ℂ) (p : J → ℕ) :
    finiteEdgeWeight (fun i j => E (e i) (e j)) (fun i => ν (e i)) (fun i => p (e i)) =
      finiteEdgeWeight E ν p := by
  unfold finiteEdgeWeight
  calc
    _ = ∏ i, ν (e i) (p (e i)) * ∏ j, E (e i) j (p (e i)) (p j) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [e.prod_comp (fun j => E (e i) j (p (e i)) (p j))]
    _ = _ := e.prod_comp (fun i => ν i (p i) * ∏ j, E i j (p i) (p j))

theorem dirichlet_graph_quotient {I : Type*} [Fintype I]
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (b c : I → I → ℤ) (ν ω : I → ℕ → ℂ) (p : I → ℕ)
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (hb : ∀ i, b i i = 0) (hcdiag : ∀ i, c i i = 0) :
    finiteEdgeWeight (dirichletGraphEdge χ b) ν p *
        conj (finiteEdgeWeight (dirichletGraphEdge χ c) ω p) =
      finiteEdgeWeight (dirichletGraphEdge χ (graphDifference b c))
        (fun i x => ν i x * conj (ω i x)) p := by
  unfold finiteEdgeWeight
  rw [map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [map_mul, map_prod]
  rw [show (ν i (p i) * ∏ j, dirichletGraphEdge χ b i j (p i) (p j)) *
      (conj (ω i (p i)) * ∏ j, conj (dirichletGraphEdge χ c i j (p i) (p j))) =
      (ν i (p i) * conj (ω i (p i))) *
        ((∏ j, dirichletGraphEdge χ b i j (p i) (p j)) *
          ∏ j, conj (dirichletGraphEdge χ c i j (p i) (p j))) by ring]
  rw [← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp only [dirichletGraphEdge, graphDifference, hb, hcdiag, sub_self,
      zpow_zero, map_one, mul_one]
  · have hu : IsUnit (p j : ZMod (p i)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (hc hij).symm
    have hn : χ i (p i) (p j : ZMod (p i)) ≠ 0 :=
      MulChar.apply_ne_zero_iff.mpr hu
    simp only [dirichletGraphEdge, graphDifference, conjugate_character_power]
    rw [← zpow_add₀ hn, sub_eq_add_neg]

theorem graphQuotientUnary_norm {I : Type*} (ν ω : I → ℕ → ℂ)
    (hν : ∀ i x, ‖ν i x‖ ≤ 1) (hω : ∀ i x, ‖ω i x‖ ≤ 1) (i : I) (x : ℕ) :
    ‖ν i x * conj (ω i x)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_conj]
  exact (mul_le_mul (hν i x) (hω i x) (norm_nonneg _) (by norm_num)).trans
    (by norm_num)

def transportGraph {I J : Type*} (e : I ≃ J) (b : I → I → ℤ) (i j : J) : ℤ :=
  b (e.symm i) (e.symm j)

theorem matched_graph_quotient {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (χ : J → ∀ p : ℕ, DirichletCharacter ℂ p)
    (b : I → I → ℤ) (c : J → J → ℤ)
    (ν : I → ℕ → ℂ) (ω : J → ℕ → ℂ) (p : J → ℕ)
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (hb : ∀ i, b i i = 0) (hcdiag : ∀ i, c i i = 0) :
    finiteEdgeWeight (dirichletGraphEdge (fun i => χ (e i)) b) ν (fun i => p (e i)) *
        conj (finiteEdgeWeight (dirichletGraphEdge χ c) ω p) =
      finiteEdgeWeight (dirichletGraphEdge χ (graphDifference (transportGraph e b) c))
        (fun j x => ν (e.symm j) x * conj (ω j x)) p := by
  have he : finiteEdgeWeight (dirichletGraphEdge (fun i => χ (e i)) b) ν
      (fun i => p (e i)) =
      finiteEdgeWeight (dirichletGraphEdge χ (transportGraph e b))
        (fun j => ν (e.symm j)) p := by
    simpa only [finiteEdgeWeight, dirichletGraphEdge, transportGraph,
      Equiv.symm_apply_apply] using
      finiteEdgeWeight_equiv e (dirichletGraphEdge χ (transportGraph e b))
        (fun j => ν (e.symm j)) p
  rw [he]
  exact dirichlet_graph_quotient χ (transportGraph e b) c _ ω p hc
    (fun i => hb (e.symm i)) hcdiag

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/MatchedDirectedPhase.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

theorem directedPrimePhase_split {I : Type*} [Fintype I]
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (p : I → ℕ) (hp : ∀ i, p i ≠ 0) (t : ∀ p : ℕ, ZMod p)
    (ν : I → ℕ → ℂ) (b : I → I → ℤ) (v : ℤ) :
    let : ∀ i, NeZero (p i) := fun i => ⟨hp i⟩
    directedPrimePhase p (fun i => χ i (p i)) (fun i => t (p i))
      (fun i => ν i (p i)) b v =
      primeTupleAdditivePhase p hp t v * finiteEdgeWeight (dirichletGraphEdge χ b) ν p := by
  dsimp only
  simp only [directedPrimePhase, primeTupleAdditivePhase, finiteEdgeWeight,
    dirichletGraphEdge, mul_assoc, Finset.prod_mul_distrib]


theorem matched_directed_phase_quotient {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (χ : J → ∀ p : ℕ, DirichletCharacter ℂ p)
    (p : J → ℕ) (hp : ∀ j, p j ≠ 0) (t : ∀ p : ℕ, ZMod p)
    (ν : I → ℕ → ℂ) (ω : J → ℕ → ℂ)
    (b : I → I → ℤ) (c : J → J → ℤ) (v : ℤ)
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (hb : ∀ i, b i i = 0) (hcdiag : ∀ i, c i i = 0) :
    let : ∀ j, NeZero (p j) := fun j => ⟨hp j⟩
    let : ∀ i, NeZero (p (e i)) := fun i => ⟨hp (e i)⟩
    directedPrimePhase (fun i => p (e i)) (fun i => χ (e i) (p (e i)))
        (fun i => t (p (e i))) (fun i => ν i (p (e i))) b v *
      conj (directedPrimePhase p (fun j => χ j (p j)) (fun j => t (p j))
        (fun j => ω j (p j)) c v) =
      finiteEdgeWeight (dirichletGraphEdge χ (graphDifference (transportGraph e b) c))
        (fun j x => ν (e.symm j) x * conj (ω j x)) p := by
  dsimp only
  rw [directedPrimePhase_split (fun i => χ (e i)) (fun i => p (e i))
      (fun i => hp (e i)) t ν b v,
    directedPrimePhase_split χ p hp t ω c v,
    permuted_additive_phase_cancel e p hp t v,
    matched_graph_quotient e χ b c ν ω p hc hb hcdiag]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/DyadicGuardedGraph.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem dyadic_guarded_graph_bound {J σ I : Type*} [Fintype J] [Fintype I] {n t : ℕ}
    (χ : (Bool ⊕ J) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (graph : (Bool ⊕ J) → (Bool ⊕ J) → ℤ)
    (unary : (Bool ⊕ J) → ℕ → ℂ) (outside : J → ℕ)
    (hunary : ∀ i x, ‖unary i x‖ ≤ 1)
    (hself : graph (.inl true) (.inl true) = 0 ∧ graph (.inl false) (.inl false) = 0)
    (hreverse : graph (.inl false) (.inl true) = 0)
    (P Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime)
    (hnonprincipal : ∀ q ∈ Q, χ (.inl true) q ^ graph (.inl true) (.inl false) ≠ 1)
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
    (hBq : ∀ q : Q, (q : ℕ) ≤ Bq) :
    ‖∑ p : P, (primeSubsetPrior P P p : ℂ) *
      ∑ q : Q, (primeSubsetPrior Q Q q : ℂ) *
        (finiteEdgeWeight (dirichletGraphEdge χ graph) unary
          (twoVertexLabels outside (q : ℕ) (p : ℕ)) *
          guardedHistoryAmplitude (N q) (d q) (s q) (fixed q) coord (F q) (H q) (keep q) (p : ℕ))‖ ^ 2 ≤
      ((Nat.log 2 E + 1 : ℕ) : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹)⁻¹ *
        (((∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * b⁻¹) * (2 * B ^ 2) +
          (M : ℝ) * ((3 ^ (2 * R) : ℕ) * (2 * (A : ℝ)⁻¹ * B ^ 2)) * (Bq : ℝ) ^ 2) := by
  have hQne : Q.Nonempty := by
    by_contra h
    have he : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [he, Finset.sum_empty] at hQmass
    exact (lt_irrefl (0 : ℝ)) hQmass
  obtain ⟨q₀, hq₀⟩ := hQne
  have hforward : graph (.inl true) (.inl false) ≠ 0 := by
    intro h
    have hh := hnonprincipal q₀ hq₀
    simp only [h, zpow_zero, ne_eq, not_true_eq_false] at hh
  obtain ⟨U, V, hU, hV, hfactor⟩ := dirichlet_one_sided_graph_factorization
    χ graph unary outside hunary hself hreverse hforward
  have hbound := dyadic_guarded_history_bound P Q hprime
    (fun q => χ (.inl true) q ^ graph (.inl true) (.inl false))
    (fun q => hnonprincipal q q.property) A E M hA hMA hM hlow hhigh b hb hbQ hPmass hQmass
    N d s fixed coord hd hdiv F H keep B R Bq hB hbudget hcomplexity hBq U (fun q => V q)
    (fun p _ => hU p) (fun q => hV q)
  have he : (∑ p : P, (primeSubsetPrior P P p : ℂ) *
      ∑ q : Q, (primeSubsetPrior Q Q q : ℂ) *
        (finiteEdgeWeight (dirichletGraphEdge χ graph) unary
          (twoVertexLabels outside (q : ℕ) (p : ℕ)) *
          guardedHistoryAmplitude (N q) (d q) (s q) (fixed q) coord (F q) (H q) (keep q) (p : ℕ))) =
      ∑ p : P, (primeSubsetPrior P P p : ℂ) *
        (U p * ∑ q : Q, (primeSubsetPrior Q Q q : ℂ) * V q *
          ((χ (.inl true) q ^ graph (.inl true) (.inl false)) ((p : ℕ) : ZMod (q : ℕ)) *
            guardedHistoryAmplitude (N q) (d q) (s q) (fixed q) coord (F q) (H q) (keep q) (p : ℕ))) := by
    apply Finset.sum_congr rfl
    intro p _
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [hfactor]
    ring
  rw [he]
  exact hbound

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordTransferPairBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

theorem wordTransfer_pair_dyadic_bound {J σ : Type*} [Fintype J] {n : ℕ}
    (template template' : WordTransferTemplate σ n) (t t' : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (hn' : NonzeroInternalFrequencies n t')
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hwords' : template'.WordsBounded B)
    (hz : ∀ s ∈ allFrequencyList n t, s ≠ 0) (hz' : ∀ s ∈ allFrequencyList n t', s ≠ 0)
    (f f' : WordFourierParameters n)
    (χ : (Bool ⊕ J) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (graph : (Bool ⊕ J) → (Bool ⊕ J) → ℤ)
    (unary : (Bool ⊕ J) → ℕ → ℂ) (outside : J → ℕ)
    (hunary : ∀ i x, ‖unary i x‖ ≤ 1)
    (hself : graph (.inl true) (.inl true) = 0 ∧ graph (.inl false) (.inl false) = 0)
    (hreverse : graph (.inl false) (.inl true) = 0)
    (P Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime)
    (hnonprincipal : ∀ q ∈ Q, χ (.inl true) q ^ graph (.inl true) (.inl false) ≠ 1)
    (A E : ℕ) (hA : 0 < A)
    (hMA : wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A)
    (hsmall : ∀ q ∈ Q, ∀ s ∈ allFrequencyList n t, s.natAbs < q)
    (hsmall' : ∀ q ∈ Q, ∀ s ∈ allFrequencyList n t', s.natAbs < q)
    (hlow : ∀ p ∈ P, 2 * A ≤ p) (hhigh : ∀ p ∈ P, p ≤ E)
    (b : ℝ) (hb : 0 < b) (hbQ : ∀ q ∈ Q, b ≤ (q : ℝ))
    (hPmass : 0 < ∑ p ∈ P, (p : ℝ)⁻¹) (hQmass : 0 < ∑ q ∈ Q, (q : ℝ)⁻¹)
    (fixed : Q → σ → ℤ) (coord : σ) (Bq : ℕ) (hBq : ∀ q : Q, (q : ℕ) ≤ Bq) :
    let M := wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B
    let R := (3 * 2 ^ n + 3 * (2 ^ n - 1)) * B ^ (n + 1)
    let C := f.budget template t hn * f'.budget template' t' hn'
    ‖∑ p : P, (primeSubsetPrior P P p : ℂ) *
      ∑ q : Q, (primeSubsetPrior Q Q q : ℂ) *
        (finiteEdgeWeight (dirichletGraphEdge χ graph) unary
          (twoVertexLabels outside (q : ℕ) (p : ℕ)) *
          (f.coefficient template t hn (Function.update (fixed q) coord (p : ℕ)) *
            conj (f'.coefficient template' t' hn' (Function.update (fixed q) coord (p : ℕ)))))‖ ^ 2 ≤
      ((Nat.log 2 E + 1 : ℕ) : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹)⁻¹ *
        (((∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * b⁻¹) * (2 * C ^ 2) +
          (M : ℝ) * ((3 ^ (2 * (R + R)) : ℕ) * (2 * (A : ℝ)⁻¹ * C ^ 2)) * (Bq : ℝ) ^ 2) := by
  let M := wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B
  let R := (3 * 2 ^ n + 3 * (2 ^ n - 1)) * B ^ (n + 1)
  let G := template.guardAt t hn
  let G' := template'.guardAt t' hn'
  have hMpos : 0 < M := Nat.mul_pos (wordTransferFullPeriod_pos n t B hz)
    (wordTransferFullPeriod_pos n t' B hz')
  let : NeZero M := ⟨Nat.ne_of_gt hMpos⟩
  have hM (q : Q) : M.Coprime (q : ℕ) := by
    exact ((prime_coprime_wordTransferFullPeriod n t B q (hprime q q.property)
      (fun s hs => ⟨Int.natAbs_pos.mpr (hz s hs), hsmall q q.property s hs⟩)).mul_right
      (prime_coprime_wordTransferFullPeriod n t' B q (hprime q q.property)
        (fun s hs => ⟨Int.natAbs_pos.mpr (hz' s hs), hsmall' q q.property s hs⟩))).symm
  have hden (i : Fin ((2 ^ n - 1 + (2 ^ n - 1)) + (2 ^ n - 1 + (2 ^ n - 1)))) :
      Fin.append (wordGuardDenominators G) (wordGuardDenominators G') i ≠ 0 := by
    exact Fin.addCases (fun j => by simpa only [Fin.append_left] using template.guardAt_denominators_ne_zero t hn j)
      (fun j => by simpa only [Fin.append_right] using template'.guardAt_denominators_ne_zero t' hn' j) i
  have hdiv (i : Fin ((2 ^ n - 1 + (2 ^ n - 1)) + (2 ^ n - 1 + (2 ^ n - 1)))) :
      Fin.append (wordGuardDenominators G) (wordGuardDenominators G') i *
        ((Fin.append (wordGuardModuli G) (wordGuardModuli G') i : ℕ) : ℤ) ∣ (M : ℤ) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left, M, Nat.cast_mul] using
        (template.guardAt_full_period t hn B hB hwords j).trans (dvd_mul_right _ _)
    · simpa only [Fin.append_right, M, Nat.cast_mul] using
        (template'.guardAt_full_period t' hn' B hB hwords' j).trans (dvd_mul_left _ _)
  simp_rw [f.coefficient_local template t hn, f'.coefficient_local template' t' hn']
  simp_rw [← guardedHistoryAmplitude_pair]
  apply dyadic_guarded_graph_bound χ graph unary outside hunary hself hreverse P Q hprime
    hnonprincipal A E M hA hMA hM hlow hhigh b hb hbQ hPmass hQmass
  · exact fun _ => hden
  · exact fun _ => hdiv
  · exact mul_nonneg (f.budget_nonneg template t hn) (f'.budget_nonneg template' t' hn')
  · intro q
    rw [pairedPolynomialFactors_budget, f.factors_budget, f'.factors_budget]
  · intro q
    rw [polynomialWeightComplexity_pair]
    exact Nat.add_le_add (f.complexity_bound template t hn (fixed q) coord B hB hwords)
      (f'.complexity_bound template' t' hn' (fixed q) coord B hB hwords')
  · exact hBq

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GroupedPivotPhase.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem regular_prime_row_product {I : Type*} [Fintype I] (p : I → ℕ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (b : I → I → ℤ) (i : I) (ε : ℤ)
    (hself : b i i = 0) (hrow : ∀ j, j ≠ i → b i j = ε) :
    (∏ j, χ (p j : ZMod q) ^ b i j) = χ (tupleCofactor p i : ZMod q) ^ ε := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => χ (p j : ZMod q) ^ b i j)
    (Finset.mem_univ i), hself, zpow_zero, one_mul]
  simp only [tupleCofactor, Nat.cast_prod, map_prod]
  rw [← Finset.prod_zpow]
  exact Finset.prod_congr rfl (fun j hj => by rw [hrow j (Finset.mem_erase.mp hj).1])


theorem grouped_incoming_row {K I : Type*} [Fintype K] [Fintype I]
    (P : K → ℕ) (Q : I → ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (g : (K ⊕ I) → (K ⊕ I) → ℤ)
    (b : Option I → Option I → ℤ) (i : I)
    (hpivot : ∀ k, g (.inr i) (.inl k) = b (some i) none)
    (hrest : ∀ j, g (.inr i) (.inr j) = b (some i) (some j)) :
    (∏ j, χ ((Sum.elim P Q j : ℕ) : ZMod q) ^ g (.inr i) j) =
      retainedGraphRow χ b i ((∏ k, P k : ℕ) : ZMod q)
        (fun j => (Q j : ZMod q)) := by
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, hpivot, hrest, retainedGraphRow]
  rw [Nat.cast_prod, character_product_power]

noncomputable def retainedGroupedPhase {I : Type*} [Fintype I] (Q : I → ℕ)
    [∀ i, NeZero (Q i)] (χ : ∀ i, DirichletCharacter ℂ (Q i))
    (t : ∀ i, ZMod (Q i)) (ν : I → ℂ)
    (b : Option I → Option I → ℤ) (M : ℕ) (v : ℤ) : ℂ :=
  ∏ i, ZMod.stdAddChar (t i * (((M * tupleCofactor Q i : ℕ) : ZMod (Q i))⁻¹ * (v : ZMod (Q i)))) * ν i *
      retainedGraphRow (χ i) b i (M : ZMod (Q i)) (fun j => (Q j : ZMod (Q i)))


set_option maxHeartbeats 1500000 in
theorem directedPrimePhase_remove_grouped_pivot {K I : Type*} [Fintype K] [Fintype I]
    (p : K ⊕ I → ℕ) [∀ j, NeZero (p j)]
    (χ : ∀ j, DirichletCharacter ℂ (p j))
    (t : ∀ j, ZMod (p j)) (ν : (K ⊕ I) → ℂ)
    (g : (K ⊕ I) → (K ⊕ I) → ℤ) (b : Option I → Option I → ℤ)
    (ε : K → ℤ) (v : ℤ)
    (hself : ∀ k, g (.inl k) (.inl k) = 0)
    (hrow : ∀ k j, j ≠ .inl k → g (.inl k) j = ε k)
    (hpivot : ∀ i k, g (.inr i) (.inl k) = b (some i) none)
    (hrest : ∀ i j, g (.inr i) (.inr j) = b (some i) (some j)) :
    directedPrimePhase p χ t ν g v =
      (∏ k, ZMod.stdAddChar (t (.inl k) *
        (((tupleCofactor (fun k => p (.inl k)) k * ∏ i, p (.inr i) : ℕ) :
          ZMod (p (.inl k)))⁻¹ * (v : ZMod (p (.inl k))))) *
        ν (.inl k) *
        χ (.inl k) ((tupleCofactor (fun k => p (.inl k)) k * ∏ i, p (.inr i) : ℕ) :
          ZMod (p (.inl k))) ^ ε k) *
      retainedGroupedPhase (fun i => p (.inr i)) (fun i => χ (.inr i))
        (fun i => t (.inr i)) (fun i => ν (.inr i)) b (∏ k, p (.inl k)) v := by
  have hp : p = Sum.elim (fun k => p (.inl k)) (fun i => p (.inr i)) := by
    funext j
    cases j <;> rfl
  have hcoP (k : K) : tupleCofactor p (.inl k) =
      tupleCofactor (fun k => p (.inl k)) k * ∏ i, p (.inr i) := by
    conv_lhs => rw [hp]
    exact tupleCofactor_sum_left _ _ k (NeZero.ne _)
  have hcoQ (i : I) : tupleCofactor p (.inr i) =
      (∏ k, p (.inl k)) * tupleCofactor (fun i => p (.inr i)) i := by
    conv_lhs => rw [hp]
    exact tupleCofactor_sum_right _ _ i (NeZero.ne _)
  rw [directedPrimePhase, Fintype.prod_sum_type]
  apply congrArg₂ (fun a b : ℂ => a * b)
  · apply Finset.prod_congr rfl
    intro k _
    rw [regular_prime_row_product p (χ (.inl k)) g (.inl k) (ε k)
      (hself k) (hrow k), hcoP]
  · unfold retainedGroupedPhase
    apply Finset.prod_congr rfl
    intro i _
    rw [hcoQ]
    congr 1
    convert grouped_incoming_row (fun k => p (.inl k)) (fun j => p (.inr j))
      (χ (.inr i)) g b i (hpivot i) (hrest i) using 1
    apply Finset.prod_congr rfl
    intro j _
    cases j <;> rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RetainedGroupedPhase.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem retainedGroupedPhase_split {H Y : Type*} [Fintype H] [Fintype Y]
    (q : H ⊕ Y → ℕ) [∀ i, Fact (q i).Prime]
    (χ : (H ⊕ Y) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (t : ∀ p : ℕ, ZMod p) (ν : H ⊕ Y → ℂ)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ) (M : ℕ) (v : ℤ) :
    retainedGroupedPhase q (fun i => χ i (q i)) (fun i => t (q i)) ν b M v =
      retainedPrimePhase (fun h => q (.inl h)) (fun y => q (.inr y)) t
        (fun h => χ (.inl h)) (fun y => χ (.inr y)) b
        (fun h => ν (.inl h)) (fun y => ν (.inr y)) M v := by
  have hq : q = Sum.elim (fun h => q (.inl h)) (fun y => q (.inr y)) := by
    funext i
    cases i <;> rfl
  have hcoH (h : H) : tupleCofactor q (.inl h) =
      tupleCofactor (fun h => q (.inl h)) h * ∏ y, q (.inr y) := by
    conv_lhs => rw [hq]
    exact tupleCofactor_sum_left _ _ h (NeZero.ne _)
  have hcoY (y : Y) : tupleCofactor q (.inr y) =
      (∏ h, q (.inl h)) * tupleCofactor (fun y => q (.inr y)) y := by
    conv_lhs => rw [hq]
    exact tupleCofactor_sum_right _ _ y (NeZero.ne _)
  have henv {p : ℕ} : (fun j => (q j : ZMod p)) =
      Sum.elim (fun h => (q (.inl h) : ZMod p)) (fun y => (q (.inr y) : ZMod p)) := by
    funext j
    cases j <;> rfl
  have hvD {p : ℕ} (D : ZMod p) : D⁻¹ * (v : ZMod p) = (v : ZMod p) * D⁻¹ := mul_comm _ _
  simp only [retainedGroupedPhase, Fintype.prod_sum_type, hcoH, hcoY,
    retainedPrimePhase, retainedAdditiveBranch, retainedCharacterBranch,
    henv, div_eq_mul_inv, hvD, mul_assoc, Finset.prod_mul_distrib]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferDirectedPhase.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

def copiedSlotCharacter {H Y : Type*}
    (χH : H → ∀ p : ℕ, DirichletCharacter ℂ p)
    (χY : Y → ∀ p : ℕ, DirichletCharacter ℂ p) :
    (Bool × H) ⊕ Y → ∀ p : ℕ, DirichletCharacter ℂ p
  | .inl (_, h) => χH h
  | .inr y => χY y

noncomputable def copiedSlotUnary {H Y : Type*}
    (q : (Bool × H) ⊕ Y → ℕ) [∀ i, Fact (q i).Prime]
    (χH : H → ∀ p : ℕ, DirichletCharacter ℂ p)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ)
    (νL νR : H → ℂ) (νYL νYR : Y → ℂ) (v w s : ℤ) : (Bool × H) ⊕ Y → ℂ
  | .inl (true, h) => νL h * χH h (q (.inl (true, h)))
      ((v : ZMod (q (.inl (true, h)))) / (s : ZMod (q (.inl (true, h))))) ^
        b (some (.inl h)) none
  | .inl (false, h) => conj (νR h) * χH h (q (.inl (false, h)))
      ((-w : ZMod (q (.inl (false, h)))) / (s : ZMod (q (.inl (false, h))))) ^
        (-b (some (.inl h)) none)
  | .inr y => νYL y * conj (νYR y)


theorem transfer_directed_phase {H Y : Type*} [Fintype H] [Fintype Y]
    (q : (Bool × H) ⊕ Y → ℕ) [∀ i, Fact (q i).Prime]
    (t : ∀ p : ℕ, ZMod p)
    (χH : H → ∀ p : ℕ, DirichletCharacter ℂ p)
    (χY : Y → ∀ p : ℕ, DirichletCharacter ℂ p)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ)
    (νL νR : H → ℂ) (νYL νYR : Y → ℂ) (M : ℕ) (v w s : ℤ)
    (hrel : v * (∏ h, q (.inl (false, h))) - w * (∏ h, q (.inl (true, h))) = s * M)
    (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hM : ∀ i, M.Coprime (q i))
    (hs : ∀ i, IsUnit (s : ZMod (q i)))
    (hb : ∀ y, b (some (.inr y)) (some (.inr y)) = 0) :
    retainedPrimePhase (fun h => q (.inl (true, h))) (fun y => q (.inr y)) t χH χY b
        νL νYL M v *
      conj (retainedPrimePhase (fun h => q (.inl (false, h))) (fun y => q (.inr y))
        t χH χY b νR νYR M w) =
      directedPrimePhase q (fun i => copiedSlotCharacter χH χY i (q i))
        (fun i => t (q i)) (copiedSlotUnary q χH b νL νR νYL νYR v w s)
        (transferredGraph b) s := by
  let L : H → ℕ := fun h => q (.inl (true, h))
  let R : H → ℕ := fun h => q (.inl (false, h))
  let U : Y → ℕ := fun y => q (.inr y)
  have heq : transferredLabels L R U = q := by
    funext i
    rcases i with ⟨b, h⟩ | y
    · cases b <;> rfl
    · rfl
  have hco (i) : tupleCofactor (transferredLabels L R U) i = tupleCofactor q i := by rw [heq]
  have ha (i) : transferredAdditiveRow L R U t s i =
      ZMod.stdAddChar (t (q i) * ((tupleCofactor q i : ZMod (q i))⁻¹ * (s : ZMod (q i)))) := by
    rcases i with ⟨b, h⟩ | y
    · cases b <;> simp only [transferredAdditiveRow, hco, L, R, div_eq_mul_inv, mul_comm]
    · simp only [transferredAdditiveRow, hco, U, div_eq_mul_inv, mul_comm]
  have henv {p : ℕ} : transferredLabels (fun h => (L h : ZMod p))
      (fun h => (R h : ZMod p)) (fun y => (U y : ZMod p)) = (fun i => (q i : ZMod p)) := by
    funext i
    rcases i with ⟨b, h⟩ | y
    · cases b <;> rfl
    · rfl
  have hchar (i) : transferredCharacterFactor L R U χH χY b νL νR νYL νYR v w s i =
      copiedSlotUnary q χH b νL νR νYL νYR v w s i *
        ∏ j, copiedSlotCharacter χH χY i (q i) (q j : ZMod (q i)) ^ transferredGraph b i j := by
    rcases i with ⟨c, h⟩ | y
    · cases c <;> simp only [transferredCharacterFactor, copiedSlotUnary,
        copiedSlotCharacter, updatedGraphRow, henv, L, R]
    · simp only [transferredCharacterFactor, copiedSlotUnary, copiedSlotCharacter,
        updatedGraphRow, henv, U]
  have hcp : Pairwise (fun i j => (transferredLabels L R U i).Coprime
      (transferredLabels L R U j)) := by simpa only [heq] using hc
  have hMp : ∀ i, M.Coprime (transferredLabels L R U i) := by simpa only [heq] using hM
  have hsp : ∀ i, IsUnit (s : ZMod (transferredLabels L R U i)) := by
    intro i
    rcases i with ⟨c, h⟩ | y
    · cases c <;> exact hs _
    · exact hs _
  have ht := transfer_complete_phase L R U t χH χY b νL νR νYL νYR M v w s
    hrel hcp hMp hsp hb
  refine ht.trans ?_
  unfold directedPrimePhase
  apply Finset.prod_congr rfl
  intro i _
  rw [ha, hchar]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/CopiedDirectedPhase.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

theorem transferredPrimeFact {H Y : Type*} (L R : H → ℕ) (U : Y → ℕ)
    [∀ h, Fact (L h).Prime] [∀ h, Fact (R h).Prime] [∀ y, Fact (U y).Prime]
    (i : (Bool × H) ⊕ Y) : Fact (transferredLabels L R U i).Prime := by
  rcases i with ⟨c, h⟩ | y
  · cases c
    · exact (inferInstance : Fact (R h).Prime)
    · exact (inferInstance : Fact (L h).Prime)
  · exact (inferInstance : Fact (U y).Prime)

noncomputable def copiedDirectedPhase {H Y : Type*} [Fintype H] [Fintype Y]
    (L R : H → ℕ) (U : Y → ℕ)
    [∀ h, Fact (L h).Prime] [∀ h, Fact (R h).Prime] [∀ y, Fact (U y).Prime]
    (t : ∀ p : ℕ, ZMod p)
    (χH : H → ∀ p : ℕ, DirichletCharacter ℂ p)
    (χY : Y → ∀ p : ℕ, DirichletCharacter ℂ p)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ)
    (νL νR : H → ℂ) (νYL νYR : Y → ℂ) (v w s : ℤ) : ℂ := by
  letI := transferredPrimeFact L R U
  exact directedPrimePhase (transferredLabels L R U)
    (fun i => copiedSlotCharacter χH χY i (transferredLabels L R U i))
    (fun i => t (transferredLabels L R U i))
    (copiedSlotUnary (transferredLabels L R U) χH b νL νR νYL νYR v w s)
    (transferredGraph b) s

theorem transfer_copiedDirectedPhase_of_ranges {H Y : Type*} [Fintype H] [Fintype Y]
    (L R : H → ℕ) (U : Y → ℕ)
    [∀ h, Fact (L h).Prime] [∀ h, Fact (R h).Prime] [∀ y, Fact (U y).Prime]
    (t : ∀ p : ℕ, ZMod p)
    (χH : H → ∀ p : ℕ, DirichletCharacter ℂ p)
    (χY : Y → ∀ p : ℕ, DirichletCharacter ℂ p)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ)
    (νL νR : H → ℂ) (νYL νYR : Y → ℂ) (M : ℕ) (v w s : ℤ)
    (hrel : v * (∏ h, R h) - w * (∏ h, L h) = s * M)
    (B K V : ℕ) (hMpos : 0 < M) (hs : s ≠ 0)
    (hv : v.natAbs ≤ B) (hw : w.natAbs ≤ B)
    (hLbound : (∏ h, L h) ≤ K) (hRbound : (∏ h, R h) ≤ K)
    (hscale : 2 * B * K ≤ V * M)
    (hL : Pairwise (fun h k => (L h).Coprime (L k)))
    (hR : Pairwise (fun h k => (R h).Coprime (R k)))
    (hU : Pairwise (fun y z => (U y).Coprime (U z)))
    (hLU : (∏ h, L h).Coprime (∏ y, U y)) (hRU : (∏ h, R h).Coprime (∏ y, U y))
    (hML : M.Coprime (∏ h, L h)) (hMR : M.Coprime (∏ h, R h)) (hMU : M.Coprime (∏ y, U y))
    (hlargeL : ∀ h, V < L h) (hlargeR : ∀ h, V < R h) (hlargeU : ∀ y, V < U y)
    (hb : ∀ y, b (some (.inr y)) (some (.inr y)) = 0) :
    retainedPrimePhase L U t χH χY b νL νYL M v *
      conj (retainedPrimePhase R U t χH χY b νR νYR M w) =
        copiedDirectedPhase L R U t χH χY b νL νR νYL νYR v w s := by
  let := transferredPrimeFact L R U
  obtain ⟨_, hc, hM, hsu⟩ := transfer_copied_support_of_ranges L R U M B K V v w s
    hMpos hs hrel hv hw hLbound hRbound hscale hL hR hU hLU hRU hML hMR hMU
    hlargeL hlargeR hlargeU
  exact transfer_directed_phase (transferredLabels L R U) t χH χY b νL νR νYL νYR
    M v w s hrel hc hM hsu hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/DirectedPhaseReindex.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem directedPrimePhase_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (p : J → ℕ) [∀ j, NeZero (p j)]
    (χ : ∀ j, DirichletCharacter ℂ (p j)) (t : ∀ j, ZMod (p j))
    (ν : J → ℂ) (b : J → J → ℤ) (v : ℤ) :
    directedPrimePhase (fun i => p (e i)) (fun i => χ (e i)) (fun i => t (e i))
        (fun i => ν (e i)) (fun i j => b (e i) (e j)) v =
      directedPrimePhase p χ t ν b v := by
  unfold directedPrimePhase
  rw [← e.prod_comp (fun j => ZMod.stdAddChar
    (t j * ((tupleCofactor p j : ZMod (p j))⁻¹ * (v : ZMod (p j)))) *
      ν j * ∏ k, χ j (p k : ZMod (p j)) ^ b j k)]
  apply Finset.prod_congr rfl
  intro i _
  rw [tupleCofactor_equiv e p (fun j => NeZero.ne (p j)) i]
  dsimp only
  rw [e.prod_comp (fun j => χ (e i) (p j : ZMod (p (e i))) ^ b (e i) j)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GroupedResidueRow.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def groupedResidueRow {K : Type*} [Fintype K] (P : K → ℕ)
    [∀ k, NeZero (P k)] (χ : ∀ k, DirichletCharacter ℂ (P k))
    (κ : K → ℂ) (t : ∀ k, ZMod (P k)) (Y : ℕ) (ε : K → ℤ)
    (u : Fin (∏ k, P k)) : ℂ :=
  pivotTupleRow P χ κ t (fun k => (tupleCofactor P k : ZMod (P k)))
    (fun k => (Y : ZMod (P k))) (fun k => (u.val : ZMod (P k))) ε

theorem groupedResidueRow_norm_le_one {K : Type*} [Fintype K] (P : K → ℕ)
    [∀ k, NeZero (P k)] (χ : ∀ k, DirichletCharacter ℂ (P k))
    (κ : K → ℂ) (hκ : ∀ k, ‖κ k‖ ≤ 1) (t : ∀ k, ZMod (P k))
    (Y : ℕ) (ε : K → ℤ) (u : Fin (∏ k, P k)) :
    ‖groupedResidueRow P χ κ t Y ε u‖ ≤ 1 :=
  pivotTupleRow_norm_le_one P χ κ hκ t _ _ _ ε


theorem grouped_outgoing_local {p : ℕ} [Fact p.Prime]
    (χ : DirichletCharacter ℂ p) (κ : ℂ) (t : ZMod p)
    (D H Y M : ℕ) (hM : 0 < M) (v ε : ℤ)
    (hpM : p ∣ M) (hHM : H.Coprime M)
    (hD : (D : ZMod p) ≠ 0) (hY : (Y : ZMod p) ≠ 0)
    (hv : (v : ZMod p) ≠ 0) :
    ZMod.stdAddChar (t * (((D * H * Y : ℕ) : ZMod p)⁻¹ * (v : ZMod p))) *
      (κ * χ (v : ZMod p) ^ (-ε)) * χ ((D * H * Y : ℕ) : ZMod p) ^ ε =
    pivotLocalRow χ κ t (D : ZMod p) (Y : ZMod p)
      ((positiveIntegerPivotKey M hM H v).val : ZMod p) ε := by
  let u : ZMod p := (positiveIntegerPivotKey M hM H v).val
  have hrel : (v : ZMod p) = u * (H : ZMod p) :=
    (positiveIntegerPivotKey_mul_at_divisor M hM H v hpM hHM).symm
  have hH : (H : ZMod p) ≠ 0 := by
    have hc := hHM.of_dvd_right hpM
    exact isUnit_iff_ne_zero.mp ((ZMod.isUnit_iff_coprime H p).mpr hc)
  have hu : u ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hrel
    exact hv hrel
  have hh := pivotLocalRow_eq χ κ t (D : ZMod p) (Y : ZMod p) (H : ZMod p)
    (v : ZMod p) u ε hD hY hH hu hrel
  have hC : ((D * H * Y : ℕ) : ZMod p) = (D : ZMod p) * (Y : ZMod p) * (H : ZMod p) := by
    push_cast
    ring
  rw [hC]
  have hA : ((D : ZMod p) * (Y : ZMod p) * (H : ZMod p))⁻¹ * v =
      (v : ZMod p) / ((D : ZMod p) * (Y : ZMod p) * (H : ZMod p)) := by
    rw [div_eq_mul_inv, mul_comm]
  rw [hA]
  calc
    _ = ZMod.stdAddChar (t * ((v : ZMod p) / ((D : ZMod p) * (Y : ZMod p) * (H : ZMod p)))) * κ *
        (χ (v : ZMod p) ^ (-ε) * χ ((D : ZMod p) * (Y : ZMod p) * (H : ZMod p)) ^ ε) := by ring
    _ = _ := hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GroupedPhaseFactorization.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem groupedPivotProduct_pos {K : Type*} [Fintype K] (P : K → ℕ)
    [∀ k, Fact (P k).Prime] : 0 < ∏ k, P k :=
  Finset.prod_pos fun k _ => (Fact.out : (P k).Prime).pos


set_option maxHeartbeats 1500000 in
theorem directedPrimePhase_factor_grouped {K I : Type*} [Fintype K] [Fintype I]
    (p : K ⊕ I → ℕ) [∀ j, Fact (p j).Prime]
    (χ : ∀ j, DirichletCharacter ℂ (p j))
    (t : ∀ j, ZMod (p j)) (ν : (K ⊕ I) → ℂ)
    (g : (K ⊕ I) → (K ⊕ I) → ℤ) (b : Option I → Option I → ℤ)
    (κ : K → ℂ) (ε : K → ℤ) (H Y : ℕ) (v : ℤ)
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (hHY : (∏ i, p (.inr i)) = H * Y)
    (hv : ∀ k, (v : ZMod (p (.inl k))) ≠ 0)
    (hν : ∀ k, ν (.inl k) = κ k * χ (.inl k) (v : ZMod (p (.inl k))) ^ (-ε k))
    (hself : ∀ k, g (.inl k) (.inl k) = 0)
    (hrow : ∀ k j, j ≠ .inl k → g (.inl k) j = ε k)
    (hpivot : ∀ i k, g (.inr i) (.inl k) = b (some i) none)
    (hrest : ∀ i j, g (.inr i) (.inr j) = b (some i) (some j)) :
    directedPrimePhase p χ t ν g v =
      groupedResidueRow (fun k => p (.inl k)) (fun k => χ (.inl k)) κ
        (fun k => t (.inl k)) Y ε
        (positiveIntegerPivotKey (∏ k, p (.inl k))
          (groupedPivotProduct_pos (fun k => p (.inl k))) H v) *
      retainedGroupedPhase (fun i => p (.inr i)) (fun i => χ (.inr i))
        (fun i => t (.inr i)) (fun i => ν (.inr i)) b (∏ k, p (.inl k)) v := by
  have hcross (k : K) : (p (.inl k)).Coprime (H * Y) := by
    rw [← hHY]
    exact Nat.coprime_prod_right_iff.mpr fun i _ => hc (by intro he; cases he)
  have hHM : H.Coprime (∏ k, p (.inl k)) := by
    exact Nat.coprime_prod_right_iff.mpr fun k _ =>
      (hcross k).symm.of_dvd_left (Nat.dvd_mul_right H Y)
  have hD (k : K) : (tupleCofactor (fun k => p (.inl k)) k : ZMod (p (.inl k))) ≠ 0 := by
    have hcp : Pairwise (fun i j : K => (p (.inl i)).Coprime (p (.inl j))) := by
      intro i j hij
      exact hc (fun he => hij (Sum.inl.inj he))
    exact isUnit_iff_ne_zero.mp ((ZMod.isUnit_iff_coprime _ _).mpr
      (tupleCofactor_coprime _ hcp k))
  have hY (k : K) : (Y : ZMod (p (.inl k))) ≠ 0 := by
    exact isUnit_iff_ne_zero.mp ((ZMod.isUnit_iff_coprime _ _).mpr
      ((hcross k).symm.of_dvd_left (Nat.dvd_mul_left Y H)))
  rw [directedPrimePhase_remove_grouped_pivot p χ t ν g b ε v hself hrow hpivot hrest]
  apply congrArg (fun z : ℂ => z *
    retainedGroupedPhase (fun i => p (.inr i)) (fun i => χ (.inr i))
      (fun i => t (.inr i)) (fun i => ν (.inr i)) b (∏ k, p (.inl k)) v)
  unfold groupedResidueRow pivotTupleRow
  apply Finset.prod_congr rfl
  intro k _
  rw [hHY, hν]
  have he := grouped_outgoing_local (χ (.inl k)) (κ k) (t (.inl k))
    (tupleCofactor (fun k => p (.inl k)) k) H Y (∏ k, p (.inl k))
    (groupedPivotProduct_pos (fun k => p (.inl k))) v (ε k)
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ k)) hHM (hD k) (hY k) (hv k)
  simpa only [mul_assoc] using he

end Ostmann

end OAI

end
