import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.NormalizedFourierProfile
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseConductorCutoff
import Mathlib.Data.Int.Cast.Field
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WholePrimeGrid
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ArithmeticSplitData
import Mathlib.Data.List.GetD
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkSymmetrization
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AnchorMatchingCount
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SampleEqualityPatterns

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SupportedPolynomialCharacterSum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

noncomputable def historyWeightRootCuts {n t : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (H : Fin t → Polynomial ℝ) : Finset ℝ :=
  polynomialRootCuts (Sum.elim (fun i => (F i).polynomial.derivative) H)

theorem historyWeightRootCuts_factor {n t : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (H : Fin t → Polynomial ℝ) (i : Fin n) (x : ℝ)
    (hx : x ∈ (F i).polynomial.derivative.roots) : x ∈ historyWeightRootCuts F H := by
  apply Finset.mem_biUnion.mpr
  exact ⟨Sum.inl i, Finset.mem_univ _, by simpa only [Sum.elim_inl, Multiset.mem_toFinset] using hx⟩

theorem historyWeightRootCuts_support {n t : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (H : Fin t → Polynomial ℝ) (i : Fin t) (x : ℝ) (hx : x ∈ (H i).roots) :
    x ∈ historyWeightRootCuts F H := by
  apply Finset.mem_biUnion.mpr
  exact ⟨Sum.inr i, Finset.mem_univ _, by simpa only [Sum.elim_inr, Multiset.mem_toFinset] using hx⟩

theorem historyWeightRootCuts_card {n t : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (H : Fin t → Polynomial ℝ) :
    (historyWeightRootCuts F H).card ≤
      (∑ i, (F i).polynomial.derivative.natDegree) + ∑ i, (H i).natDegree := by
  simpa only [historyWeightRootCuts, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using
    polynomialRootCuts_card (Sum.elim (fun i => (F i).polynomial.derivative) H)

theorem supported_polynomial_character_progression {q r : ℕ} [NeZero q] [NeZero r]
    (hqr : q.Coprime r) (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (hχ : χ ≠ 1) (a M N : ℕ) (ha : 0 < a) (hM : M.Coprime (q * r))
    {n t : ℕ} (F : Fin n → ClippedPolynomialFactor) (H : Fin t → Polynomial ℝ)
    (keep : (Fin t → Bool) → Bool) :
    ‖∑ j ∈ Finset.range N,
      (if keep (polynomialSupportCode H ((a + M * j : ℕ) : ℝ)) = true then (1 : ℂ) else 0) *
      (Complex.ofReal (((a + M * j : ℕ) : ℝ)⁻¹) *
        smoothPolynomialWeight F ((a + M * j : ℕ) : ℝ)) *
      (χ ((a + M * j : ℕ) : ZMod q) * conj (ψ ((a + M * j : ℕ) : ZMod r)))‖ ≤
      (3 ^ ((∑ i, (F i).polynomial.derivative.natDegree) + ∑ i, (H i).natDegree) : ℕ) *
        (2 * (a : ℝ)⁻¹ * smoothPolynomialBudget F) * (q * r) := by
  let S := historyWeightRootCuts F H
  have hb := polynomial_weighted_character_progression hqr χ ψ hχ a M N ha hM F S
    (historyWeightRootCuts_factor F H) (polynomialRootCellFlag H S keep)
    (polynomialRootCellFlag_norm H S keep)
  simp_rw [polynomialRootCellFlag_value H S (historyWeightRootCuts_support F H) keep] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by
    have hV := smoothPolynomialBudget_nonneg F
    positivity)
  exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < (3 : ℕ)) (historyWeightRootCuts_card F H)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/IntegerHistoryReconstruction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

structure HistoryPivotStep (σ : Type*) where
  target : σ
  left : List σ
  right : List σ
  v : ℤ
  w : ℤ
  s : ℤ
  s_ne_zero : s ≠ 0

namespace HistoryPivotStep

variable {σ : Type*}

noncomputable def formula (step : HistoryPivotStep σ) : HistoryFormula σ :=
  .solve (.listProduct (step.left.map .prime)) (.listProduct (step.right.map .prime))
    step.v step.w step.s step.s_ne_zero

def numerator (step : HistoryPivotStep σ) (x : σ → ℤ) : ℤ :=
  step.v * (step.right.map x).prod - step.w * (step.left.map x).prod

def Valid (step : HistoryPivotStep σ) (x : σ → ℤ) : Prop := step.s ∣ step.numerator x

noncomputable def applyInteger (step : HistoryPivotStep σ) (x : σ → ℤ) : σ → ℤ :=
  Function.update x step.target (step.numerator x / step.s)

theorem formula_value (step : HistoryPivotStep σ) (x : σ → ℤ) :
    step.formula.value (fun i => (x i : ℚ)) = (step.numerator x : ℚ) / step.s := by
  have hp (l : List σ) : (l.map (fun i => (x i : ℚ))).prod = ((l.map x).prod : ℚ) := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  simp only [formula, HistoryFormula.value_solve, HistoryFormula.value_listProduct,
    List.map_map, Function.comp_def, HistoryFormula.value_prime, hp, numerator,
    Int.cast_sub, Int.cast_mul]

theorem formula_value_integer (step : HistoryPivotStep σ) (x : σ → ℤ) (hx : step.Valid x) :
    step.formula.value (fun i => (x i : ℚ)) = (step.numerator x / step.s : ℤ) := by
  rw [formula_value, Int.cast_div hx (Int.cast_ne_zero.mpr step.s_ne_zero)]

theorem applyInteger_cast (step : HistoryPivotStep σ) (x : σ → ℤ) (hx : step.Valid x) :
    (fun i => (step.applyInteger x i : ℚ)) =
      Function.update (fun i => (x i : ℚ)) step.target (step.formula.value (fun i => (x i : ℚ))) := by
  classical
  funext i
  by_cases hi : i = step.target
  · subst i
    simp only [applyInteger, Function.update_self, formula_value_integer step x hx]
  · simp only [applyInteger, Function.update_of_ne hi]

theorem formula_cost (step : HistoryPivotStep σ) :
    step.formula.cost = step.left.length + step.right.length + 4 := by
  have hc (l : List σ) : (l.map (fun _ => (1 : ℕ))).sum = l.length := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  simp only [formula, HistoryFormula.cost, HistoryFormula.cost_listProduct, List.map_map,
    Function.comp_def, hc]
  omega

end HistoryPivotStep

noncomputable def reconstructIntegers {σ : Type*} : List (HistoryPivotStep σ) → (σ → ℤ) → σ → ℤ
  | [], x => x
  | step :: rest, x => reconstructIntegers rest (step.applyInteger x)

def ValidIntegerReconstruction {σ : Type*} : List (HistoryPivotStep σ) → (σ → ℤ) → Prop
  | [], _ => True
  | step :: rest, x => step.Valid x ∧ ValidIntegerReconstruction rest (step.applyInteger x)

noncomputable def integerReconstructionFormulas {σ : Type*} (steps : List (HistoryPivotStep σ)) :
    σ → HistoryFormula σ :=
  HistoryFormula.reconstructedFormulas (steps.map fun step => (step.target, step.formula))

theorem replay_integer_history {σ : Type*} (steps : List (HistoryPivotStep σ))
    (x : σ → ℤ) (hx : ValidIntegerReconstruction steps x) (i : σ) :
    HistoryFormula.replayValues (steps.map fun step => (step.target, step.formula))
      (fun j => (x j : ℚ)) i = (reconstructIntegers steps x i : ℚ) := by
  induction steps generalizing x with
  | nil => rfl
  | cons step rest ih =>
    rw [List.map_cons, HistoryFormula.replayValues, ← step.applyInteger_cast x hx.1]
    exact ih (step.applyInteger x) hx.2

theorem integerReconstructionFormulas_value {σ : Type*} (steps : List (HistoryPivotStep σ))
    (x : σ → ℤ) (hx : ValidIntegerReconstruction steps x) (i : σ) :
    (integerReconstructionFormulas steps i).value (fun j => (x j : ℚ)) =
      (reconstructIntegers steps x i : ℚ) := by
  rw [integerReconstructionFormulas, HistoryFormula.reconstructedFormulas_value]
  exact replay_integer_history steps x hx i

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticSplitTreeSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

structure NodeFrequencies where
  root : ℤ
  left : ℤ
  right : ℤ

def NodeFrequencies.reducedModulus (f : NodeFrequencies) : ℕ :=
  reducedFrequency (f.left.natAbs.gcd f.right.natAbs) f.root.natAbs

def ArithmeticSplitData.hasFrequencies {Q : ℕ} (d : ArithmeticSplitData Q)
    (f : NodeFrequencies) : Prop :=
  d.frequency = f.root ∧ d.leftFrequency = f.left ∧ d.rightFrequency = f.right

theorem ArithmeticSplitData.reducedModulus_eq {Q : ℕ} (d : ArithmeticSplitData Q)
    (f : NodeFrequencies) (h : d.hasFrequencies f) : d.reducedModulus = f.reducedModulus := by
  simp only [ArithmeticSplitData.reducedModulus, NodeFrequencies.reducedModulus, h.1, h.2.1, h.2.2]

noncomputable def pairFrequencySupportBound (D : ℝ) (f : NodeFrequencies × NodeFrequencies) : ℝ :=
  2 * D ^ 2 / f.1.reducedModulus.lcm f.2.reducedModulus

theorem pairFrequencySupportBound_nonneg (D : ℝ) (f : NodeFrequencies × NodeFrequencies) :
    0 ≤ pairFrequencySupportBound D f := by unfold pairFrequencySupportBound; positivity


theorem arithmetic_support_fixed_frequencies {Q : ℕ} [NeZero Q]
    (data : List (ZMod Q)ˣ → Option (ArithmeticSplitData Q × ArithmeticSplitData Q))
    (frequencies : ℕ → NodeFrequencies × NodeFrequencies) (D : ℝ) (_hD : 0 ≤ D)
    (hmatch : ∀ past d e, data past = some (d, e) →
      d.hasFrequencies (frequencies past.length).1 ∧
        e.hasFrequencies (frequencies past.length).2)
    (hdiv : ∀ j, (((frequencies j).1.reducedModulus.lcm
      (frequencies j).2.reducedModulus).divisors.card : ℝ) ≤ D)
    (n : ℕ) :
    (Fintype.card (ZMod Q)ˣ : ℝ)⁻¹ ^ n *
        (∑ x : SplitSamples (ZMod Q)ˣ n,
          sequentialSupport (fun past y => arithmeticPairSplitTest (data past) y) [] n x) ≤
      ∏ j ∈ Finset.range n, pairFrequencySupportBound D (frequencies j) := by
  apply arithmetic_sequential_support_le data _ (fun _ => pairFrequencySupportBound_nonneg _ _) _ n
  intro past d e hd
  obtain ⟨hdmatch, hematch⟩ := hmatch past d e hd
  rw [d.reducedModulus_eq _ hdmatch, e.reducedModulus_eq _ hematch]
  unfold pairFrequencySupportBound
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv past.length) 2) (by norm_num)


theorem arithmetic_leaf_support_fixed_frequencies {Q : ℕ} [NeZero Q]
    (data : List (ZMod Q)ˣ → Option (ArithmeticSplitData Q × ArithmeticSplitData Q))
    (frequencies : ℕ → NodeFrequencies × NodeFrequencies) (D : ℝ) (hD : 0 ≤ D)
    (hmatch : ∀ past d e, data past = some (d, e) →
      d.hasFrequencies (frequencies past.length).1 ∧
        e.hasFrequencies (frequencies past.length).2)
    (hdiv : ∀ j, (((frequencies j).1.reducedModulus.lcm
      (frequencies j).2.reducedModulus).divisors.card : ℝ) ≤ D)
    (n : ℕ) (P : (ZMod Q)ˣ) :
    (Fintype.card (TreeLeafFiber (ZMod Q)ˣ n P) : ℝ)⁻¹ *
        (∑ x : TreeLeafFiber (ZMod Q)ˣ n P,
          sequentialSupport (fun past y => arithmeticPairSplitTest (data past) y) []
            (2 ^ n - 1) (treeLeafSplitEquiv n P x)) ≤
      ∏ j ∈ Finset.range (2 ^ n - 1), pairFrequencySupportBound D (frequencies j) := by
  rw [treeLeafSplit_average]
  exact arithmetic_support_fixed_frequencies data frequencies D hD hmatch hdiv (2 ^ n - 1)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrequencyTreeNodes.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

def pairedNodeFrequencies (S : Finset ℤ) (root left right : S × S) :
    NodeFrequencies × NodeFrequencies :=
  (⟨root.1, left.1, right.1⟩, ⟨root.2, left.2, right.2⟩)

theorem pairedNodeFrequencies_bound (S : Finset ℤ) (D : ℝ) (root left right : S × S) :
    pairFrequencySupportBound D (pairedNodeFrequencies S root left right) =
      pairedFrequencyKernel S D root left right := by
  simp only [pairFrequencySupportBound, pairedNodeFrequencies, NodeFrequencies.reducedModulus,
    pairedFrequencyKernel, div_eq_mul_inv]

def frequencySplitList (S : Finset ℤ) : (n : ℕ) →
    FrequencyTree (S × S) n → List (NodeFrequencies × NodeFrequencies)
  | 0, _ => []
  | n + 1, x => pairedNodeFrequencies S x.1 (frequencyRoot n x.2.1) (frequencyRoot n x.2.2) ::
      (frequencySplitList S n x.2.1 ++ frequencySplitList S n x.2.2)

theorem frequencySplitList_length (S : Finset ℤ) (n : ℕ) (x : FrequencyTree (S × S) n) :
    (frequencySplitList S n x).length = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [frequencySplitList, List.length_cons, List.length_append, ih]
    have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ]
    omega

noncomputable def frequencyLeafWeight {A : Type} (W : A → ℝ) :
    (n : ℕ) → FrequencyTree A n → ℝ
  | 0, x => W x
  | n + 1, x => frequencyLeafWeight W n x.2.1 * frequencyLeafWeight W n x.2.2

theorem frequencyLeafWeight_nonneg {A : Type} (W : A → ℝ) (hW : ∀ a, 0 ≤ W a)
    (n : ℕ) (x : FrequencyTree A n) : 0 ≤ frequencyLeafWeight W n x := by
  induction n with
  | zero => exact hW x
  | succ n ih => exact mul_nonneg (ih _) (ih _)

theorem frequencyTreeWeight_eq_splitList (S : Finset ℤ) (D : ℝ) (W : S × S → ℝ)
    (n : ℕ) (x : FrequencyTree (S × S) n) :
    frequencyTreeWeight (pairedFrequencyKernel S D) W n x =
      ((frequencySplitList S n x).map (pairFrequencySupportBound D)).prod *
        frequencyLeafWeight W n x := by
  induction n with
  | zero => simp [frequencyTreeWeight, frequencySplitList, frequencyLeafWeight]
  | succ n ih =>
    simp only [frequencyTreeWeight, frequencySplitList, frequencyLeafWeight,
      List.map_cons, List.map_append, List.prod_cons, List.prod_append,
      pairedNodeFrequencies_bound, ih]
    ring

theorem prod_range_list_getD {A : Type} (l : List A) (d : A) (f : A → ℝ) :
    (∏ j ∈ Finset.range l.length, f (l.getD j d)) = (l.map f).prod := by
  rw [← Fin.prod_univ_eq_prod_range]
  calc
    _ = ∏ i : Fin l.length, f l[i.val] := by
      apply Finset.prod_congr rfl
      intro i _
      rw [List.getD_eq_getElem l d i.isLt]
    _ = _ := Fin.prod_univ_fun_getElem l f

def emptyNodeFrequencies : NodeFrequencies := ⟨0, 0, 0⟩

def treeNodeFrequencies (S : Finset ℤ) (n : ℕ) (x : FrequencyTree (S × S) n)
    (j : ℕ) : NodeFrequencies × NodeFrequencies :=
  (frequencySplitList S n x).getD j (emptyNodeFrequencies, emptyNodeFrequencies)

theorem pairedNodeFrequencies_moduli_bounds (S : Finset ℤ) (N : ℕ)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N) (root left right : S × S) :
    (pairedNodeFrequencies S root left right).1.reducedModulus ∈ Finset.Icc 1 N ∧
      (pairedNodeFrequencies S root left right).2.reducedModulus ∈ Finset.Icc 1 N := by
  constructor
  · apply reducedFrequency_mem
    exact Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr (hS _ root.1.property).1,
      (hS _ root.1.property).2⟩
  · apply reducedFrequency_mem
    exact Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr (hS _ root.2.property).1,
      (hS _ root.2.property).2⟩

theorem frequencySplitList_moduli_bounds (S : Finset ℤ) (N : ℕ)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N) (n : ℕ) (x : FrequencyTree (S × S) n)
    (f : NodeFrequencies × NodeFrequencies) (hf : f ∈ frequencySplitList S n x) :
    f.1.reducedModulus ∈ Finset.Icc 1 N ∧ f.2.reducedModulus ∈ Finset.Icc 1 N := by
  induction n with
  | zero => simp [frequencySplitList] at hf
  | succ n ih =>
    simp only [frequencySplitList, List.mem_cons, List.mem_append] at hf
    rcases hf with rfl | hf | hf
    · exact pairedNodeFrequencies_moduli_bounds S N hS _ _ _
    · exact ih _ hf
    · exact ih _ hf

theorem treeNodeFrequencies_divisor_bound (S : Finset ℤ) (N : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N)
    (hdiv : ∀ q : ℕ, q ≠ 0 → q ≤ N ^ 2 → (q.divisors.card : ℝ) ≤ D)
    (n : ℕ) (x : FrequencyTree (S × S) n) (j : ℕ) :
    (((treeNodeFrequencies S n x j).1.reducedModulus.lcm
      (treeNodeFrequencies S n x j).2.reducedModulus).divisors.card : ℝ) ≤ D := by
  by_cases hj : j < (frequencySplitList S n x).length
  · have hmem : treeNodeFrequencies S n x j ∈ frequencySplitList S n x := by
      rw [treeNodeFrequencies, List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
    obtain ⟨ha, hb⟩ := frequencySplitList_moduli_bounds S N hS n x _ hmem
    apply hdiv
    · exact Nat.lcm_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp ha).1)
        (Nat.ne_of_gt (Finset.mem_Icc.mp hb).1)
    · exact (Nat.lcm_le_mul (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1).trans (by
        rw [pow_two]
        exact Nat.mul_le_mul (Finset.mem_Icc.mp ha).2 (Finset.mem_Icc.mp hb).2)
  · rw [treeNodeFrequencies, List.getD_eq_default _ _ (by omega)]
    simpa [emptyNodeFrequencies, NodeFrequencies.reducedModulus, reducedFrequency] using hD

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticHistorySupportSum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem gcd_frequency_divisor_bound (S : Finset ℤ) (N : ℕ) (D : ℝ)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N)
    (hdiv : ∀ q : ℕ, q ≠ 0 → q ≤ N ^ 2 → (q.divisors.card : ℝ) ≤ D)
    (v : ℤ) (hv : v ∈ S) (w : ℤ) (_hw : w ∈ S) :
    ((v.natAbs.gcd w.natAbs).divisors.card : ℝ) ≤ D := by
  have hv0 : 0 < v.natAbs := Int.natAbs_pos.mpr (hS v hv).1
  have hN : 0 < N := hv0.trans_le (hS v hv).2
  apply hdiv
  · exact Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ hv0)
  · calc
      _ ≤ v.natAbs := Nat.gcd_le_left _ hv0
      _ ≤ N := (hS v hv).2
      _ ≤ N ^ 2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right N hN


theorem arithmetic_history_support_sum_le {Q : ℕ} [NeZero Q]
    (S : Finset ℤ) (N V n : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N)
    (hdiv : ∀ q : ℕ, q ≠ 0 → q ≤ N ^ 2 → (q.divisors.card : ℝ) ≤ D)
    (P : FrequencyTree (S × S) n → (ZMod Q)ˣ)
    (data : FrequencyTree (S × S) n → List (ZMod Q)ˣ →
      Option (ArithmeticSplitData Q × ArithmeticSplitData Q))
    (hmatch : ∀ t past d e, data t past = some (d, e) →
      d.hasFrequencies (treeNodeFrequencies S n t past.length).1 ∧
        e.hasFrequencies (treeNodeFrequencies S n t past.length).2) :
    (∑ t : FrequencyTree (S × S) n,
      frequencyLeafWeight (pairedFrequencyLeaf S V) n t *
        ((Fintype.card (TreeLeafFiber (ZMod Q)ˣ n (P t)) : ℝ)⁻¹ *
          ∑ x : TreeLeafFiber (ZMod Q)ˣ n (P t),
            sequentialSupport (fun past y => arithmeticPairSplitTest (data t past) y) []
              (2 ^ n - 1) (treeLeafSplitEquiv n (P t) x))) ≤
      (8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (2 ^ n - 1) * (2 * (V : ℝ)) ^ (2 * 2 ^ n) := by
  apply le_trans _ (arithmetic_frequency_tree_sum_le S N V D hD hS
    (gcd_frequency_divisor_bound S N D hS hdiv) n)
  apply Finset.sum_le_sum
  intro t _
  have hlocal := arithmetic_leaf_support_fixed_frequencies (data t) (treeNodeFrequencies S n t)
    D hD (hmatch t) (treeNodeFrequencies_divisor_bound S N D hD hS hdiv n t) n (P t)
  have hprod : (∏ j ∈ Finset.range (2 ^ n - 1),
      pairFrequencySupportBound D (treeNodeFrequencies S n t j)) =
      ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod := by
    rw [← frequencySplitList_length S n t]
    exact prod_range_list_getD _ _ _
  rw [hprod] at hlocal
  calc
    _ ≤ frequencyLeafWeight (pairedFrequencyLeaf S V) n t *
        ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod :=
      mul_le_mul_of_nonneg_left hlocal (frequencyLeafWeight_nonneg _
        (fun _ => by unfold pairedFrequencyLeaf; split_ifs <;> norm_num) n t)
    _ = _ := by rw [frequencyTreeWeight_eq_splitList]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SingleFrequencyTree.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def singleFrequencyKernel (S : Finset ℤ) (D : ℝ)
    (root left right : S) : ℝ :=
  2 * D ^ 2 / reducedFrequency ((left : ℤ).natAbs.gcd (right : ℤ).natAbs) (root : ℤ).natAbs

noncomputable def singleFrequencyLeaf (S : Finset ℤ) (V : ℕ) (x : S) : ℝ :=
  if (x : ℤ).natAbs ≤ V then 1 else 0

theorem signed_reducedFrequency_sum_le (S : Finset ℤ) (N g : ℕ)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N) (hg : g ≠ 0) :
    (∑ s ∈ S, ((reducedFrequency g s.natAbs : ℕ) : ℝ)⁻¹) ≤
      2 * (g.divisors.card : ℝ) * (1 + Real.log N) := by
  have hh : (∑ a ∈ Finset.Icc 1 N, (a : ℝ)⁻¹) ≤ 1 + Real.log N := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log N
  calc
    _ ≤ 2 * ∑ a ∈ Finset.Icc 1 N, ((reducedFrequency g a : ℕ) : ℝ)⁻¹ :=
      sum_signed_magnitudes_le S N hS _ (fun _ _ => by positivity)
    _ ≤ 2 * ((g.divisors.card : ℝ) * ∑ a ∈ Finset.Icc 1 N, (a : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (sum_reducedFrequency_le N g hg
        (fun a => (a : ℝ)⁻¹) (fun _ _ => by positivity)) (by norm_num)
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left hh (show 0 ≤ (g.divisors.card : ℝ) by positivity)
      nlinarith

theorem singleFrequencyKernel_sum_le (S : Finset ℤ) (N : ℕ) (D : ℝ)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N)
    (hdiv : ∀ v ∈ S, ∀ w ∈ S, ((v.natAbs.gcd w.natAbs).divisors.card : ℝ) ≤ D)
    (left right : S) :
    (∑ root : S, singleFrequencyKernel S D root left right) ≤
      4 * D ^ 3 * (1 + Real.log N) := by
  let g := (left : ℤ).natAbs.gcd (right : ℤ).natAbs
  have hg : g ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _
    (Int.natAbs_pos.mpr (hS _ left.property).1))
  have hb := signed_reducedFrequency_sum_le S N g hS hg
  have hd : (g.divisors.card : ℝ) ≤ D := hdiv _ left.property _ right.property
  calc
    _ = 2 * D ^ 2 * (∑ s ∈ S, ((reducedFrequency g s.natAbs : ℕ) : ℝ)⁻¹) := by
      unfold singleFrequencyKernel
      simp only [div_eq_mul_inv, ← Finset.mul_sum]
      rw [Finset.sum_coe_sort S (fun s : ℤ => ((reducedFrequency g s.natAbs : ℕ) : ℝ)⁻¹)]
    _ ≤ 2 * D ^ 2 * (2 * (g.divisors.card : ℝ) * (1 + Real.log N)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ 2 * D ^ 2 * (2 * D * (1 + Real.log N)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num))
        (by have := Real.log_natCast_nonneg N; positivity)
    _ = _ := by ring

theorem singleFrequencyLeaf_sum_le (S : Finset ℤ) (V : ℕ)
    (hS : ∀ s ∈ S, s ≠ 0) :
    (∑ x : S, singleFrequencyLeaf S V x) ≤ 2 * V := by
  let T := S.filter fun s => s.natAbs ≤ V
  have hT : ∀ s ∈ T, s ≠ 0 ∧ s.natAbs ≤ V := by
    intro s hs
    exact ⟨hS s (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩
  have hb := sum_signed_magnitudes_le T V hT (fun _ => (1 : ℝ)) (by intros; norm_num)
  unfold singleFrequencyLeaf
  rw [Finset.sum_coe_sort S (fun s : ℤ => if s.natAbs ≤ V then (1 : ℝ) else 0)]
  simpa [← Finset.sum_filter, T] using hb

theorem single_frequency_tree_sum_le (S : Finset ℤ) (N V n : ℕ) (D : ℝ)
    (hD : 0 ≤ D) (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N)
    (hdiv : ∀ v ∈ S, ∀ w ∈ S, ((v.natAbs.gcd w.natAbs).divisors.card : ℝ) ≤ D) :
    (∑ x : FrequencyTree S n,
      frequencyTreeWeight (singleFrequencyKernel S D) (singleFrequencyLeaf S V) n x) ≤
      (4 * D ^ 3 * (1 + Real.log N)) ^ (2 ^ n - 1) * (2 * (V : ℝ)) ^ (2 ^ n) := by
  have hC : 0 ≤ 4 * D ^ 3 * (1 + Real.log N) := by
    have := Real.log_natCast_nonneg N
    positivity
  apply (frequencyTree_sum_le (singleFrequencyKernel S D) (singleFrequencyLeaf S V)
    _ (by intros; unfold singleFrequencyKernel; positivity)
    (by intros; unfold singleFrequencyLeaf; split_ifs <;> norm_num) hC
    (singleFrequencyKernel_sum_le S N D hS hdiv) n).trans
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => by
      unfold singleFrequencyLeaf; split_ifs <;> norm_num)
      (singleFrequencyLeaf_sum_le S V (fun s hs => (hS s hs).1)) _) (pow_nonneg hC _)

def singleFrequencySplitList (S : Finset ℤ) : (n : ℕ) →
    FrequencyTree S n → List NodeFrequencies
  | 0, _ => []
  | n + 1, x => ⟨x.1, (frequencyRoot n x.2.1 : S), (frequencyRoot n x.2.2 : S)⟩ ::
      (singleFrequencySplitList S n x.2.1 ++ singleFrequencySplitList S n x.2.2)

theorem singleFrequencySplitList_length (S : Finset ℤ) (n : ℕ) (x : FrequencyTree S n) :
    (singleFrequencySplitList S n x).length = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [singleFrequencySplitList, List.length_cons, List.length_append, ih]
    have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ]
    omega

noncomputable def singleFrequencySupportBound (D : ℝ) (f : NodeFrequencies) : ℝ :=
  2 * D ^ 2 / f.reducedModulus

theorem singleFrequencyTreeWeight_eq (S : Finset ℤ) (D : ℝ) (W : S → ℝ)
    (n : ℕ) (x : FrequencyTree S n) :
    frequencyTreeWeight (singleFrequencyKernel S D) W n x =
      ((singleFrequencySplitList S n x).map (singleFrequencySupportBound D)).prod *
        frequencyLeafWeight W n x := by
  induction n with
  | zero => simp [frequencyTreeWeight, singleFrequencySplitList, frequencyLeafWeight]
  | succ n ih =>
    simp only [frequencyTreeWeight, singleFrequencySplitList, frequencyLeafWeight,
      List.map_cons, List.map_append, List.prod_cons, List.prod_append, ih,
      singleFrequencySupportBound, singleFrequencyKernel, NodeFrequencies.reducedModulus]
    ring

def singleTreeNodeFrequencies (S : Finset ℤ) (n : ℕ) (x : FrequencyTree S n)
    (j : ℕ) : NodeFrequencies :=
  (singleFrequencySplitList S n x).getD j emptyNodeFrequencies

theorem singleFrequencySplitList_modulus_mem (S : Finset ℤ) (N : ℕ)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N) (n : ℕ) (x : FrequencyTree S n)
    (f : NodeFrequencies) (hf : f ∈ singleFrequencySplitList S n x) :
    f.reducedModulus ∈ Finset.Icc 1 N := by
  induction n with
  | zero => simp [singleFrequencySplitList] at hf
  | succ n ih =>
    simp only [singleFrequencySplitList, List.mem_cons, List.mem_append] at hf
    rcases hf with rfl | hf | hf
    · exact reducedFrequency_mem (Finset.mem_Icc.mpr
        ⟨Int.natAbs_pos.mpr (hS _ x.1.property).1, (hS _ x.1.property).2⟩)
    · exact ih _ hf
    · exact ih _ hf

theorem singleTreeNodeFrequencies_divisor_bound (S : Finset ℤ) (N : ℕ) (D : ℝ)
    (hD : 0 ≤ D) (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N)
    (hdiv : ∀ q : ℕ, q ≠ 0 → q ≤ N ^ 2 → (q.divisors.card : ℝ) ≤ D)
    (n : ℕ) (x : FrequencyTree S n) (j : ℕ) :
    (((singleTreeNodeFrequencies S n x j).reducedModulus).divisors.card : ℝ) ≤ D := by
  by_cases hj : j < (singleFrequencySplitList S n x).length
  · have hmem : singleTreeNodeFrequencies S n x j ∈ singleFrequencySplitList S n x := by
      rw [singleTreeNodeFrequencies, List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp (singleFrequencySplitList_modulus_mem S N hS n x _ hmem)
    apply hdiv _ (Nat.ne_of_gt hpos)
    exact hle.trans (by nlinarith)
  · rw [singleTreeNodeFrequencies, List.getD_eq_default _ _ (by omega)]
    simpa [emptyNodeFrequencies, NodeFrequencies.reducedModulus, reducedFrequency] using hD

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SingleHistorySupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

def diagonalSplitData {Q : ℕ} (d : Option (ArithmeticSplitData Q)) :
    Option (ArithmeticSplitData Q × ArithmeticSplitData Q) := d.map fun e => (e, e)

def singleArithmeticSplitTest {Q : ℕ} (d : Option (ArithmeticSplitData Q))
    (x : (ZMod Q)ˣ) : Prop := match d with
  | none => False
  | some e => e.test x

theorem diagonalSplitData_test {Q : ℕ} (d : Option (ArithmeticSplitData Q))
    (x : (ZMod Q)ˣ) :
    arithmeticPairSplitTest (diagonalSplitData d) x ↔ singleArithmeticSplitTest d x := by
  cases d <;> simp [diagonalSplitData, arithmeticPairSplitTest, singleArithmeticSplitTest]

noncomputable def singleArithmeticLeafSupport {Q : ℕ} [NeZero Q]
    (n : ℕ) (data : (ZMod Q)ˣ → List (ZMod Q)ˣ → Option (ArithmeticSplitData Q))
    (x : TreeLeafTuple (ZMod Q)ˣ n) : ℝ :=
  sequentialSupport (fun past y => singleArithmeticSplitTest (data (treeLeafProduct n x) past) y)
    [] (2 ^ n - 1) (treeLeafSplitEquiv n (treeLeafProduct n x) ⟨x, rfl⟩)

theorem singleArithmeticLeafSupport_nonneg {Q : ℕ} [NeZero Q]
    (n : ℕ) (data : (ZMod Q)ˣ → List (ZMod Q)ˣ → Option (ArithmeticSplitData Q))
    (x : TreeLeafTuple (ZMod Q)ˣ n) : 0 ≤ singleArithmeticLeafSupport n data x :=
  sequentialSupport_nonneg _ _ _ _


theorem single_arithmetic_leaf_support_le {Q : ℕ} [NeZero Q]
    (data : List (ZMod Q)ˣ → Option (ArithmeticSplitData Q))
    (frequencies : ℕ → NodeFrequencies) (D : ℝ) (hD : 0 ≤ D)
    (hmatch : ∀ past d, data past = some d → d.hasFrequencies (frequencies past.length))
    (hdiv : ∀ j, ((frequencies j).reducedModulus.divisors.card : ℝ) ≤ D)
    (n : ℕ) (P : (ZMod Q)ˣ) :
    (Fintype.card (TreeLeafFiber (ZMod Q)ˣ n P) : ℝ)⁻¹ *
      (∑ x : TreeLeafFiber (ZMod Q)ˣ n P,
        sequentialSupport (fun past y => singleArithmeticSplitTest (data past) y) []
          (2 ^ n - 1) (treeLeafSplitEquiv n P x)) ≤
      ∏ j ∈ Finset.range (2 ^ n - 1), singleFrequencySupportBound D (frequencies j) := by
  have hm : ∀ past d e, diagonalSplitData (data past) = some (d, e) →
      d.hasFrequencies (frequencies past.length) ∧
      e.hasFrequencies (frequencies past.length) := by
    intro past d e he
    cases hd : data past with
    | none => simp [diagonalSplitData, hd] at he
    | some f =>
      have heq : (f, f) = (d, e) := by simpa [diagonalSplitData, hd] using he
      have hf := hmatch past f hd
      cases heq
      exact ⟨hf, hf⟩
  have hb := arithmetic_leaf_support_fixed_frequencies
    (fun past => diagonalSplitData (data past)) (fun j => (frequencies j, frequencies j)) D hD hm
    (fun j => by simpa only [Nat.lcm_self] using hdiv j) n P
  simpa only [diagonalSplitData_test, pairFrequencySupportBound, Nat.lcm_self,
    singleFrequencySupportBound] using hb


theorem single_arithmetic_leaf_average_le {Q : ℕ} [NeZero Q]
    (S : Finset ℤ) (N n : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N)
    (hdiv : ∀ q : ℕ, q ≠ 0 → q ≤ N ^ 2 → (q.divisors.card : ℝ) ≤ D)
    (t : FrequencyTree S n)
    (data : (ZMod Q)ˣ → List (ZMod Q)ˣ → Option (ArithmeticSplitData Q))
    (hmatch : ∀ P past d, data P past = some d →
      d.hasFrequencies (singleTreeNodeFrequencies S n t past.length)) :
    (Fintype.card (TreeLeafTuple (ZMod Q)ˣ n) : ℝ)⁻¹ *
      (∑ x : TreeLeafTuple (ZMod Q)ˣ n, singleArithmeticLeafSupport n data x) ≤
      ((singleFrequencySplitList S n t).map (singleFrequencySupportBound D)).prod := by
  have hprod : (∏ j ∈ Finset.range (2 ^ n - 1),
      singleFrequencySupportBound D (singleTreeNodeFrequencies S n t j)) =
      ((singleFrequencySplitList S n t).map (singleFrequencySupportBound D)).prod := by
    rw [← singleFrequencySplitList_length S n t]
    exact prod_range_list_getD _ _ _
  unfold singleArithmeticLeafSupport
  rw [treeLeaf_average_by_product (G := (ZMod Q)ˣ) n
    (fun P x => sequentialSupport (fun past y => singleArithmeticSplitTest (data P past) y)
      [] (2 ^ n - 1) (treeLeafSplitEquiv n P x))]
  calc
    _ ≤ (Fintype.card (ZMod Q)ˣ : ℝ)⁻¹ * ∑ _P : (ZMod Q)ˣ,
        ((singleFrequencySplitList S n t).map (singleFrequencySupportBound D)).prod := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun P _ =>
        (single_arithmetic_leaf_support_le (data P) (singleTreeNodeFrequencies S n t) D hD
          (hmatch P) (singleTreeNodeFrequencies_divisor_bound S N D hD hS hdiv n t) n P).trans_eq hprod
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

noncomputable def singleArithmeticSupportSum {Q : ℕ} [NeZero Q]
    (S : Finset ℤ) (V n : ℕ)
    (data : FrequencyTree S n → (ZMod Q)ˣ → List (ZMod Q)ˣ → Option (ArithmeticSplitData Q)) : ℝ :=
  ∑ t : FrequencyTree S n, frequencyLeafWeight (singleFrequencyLeaf S V) n t *
    ((Fintype.card (TreeLeafTuple (ZMod Q)ˣ n) : ℝ)⁻¹ *
      ∑ x : TreeLeafTuple (ZMod Q)ˣ n, singleArithmeticLeafSupport n (data t) x)


theorem single_arithmetic_support_sum_le {Q : ℕ} [NeZero Q]
    (S : Finset ℤ) (N V n : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N)
    (hdiv : ∀ q : ℕ, q ≠ 0 → q ≤ N ^ 2 → (q.divisors.card : ℝ) ≤ D)
    (data : FrequencyTree S n → (ZMod Q)ˣ → List (ZMod Q)ˣ → Option (ArithmeticSplitData Q))
    (hmatch : ∀ t P past d, data t P past = some d →
      d.hasFrequencies (singleTreeNodeFrequencies S n t past.length)) :
    singleArithmeticSupportSum S V n data ≤
      (4 * D ^ 3 * (1 + Real.log N)) ^ (2 ^ n - 1) * (2 * (V : ℝ)) ^ (2 ^ n) := by
  have hlocal (t : FrequencyTree S n) (P : (ZMod Q)ˣ) :=
    single_arithmetic_leaf_support_le (data t P) (singleTreeNodeFrequencies S n t) D hD
      (hmatch t P) (singleTreeNodeFrequencies_divisor_bound S N D hD hS hdiv n t) n P
  have hprod (t : FrequencyTree S n) :
      (∏ j ∈ Finset.range (2 ^ n - 1),
        singleFrequencySupportBound D (singleTreeNodeFrequencies S n t j)) =
      ((singleFrequencySplitList S n t).map (singleFrequencySupportBound D)).prod := by
    rw [← singleFrequencySplitList_length S n t]
    exact prod_range_list_getD _ _ _
  apply le_trans _ (single_frequency_tree_sum_le S N V n D hD hS
    (gcd_frequency_divisor_bound S N D hS hdiv))
  unfold singleArithmeticSupportSum
  apply Finset.sum_le_sum
  intro t _
  rw [singleFrequencyTreeWeight_eq]
  apply le_trans _ (le_of_eq (mul_comm _ _))
  apply mul_le_mul_of_nonneg_left _ (frequencyLeafWeight_nonneg _
    (fun _ => by unfold singleFrequencyLeaf; split_ifs <;> norm_num) n t)
  unfold singleArithmeticLeafSupport
  rw [treeLeaf_average_by_product (G := (ZMod Q)ˣ) n
    (fun P x => sequentialSupport (fun past y => singleArithmeticSplitTest (data t P past) y)
      [] (2 ^ n - 1) (treeLeafSplitEquiv n P x))]
  calc
    _ ≤ (Fintype.card (ZMod Q)ˣ : ℝ)⁻¹ * ∑ _P : (ZMod Q)ˣ,
        ((singleFrequencySplitList S n t).map (singleFrequencySupportBound D)).prod := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun P _ => (hlocal t P).trans_eq (hprod t)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SplitPrefixProducts.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


def pendingSplitBranch {G : Type*} (n : ℕ) (P : G) (rest : List (ℕ × G)) : List (ℕ × G) :=
  match n with
  | 0 => rest
  | n + 1 => (n + 1, P) :: rest

def splitFrontierStep {G : Type*} [Div G] (frontier : List (ℕ × G)) (x : G) : List (ℕ × G) :=
  match frontier with
  | [] => []
  | (0, _) :: rest => rest
  | (n + 1, P) :: rest => pendingSplitBranch n x (pendingSplitBranch n (P / x) rest)

def currentSplitParent {G : Type*} [One G] (frontier : List (ℕ × G)) : G :=
  match frontier with
  | [] => 1
  | (_, P) :: _ => P

def splitPrefixParent {G : Type*} [Div G] [One G] (n : ℕ) (P : G) (past : List G) : G :=
  currentSplitParent (past.foldr (fun x frontier => splitFrontierStep frontier x)
    (pendingSplitBranch n P []))

def actualSplitValues {G : Type*} [CommMonoid G] : (n : ℕ) → TreeLeafTuple G n → List G
  | 0, _ => []
  | n + 1, x => treeLeafProduct n x.1 :: (actualSplitValues n x.1 ++ actualSplitValues n x.2)

def actualParentSplits {G : Type*} [CommMonoid G] : (n : ℕ) → TreeLeafTuple G n → List (G × G)
  | 0, _ => []
  | n + 1, x => (treeLeafProduct (n + 1) x, treeLeafProduct n x.1) ::
      (actualParentSplits n x.1 ++ actualParentSplits n x.2)

def splitFrontierTrace {G : Type*} [Div G] [One G] (frontier : List (ℕ × G)) : List G → List (G × G)
  | [] => []
  | x :: xs => (currentSplitParent frontier, x) ::
      splitFrontierTrace (splitFrontierStep frontier x) xs

theorem splitFrontierTrace_append {G : Type*} [Div G] [One G]
    (frontier : List (ℕ × G)) (xs ys : List G) :
    splitFrontierTrace frontier (xs ++ ys) = splitFrontierTrace frontier xs ++
      splitFrontierTrace (xs.foldl splitFrontierStep frontier) ys := by
  induction xs generalizing frontier with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, splitFrontierTrace, List.foldl_cons, ih]

theorem splitFrontier_after_actual {G : Type*} [CommGroup G]
    (n : ℕ) (x : TreeLeafTuple G n) (rest : List (ℕ × G)) :
    (actualSplitValues n x).foldl splitFrontierStep
      (pendingSplitBranch n (treeLeafProduct n x) rest) = rest := by
  induction n generalizing rest with
  | zero => rfl
  | succ n ih =>
    change (actualSplitValues n x.1 ++ actualSplitValues n x.2).foldl splitFrontierStep
      (pendingSplitBranch n (treeLeafProduct n x.1)
        (pendingSplitBranch n ((treeLeafProduct n x.1 * treeLeafProduct n x.2) /
          treeLeafProduct n x.1) rest)) = rest
    rw [mul_div_cancel_left, List.foldl_append, ih, ih]

theorem splitFrontierTrace_actual {G : Type*} [CommGroup G]
    (n : ℕ) (x : TreeLeafTuple G n) (rest : List (ℕ × G)) :
    splitFrontierTrace (pendingSplitBranch n (treeLeafProduct n x) rest)
      (actualSplitValues n x) = actualParentSplits n x := by
  induction n generalizing rest with
  | zero => rfl
  | succ n ih =>
    change (treeLeafProduct n x.1 * treeLeafProduct n x.2, treeLeafProduct n x.1) ::
      splitFrontierTrace (pendingSplitBranch n (treeLeafProduct n x.1)
        (pendingSplitBranch n ((treeLeafProduct n x.1 * treeLeafProduct n x.2) /
          treeLeafProduct n x.1) rest)) (actualSplitValues n x.1 ++ actualSplitValues n x.2) =
      (treeLeafProduct n x.1 * treeLeafProduct n x.2, treeLeafProduct n x.1) ::
        (actualParentSplits n x.1 ++ actualParentSplits n x.2)
    rw [mul_div_cancel_left, splitFrontierTrace_append, splitFrontier_after_actual, ih, ih]


theorem splitPrefixParent_eq_foldl {G : Type*} [Div G] [One G]
    (n : ℕ) (P : G) (past : List G) :
    splitPrefixParent n P past = currentSplitParent
      (past.reverse.foldl splitFrontierStep (pendingSplitBranch n P [])) := by
  rw [splitPrefixParent, List.foldr_eq_foldl_reverse]

theorem actualSplitValues_length {G : Type*} [CommGroup G]
    (n : ℕ) (x : TreeLeafTuple G n) : (actualSplitValues n x).length = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [actualSplitValues, List.length_cons, List.length_append, ih]
    have h := Nat.one_le_two_pow (n := n)
    rw [pow_succ]
    omega

theorem splitFrontierTrace_getD {G : Type*} [Div G] [One G]
    (frontier : List (ℕ × G)) (xs : List G) (j : ℕ) (hj : j < xs.length) :
    (splitFrontierTrace frontier xs).getD j (1, 1) =
      (currentSplitParent ((xs.take j).foldl splitFrontierStep frontier), xs.getD j 1) := by
  induction xs generalizing frontier j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simpa only [splitFrontierTrace, List.getD_cons_succ, List.take_succ_cons, List.foldl_cons] using
        ih (splitFrontierStep frontier x) j (by simpa using hj)


theorem actualParentSplits_from_prefix {G : Type*} [CommGroup G]
    (n : ℕ) (x : TreeLeafTuple G n) (j : ℕ) (hj : j < 2 ^ n - 1) :
    (actualParentSplits n x).getD j (1, 1) =
      (splitPrefixParent n (treeLeafProduct n x) ((actualSplitValues n x).take j).reverse,
        (actualSplitValues n x).getD j 1) := by
  rw [← splitFrontierTrace_actual n x []]
  rw [splitFrontierTrace_getD _ _ j (by simpa only [actualSplitValues_length] using hj)]
  rw [splitPrefixParent_eq_foldl, List.reverse_reverse]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SplitSampleLists.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

abbrev splitSampleList {G : Type} : (n : ℕ) → SplitSamples G n → List G
  | 0, _ => []
  | n + 1, x => x.1 :: splitSampleList n x.2

theorem splitSampleList_cast_symm {G A : Type} (m n : ℕ) (h : m = n)
    (e : SplitSamples G m ≃ A) (he : (SplitSamples G n ≃ A) = (SplitSamples G m ≃ A)) (x : A) :
    splitSampleList n ((he.mpr e).symm x) = splitSampleList m (e.symm x) := by
  cases h
  rfl

theorem splitSampleList_cast_apply {G A : Type} (m n : ℕ) (h : m = n)
    (e : A ≃ SplitSamples G m) (he : (A ≃ SplitSamples G n) = (A ≃ SplitSamples G m)) (x : A) :
    splitSampleList n ((he.mpr e) x) = splitSampleList m (e x) := by
  cases h
  rfl

theorem splitSampleList_append {G : Type} (m n : ℕ)
    (x : SplitSamples G m) (y : SplitSamples G n) :
    splitSampleList (m + n) ((splitSamplesAppendEquiv G m n).symm (x, y)) =
      splitSampleList m x ++ splitSampleList n y := by
  induction m with
  | zero =>
    simp only [splitSamplesAppendEquiv]
    rw [splitSampleList_cast_symm n (0 + n) (Nat.zero_add n).symm]
    rfl
  | succ m ih =>
    simp only [splitSamplesAppendEquiv]
    rw [splitSampleList_cast_symm (m + n + 1) (m + 1 + n) (by omega)]
    change x.1 :: splitSampleList (m + n) ((splitSamplesAppendEquiv G m n).symm (x.2, y)) =
      (x.1 :: splitSampleList m x.2) ++ splitSampleList n y
    rw [ih]
    rfl

theorem splitSampleList_treeLeafSplit {G : Type} [CommGroup G]
    (n : ℕ) (P : G) (x : TreeLeafFiber G n P) :
    splitSampleList (2 ^ n - 1) (treeLeafSplitEquiv n P x) = actualSplitValues n x.1 := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    have hn : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have he : (2 ^ n - 1) + (2 ^ n - 1) + 1 = 2 ^ (n + 1) - 1 := by
      rw [pow_succ]
      omega
    simp only [treeLeafSplitEquiv]
    rw [splitSampleList_cast_apply _ _ he]
    change treeLeafProduct n x.1.1 ::
      splitSampleList ((2 ^ n - 1) + (2 ^ n - 1))
        ((splitSamplesAppendEquiv G (2 ^ n - 1) (2 ^ n - 1)).symm
          (treeLeafSplitEquiv n (treeLeafProduct n x.1.1) ⟨x.1.1, rfl⟩,
           treeLeafSplitEquiv n (P / treeLeafProduct n x.1.1) ⟨x.1.2, _⟩)) = _
    rw [splitSampleList_append]
    let left : TreeLeafFiber G n (treeLeafProduct n x.1.1) := ⟨x.1.1, rfl⟩
    have hprod : treeLeafProduct n x.1.2 = P / treeLeafProduct n x.1.1 :=
      (mul_div_cancel_left (treeLeafProduct n x.1.1) (treeLeafProduct n x.1.2)).symm.trans
        (congrArg (fun p : G => p / treeLeafProduct n x.1.1) x.property)
    let right : TreeLeafFiber G n (P / treeLeafProduct n x.1.1) := ⟨x.1.2, hprod⟩
    have hl := ih (treeLeafProduct n x.1.1) left
    have hr := ih (P / treeLeafProduct n x.1.1) right
    exact congrArg (List.cons (treeLeafProduct n x.1.1)) (congrArg₂ List.append hl hr)


theorem split_coordinate_parent {G : Type} [CommGroup G]
    (n : ℕ) (P : G) (x : TreeLeafFiber G n P) (j : ℕ) (hj : j < 2 ^ n - 1) :
    (actualParentSplits n x.1).getD j (1, 1) =
      (splitPrefixParent n P
        ((splitSampleList (2 ^ n - 1) (treeLeafSplitEquiv n P x)).take j).reverse,
        (splitSampleList (2 ^ n - 1) (treeLeafSplitEquiv n P x)).getD j 1) := by
  rw [splitSampleList_treeLeafSplit]
  have h := actualParentSplits_from_prefix n x.1 j hj
  simpa only [x.property] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SequentialActualSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem sequentialSupport_eq_one_of_prefix {A : Type} [One A]
    (test : List A → A → Prop) (past : List A) (n : ℕ) (x : SplitSamples A n)
    (htest : ∀ j < n, test (((splitSampleList n x).take j).reverse ++ past)
      ((splitSampleList n x).getD j 1)) : sequentialSupport test past n x = 1 := by
  induction n generalizing past with
  | zero => rfl
  | succ n ih =>
    have h0 : test past x.1 := by simpa [splitSampleList] using htest 0 (by omega)
    change (if test past x.1 then sequentialSupport test (x.1 :: past) n x.2 else 0) = 1
    rw [ite_eq_left h0]
    apply ih
    intro j hj
    have ht := htest (j + 1) (by omega)
    simpa only [splitSampleList, List.take_succ_cons, List.reverse_cons,
      List.getD_cons_succ, List.append_assoc, List.singleton_append] using ht


theorem singleArithmeticLeafSupport_eq_one_of_actual_tests {Q : ℕ} [NeZero Q]
    (n : ℕ) (data : (ZMod Q)ˣ → List (ZMod Q)ˣ → Option (ArithmeticSplitData Q))
    (x : TreeLeafTuple (ZMod Q)ˣ n)
    (htest : ∀ j < 2 ^ n - 1,
      singleArithmeticSplitTest
        (data (treeLeafProduct n x) (((actualSplitValues n x).take j).reverse))
        ((actualSplitValues n x).getD j 1)) :
    singleArithmeticLeafSupport n data x = 1 := by
  let P := treeLeafProduct n x
  let fiber : TreeLeafFiber (ZMod Q)ˣ n P := ⟨x, rfl⟩
  let samples := treeLeafSplitEquiv n P fiber
  have hlist : splitSampleList (2 ^ n - 1) samples = actualSplitValues n x :=
    splitSampleList_treeLeafSplit n P fiber
  change sequentialSupport (fun past y => singleArithmeticSplitTest (data P past) y)
    [] (2 ^ n - 1) samples = 1
  refine sequentialSupport_eq_one_of_prefix
    (fun past y => singleArithmeticSplitTest (data P past) y) [] (2 ^ n - 1) samples ?_
  intro j hj
  rw [hlist, List.append_nil]
  exact htest j hj

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticResidueSplit.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical


structure ArithmeticResidueSplit (Q : ℕ) where
  frequencies : NodeFrequencies
  frequency_ne_zero : frequencies.root ≠ 0
  frequency_dvd : frequencies.root.natAbs ∣ Q
  leftFactor : ZMod Q
  rightFactor : ZMod Q
  parentProduct : (ZMod Q)ˣ

def ArithmeticResidueSplit.reduce {Q : ℕ} (d : ArithmeticResidueSplit Q) :
    ZMod Q →+* ZMod d.frequencies.root.natAbs :=
  ZMod.castHom d.frequency_dvd _

def ArithmeticResidueSplit.numerator {Q : ℕ} (d : ArithmeticResidueSplit Q)
    (x : (ZMod Q)ˣ) : ZMod Q :=
  (d.frequencies.left : ZMod Q) * d.leftFactor * ↑(d.parentProduct / x) -
    (d.frequencies.right : ZMod Q) * d.rightFactor * ↑x

def ArithmeticResidueSplit.support {Q : ℕ} (d : ArithmeticResidueSplit Q)
    (x : (ZMod Q)ˣ) : Prop :=
  IsUnit (d.reduce d.leftFactor) ∧ IsUnit (d.reduce d.rightFactor) ∧
    d.reduce (d.numerator x) = 0

noncomputable def ArithmeticResidueSplit.toData {Q : ℕ} (d : ArithmeticResidueSplit Q) :
    Option (ArithmeticSplitData Q) :=
  if hL : IsUnit (d.reduce d.leftFactor) then
    if hR : IsUnit (d.reduce d.rightFactor) then
      some {
        frequency := d.frequencies.root
        frequency_ne_zero := d.frequency_ne_zero
        frequency_dvd := d.frequency_dvd
        leftFrequency := d.frequencies.left
        rightFrequency := d.frequencies.right
        leftFactor := hL.unit
        rightFactor := hR.unit
        parentProduct := ZMod.unitsMap d.frequency_dvd d.parentProduct }
    else none
  else none

theorem ArithmeticResidueSplit.toData_frequencies {Q : ℕ}
    (d : ArithmeticResidueSplit Q) (e : ArithmeticSplitData Q)
    (h : d.toData = some e) : e.hasFrequencies d.frequencies := by
  unfold ArithmeticResidueSplit.toData at h
  split_ifs at h with hL hR
  · cases Option.some.inj h
    exact ⟨rfl, rfl, rfl⟩

theorem ArithmeticResidueSplit.toData_test {Q : ℕ}
    (d : ArithmeticResidueSplit Q) (x : (ZMod Q)ˣ) :
    (∃ e, d.toData = some e ∧ e.test x) ↔ d.support x := by
  have hquot : ZMod.unitsMap d.frequency_dvd d.parentProduct /
      ZMod.unitsMap d.frequency_dvd x = ZMod.unitsMap d.frequency_dvd (d.parentProduct / x) :=
    (map_div (ZMod.unitsMap d.frequency_dvd) _ _).symm
  unfold ArithmeticResidueSplit.toData ArithmeticResidueSplit.support
  split_ifs with hL hR
  · simp only [Option.some.injEq, hL, hR, true_and]
    constructor
    · rintro ⟨e, rfl, h⟩
      dsimp only [ArithmeticSplitData.test] at h
      rw [hquot] at h
      simpa only [ArithmeticResidueSplit.numerator, ArithmeticResidueSplit.reduce,
        map_sub, map_mul, map_intCast, sub_eq_zero, Units.val_mul, IsUnit.unit_spec,
        ZMod.unitsMap, Units.coe_map, MonoidHom.coe_coe, mul_assoc] using h
    · intro h
      refine ⟨_, rfl, ?_⟩
      dsimp only [ArithmeticSplitData.test]
      rw [hquot]
      simpa only [ArithmeticResidueSplit.numerator, ArithmeticResidueSplit.reduce,
        map_sub, map_mul, map_intCast, sub_eq_zero, Units.val_mul, IsUnit.unit_spec,
        ZMod.unitsMap, Units.coe_map, MonoidHom.coe_coe, mul_assoc] using h
  · simp [hR]
  · simp [hL]

noncomputable def arithmeticResiduePairData {Q : ℕ}
    (d e : ArithmeticResidueSplit Q) : Option (ArithmeticSplitData Q × ArithmeticSplitData Q) :=
  match d.toData, e.toData with
  | some d', some e' => some (d', e')
  | _, _ => none

theorem arithmeticResiduePairData_test {Q : ℕ}
    (d e : ArithmeticResidueSplit Q) (x : (ZMod Q)ˣ) :
    arithmeticPairSplitTest (arithmeticResiduePairData d e) x ↔
      d.support x ∧ e.support x := by
  rw [← d.toData_test x, ← e.toData_test x]
  unfold arithmeticResiduePairData
  cases hd : d.toData <;> cases he : e.toData <;>
    simp [arithmeticPairSplitTest]

theorem arithmeticResiduePairData_frequencies {Q : ℕ}
    (d e : ArithmeticResidueSplit Q) (d' e' : ArithmeticSplitData Q)
    (h : arithmeticResiduePairData d e = some (d', e')) :
    d'.hasFrequencies d.frequencies ∧ e'.hasFrequencies e.frequencies := by
  unfold arithmeticResiduePairData at h
  cases hd : d.toData <;> cases he : e.toData <;> simp only [hd, he] at h
  · cases h
  · cases h
  · cases h
  · cases Option.some.inj h
    exact ⟨d.toData_frequencies _ hd, e.toData_frequencies _ he⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/IntegerResidueSplit.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem intCast_frequency_zero (s : ℤ) : (s : ZMod s.natAbs) = 0 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd s s.natAbs).mpr
  exact Int.natCast_dvd.mpr (dvd_refl _)

theorem intCast_isUnit_of_coprime_frequency (a s : ℤ) (ha : IsCoprime a s) :
    IsUnit (a : ZMod s.natAbs) := by
  have h := ha.map (Int.castRingHom (ZMod s.natAbs))
  simpa only [Int.coe_castRingHom, intCast_frequency_zero, isCoprime_zero_right] using h


def integerResidueSplit {Q : ℕ} (f : NodeFrequencies) (hs : f.root ≠ 0)
    (hdvd : f.root.natAbs ∣ Q) (A B : ℤ) (L R : (ZMod Q)ˣ) : ArithmeticResidueSplit Q where
  frequencies := f
  frequency_ne_zero := hs
  frequency_dvd := hdvd
  leftFactor := (A : ZMod Q)
  rightFactor := (B : ZMod Q)
  parentProduct := L * R


theorem integerResidueSplit_support {Q : ℕ} (f : NodeFrequencies)
    (hs : f.root ≠ 0) (hdvd : f.root.natAbs ∣ Q)
    (A B l r P : ℤ) (L R : (ZMod Q)ˣ)
    (hL : (L : ZMod Q) = l) (hR : (R : ZMod Q) = r)
    (hA : IsCoprime A f.root) (hB : IsCoprime B f.root)
    (heq : f.left * A * r - f.right * B * l = f.root * P) :
    (integerResidueSplit f hs hdvd A B L R).support L := by
  have hquot : L * R / L = R := mul_div_cancel_left L R
  constructor
  · change IsUnit (ZMod.cast (A : ZMod Q) : ZMod f.root.natAbs)
    rw [ZMod.cast_intCast hdvd A]
    exact intCast_isUnit_of_coprime_frequency A f.root hA
  constructor
  · change IsUnit (ZMod.cast (B : ZMod Q) : ZMod f.root.natAbs)
    rw [ZMod.cast_intCast hdvd B]
    exact intCast_isUnit_of_coprime_frequency B f.root hB
  · have hrel := congrArg (fun z : ℤ => (z : ZMod f.root.natAbs)) heq
    simp only [Int.cast_sub, Int.cast_mul, intCast_frequency_zero, zero_mul] at hrel
    dsimp only [ArithmeticResidueSplit.reduce, ArithmeticResidueSplit.numerator, integerResidueSplit]
    rw [hquot, hL, hR]
    simp only [← Int.cast_mul, ← Int.cast_sub]
    change (ZMod.cast ((f.left * A * r - f.right * B * l : ℤ) : ZMod Q) :
      ZMod f.root.natAbs) = 0
    rw [ZMod.cast_intCast hdvd]
    simpa only [Int.cast_sub, Int.cast_mul] using hrel

theorem singleArithmeticSplitTest_toData {Q : ℕ} (d : ArithmeticResidueSplit Q)
    (x : (ZMod Q)ˣ) : singleArithmeticSplitTest d.toData x ↔ d.support x := by
  rw [← d.toData_test x]
  cases hd : d.toData <;> simp [singleArithmeticSplitTest]


theorem integerResidueSplit_test {Q : ℕ} (f : NodeFrequencies)
    (hs : f.root ≠ 0) (hdvd : f.root.natAbs ∣ Q)
    (A B l r P : ℤ) (L R : (ZMod Q)ˣ)
    (hL : (L : ZMod Q) = l) (hR : (R : ZMod Q) = r)
    (hA : IsCoprime A f.root) (hB : IsCoprime B f.root)
    (heq : f.left * A * r - f.right * B * l = f.root * P) :
    singleArithmeticSplitTest (integerResidueSplit f hs hdvd A B L R).toData L := by
  exact (singleArithmeticSplitTest_toData _ _).mpr
    (integerResidueSplit_support f hs hdvd A B l r P L R hL hR hA hB heq)


theorem ArithmeticResidueSplit.support_of_reduced_integer_data {Q : ℕ}
    (d : ArithmeticResidueSplit Q) (x : (ZMod Q)ˣ)
    (A B l r P : ℤ) (L R : (ZMod d.frequencies.root.natAbs)ˣ)
    (hA : d.reduce d.leftFactor = A) (hB : d.reduce d.rightFactor = B)
    (hparent : ZMod.unitsMap d.frequency_dvd d.parentProduct = L * R)
    (hx : ZMod.unitsMap d.frequency_dvd x = L)
    (hL : (L : ZMod d.frequencies.root.natAbs) = l)
    (hR : (R : ZMod d.frequencies.root.natAbs) = r)
    (huA : IsCoprime A d.frequencies.root) (huB : IsCoprime B d.frequencies.root)
    (heq : d.frequencies.left * A * r - d.frequencies.right * B * l = d.frequencies.root * P) :
    d.support x := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]
    exact intCast_isUnit_of_coprime_frequency A d.frequencies.root huA
  · rw [hB]
    exact intCast_isUnit_of_coprime_frequency B d.frequencies.root huB
  · have hrel := congrArg (fun z : ℤ => (z : ZMod d.frequencies.root.natAbs)) heq
    simp only [Int.cast_sub, Int.cast_mul, intCast_frequency_zero, zero_mul] at hrel
    have hquot : ZMod.unitsMap d.frequency_dvd (d.parentProduct / x) = R := by
      rw [map_div, hparent, hx, mul_div_cancel_left]
    have hnum : d.reduce (d.numerator x) =
        (d.frequencies.left : ZMod d.frequencies.root.natAbs) * d.reduce d.leftFactor *
          (ZMod.unitsMap d.frequency_dvd (d.parentProduct / x) : (ZMod d.frequencies.root.natAbs)ˣ) -
        (d.frequencies.right : ZMod d.frequencies.root.natAbs) * d.reduce d.rightFactor *
          (ZMod.unitsMap d.frequency_dvd x : (ZMod d.frequencies.root.natAbs)ˣ) := by
      simp only [ArithmeticResidueSplit.reduce, ArithmeticResidueSplit.numerator,
        map_sub, map_mul, map_intCast, ZMod.unitsMap, Units.coe_map, MonoidHom.coe_coe]
    rw [hnum, hA, hB, hquot, hx, hL, hR]
    exact hrel

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SingleFrequencyModulus.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


def historyFrequencyProduct (S : Finset ℤ) : (n : ℕ) → FrequencyTree S n → ℕ
  | 0, s => (show S from s).val.natAbs
  | n + 1, t => (t.1 : ℤ).natAbs * historyFrequencyProduct S n t.2.1 *
      historyFrequencyProduct S n t.2.2

def historyFrequencyModulus (S : Finset ℤ) (n k : ℕ) (t : FrequencyTree S n) : ℕ :=
  historyFrequencyProduct S n t ^ (k + 2)

theorem historyFrequencyProduct_pos (S : Finset ℤ) (hS : ∀ s ∈ S, s ≠ 0)
    (n : ℕ) (t : FrequencyTree S n) : 0 < historyFrequencyProduct S n t := by
  induction n with
  | zero => exact Int.natAbs_pos.mpr (hS _ t.property)
  | succ n ih =>
      exact Nat.mul_pos
        (Nat.mul_pos (Int.natAbs_pos.mpr (hS _ t.1.property)) (ih _)) (ih _)

theorem historyFrequencyModulus_pos (S : Finset ℤ) (hS : ∀ s ∈ S, s ≠ 0)
    (n k : ℕ) (t : FrequencyTree S n) : 0 < historyFrequencyModulus S n k t :=
  pow_pos (historyFrequencyProduct_pos S hS n t) _

theorem historyFrequencyProduct_le (S : Finset ℤ) (N : ℕ)
    (hS : ∀ s ∈ S, s.natAbs ≤ N) (n : ℕ) (t : FrequencyTree S n) :
    historyFrequencyProduct S n t ≤ N ^ (2 ^ (n + 1) - 1) := by
  induction n with
  | zero => simpa [historyFrequencyProduct] using hS _ t.property
  | succ n ih =>
    have he : 2 ^ (n + 1 + 1) - 1 = 1 + (2 ^ (n + 1) - 1) + (2 ^ (n + 1) - 1) := by
      have hp : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    calc
      _ ≤ N * N ^ (2 ^ (n + 1) - 1) * N ^ (2 ^ (n + 1) - 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (hS _ t.1.property) (ih _)) (ih _)
      _ = _ := by rw [he]; simp only [pow_add, pow_one]

theorem historyFrequencyModulus_le (S : Finset ℤ) (N : ℕ)
    (hS : ∀ s ∈ S, s.natAbs ≤ N) (n k : ℕ) (t : FrequencyTree S n) :
    historyFrequencyModulus S n k t ≤ N ^ ((2 ^ (n + 1) - 1) * (k + 2)) := by
  simpa only [historyFrequencyModulus, pow_mul] using
    Nat.pow_le_pow_left (historyFrequencyProduct_le S N hS n t) (k + 2)

theorem history_root_dvd_frequencyProduct (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n) :
    ((frequencyRoot n t : S) : ℤ).natAbs ∣ historyFrequencyProduct S n t := by
  cases n with
  | zero =>
      change t.val.natAbs ∣ t.val.natAbs
      exact dvd_rfl
  | succ n =>
      change (t.1 : ℤ).natAbs ∣ (t.1 : ℤ).natAbs * _ * _
      exact dvd_mul_of_dvd_left (dvd_mul_right (t.1 : ℤ).natAbs _) _

theorem singleFrequencySplitList_root_mem (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (f : NodeFrequencies) (hf : f ∈ singleFrequencySplitList S n t) : f.root ∈ S := by
  induction n with
  | zero => simp [singleFrequencySplitList] at hf
  | succ n ih =>
    simp only [singleFrequencySplitList, List.mem_cons, List.mem_append] at hf
    rcases hf with rfl | hf | hf
    · exact t.1.property
    · exact ih _ hf
    · exact ih _ hf

theorem singleTreeNodeFrequencies_root_mem (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (j : ℕ) (hj : j < 2 ^ n - 1) : (singleTreeNodeFrequencies S n t j).root ∈ S := by
  apply singleFrequencySplitList_root_mem S n t
  have hj' : j < (singleFrequencySplitList S n t).length := by
    simpa only [singleFrequencySplitList_length] using hj
  rw [singleTreeNodeFrequencies, List.getD_eq_getElem _ _ hj']
  exact List.getElem_mem hj'

theorem history_node_dvd_frequencyProduct (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (f : NodeFrequencies) (hf : f ∈ singleFrequencySplitList S n t) :
    f.root.natAbs ∣ historyFrequencyProduct S n t := by
  induction n with
  | zero => simp [singleFrequencySplitList] at hf
  | succ n ih =>
    simp only [singleFrequencySplitList, List.mem_cons, List.mem_append] at hf
    rcases hf with rfl | hf | hf
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (ih _ hf) _) _
    · exact dvd_mul_of_dvd_right (ih _ hf) _

theorem history_node_dvd_frequencyModulus (S : Finset ℤ) (n k : ℕ) (t : FrequencyTree S n)
    (f : NodeFrequencies) (hf : f ∈ singleFrequencySplitList S n t) :
    f.root.natAbs ∣ historyFrequencyModulus S n k t :=
  (history_node_dvd_frequencyProduct S n t f hf).trans (dvd_pow_self _ (by omega))


theorem prime_coprime_historyFrequencyModulus (S : Finset ℤ) (N p : ℕ)
    (hp : p.Prime) (hpN : N < p)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N) (n k : ℕ) (t : FrequencyTree S n) :
    p.Coprime (historyFrequencyModulus S n k t) := by
  have hfreq (s : S) : p.Coprime (s : ℤ).natAbs := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hpos : 0 < (s : ℤ).natAbs := Int.natAbs_pos.mpr (hS _ s.property).1
    have hle := Nat.le_of_dvd hpos hd
    have hbound := (hS _ s.property).2
    omega
  have hprod : p.Coprime (historyFrequencyProduct S n t) := by
    induction n with
    | zero => exact hfreq t
    | succ n ih => exact (hfreq t.1).mul_right (ih t.2.1) |>.mul_right (ih t.2.2)
  exact hprod.pow_right (k + 2)

theorem historyFrequencyModulus_le_exp (S : Finset ℤ) (N n k : ℕ) (C m : ℝ)
    (hS : ∀ s ∈ S, s.natAbs ≤ N) (hN : (N : ℝ) ≤ Real.exp (C * m))
    (t : FrequencyTree S n) :
    (historyFrequencyModulus S n k t : ℝ) ≤
      Real.exp (((2 ^ (n + 1) - 1) * (k + 2) : ℕ) * (C * m)) := by
  calc
    _ ≤ (N : ℝ) ^ ((2 ^ (n + 1) - 1) * (k + 2)) := by
      exact_mod_cast historyFrequencyModulus_le S N hS n k t
    _ ≤ Real.exp (C * m) ^ ((2 ^ (n + 1) - 1) * (k + 2)) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hN _
    _ = _ := (Real.exp_nat_mul _ _).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkIntegrands.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical

structure BulkIntegrand (σ : Type*) where
  toFun : (σ → ℝ) → ℂ
  measurable : Measurable toFun
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖toFun x‖ ≤ C

instance {σ : Type*} : CoeFun (BulkIntegrand σ) (fun _ => (σ → ℝ) → ℂ) := ⟨BulkIntegrand.toFun⟩

 theorem BulkIntegrand.ext {σ : Type*} {f g : BulkIntegrand σ}
    (h : ∀ x, f x = g x) : f = g := by
  cases f
  cases g
  have he := funext h
  cases he
  rfl

noncomputable def BulkIntegrand.sub {σ : Type*} (f g : BulkIntegrand σ) : BulkIntegrand σ where
  toFun x := f x - g x
  measurable := f.measurable.sub g.measurable
  bounded := by
    obtain ⟨A, hA, hf⟩ := f.bounded
    obtain ⟨B, hB, hg⟩ := g.bounded
    exact ⟨A + B, add_nonneg hA hB, fun x => (norm_sub_le _ _).trans (add_le_add (hf x) (hg x))⟩

theorem BulkIntegrand.integrable {σ : Type*} [Fintype σ] (f : BulkIntegrand σ)
    (μ : Measure (σ → ℝ)) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C, _, hC⟩ := f.bounded
  exact ⟨f.measurable.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall hC)⟩

theorem BulkIntegrand.slice_integrable {σ : Type*} [Fintype σ] (f : BulkIntegrand σ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (i : σ) (x : σ → ℝ) :
    Integrable (fun t => f (Function.update x i t)) μ := by
  obtain ⟨C, _, hC⟩ := f.bounded
  exact ⟨(f.measurable.comp (continuous_const.update i continuous_id).measurable).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun t => hC _)⟩

noncomputable def BulkIntegrand.average {σ : Type*} [Fintype σ]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (i : σ) (f : BulkIntegrand σ) : BulkIntegrand σ where
  toFun x := ∫ t, f (Function.update x i t) ∂μ
  measurable := by
    have hj : Measurable (fun z : (σ → ℝ) × ℝ => f (Function.update z.1 i z.2)) :=
      f.measurable.comp (continuous_update i).measurable
    exact hj.stronglyMeasurable.integral_prod_right'.measurable
  bounded := by
    obtain ⟨C, hC, hf⟩ := f.bounded
    refine ⟨C * μ.real Set.univ, mul_nonneg hC measureReal_nonneg, fun x => ?_⟩
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun _t => hf _)

theorem BulkIntegrand.average_bound {σ : Type*} [Fintype σ]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (i : σ) (f : BulkIntegrand σ)
    (C : ℝ) (hf : ∀ x, ‖f x‖ ≤ C) (x : σ → ℝ) :
    ‖f.average μ i x‖ ≤ C * μ.real Set.univ :=
  norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun _t => hf _)

theorem BulkIntegrand.average_sub {σ : Type*} [Fintype σ]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (i : σ) (f g : BulkIntegrand σ) :
    (f.sub g).average μ i = (f.average μ i).sub (g.average μ i) := by
  apply BulkIntegrand.ext
  intro x
  exact integral_sub (f.slice_integrable μ i x) (g.slice_integrable μ i x)

theorem BulkIntegrand.average_commute {σ : Type*} [Fintype σ]
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (i j : σ) (hij : i ≠ j) (f : BulkIntegrand σ) :
    (f.average ν j).average μ i = (f.average μ i).average ν j := by
  apply BulkIntegrand.ext
  intro x
  obtain ⟨C, _, hC⟩ := f.bounded
  have hj : Measurable (fun z : ℝ × ℝ => f (Function.update (Function.update x i z.1) j z.2)) :=
    f.measurable.comp (((show Continuous (fun _ : ℝ × ℝ => x) from continuous_const).update i
      continuous_fst).update j continuous_snd).measurable
  have hg : Integrable (fun z : ℝ × ℝ => f (Function.update (Function.update x i z.1) j z.2))
      (μ.prod ν) := ⟨hj.aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun z => hC _)⟩
  have he := integral_integral_swap (μ := μ) (ν := ν)
    (f := fun t s => f (Function.update (Function.update x i t) j s)) hg
  change (∫ t, ∫ s, f (Function.update (Function.update x i t) j s) ∂ν ∂μ) = _
  rw [he]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => integral_congr_ae
    (Filter.Eventually.of_forall fun t => by dsimp only; rw [Function.update_comm hij])

noncomputable def BulkIntegrand.averages {σ : Type*} [Fintype σ] (μ : σ → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] : List σ → BulkIntegrand σ → BulkIntegrand σ
  | [], f => f
  | i :: l, f => (f.averages μ l).average (μ i) i

theorem BulkIntegrand.averages_sub {σ : Type*} [Fintype σ] (μ : σ → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (l : List σ) (f g : BulkIntegrand σ) :
    (f.sub g).averages μ l = (f.averages μ l).sub (g.averages μ l) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [averages, ih, average_sub]

theorem BulkIntegrand.averages_bound {σ : Type*} [Fintype σ] (μ : σ → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (l : List σ)
    (hμ : ∀ i ∈ l, (μ i).real Set.univ ≤ 2) (f : BulkIntegrand σ)
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ x, ‖f x‖ ≤ C) :
    ∀ x, ‖f.averages μ l x‖ ≤ 2 ^ l.length * C := by
  induction l with
  | nil => simpa only [averages, List.length_nil, pow_zero, one_mul] using hf
  | cons i l ih =>
    intro x
    have ht := ih (fun j hj => hμ j (by simp [hj]))
    calc
      _ ≤ (2 ^ l.length * C) * (μ i).real Set.univ := average_bound _ _ _ _ ht x
      _ ≤ (2 ^ l.length * C) * 2 := mul_le_mul_of_nonneg_left (hμ i (by simp)) (by positivity)
      _ = _ := by simp only [List.length_cons, pow_succ]; ring

theorem BulkIntegrand.averages_commute {σ : Type*} [Fintype σ] (μ : σ → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (l : List σ) (i : σ) (hi : i ∉ l) (f : BulkIntegrand σ) :
    (f.averages μ l).average ν i = (f.average ν i).averages μ l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hij : i ≠ j := fun h => hi (by simp [h])
    have hil : i ∉ l := fun h => hi (by simp [h])
    simp only [averages, average_commute ν (μ j) i j hij, ih hil]

theorem BulkIntegrand.averages_comparison {σ : Type*} [Fintype σ] (μ ν : σ → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (l : List σ) (hl : l.Nodup)
    (hμ : ∀ i ∈ l, (μ i).real Set.univ ≤ 2) (hν : ∀ i ∈ l, (ν i).real Set.univ ≤ 2)
    (f : BulkIntegrand σ) (ε : σ → ℝ) (hε : ∀ i ∈ l, 0 ≤ ε i)
    (herr : ∀ i ∈ l, ∀ x, ‖f.average (μ i) i x - f.average (ν i) i x‖ ≤ ε i) :
    ∀ x, ‖f.averages μ l x - f.averages ν l x‖ ≤ 2 ^ l.length * (l.map ε).sum := by
  induction l with
  | nil => simp [averages]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hμl : ∀ j ∈ l, (μ j).real Set.univ ≤ 2 := fun j hj => hμ j (by simp [hj])
    have hνl : ∀ j ∈ l, (ν j).real Set.univ ≤ 2 := fun j hj => hν j (by simp [hj])
    have he0 := hε i (by simp)
    have heSum : 0 ≤ (l.map ε).sum := List.sum_nonneg (by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      exact hε j (by simp [hj]))
    have htail := ih hl hμl hνl (fun j hj => hε j (by simp [hj]))
      (fun j hj => herr j (by simp [hj]))
    have hfirst (x : σ → ℝ) :
        ‖(f.averages ν l).average (μ i) i x - (f.averages ν l).average (ν i) i x‖ ≤
          2 ^ l.length * ε i := by
      rw [averages_commute ν (μ i) l i hi, averages_commute ν (ν i) l i hi]
      have hb := averages_bound ν l hνl ((f.average (μ i) i).sub (f.average (ν i) i))
        (ε i) he0 (herr i (by simp)) x
      rw [averages_sub] at hb
      exact hb
    intro x
    change ‖(f.averages μ l).average (μ i) i x - (f.averages ν l).average (ν i) i x‖ ≤ _
    calc
      _ ≤ ‖(f.averages μ l).average (μ i) i x - (f.averages ν l).average (μ i) i x‖ +
          ‖(f.averages ν l).average (μ i) i x - (f.averages ν l).average (ν i) i x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * (2 ^ l.length * (l.map ε).sum) + 2 ^ l.length * ε i := by
        apply add_le_add _ (hfirst x)
        have ha := average_bound (μ i) i ((f.averages μ l).sub (f.averages ν l))
          (2 ^ l.length * (l.map ε).sum) htail x
        rw [average_sub] at ha
        apply ha.trans
        calc
          _ ≤ (2 ^ l.length * (l.map ε).sum) * 2 :=
            mul_le_mul_of_nonneg_left (hμ i (by simp)) (mul_nonneg (by positivity) heSum)
          _ = _ := by ring
      _ ≤ _ := by
        simp only [List.length_cons, List.map_cons, List.sum_cons, pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) l.length]

end Ostmann

end OAI

end
