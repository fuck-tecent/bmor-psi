import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WordRangeBounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ExpandedRangeReplay
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WordTransferArrays
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingHarmonicKeyMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingGiantSamples
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ExpandedOutsideCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

def ExpandedActualCoordinates {I α : Type*} (role : I → CopyScheduleRole)
    (depth n : ℕ) (current : CopyScheduleAtoms role n → List (ExpandedScheduledVariable α depth)) : Prop :=
  ∀ i, (∀ k, copyScheduleRole role n i.val ≠ .pivot k) →
    ∀ v ∈ current i, ∃ a : α, v = .inl a

theorem copyScheduleY_not_pivot {I : Type*} (role : I → CopyScheduleRole) (n : ℕ)
    (i : CopyScheduleY role n) (k : ℕ) : copyScheduleRole role n i.val ≠ .pivot k := by
  intro hk
  have hn := (surviving_pivot_is_positive role n k i.val i.property.1 hk).1
  have hc := i.property.2.1
  have he := i.property.2.2
  rw [hk] at hc he
  simp only [CopyScheduleRole.copiedAt, decide_eq_false_iff_not, CopyScheduleRole.erasedAt] at hc he
  omega


theorem reverseExpandedActualCoordinates {I α : Type*} (role : I → CopyScheduleRole)
    (depth n : ℕ) (b : Bool) (pivot : ExpandedScheduledVariable α depth)
    (current : CopyScheduleAtoms role (n + 1) → List (ExpandedScheduledVariable α depth))
    (hc : ExpandedActualCoordinates role depth (n + 1) current) :
    ExpandedActualCoordinates role depth n (reverseCopyLabelMap role n b [pivot] current) := by
  intro i hi v hv
  unfold reverseCopyLabelMap at hv
  split_ifs at hv with hcopy herase
  · apply hc _ _ v hv
    intro k hk
    change (copyScheduleRole role n i.val).afterCopy b = .pivot k at hk
    exact hi k ((CopyScheduleRole.afterCopy_eq_pivot _ b k).mp hk).2
  · have he := herase
    cases hr : copyScheduleRole role n i.val <;>
      simp only [hr, CopyScheduleRole.erasedAt, Bool.false_eq_true] at he
    rename_i k
    exact False.elim (hi k hr)
  · apply hc _ ?_ v hv
    intro k hk
    exact hi k hk

theorem expandedRoot_actual_coordinates {I α : Type*} (role : I → CopyScheduleRole)
    (depth : ℕ) (words : CopyScheduleAtoms role depth → List α) :
    ExpandedActualCoordinates role depth depth (fun i => (words i).map Sum.inl) := by
  intro i _ v hv
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
  exact ⟨a, rfl⟩


theorem expandedYWord_actual {I α : Type*} (role : I → CopyScheduleRole)
    (depth n : ℕ)
    (current : CopyScheduleAtoms role (n + 1) → List (ExpandedScheduledVariable α depth))
    (hc : ExpandedActualCoordinates role depth (n + 1) current)
    (i : CopyScheduleY role n) :
    ∀ v ∈ current ⟨.inr i.val, i.property⟩, ∃ a : α, v = .inl a := by
  apply hc
  exact fun k => copyScheduleY_not_pivot role n i k

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ExpandedOutsideWords.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

def expandedOriginalWord {V : Type*} {depth : ℕ} :
    List (ExpandedScheduledVariable V depth) → List V
  | [] => []
  | .inl v :: w => v :: expandedOriginalWord w
  | .inr _ :: w => expandedOriginalWord w

theorem expandedOriginalWord_length {V : Type*} {depth : ℕ}
    (w : List (ExpandedScheduledVariable V depth)) :
    (expandedOriginalWord w).length ≤ w.length := by
  induction w with
  | nil => rfl
  | cons v w ih => cases v <;> simp only [expandedOriginalWord, List.length_cons] <;> omega

theorem expandedOriginalWord_exact {V : Type*} {depth : ℕ}
    (w : List (ExpandedScheduledVariable V depth))
    (hw : ∀ v ∈ w, ∃ a : V, v = .inl a) :
    (expandedOriginalWord w).map Sum.inl = w := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    obtain ⟨a, rfl⟩ := hw v (by simp)
    simp only [expandedOriginalWord, List.map_cons]
    rw [ih (fun v hv => hw v (by simp only [List.mem_cons]; exact Or.inr hv))]

theorem expandedOriginalWord_values {V : Type*} {depth : ℕ} {β : Type*}
    (w : List (ExpandedScheduledVariable V depth))
    (hw : ∀ v ∈ w, ∃ a : V, v = .inl a)
    (x : ExpandedScheduledVariable V depth → β) :
    (expandedOriginalWord w).map (fun a => x (.inl a)) = w.map x := by
  calc
    _ = ((expandedOriginalWord w).map Sum.inl).map x := (List.map_map ..).symm
    _ = _ := congrArg (List.map x) (expandedOriginalWord_exact w hw)

def expandedYPrimeWord {I V : Type*} (role : I → CopyScheduleRole) (depth n : ℕ)
    (current : CopyScheduleAtoms role (n + 1) → List (ExpandedScheduledVariable V depth))
    (i : CopyScheduleY role n) : List V :=
  expandedOriginalWord (current ⟨.inr i.val, i.property⟩)

theorem expandedYPrimeWord_values {I V β : Type*} (role : I → CopyScheduleRole)
    (depth n : ℕ)
    (current : CopyScheduleAtoms role (n + 1) → List (ExpandedScheduledVariable V depth))
    (hc : ExpandedActualCoordinates role depth (n + 1) current)
    (i : CopyScheduleY role n) (x : ExpandedScheduledVariable V depth → β) :
    (expandedYPrimeWord role depth n current i).map (fun a => x (.inl a)) =
      (current ⟨.inr i.val, i.property⟩).map x :=
  expandedOriginalWord_values _ (expandedYWord_actual role depth n current hc i) x

theorem expandedYPrimeWord_product {I V : Type*} (role : I → CopyScheduleRole)
    (depth n : ℕ)
    (current : CopyScheduleAtoms role (n + 1) → List (ExpandedScheduledVariable V depth))
    (hc : ExpandedActualCoordinates role depth (n + 1) current)
    (i : CopyScheduleY role n) (x : ExpandedScheduledVariable V depth → ℕ) :
    ((expandedYPrimeWord role depth n current i).map (fun a => x (.inl a))).prod =
      expandedAtomValues role (n + 1) current x ⟨.inr i.val, i.property⟩ := by
  rw [expandedYPrimeWord_values role depth n current hc i x]
  rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GroupedScheduleCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap FourierTransform ComplexConjugate Classical

def expandedPrimeNatValues {V : Type*} (n : ℕ) (x : V → ℕ) : ExpandedScheduledVariable V n → ℕ
  | .inl v => x v
  | .inr _ => 1

theorem expandedPrimeNatValues_cast {V : Type*} (n : ℕ) (x : V → ℕ) :
    (fun i => (expandedPrimeNatValues n x i : ℤ)) =
      expandedPrimeValues n (fun i => (x i : ℤ)) := by
  funext i
  cases i <;> rfl

noncomputable def groupedScheduleFourierWeight {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) (words : CopyScheduleAtoms role n → List V)
    (childBound pivotBound : ℕ → ℕ) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (t : FrequencyTree ℤ n) (x : V → ℕ) : ℂ :=
  recursiveTransferWeight (scheduleAtomSystem role childBound pivotBound)
    (fun τ v => (if (scheduleAtomTotal role τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
      normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((scheduleAtomTotal role τ : ℝ) / X))
    (fun _ _ _ _ => 1) n ⟨n, fun i => ((words i).map x).prod⟩ t

theorem groupedScheduleFourierWeight_coefficient {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) (words : CopyScheduleAtoms role n → List V)
    (childBound pivotBound : ℕ → ℕ) (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ y, conj (ψ y) = ψ y)
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (x : V → ℕ) :
    groupedScheduleFourierWeight role n words childBound pivotBound ψ X lo hi t x =
      (WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi).coefficient
        (expandedRootTemplate role n words childBound pivotBound) t ht
        (expandedPrimeValues n (fun i => (x i : ℤ))) := by
  have he := expandedRootTemplate_weight_coefficient role n words childBound pivotBound
    (expandedPrimeNatValues n x) t ht ψ hreal X lo hi hlo hhi
  have hx : (fun i => (((words i).map Sum.inl).map (expandedPrimeNatValues n x)).prod) =
      fun i => ((words i).map x).prod := by
    funext i
    rw [List.map_map]
    rfl
  rw [hx, expandedPrimeNatValues_cast] at he
  exact he


theorem groupedScheduleFourierWeight_pair_mean {I V A : Type*} [Fintype I] [Fintype A]
    (role : I → CopyScheduleRole) (n : ℕ) (words words' : CopyScheduleAtoms role n → List V)
    (childBound pivotBound : ℕ → ℕ) (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ y, conj (ψ y) = ψ y)
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (t t' : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (ht' : NonzeroInternalFrequencies n t')
    (x : A → V → ℕ) (weight phase : A → ℂ) :
    (∑ a, weight a * (phase a *
      (groupedScheduleFourierWeight role n words childBound pivotBound ψ X lo hi t (x a) *
        conj (groupedScheduleFourierWeight role n words' childBound pivotBound ψ X lo hi t' (x a))))) =
    ∑ a, weight a * (phase a *
      ((WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi).coefficient
        (expandedRootTemplate role n words childBound pivotBound) t ht
        (expandedPrimeValues n (fun i => (x a i : ℤ))) *
      conj ((WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi).coefficient
        (expandedRootTemplate role n words' childBound pivotBound) t' ht'
        (expandedPrimeValues n (fun i => (x a i : ℤ)))))) := by
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg (fun z : ℂ => weight a * (phase a * z))
  exact congrArg₂ (fun z z' : ℂ => z * conj z')
    (groupedScheduleFourierWeight_coefficient role n words childBound pivotBound ψ hreal
      X lo hi hlo hhi t ht (x a))
    (groupedScheduleFourierWeight_coefficient role n words' childBound pivotBound ψ hreal
      X lo hi hlo hhi t' ht' (x a))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ExpandedRangedWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical SchwartzMap FourierTransform ComplexConjugate

theorem expanded_schedule_ranged_weight_eq {I α : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (n : ℕ) → List (ScheduleAtomRange role n)) (F : ℕ → ℤ → ℂ)
    (depth n : ℕ) (hn : n ≤ depth) (path : List Bool)
    (current : CopyScheduleAtoms role n → List (ExpandedScheduledVariable α depth))
    (hc : ∀ i v, v ∈ current i → ExpandedCoordinateAfter n v)
    (x : ExpandedScheduledVariable α depth → ℕ) (t : FrequencyTree ℤ n) :
    (expandedScheduleRanges role (expandedPivotAddress α depth) ranges n path current).weight
      (fun τ v => F (wordTransferLeafValue τ) v)
      (expandedScheduledTemplate role (expandedPivotAddress α depth) childBound pivotBound n path current) x t =
      (if scheduleAtomRangesValid role childBound pivotBound ranges n (expandedAtomValues role n current x) t
        then 1 else 0) *
      recursiveTransferWeight (scheduleAtomSystem role childBound pivotBound)
        (fun τ v => F (scheduleAtomTotal role τ) v) (fun _ _ _ _ => 1) n
        ⟨n, expandedAtomValues role n current x⟩ t := by
  rw [WordRangeDecoration.weight_eq,
    expanded_schedule_weight_eq role childBound pivotBound F depth n hn path current hc x t]
  have he := expandedScheduleRanges_valid_iff role childBound pivotBound ranges depth n hn path current hc x t
  simp only [he]

noncomputable def expandedRootRanges {I V : Type*}
    (role : I → CopyScheduleRole) (n : ℕ) (words : CopyScheduleAtoms role n → List V)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j)) :
    WordRangeDecoration (ExpandedScheduledVariable V n) n :=
  expandedScheduleRanges role (expandedPivotAddress V n) ranges n [] (fun i => (words i).map Sum.inl)

noncomputable def groupedRangedFourierWeight {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) (words : CopyScheduleAtoms role n → List V)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (t : FrequencyTree ℤ n) (x : V → ℕ) : ℂ :=
  (if scheduleAtomRangesValid role childBound pivotBound ranges n (fun i => ((words i).map x).prod) t
    then 1 else 0) * groupedScheduleFourierWeight role n words childBound pivotBound ψ X lo hi t x


theorem groupedRangedFourierWeight_coefficient {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) (words : CopyScheduleAtoms role n → List V)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ y, conj (ψ y) = ψ y)
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (x : V → ℕ) :
    groupedRangedFourierWeight role n words childBound pivotBound ranges ψ X lo hi t x =
      (WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi).rangedCoefficient
        (expandedRootRanges role n words ranges) (expandedRootTemplate role n words childBound pivotBound)
        t ht (expandedPrimeValues n (fun i => (x i : ℤ))) := by
  let F : ℕ → ℤ → ℂ := fun M v => (if (M : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
    normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((M : ℝ) / X)
  have he := expanded_schedule_ranged_weight_eq role childBound pivotBound ranges F n n le_rfl []
    (fun i => (words i).map Sum.inl) (expandedRootCoordinates_after role n words)
    (expandedPrimeNatValues n x) t
  have hx : expandedAtomValues role n (fun i => (words i).map Sum.inl) (expandedPrimeNatValues n x) =
      fun i => ((words i).map x).prod := by
    funext i
    unfold expandedAtomValues
    rw [List.map_map]
    rfl
  rw [hx] at he
  have hw := (expandedRootRanges role n words ranges).weight_coefficient
    (expandedRootTemplate role n words childBound pivotBound) (expandedPrimeNatValues n x)
    t ht ψ hreal X lo hi hlo hhi
  rw [expandedPrimeNatValues_cast] at hw
  exact he.symm.trans hw

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordPrimeReplay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

structure HistoryPrimeCheck (σ V : Type*) where
  formula : HistoryFormula σ
  coordinate : V

noncomputable def HistoryPrimeCheck.Holds {σ V : Type*} (g : HistoryPrimeCheck σ V)
    (a : σ → ℤ) (prime : V → ℕ) : Prop :=
  (prime g.coordinate).Coprime (g.formula.integerValue a).natAbs

theorem HistoryFormula.integerValue_of_value {σ : Type*} (F : HistoryFormula σ)
    (a : σ → ℤ) (y : ℤ) (hy : F.value (fun i => (a i : ℚ)) = y) :
    F.integerValue a = y := by
  unfold integerValue
  rw [F.cleared.integer_value_cleared a y hy,
    Int.mul_ediv_cancel_left _ F.cleared.denominator_ne_zero]

inductive WordPrimeDecoration (V : Type*) : ℕ → Type _ where
  | leaf : WordPrimeDecoration V 0
  | node {n : ℕ} (coordinates : List V)
      (left right : WordPrimeDecoration V n) : WordPrimeDecoration V (n + 1)

noncomputable def WordPrimeDecoration.ValidAt {σ V : Type*} :
    {n : ℕ} → WordPrimeDecoration V n → WordTransferTemplate σ n →
      (σ → ℕ) → (V → ℕ) → FrequencyTree ℤ n → Prop
  | 0, .leaf, .leaf _, _, _, _ => True
  | n + 1, .node coordinates L R, .node d l r, x, prime, t =>
      let P := historyPivot (wordTransferSystem σ) ((WordTransferTemplate.node d l r).state x)
        t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
      (∀ v ∈ coordinates, (prime v).Coprime P) ∧
        L.ValidAt l (Function.update x d.target P) prime t.2.1 ∧
        R.ValidAt r (Function.update x d.target P) prime t.2.2

noncomputable def WordPrimeDecoration.checks {σ V : Type*} :
    {n : ℕ} → WordPrimeDecoration V n → WordTransferTemplate σ n →
      (t : FrequencyTree ℤ n) → NonzeroInternalFrequencies n t →
        (σ → HistoryFormula σ) → List (HistoryPrimeCheck σ V)
  | 0, .leaf, .leaf _, _, _, _ => []
  | n + 1, .node coordinates L R, .node d l r, t, ht, env =>
      let step := wordTransferStep d t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) ht.1
      let next := BranchingWordHistory.updatedFormulas step env
      coordinates.map (fun v => ⟨step.formula.bind env, v⟩) ++
        (L.checks l t.2.1 ht.2.1 next ++ R.checks r t.2.2 ht.2.2 next)

theorem wordTransfer_pivot_formula_value {σ : Type*} {n : ℕ}
    (d : WordTransferNode σ) (l r : WordTransferTemplate σ n) (x : σ → ℕ)
    (s v w : ℤ) (hs : s ≠ 0) (P : ℕ)
    (hp : ValidTransferNode (wordTransferSystem σ) ((WordTransferTemplate.node d l r).state x) s v w P)
    (env : σ → HistoryFormula σ) (a : σ → ℤ)
    (henv : ∀ i, (env i).value (fun j => (a j : ℚ)) = (x i : ℚ)) :
    ((wordTransferStep d s v w hs).formula.bind env).value (fun j => (a j : ℚ)) = (P : ℤ) := by
  have h := wordTransferUpdatedFormulas_nat d l r x s v w hs P hp env a henv d.target
  simpa only [BranchingWordHistory.updatedFormulas, wordTransferStep, Function.update_self,
    Int.cast_natCast] using h

theorem WordPrimeDecoration.checks_iff {σ V : Type*} {n : ℕ}
    (D : WordPrimeDecoration V n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
    (env : σ → HistoryFormula σ) (a : σ → ℤ) (x : σ → ℕ) (prime : V → ℕ)
    (henv : ∀ i, (env i).value (fun j => (a j : ℚ)) = (x i : ℚ))
    (hv : ValidTransferHistory (wordTransferSystem σ) n (template.state x) t) :
    (∀ g ∈ D.checks template t ht env, g.Holds a prime) ↔ D.ValidAt template x prime t := by
  induction template generalizing env x with
  | leaf word => cases D; simp only [checks, List.not_mem_nil, false_implies, implies_true, ValidAt]
  | @node n d l r ihL ihR =>
    cases D with
    | node coordinates L R =>
      obtain ⟨P, hp, hvL, hvR⟩ := hv
      have hu := wordTransferUpdatedFormulas_nat d l r x _ _ _ ht.1 P hp env a henv
      have hpv := wordTransfer_pivot_formula_value d l r x _ _ _ ht.1 P hp env a henv
      have hpi := HistoryFormula.integerValue_of_value _ a (P : ℤ) hpv
      simp only [checks, List.forall_mem_append, List.forall_mem_map, ValidAt,
        hp.historyPivot_eq, HistoryPrimeCheck.Holds, hpi, Int.natAbs_natCast]
      exact and_congr Iff.rfl
        (and_congr (ihL L t.2.1 ht.2.1 _ _ hu hvL) (ihR R t.2.2 ht.2.2 _ _ hu hvR))

def WordPrimeDecoration.count {V : Type*} : {n : ℕ} → WordPrimeDecoration V n → ℕ
  | 0, .leaf => 0
  | _ + 1, .node coordinates L R => coordinates.length + L.count + R.count

theorem WordPrimeDecoration.checks_length {σ V : Type*} {n : ℕ}
    (D : WordPrimeDecoration V n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (env : σ → HistoryFormula σ) :
    (D.checks template t ht env).length = D.count := by
  induction template generalizing env with
  | leaf word => cases D; rfl
  | node d l r ihL ihR =>
    cases D
    simp only [checks, count, List.length_append, List.length_map, ihL, ihR]
    omega


theorem WordPrimeDecoration.check_formula_mem {σ V : Type*} {n : ℕ}
    (D : WordPrimeDecoration V n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (env : σ → HistoryFormula σ) :
    ∀ g ∈ D.checks template t ht env,
      g.formula ∈ (template.branching t ht).pivotFormulas env := by
  induction template generalizing env with
  | leaf word => cases D; simp only [checks, List.not_mem_nil, false_implies, implies_true]
  | @node n d l r ihL ihR =>
    cases D with
    | node coordinates L R =>
      intro g hg
      change g ∈ coordinates.map _ ++ _ at hg
      change g.formula ∈ _ :: (_ ++ _)
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hg
        exact List.mem_cons_self
      · apply List.mem_cons_of_mem
        rcases List.mem_append.mp hg with hg | hg
        · exact List.mem_append_left _ (ihL L _ _ _ g hg)
        · exact List.mem_append_right _ (ihR R _ _ _ g hg)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordPrimeBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem WordPrimeDecoration.check_cost {σ V : Type*} {n : ℕ}
    (D : WordPrimeDecoration V n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) :
    ∀ g ∈ D.checks template t ht .prime, g.formula.cost ≤ B ^ (n + 1) := by
  intro g hg
  simpa only [Nat.one_mul] using
    (template.branching_formula_cost t ht B 1 hB le_rfl hwords .prime (fun _ => le_rfl)).2
      g.formula (D.check_formula_mem template t ht .prime g hg)

theorem WordPrimeDecoration.check_denominator {σ V : Type*} {n : ℕ}
    (D : WordPrimeDecoration V n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) :
    ∀ g ∈ D.checks template t ht .prime,
      g.formula.cleared.denominator ∣ (wordTransferFullPeriod n t B : ℤ) := by
  intro g hg
  have hd := (template.branching_denominator_period t ht B hB hwords 1 (one_dvd _)).2
    g.formula (D.check_formula_mem template t ht .prime g hg)
  simp only [mul_one] at hd
  exact hd.trans (by
    rw [wordTransferFullPeriod, Nat.cast_mul]
    exact dvd_mul_right _ _)

theorem WordPrimeDecoration.check_integer_value {σ V : Type*} {n : ℕ}
    (D : WordPrimeDecoration V n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
    (x : σ → ℕ) (hv : ValidTransferHistory (wordTransferSystem σ) n (template.state x) t) :
    ∀ g ∈ D.checks template t ht .prime,
      g.formula.value (fun i => (x i : ℚ)) = g.formula.integerValue (fun i => (x i : ℤ)) := by
  intro g hg
  have hi := (BranchingWordHistory.pivotFormulas_integral_iff (template.branching t ht)
    .prime (fun i => (x i : ℤ)) (fun i => (x i : ℤ))
    (by intro i; simp only [HistoryFormula.value_prime])).mpr
      (template.branching_valid x t ht hv)
  obtain ⟨z, hz⟩ := hi g.formula (D.check_formula_mem template t ht .prime g hg)
  rw [g.formula.integerValue_of_value _ z hz]
  simpa only [Int.cast_natCast] using hz

theorem WordTransferTemplate.pivot_inputsBounded {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (ht : NonzeroInternalFrequencies n t) (R : ℝ) (hR : 1 ≤ R)
    (hf : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ R)
    (env : σ → HistoryFormula σ) (henv : ∀ i, (env i).InputsBounded R) :
    ∀ F ∈ (template.branching t ht).pivotFormulas env, F.InputsBounded R := by
  induction template generalizing env with
  | leaf word => simp only [branching, BranchingWordHistory.pivotFormulas,
      List.not_mem_nil, false_implies, implies_true]
  | @node n d l r ihL ihR =>
    let step := wordTransferStep d t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) ht.1
    have hs : step.formula.InputsBounded R := step.formula_inputsBounded R hR
      (hf _ (List.mem_cons_of_mem _ (List.mem_append_left _ (frequencyRoot_mem_allFrequencyList n t.2.1))))
      (hf _ (List.mem_cons_of_mem _ (List.mem_append_right _ (frequencyRoot_mem_allFrequencyList n t.2.2))))
      (hf _ (List.mem_cons_self ..))
    have hp := step.formula.inputsBounded_bind env R hs henv
    have hu : ∀ i, (BranchingWordHistory.updatedFormulas step env i).InputsBounded R := by
      intro i
      by_cases hi : i = step.target
      · subst i
        simpa only [BranchingWordHistory.updatedFormulas, Function.update_self] using hp
      · simpa only [BranchingWordHistory.updatedFormulas, Function.update_of_ne hi] using henv i
    have hl := ihL t.2.1 ht.2.1
      (fun s hs => hf s (List.mem_cons_of_mem _ (List.mem_append_left _ hs))) _ hu
    have hr := ihR t.2.2 ht.2.2
      (fun s hs => hf s (List.mem_cons_of_mem _ (List.mem_append_right _ hs))) _ hu
    intro F hF
    change F ∈ step.formula.bind env :: (_ ++ _) at hF
    rcases List.mem_cons.mp hF with rfl | hF
    · exact hp
    · rcases List.mem_append.mp hF with hF | hF
      · exact hl F hF
      · exact hr F hF

def WordPrimeDecoration.CountBounded {V : Type*} (K : ℕ) :
    {n : ℕ} → WordPrimeDecoration V n → Prop
  | 0, .leaf => True
  | _ + 1, .node coordinates L R =>
      coordinates.length ≤ K ∧ L.CountBounded K ∧ R.CountBounded K

theorem WordPrimeDecoration.count_le {V : Type*} {n : ℕ}
    (D : WordPrimeDecoration V n) (K : ℕ) (hD : D.CountBounded K) :
    D.count ≤ K * (2 ^ n - 1) := by
  induction D with
  | leaf => simp only [count, pow_zero, Nat.sub_self, Nat.mul_zero, le_refl]
  | @node n coordinates L R ihL ihR =>
    have hL := ihL hD.2.1
    have hR := ihR hD.2.2
    have hp := Nat.one_le_two_pow (n := n)
    change coordinates.length + L.count + R.count ≤ K * (2 ^ (n + 1) - 1)
    rw [pow_succ]
    have he : 2 ^ n * 2 - 1 = (2 ^ n - 1) * 2 + 1 := by omega
    rw [he]
    nlinarith only [hD.1, hL, hR]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordPrimeCheckBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def WordPrimeDecoration.checkAt {σ V : Type*} {n : ℕ}
    (D : WordPrimeDecoration V n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
    (i : Fin D.count) : HistoryPrimeCheck σ V :=
  (D.checks template t ht .prime)[i.val]'(by rw [D.checks_length]; exact i.isLt)

theorem WordPrimeDecoration.checkAt_mem {σ V : Type*} {n : ℕ}
    (D : WordPrimeDecoration V n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (i : Fin D.count) :
    D.checkAt template t ht i ∈ D.checks template t ht .prime := List.getElem_mem _

theorem WordPrimeDecoration.checkAt_all {σ V : Type*} {n : ℕ}
    (D : WordPrimeDecoration V n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
    (a : σ → ℤ) (prime : V → ℕ) :
    (∀ i, (D.checkAt template t ht i).Holds a prime) ↔
      ∀ g ∈ D.checks template t ht .prime, g.Holds a prime := by
  constructor
  · intro h g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    have hi' : i < D.count := by rwa [D.checks_length] at hi
    exact h ⟨i, hi'⟩
  · intro h i
    exact h _ (D.checkAt_mem template t ht i)


theorem word_prime_checks_bound
    {A : Type*} [Fintype A] [Nonempty A] {m n : ℕ}
    (prime : A → ℕ) (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (D : WordPrimeDecoration (Fin (m + 1)) n)
    (template : WordTransferTemplate (ExpandedScheduledVariable (Fin (m + 1)) n) n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B)
    (μ : Fin (m + 1) → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (hmass : ∀ i, ∑ a, μ i a = 1)
    (α β V R : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hV : 0 < V) (hR : 3 ≤ R)
    (hmax : ∀ i a, μ i a ≤ α) (hpmax : ∀ i a, μ i a ≤ β)
    (hlower : ∀ a, V ≤ Real.log (prime a : ℝ)) (hupper : ∀ a, (prime a : ℝ) ≤ R)
    (hfreq : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ R)
    (hsmall : ∀ a, ∀ s ∈ allFrequencyList n t, 0 < s.natAbs ∧ s.natAbs < prime a)
    (W : (Fin (m + 1) → A) → ℂ) (C δ : ℝ)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hW : ∀ x, ‖W x‖ ≤ C)
    (hvalid : ∀ x, W x ≠ 0 → ValidTransferHistory
      (wordTransferSystem (ExpandedScheduledVariable (Fin (m + 1)) n)) n
      (template.state (expandedPrimeNatValues n (fun i => prime (x i)))) t)
    (hcancel : ‖∑ x, (productPrior μ x : ℂ) * W x‖ ≤ δ) :
    ‖∑ x, (productPrior μ x : ℂ) *
      (if ∀ g ∈ D.checks template t ht .prime,
          g.Holds (expandedPrimeValues n (fun i => (prime (x i) : ℤ))) (fun i => prime (x i))
        then W x else 0)‖ ≤
      δ + C * (D.count : ℝ) * (B ^ (n + 1) : ℕ) * (α + Real.log R / V * β) := by
  let G := D.checkAt template t ht
  let F := fun i => (G i).formula.originalPrimes
  let coord := fun i => (G i).coordinate
  let y := fun i (x : Fin (m + 1) → A) =>
    (G i).formula.integerValue (expandedPrimeValues n (fun k => (prime (x k) : ℤ)))
  have hmem i := D.checkAt_mem template t ht i
  have hinputs i : (F i).InputsBounded R :=
    (G i).formula.originalPrimes_inputs R (by linarith)
      (template.pivot_inputsBounded t ht R (by linarith) hfreq .prime (fun _ => trivial)
        _ (D.check_formula_mem template t ht .prime _ (hmem i)))
  have hv (x : Fin (m + 1) → A) (hw : W x ≠ 0) (i : Fin D.count) :
      (F i).value (fun k => (prime (x k) : ℚ)) = y i x ∧
        ¬prime (x (coord i)) ∣ (F i).cleared.denominator.natAbs := by
    constructor
    · have hi := D.check_integer_value template t ht
        (expandedPrimeNatValues n (fun k => prime (x k))) (hvalid x hw) _ (hmem i)
      rw [expandedPrimeNatValues_cast] at hi
      have hq : (fun k => (expandedPrimeNatValues n (fun j => prime (x j)) k : ℚ)) =
          (fun k => (expandedPrimeValues n (fun j => (prime (x j) : ℤ)) k : ℚ)) := by
        funext k
        cases k <;> rfl
      rw [hq] at hi
      exact ((G i).formula.originalPrimes_value _).trans hi
    · have hd := D.check_denominator template t ht B hB hwords _ (hmem i)
      have hdN : (G i).formula.cleared.denominator.natAbs ∣ wordTransferFullPeriod n t B := by
        simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
      have hp := prime_coprime_wordTransferFullPeriod n t B (prime (x (coord i)))
        (hprime _) (hsmall _)
      change ¬prime (x (coord i)) ∣ (G i).formula.originalPrimes.cleared.denominator.natAbs
      rw [HistoryFormula.originalPrimes_denominator]
      exact (hprime _).coprime_iff_not_dvd.mp (hp.of_dvd_right hdN)
  have hh := reconstructed_coprimality_bound prime hpInj hprime F coord y μ hμ hmass
    α V R (fun _ => β) hα (fun _ => hβ) hV hR hmax
    (fun i a => hpmax (coord i) a) hlower hupper hinputs W C δ hC hδ hW hv hcancel
  have he (x : Fin (m + 1) → A) :
      (∀ i, (prime (x (coord i))).Coprime (y i x).natAbs) ↔
        ∀ g ∈ D.checks template t ht .prime,
          g.Holds (expandedPrimeValues n (fun k => (prime (x k) : ℤ))) (fun k => prime (x k)) := by
    simpa only [G, coord, y, HistoryPrimeCheck.Holds] using
      D.checkAt_all template t ht (expandedPrimeValues n (fun k => (prime (x k) : ℤ)))
        (fun k => prime (x k))
  simp_rw [he] at hh
  apply hh.trans
  apply add_le_add le_rfl
  have hnonneg : 0 ≤ α + Real.log R / V * β :=
    (add_nonneg) hα (mul_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hV.le) hβ)
  have hs : (∑ i : Fin D.count, ((F i).cost : ℝ) * (α + Real.log R / V * β)) ≤
      (D.count : ℝ) * (B ^ (n + 1) : ℕ) * (α + Real.log R / V * β) := by
    calc
      _ ≤ ∑ _i : Fin D.count, (B ^ (n + 1) : ℕ) * (α + Real.log R / V * β) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_right _ hnonneg
        exact_mod_cast (show (F i).cost ≤ B ^ (n + 1) by
          rw [HistoryFormula.originalPrimes_cost]
          exact D.check_cost template t ht B hB hwords _ (hmem i))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; ring
  exact (mul_le_mul_of_nonneg_left hs hC).trans_eq (by ring)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeWordCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann.WordFourierParameters

open scoped Classical

noncomputable def primeUnitRangedCoefficient {V : Type*} {n : ℕ} (p : WordFourierParameters n)
    (C : WordPrimeDecoration V n)
    (U D : WordRangeDecoration (ExpandedScheduledVariable V n) n)
    (template : WordTransferTemplate (ExpandedScheduledVariable V n) n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (x : V → ℕ) : ℂ :=
  if ∀ g ∈ C.checks template t ht .prime,
      g.Holds (expandedPrimeValues n (fun i => (x i : ℤ))) x then
    p.unitRangedCoefficient U D template t ht (expandedPrimeValues n (fun i => (x i : ℤ)))
  else 0

theorem primeUnitRangedCoefficient_norm {V : Type*} {n : ℕ} (p : WordFourierParameters n)
    (C : WordPrimeDecoration V n)
    (U D : WordRangeDecoration (ExpandedScheduledVariable V n) n)
    (template : WordTransferTemplate (ExpandedScheduledVariable V n) n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (x : V → ℕ) :
    ‖p.primeUnitRangedCoefficient C U D template t ht x‖ ≤
      (SchwartzMap.seminorm ℝ 0 0 p.profile) ^ (2 ^ n) := by
  unfold primeUnitRangedCoefficient
  split_ifs
  · exact p.unitRangedCoefficient_norm U D template t ht _
  · simpa only [norm_zero] using pow_nonneg
      ((norm_nonneg (p.profile 0)).trans (p.profile.norm_le_seminorm ℝ 0)) (2 ^ n)

theorem primeUnitRangedCoefficient_nat {V : Type*} {n : ℕ} (p : WordFourierParameters n)
    (C : WordPrimeDecoration V n)
    (U D : WordRangeDecoration (ExpandedScheduledVariable V n) n)
    (template : WordTransferTemplate (ExpandedScheduledVariable V n) n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (x : V → ℕ) :
    p.primeUnitRangedCoefficient C U D template t ht x =
      (if C.ValidAt template (expandedPrimeNatValues n x) x t then 1 else 0) *
        p.unitRangedCoefficient U D template t ht (expandedPrimeValues n (fun i => (x i : ℤ))) := by
  by_cases hv : ValidTransferHistory (wordTransferSystem (ExpandedScheduledVariable V n)) n
      (template.state (expandedPrimeNatValues n x)) t
  · have he := C.checks_iff template t ht .prime
      (expandedPrimeValues n (fun i => (x i : ℤ))) (expandedPrimeNatValues n x) x
      (by intro i; simp only [HistoryFormula.value_prime]; cases i <;>
        simp only [expandedPrimeValues, expandedPrimeNatValues, Int.cast_natCast, Int.cast_one, Nat.cast_one]) hv
    unfold primeUnitRangedCoefficient
    simp only [he]
    split_ifs <;> simp only [one_mul, zero_mul]
  · have hz : p.unitRangedCoefficient U D template t ht
        (expandedPrimeValues n (fun i => (x i : ℤ))) = 0 := by
      rw [← expandedPrimeNatValues_cast]
      simp only [unitRangedCoefficient, rangedCoefficient,
        p.coefficient_eq_zero_of_not_valid template t ht _ hv, mul_zero]
    simp only [primeUnitRangedCoefficient, hz, ite_self, mul_zero]

end Ostmann.WordFourierParameters

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordRootRange.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def WordRangeDecoration.prependRoot {σ : Type*} (r : WordRange σ) :
    {n : ℕ} → WordRangeDecoration σ n → WordRangeDecoration σ n
  | 0, .leaf ranges => .leaf (r :: ranges)
  | _ + 1, .node ranges L R => .node (r :: ranges) L R

theorem WordRangeDecoration.prependRoot_count {σ : Type*} {n : ℕ}
    (r : WordRange σ) (D : WordRangeDecoration σ n) :
    (D.prependRoot r).count = D.count + 1 := by
  cases D with
  | leaf ranges => simp only [prependRoot, count, List.length_cons]
  | node ranges L R => simp only [prependRoot, count, List.length_cons]; omega

theorem WordRangeDecoration.prependRoot_bounded {σ : Type*} {n B : ℕ}
    (r : WordRange σ) (D : WordRangeDecoration σ n)
    (hr : r.word.length + 1 ≤ B) (hD : D.WordsBounded B) :
    (D.prependRoot r).WordsBounded B := by
  cases D with
  | leaf ranges =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hr
    · exact hD q hq
  | node ranges L R =>
    refine ⟨?_, hD.2.1, hD.2.2⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hr
    · exact hD.1 q hq

theorem WordRangeDecoration.prependRoot_formulas {σ : Type*} {n : ℕ}
    (r : WordRange σ) (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (env : σ → HistoryFormula σ) :
    (D.prependRoot r).formulas template t ht env =
      r.toHistory env :: D.formulas template t ht env := by
  cases template <;> cases D <;> rfl

theorem WordFourierParameters.primeUnitRangedCoefficient_prependRoot {V : Type*} {n : ℕ}
    (f : WordFourierParameters n) (C : WordPrimeDecoration V n)
    (U D : WordRangeDecoration (ExpandedScheduledVariable V n) n)
    (r : WordRange (ExpandedScheduledVariable V n))
    (template : WordTransferTemplate (ExpandedScheduledVariable V n) n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (x : V → ℕ) :
    f.primeUnitRangedCoefficient C U (D.prependRoot r) template t ht x =
      (if (r.toHistory .prime).Holds (expandedPrimeValues n (fun i => (x i : ℤ))) then
        f.primeUnitRangedCoefficient C U D template t ht x else 0) := by
  simp only [primeUnitRangedCoefficient, unitRangedCoefficient, rangedCoefficient,
    WordRangeDecoration.prependRoot_formulas, List.forall_mem_cons]
  split_ifs <;> simp_all


theorem rangedWordTransferPairBound_root_endpoints {σ : Type*} {n : ℕ}
    (template template' : WordTransferTemplate σ n) (D D' : WordRangeDecoration σ n)
    (r r' : WordRange σ) (t t' : FrequencyTree ℤ n)
    (ht : NonzeroInternalFrequencies n t) (ht' : NonzeroInternalFrequencies n t')
    (B : ℕ) (f f' : WordFourierParameters n) (A E : ℕ)
    (P Q : Finset ℕ) (lower : ℝ) (Bq : ℕ) :
    rangedWordTransferPairBound template template' (D.prependRoot r) D' t t' ht ht' B f f' A E P Q lower Bq =
      rangedWordTransferPairBound template template' (D.prependRoot r') D' t t' ht ht' B f f' A E P Q lower Bq := by
  simp only [rangedWordTransferPairBound, WordRangeDecoration.prependRoot_count]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalProductRange.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def originalProductRange {V : Type*} (w : List V) (n : ℕ) (lo hi : ℝ) :
    WordRange (ExpandedScheduledVariable V n) := ⟨w.map Sum.inl, lo, hi⟩

theorem originalProductRange_holds {V : Type*} (w : List V) (n : ℕ) (lo hi : ℝ) (x : V → ℕ) :
    ((originalProductRange w n lo hi).toHistory .prime).Holds
        (expandedPrimeValues n (fun i => (x i : ℤ))) ↔
      lo ≤ ((w.map x).prod : ℝ) ∧ ((w.map x).prod : ℝ) ≤ hi := by
  have he := WordRange.toHistory_holds (originalProductRange w n lo hi) .prime
    (expandedPrimeValues n (fun i => (x i : ℤ))) (expandedPrimeNatValues n x)
    (by
      intro i
      cases i <;> simp only [HistoryFormula.value_prime, expandedPrimeValues,
        expandedPrimeNatValues, Int.cast_natCast, Int.cast_one, Nat.cast_one])
  rw [he]
  simp only [WordRange.Holds, originalProductRange, List.map_map, Function.comp_def,
    expandedPrimeNatValues, Set.mem_Icc]

theorem primeUnitRangedCoefficient_originalProductRange {V : Type*} {n : ℕ}
    (f : WordFourierParameters n) (C : WordPrimeDecoration V n)
    (U D : WordRangeDecoration (ExpandedScheduledVariable V n) n)
    (w : List V) (lo hi : ℝ)
    (template : WordTransferTemplate (ExpandedScheduledVariable V n) n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (x : V → ℕ) :
    f.primeUnitRangedCoefficient C U (D.prependRoot (originalProductRange w n lo hi)) template t ht x =
      if lo ≤ ((w.map x).prod : ℝ) ∧ ((w.map x).prod : ℝ) ≤ hi then
        f.primeUnitRangedCoefficient C U D template t ht x else 0 := by
  simpa only [originalProductRange_holds] using
    f.primeUnitRangedCoefficient_prependRoot C U D (originalProductRange w n lo hi) template t ht x

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ExpandedUnitReplay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem ScheduleAtomRange.toWord_coprime {I σ : Type*} {role : I → CopyScheduleRole} {n : ℕ}
    (r : ScheduleAtomRange role n) (current : CopyScheduleAtoms role n → List σ) (x : σ → ℕ) (m : ℕ) :
    (((r.toWord current).word.map x).prod).Coprime m ↔
      ((r.atoms.map (expandedAtomValues role n current x)).prod).Coprime m := by
  change (((r.atoms.flatMap current).map x).prod).Coprime m ↔ _
  rw [list_flatMap_product]
  rfl

noncomputable def scheduleAtomUnitsValid {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (n : ℕ) → List (ScheduleAtomRange role n)) :
    (n : ℕ) → (CopyScheduleAtoms role n → ℕ) → FrequencyTree ℤ n → Prop
  | 0, x, v => ∀ r ∈ ranges 0, ((r.atoms.map x).prod).Coprime v.natAbs
  | n + 1, x, t =>
      let P := historyPivot (scheduleAtomSystem role childBound pivotBound) ⟨n + 1, x⟩
        t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
      (∀ r ∈ ranges (n + 1), ((r.atoms.map x).prod).Coprime t.1.natAbs) ∧
        scheduleAtomUnitsValid role childBound pivotBound ranges n (reverseCopyLabelMap role n true P x) t.2.1 ∧
        scheduleAtomUnitsValid role childBound pivotBound ranges n (reverseCopyLabelMap role n false P x) t.2.2

theorem expandedScheduleUnits_valid_iff {I α : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (n : ℕ) → List (ScheduleAtomRange role n))
    (depth n : ℕ) (hn : n ≤ depth) (path : List Bool)
    (current : CopyScheduleAtoms role n → List (ExpandedScheduledVariable α depth))
    (hc : ∀ i v, v ∈ current i → ExpandedCoordinateAfter n v)
    (x : ExpandedScheduledVariable α depth → ℕ) (t : FrequencyTree ℤ n) :
    (expandedScheduleRanges role (expandedPivotAddress α depth) ranges n path current).UnitsAt
        (expandedScheduledTemplate role (expandedPivotAddress α depth) childBound pivotBound n path current) x t ↔
      scheduleAtomUnitsValid role childBound pivotBound ranges n (expandedAtomValues role n current x) t := by
  induction n generalizing path x with
  | zero =>
    simp only [expandedScheduleRanges, expandedScheduledTemplate, WordRangeDecoration.UnitsAt,
      scheduleAtomUnitsValid, List.forall_mem_map]
    exact forall₂_congr fun r _ => r.toWord_coprime current x t.natAbs
  | succ n ih =>
    let P := historyPivot (scheduleAtomSystem role childBound pivotBound)
      ⟨n + 1, expandedAtomValues role (n + 1) current x⟩
      t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
    have hn' : n ≤ depth := by omega
    have hL := ih hn' (true :: path)
      (reverseCopyLabelMap role n true [expandedPivotAddress α depth n path] current)
      (reverseExpandedCoordinates_after role depth n hn' true path current hc)
      (Function.update x (expandedPivotAddress α depth n path) P) t.2.1
    have hR := ih hn' (false :: path)
      (reverseCopyLabelMap role n false [expandedPivotAddress α depth n path] current)
      (reverseExpandedCoordinates_after role depth n hn' false path current hc)
      (Function.update x (expandedPivotAddress α depth n path) P) t.2.2
    rw [expanded_schedule_child_state role depth n hn' true path current hc x P] at hL
    rw [expanded_schedule_child_state role depth n hn' false path current hc x P] at hR
    have hp := expanded_schedule_pivot_eq role (expandedPivotAddress α depth)
      childBound pivotBound n path current x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
    dsimp only [expandedScheduledTemplate] at hp
    simp only [expandedScheduleRanges, expandedScheduledTemplate, WordRangeDecoration.UnitsAt,
      hp, scheduleAtomUnitsValid, List.forall_mem_map]
    apply and_congr (forall₂_congr fun r _ => r.toWord_coprime current x t.1.natAbs)
    apply and_congr
    · convert hL using 2
      congr 2
      exact Subsingleton.elim _ _
    · convert hR using 2
      congr 2
      exact Subsingleton.elim _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduleInheritedCoprime.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem schedule_pivot_coprime_all {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) (x : CopyScheduleAtoms role (n + 1) → ℕ)
    (P : ℕ) (s v w : ℤ)
    (hpair : Pairwise (fun i j => (x i).Coprime (x j)))
    (hleft : (∏ i : CopyScheduleH role n, x ⟨.inl (true, i.val), i.property⟩).Coprime v.natAbs)
    (hright : (∏ i : CopyScheduleH role n, x ⟨.inl (false, i.val), i.property⟩).Coprime w.natAbs)
    (hrel : v * (∏ i : CopyScheduleH role n, (x ⟨.inl (false, i.val), i.property⟩ : ℤ)) -
      w * (∏ i : CopyScheduleH role n, (x ⟨.inl (true, i.val), i.property⟩ : ℤ)) = s * P)
    (hY : ∀ i : CopyScheduleY role n, P.Coprime (x ⟨.inr i.val, i.property⟩)) :
    ∀ i, P.Coprime (x i) := by
  let L := ∏ i : CopyScheduleH role n, x ⟨.inl (true, i.val), i.property⟩
  let R := ∏ i : CopyScheduleH role n, x ⟨.inl (false, i.val), i.property⟩
  have hLR : L.Coprime R := Nat.coprime_fintype_prod_left_iff.mpr (fun i =>
    Nat.coprime_fintype_prod_right_iff.mpr (fun j => hpair (by
      intro h
      have he := congrArg Subtype.val h
      cases congrArg Prod.fst (Sum.inl.inj he))))
  have hv : IsCoprime v (L : ℤ) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    change Nat.gcd v.natAbs L = 1
    exact hleft.symm
  have hw : IsCoprime w (R : ℤ) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    change Nat.gcd w.natAbs R = 1
    exact hright.symm
  have hr : v * (R : ℤ) - w * (L : ℤ) = s * 1 * (P : ℤ) := by
    simpa only [L, R, Nat.cast_prod, mul_one] using hrel
  have hcop := (reversal_inherited_coprime v w (L : ℤ) (R : ℤ) s 1 P
    hLR.isCoprime hv hw hr).1
  have hP : P.Coprime (L * R) := Nat.isCoprime_iff_coprime.mp (by
    simpa only [Nat.cast_mul] using hcop)
  have hPL := Nat.coprime_fintype_prod_right_iff.mp (Nat.coprime_mul_iff_right.mp hP).1
  have hPR := Nat.coprime_fintype_prod_right_iff.mp (Nat.coprime_mul_iff_right.mp hP).2
  intro i
  rcases i with ⟨i, hi⟩
  cases i with
  | inl p =>
    rcases p with ⟨b, i⟩
    cases b
    · exact hPR ⟨i, hi⟩
    · exact hPL ⟨i, hi⟩
  | inr i => exact hY ⟨i, hi⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ReverseCopyCoprime.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem CopyScheduleRole.erasedAt_eq_true_iff (r : CopyScheduleRole) (n : ℕ) :
    r.erasedAt n = true ↔ r = .pivot n := by
  cases r <;> simp [erasedAt, eq_comm]

theorem erased_schedule_atoms_unique {I : Type*} (role : I → CopyScheduleRole) (n : ℕ)
    (hu : ∀ a b, role a = .pivot n → role b = .pivot n → a = b)
    (i j : CopyScheduleAtoms role n)
    (hi : (copyScheduleRole role n i.val).erasedAt n = true)
    (hj : (copyScheduleRole role n j.val).erasedAt n = true) : i = j := by
  obtain ⟨_, a, ha, hea⟩ := surviving_pivot_is_positive role n n i.val i.property
    ((CopyScheduleRole.erasedAt_eq_true_iff _ _).mp hi)
  obtain ⟨_, b, hb, heb⟩ := surviving_pivot_is_positive role n n j.val j.property
    ((CopyScheduleRole.erasedAt_eq_true_iff _ _).mp hj)
  apply Subtype.ext
  rw [hea, heb, hu a b ha hb]

theorem reverseCopyLabelMap_pairwise_coprime {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (P : ℕ) (x : CopyScheduleAtoms role (n + 1) → ℕ)
    (hu : ∀ a c, role a = .pivot n → role c = .pivot n → a = c)
    (hpair : Pairwise (fun i j => (x i).Coprime (x j)))
    (hP : ∀ i, P.Coprime (x i)) :
    Pairwise (fun i j => (reverseCopyLabelMap role n b P x i).Coprime
      (reverseCopyLabelMap role n b P x j)) := by
  intro i j hij
  unfold reverseCopyLabelMap
  split_ifs with hic hjc hje hie hjc hje hjc hje
  · apply hpair
    intro he
    apply hij
    apply Subtype.ext
    exact (Prod.mk.inj (Sum.inl.inj (congrArg Subtype.val he))).2
  · exact (hP _).symm
  · apply hpair
    intro he
    have hv := congrArg Subtype.val he
    cases hv
  · exact hP _
  · exact False.elim (hij (erased_schedule_atoms_unique role n hu i j hie hje))
  · exact hP _
  · apply hpair
    intro he
    have hv := congrArg Subtype.val he
    cases hv
  · exact (hP _).symm
  · apply hpair
    intro he
    apply hij
    exact Subtype.ext (Sum.inr.inj (congrArg Subtype.val he))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ExpandedPrimeReplay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

noncomputable def expandedYPrimeCoordinates {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (depth n : ℕ)
    (current : CopyScheduleAtoms role (n + 1) → List (ExpandedScheduledVariable V depth)) : List V :=
  (Finset.univ.toList : List (CopyScheduleY role n)).flatMap
    (expandedYPrimeWord role depth n current)

theorem expandedYPrimeCoordinates_coprime {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (depth n : ℕ)
    (current : CopyScheduleAtoms role (n + 1) → List (ExpandedScheduledVariable V depth))
    (hc : ExpandedActualCoordinates role depth (n + 1) current)
    (x : ExpandedScheduledVariable V depth → ℕ) (prime : V → ℕ)
    (hx : ∀ v, x (.inl v) = prime v) (P : ℕ) :
    (∀ v ∈ expandedYPrimeCoordinates role depth n current, (prime v).Coprime P) ↔
      ∀ i : CopyScheduleY role n,
        (expandedAtomValues role (n + 1) current x ⟨.inr i.val, i.property⟩).Coprime P := by
  have he (i : CopyScheduleY role n) :
      ((expandedYPrimeWord role depth n current i).map prime).prod =
        expandedAtomValues role (n + 1) current x ⟨.inr i.val, i.property⟩ := by
    rw [← expandedYPrimeWord_product role depth n current hc i x]
    congr 1
    exact List.map_congr_left (fun v _ => (hx v).symm)
  constructor
  · intro h i
    rw [← he i, Nat.coprime_list_prod_left_iff]
    intro p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    exact h v (List.mem_flatMap.mpr ⟨i, by simp, hv⟩)
  · intro h v hv
    obtain ⟨i, _, hv⟩ := List.mem_flatMap.mp hv
    have hi := h i
    rw [← he i, Nat.coprime_list_prod_left_iff] at hi
    exact hi _ (List.mem_map.mpr ⟨v, hv, rfl⟩)

noncomputable def expandedSchedulePrimes {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (depth : ℕ) :
    (n : ℕ) → List Bool →
      (CopyScheduleAtoms role n → List (ExpandedScheduledVariable V depth)) → WordPrimeDecoration V n
  | 0, _, _ => .leaf
  | n + 1, path, current => .node (expandedYPrimeCoordinates role depth n current)
      (expandedSchedulePrimes role depth n (true :: path)
        (reverseCopyLabelMap role n true [expandedPivotAddress V depth n path] current))
      (expandedSchedulePrimes role depth n (false :: path)
        (reverseCopyLabelMap role n false [expandedPivotAddress V depth n path] current))

noncomputable def scheduleAtomCoprimalitiesValid {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ) :
    (n : ℕ) → (CopyScheduleAtoms role n → ℕ) → FrequencyTree ℤ n → Prop
  | 0, _, _ => True
  | n + 1, x, t =>
      let P := historyPivot (scheduleAtomSystem role childBound pivotBound) ⟨n + 1, x⟩
        t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
      (∀ i : CopyScheduleY role n, (x ⟨.inr i.val, i.property⟩).Coprime P) ∧
        scheduleAtomCoprimalitiesValid role childBound pivotBound n
          (reverseCopyLabelMap role n true P x) t.2.1 ∧
        scheduleAtomCoprimalitiesValid role childBound pivotBound n
          (reverseCopyLabelMap role n false P x) t.2.2

theorem expandedSchedulePrimes_valid_iff {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (depth n : ℕ) (hn : n ≤ depth) (path : List Bool)
    (current : CopyScheduleAtoms role n → List (ExpandedScheduledVariable V depth))
    (hc : ∀ i v, v ∈ current i → ExpandedCoordinateAfter n v)
    (ha : ExpandedActualCoordinates role depth n current)
    (x : ExpandedScheduledVariable V depth → ℕ) (prime : V → ℕ)
    (hx : ∀ v, x (.inl v) = prime v) (t : FrequencyTree ℤ n) :
    (expandedSchedulePrimes role depth n path current).ValidAt
        (expandedScheduledTemplate role (expandedPivotAddress V depth) childBound pivotBound n path current)
        x prime t ↔
      scheduleAtomCoprimalitiesValid role childBound pivotBound n
        (expandedAtomValues role n current x) t := by
  induction n generalizing path x with
  | zero => rfl
  | succ n ih =>
    let P := historyPivot (scheduleAtomSystem role childBound pivotBound)
      ⟨n + 1, expandedAtomValues role (n + 1) current x⟩
      t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
    have hn' : n ≤ depth := by omega
    have hx' (v : V) :
        Function.update x (expandedPivotAddress V depth n path) P (.inl v) = prime v := by
      simpa only [expandedPivotAddress, Function.update_of_ne (Sum.inl_ne_inr)] using hx v
    have hL := ih hn' (true :: path)
      (reverseCopyLabelMap role n true [expandedPivotAddress V depth n path] current)
      (reverseExpandedCoordinates_after role depth n hn' true path current hc)
      (reverseExpandedActualCoordinates role depth n true _ current ha)
      (Function.update x (expandedPivotAddress V depth n path) P) hx' t.2.1
    have hR := ih hn' (false :: path)
      (reverseCopyLabelMap role n false [expandedPivotAddress V depth n path] current)
      (reverseExpandedCoordinates_after role depth n hn' false path current hc)
      (reverseExpandedActualCoordinates role depth n false _ current ha)
      (Function.update x (expandedPivotAddress V depth n path) P) hx' t.2.2
    rw [expanded_schedule_child_state role depth n hn' true path current hc x P] at hL
    rw [expanded_schedule_child_state role depth n hn' false path current hc x P] at hR
    have hp := expanded_schedule_pivot_eq role (expandedPivotAddress V depth)
      childBound pivotBound n path current x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
    dsimp only [expandedScheduledTemplate] at hp
    simp only [expandedSchedulePrimes, expandedScheduledTemplate, WordPrimeDecoration.ValidAt,
      hp, scheduleAtomCoprimalitiesValid]
    apply and_congr (expandedYPrimeCoordinates_coprime role depth n current ha x prime hx P)
    apply and_congr
    · convert hL using 2
      congr 2
      exact Subsingleton.elim _ _
    · convert hR using 2
      congr 2
      exact Subsingleton.elim _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ExpandedPrimeCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem expandedYPrimeCoordinates_length {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (depth n M : ℕ)
    (current : CopyScheduleAtoms role (n + 1) → List (ExpandedScheduledVariable V depth))
    (hc : ∀ i, (current i).length ≤ M) :
    (expandedYPrimeCoordinates role depth n current).length ≤
      3 ^ n * Fintype.card I * M := by
  have hY : Fintype.card (CopyScheduleY role n) ≤ 3 ^ n * Fintype.card I := by
    rw [← copyScheduleVertex_card n]
    exact Fintype.card_subtype_le _
  apply (list_flatMap_length_bound _ _ M (fun i _ =>
    (expandedOriginalWord_length _).trans (hc ⟨.inr i.val, i.property⟩))).trans
  simpa only [Finset.length_toList, Finset.card_univ] using Nat.mul_le_mul_right M hY

theorem expandedSchedulePrimes_count_bounded {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (depth n M : ℕ) (hn : n ≤ depth) (hM : 1 ≤ M)
    (path : List Bool)
    (current : CopyScheduleAtoms role n → List (ExpandedScheduledVariable V depth))
    (hc : ∀ i, (current i).length ≤ M) :
    (expandedSchedulePrimes role depth n path current).CountBounded
      (3 ^ depth * Fintype.card I * M) := by
  induction n generalizing path with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ih (by omega) _ _ (reverseCopyLabelMap_list_length role n true _ current M hM hc),
      ih (by omega) _ _ (reverseCopyLabelMap_list_length role n false _ current M hM hc)⟩
    exact (expandedYPrimeCoordinates_length role depth n M current hc).trans
      (Nat.mul_le_mul_right M (Nat.mul_le_mul_right (Fintype.card I)
        (Nat.pow_le_pow_right (by omega) (by omega))))

theorem expandedRootPrimes_count {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n M : ℕ) (hM : 1 ≤ M)
    (words : CopyScheduleAtoms role n → List V) (hw : ∀ i, (words i).length ≤ M) :
    (expandedSchedulePrimes role n n [] (fun i => (words i).map Sum.inl)).count ≤
      (3 ^ n * Fintype.card I * M) * (2 ^ n - 1) := by
  exact WordPrimeDecoration.count_le _ _
    (expandedSchedulePrimes_count_bounded role n n M le_rfl hM [] _
      (fun i => by simpa only [List.length_map] using hw i))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TopPrimeSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

inductive TopPrimeCondition (V : Type*) where
  | distinct (left right : V)
  | external (coordinate : V) (value : ℤ)

def TopPrimeCondition.coordinate {V : Type*} : TopPrimeCondition V → V
  | .distinct a _ => a
  | .external a _ => a

def TopPrimeCondition.formula {V : Type*} : TopPrimeCondition V → HistoryFormula V
  | .distinct _ b => .prime b
  | .external _ N => .external N

def TopPrimeCondition.target {V : Type*} : TopPrimeCondition V → (V → ℕ) → ℤ
  | .distinct _ b, x => x b
  | .external _ N, _ => N

def TopPrimeCondition.Holds {V : Type*} (g : TopPrimeCondition V) (x : V → ℕ) : Prop :=
  (x g.coordinate).Coprime (g.target x).natAbs

theorem TopPrimeCondition.distinct_holds_iff {V : Type*} (a b : V) (x : V → ℕ)
    (ha : (x a).Prime) (hb : (x b).Prime) :
    (TopPrimeCondition.distinct a b).Holds x ↔ x a ≠ x b := by
  simpa only [Holds, coordinate, target, Int.natAbs_natCast] using Nat.coprime_primes ha hb

theorem TopPrimeCondition.formula_value {V : Type*} (g : TopPrimeCondition V) (x : V → ℕ) :
    g.formula.value (fun i => (x i : ℚ)) = g.target x := by
  cases g <;> simp only [formula, target, HistoryFormula.value_prime,
    HistoryFormula.value_external, Int.cast_natCast]

theorem TopPrimeCondition.formula_cost {V : Type*} (g : TopPrimeCondition V) :
    g.formula.cost = 1 := by cases g <;> rfl

theorem TopPrimeCondition.formula_denominator {V : Type*} (g : TopPrimeCondition V) :
    g.formula.cleared.denominator = 1 := by cases g <;> rfl

def TopPrimeCondition.Bounded {V : Type*} (R : ℝ) : TopPrimeCondition V → Prop
  | .distinct _ _ => True
  | .external _ N => |(N : ℝ)| ≤ R

theorem TopPrimeCondition.formula_inputs {V : Type*} (g : TopPrimeCondition V)
    (R : ℝ) (hg : g.Bounded R) : g.formula.InputsBounded R := by
  cases g <;> exact hg


theorem top_prime_support_bound {A J : Type*} [Fintype A] [Nonempty A] [Fintype J] {m : ℕ}
    (prime : A → ℕ) (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (checks : J → TopPrimeCondition (Fin (m + 1)))
    (μ : Fin (m + 1) → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (hmass : ∀ i, ∑ a, μ i a = 1)
    (α V R : ℝ) (hα : 0 ≤ α) (hV : 0 < V) (hR : 3 ≤ R)
    (hmax : ∀ i a, μ i a ≤ α)
    (hlower : ∀ a, V ≤ Real.log (prime a : ℝ)) (hupper : ∀ a, (prime a : ℝ) ≤ R)
    (hbound : ∀ j, (checks j).Bounded R)
    (W : (Fin (m + 1) → A) → ℂ) (B δ : ℝ)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hW : ∀ x, ‖W x‖ ≤ B)
    (hcancel : ‖∑ x, (productPrior μ x : ℂ) * W x‖ ≤ δ) :
    ‖∑ x, (productPrior μ x : ℂ) *
      (if ∀ j, (checks j).Holds (fun i => prime (x i)) then W x else 0)‖ ≤
      δ + B * (Fintype.card J : ℝ) * (α + Real.log R / V * α) := by
  have hv (x : Fin (m + 1) → A) (_ : W x ≠ 0) (j : J) :
      (checks j).formula.value (fun i => (prime (x i) : ℚ)) =
          (checks j).target (fun i => prime (x i)) ∧
        ¬prime (x (checks j).coordinate) ∣ (checks j).formula.cleared.denominator.natAbs := by
    refine ⟨(checks j).formula_value _, ?_⟩
    rw [TopPrimeCondition.formula_denominator, Int.natAbs_one]
    exact (hprime _).not_dvd_one
  have hh := reconstructed_coprimality_bound prime hpInj hprime
    (fun j => (checks j).formula) (fun j => (checks j).coordinate)
    (fun j x => (checks j).target (fun i => prime (x i))) μ hμ hmass α V R
    (fun _ => α) hα (fun _ => hα) hV hR hmax (fun j a => hmax (checks j).coordinate a)
    hlower hupper (fun j => (checks j).formula_inputs R (hbound j)) W B δ hB hδ hW hv hcancel
  have he (x : Fin (m + 1) → A) :
      (if ∀ j, (prime (x (checks j).coordinate)).Coprime
        ((checks j).target (fun i => prime (x i))).natAbs then W x else 0) =
      (if ∀ j, (checks j).Holds (fun i => prime (x i)) then W x else 0) := by
    congr 1
  simpa only [he, TopPrimeCondition.formula_cost, Nat.cast_one, one_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using hh

end Ostmann

end OAI

end
