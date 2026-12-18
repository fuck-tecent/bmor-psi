import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGiantLiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingGiantSupportedTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkBoxReassembly

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordTransferTemplate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

universe u

structure WordTransferNode (σ : Type u) where
  target : σ
  left : List σ
  right : List σ
  childBound : ℕ
  pivotBound : ℕ

inductive WordTransferTemplate (σ : Type u) : ℕ → Type u where
  | leaf (word : List σ) : WordTransferTemplate σ 0
  | node {n : ℕ} (data : WordTransferNode σ)
      (left right : WordTransferTemplate σ n) : WordTransferTemplate σ (n + 1)

abbrev WordTransferState (σ : Type u) := Σ n : ℕ, WordTransferTemplate σ n × (σ → ℕ)

def WordTransferTemplate.state {σ : Type u} {n : ℕ}
    (template : WordTransferTemplate σ n) (x : σ → ℕ) : WordTransferState σ := ⟨n, template, x⟩

noncomputable def wordTransferLeft {σ : Type u} : WordTransferState σ → ℕ
  | ⟨0, _, _⟩ => 1
  | ⟨_ + 1, .node d _ _, x⟩ => (d.left.map x).prod

noncomputable def wordTransferRight {σ : Type u} : WordTransferState σ → ℕ
  | ⟨0, _, _⟩ => 1
  | ⟨_ + 1, .node d _ _, x⟩ => (d.right.map x).prod

noncomputable def wordTransferChildBound {σ : Type u} : WordTransferState σ → ℕ
  | ⟨0, _, _⟩ => 0
  | ⟨_ + 1, .node d _ _, _⟩ => d.childBound

noncomputable def wordTransferPivotBound {σ : Type u} : WordTransferState σ → ℕ
  | ⟨0, _, _⟩ => 0
  | ⟨_ + 1, .node d _ _, _⟩ => d.pivotBound

noncomputable def wordTransferLeftState {σ : Type u} : WordTransferState σ → ℕ → WordTransferState σ
  | ⟨0, t, x⟩, _ => ⟨0, t, x⟩
  | ⟨n + 1, .node d l _, x⟩, P => ⟨n, l, Function.update x d.target P⟩

noncomputable def wordTransferRightState {σ : Type u} : WordTransferState σ → ℕ → WordTransferState σ
  | ⟨0, t, x⟩, _ => ⟨0, t, x⟩
  | ⟨n + 1, .node d _ r, x⟩, P => ⟨n, r, Function.update x d.target P⟩

noncomputable def wordTransferSystem (σ : Type u) : TransferHistorySystem (WordTransferState σ) where
  leftProduct := wordTransferLeft
  rightProduct := wordTransferRight
  childBound := wordTransferChildBound
  pivotBound := wordTransferPivotBound
  leftState := wordTransferLeftState
  rightState := wordTransferRightState

def NonzeroInternalFrequencies : (n : ℕ) → FrequencyTree ℤ n → Prop
  | 0, _ => True
  | n + 1, t => t.1 ≠ 0 ∧ NonzeroInternalFrequencies n t.2.1 ∧ NonzeroInternalFrequencies n t.2.2

theorem ValidTransferHistory.nonzero_internal {State : Type*} (sys : TransferHistorySystem State)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) (ht : ValidTransferHistory sys n σ t) :
    NonzeroInternalFrequencies n t := by
  induction n generalizing σ with
  | zero => trivial
  | succ n ih =>
    obtain ⟨P, hp, hl, hr⟩ := ht
    exact ⟨hp.root_ne_zero, ih _ _ hl, ih _ _ hr⟩

def wordTransferStep {σ : Type u} (d : WordTransferNode σ)
    (s v w : ℤ) (hs : s ≠ 0) : HistoryPivotStep σ where
  target := d.target
  left := d.left
  right := d.right
  s := s
  v := v
  w := w
  s_ne_zero := hs

noncomputable def WordTransferTemplate.branching {σ : Type u} :
    {n : ℕ} → WordTransferTemplate σ n → (t : FrequencyTree ℤ n) →
      NonzeroInternalFrequencies n t → BranchingWordHistory σ
  | 0, .leaf word, _, _ => .leaf word
  | n + 1, .node d l r, t, ht =>
      .node (wordTransferStep d t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) ht.1)
        (l.branching t.2.1 ht.2.1) (r.branching t.2.2 ht.2.2)

theorem wordTransferStep_numerator {σ : Type u} (d : WordTransferNode σ)
    (s v w : ℤ) (hs : s ≠ 0) (x : σ → ℕ) :
    (wordTransferStep d s v w hs).numerator (fun i => (x i : ℤ)) =
      v * ((d.right.map x).prod : ℤ) - w * ((d.left.map x).prod : ℤ) := by
  have hcast (word : List σ) : (word.map (fun i => (x i : ℤ))).prod = ((word.map x).prod : ℤ) := by
    induction word with
    | nil => rfl
    | cons i word ih => simp only [List.map_cons, List.prod_cons, Nat.cast_mul, ih]
  simp only [HistoryPivotStep.numerator, wordTransferStep, hcast]

theorem wordTransferStep_valid {σ : Type u} {n : ℕ} (d : WordTransferNode σ)
    (l r : WordTransferTemplate σ n) (x : σ → ℕ) (s v w : ℤ) (P : ℕ)
    (hp : ValidTransferNode (wordTransferSystem σ) ((WordTransferTemplate.node d l r).state x) s v w P) :
    (wordTransferStep d s v w hp.root_ne_zero).Valid (fun i => (x i : ℤ)) := by
  have hnum := wordTransferStep_numerator d s v w hp.root_ne_zero x
  change s ∣ (wordTransferStep d s v w hp.root_ne_zero).numerator (fun i => (x i : ℤ))
  rw [hnum]
  exact ⟨(P : ℤ), hp.relation⟩

theorem wordTransferStep_apply {σ : Type u} {n : ℕ} (d : WordTransferNode σ)
    (l r : WordTransferTemplate σ n) (x : σ → ℕ) (s v w : ℤ) (P : ℕ)
    (hp : ValidTransferNode (wordTransferSystem σ) ((WordTransferTemplate.node d l r).state x) s v w P) :
    (wordTransferStep d s v w hp.root_ne_zero).applyInteger (fun i => (x i : ℤ)) =
      fun i => (Function.update x d.target P i : ℤ) := by
  have hnum : (wordTransferStep d s v w hp.root_ne_zero).numerator (fun i => (x i : ℤ)) = s * P := by
    rw [wordTransferStep_numerator]
    exact hp.relation
  funext i
  by_cases hi : i = d.target
  · subst i
    simp only [HistoryPivotStep.applyInteger,
      show (wordTransferStep d s v w hp.root_ne_zero).target = d.target from rfl, Function.update_self]
    change (wordTransferStep d s v w hp.root_ne_zero).numerator (fun i => (x i : ℤ)) / s = (P : ℤ)
    rw [hnum]
    exact Int.mul_ediv_cancel_left (P : ℤ) hp.root_ne_zero
  · simp only [HistoryPivotStep.applyInteger, wordTransferStep, Function.update_of_ne hi]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordTransferReplay.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

open scoped Classical


noncomputable def wordTransferLeafValue {σ : Type*} : WordTransferState σ → ℕ
  | ⟨0, .leaf word, x⟩ => (word.map x).prod
  | ⟨_ + 1, _, _⟩ => 1

noncomputable def wordTransferSignedLeaf {σ : Type*}
    (z : (WordTransferState σ × ℤ) × Bool) : Bool × ℤ :=
  (z.2, (wordTransferLeafValue z.1.1 : ℤ))

theorem WordTransferTemplate.branching_valid {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (x : σ → ℕ) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t)
    (hv : ValidTransferHistory (wordTransferSystem σ) n (template.state x) t) :
    (template.branching t hn).Valid (fun i => (x i : ℤ)) := by
  induction template generalizing x with
  | leaf word => trivial
  | @node n d l r hl hr =>
    obtain ⟨P, hp, hvL, hvR⟩ := hv
    have hs := wordTransferStep_valid d l r x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) P hp
    have he := wordTransferStep_apply d l r x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) P hp
    change _ ∧ _ ∧ _
    refine ⟨hs, ?_, ?_⟩
    · rw [he]
      exact hl _ _ hn.2.1 hvL
    · rw [he]
      exact hr _ _ hn.2.2 hvR

theorem wordTransferSignedLeaf_flip {σ : Type*}
    (l : List ((WordTransferState σ × ℤ) × Bool)) :
    ((l.map (fun z => (z.1, !z.2))).map wordTransferSignedLeaf) =
      (l.map wordTransferSignedLeaf).map BranchingWordHistory.flipSigned := by
  simp only [List.map_map]
  rfl

theorem WordTransferTemplate.branching_leaves {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (x : σ → ℕ) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t)
    (hv : ValidTransferHistory (wordTransferSystem σ) n (template.state x) t) :
    (template.branching t hn).integerLeaves (fun i => (x i : ℤ)) =
      (transferLeafList (wordTransferSystem σ) n (template.state x) t).map wordTransferSignedLeaf := by
  induction template generalizing x with
  | leaf word =>
    simp only [WordTransferTemplate.branching, BranchingWordHistory.integerLeaves,
      WordTransferTemplate.state, transferLeafList, List.map_cons, List.map_nil,
      wordTransferSignedLeaf, wordTransferLeafValue]
    congr 2
    clear hv
    induction word with
    | nil => rfl
    | cons i word ih => simp only [List.map_cons, List.prod_cons, Nat.cast_mul, ih]
  | @node n d l r hl hr =>
    obtain ⟨P, hp, hvL, hvR⟩ := hv
    have he := wordTransferStep_apply d l r x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) P hp
    simp only [WordTransferTemplate.branching, BranchingWordHistory.integerLeaves, transferLeafList]
    rw [hp.historyPivot_eq, he]
    rw [List.map_append, wordTransferSignedLeaf_flip]
    rw [hl _ _ hn.2.1 hvL, hr _ _ hn.2.2 hvR]
    rfl


theorem WordTransferTemplate.polynomial_gates {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (x : σ → ℕ) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t)
    (hv : ValidTransferHistory (wordTransferSystem σ) n (template.state x) t) :
    ∀ F ∈ (template.branching t hn).pivotFormulas .prime,
      F.cleared.denominator ∣ MvPolynomial.eval₂Hom (RingHom.id ℤ)
        (fun i => (x i : ℤ)) F.cleared.numerator :=
  (BranchingWordHistory.branching_integer_polynomial_tests _ _).mp
    (template.branching_valid x t hn hv)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordTransferCounts.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann.WordTransferTemplate

variable {σ : Type*} {n : ℕ}

theorem branching_leafCount (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (hn : NonzeroInternalFrequencies n t) :
    (template.branching t hn).leafCount = 2 ^ n := by
  induction template with
  | leaf word => rfl
  | @node n d l r hl hr =>
    simp only [branching, BranchingWordHistory.leafCount, hl, hr]
    rw [pow_succ]
    omega

theorem branching_nodeCount (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (hn : NonzeroInternalFrequencies n t) :
    (template.branching t hn).nodeCount = 2 ^ n - 1 := by
  induction template with
  | leaf word => rfl
  | @node n d l r hl hr =>
    simp only [branching, BranchingWordHistory.nodeCount, hl, hr]
    have h := Nat.one_le_two_pow (n := n)
    rw [pow_succ]
    omega

theorem branching_leafFormulas_length (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (hn : NonzeroInternalFrequencies n t) (env : σ → HistoryFormula σ) :
    ((template.branching t hn).formulaLeaves env).length = 2 ^ n := by
  rw [BranchingWordHistory.formulaLeaves_length, branching_leafCount]

theorem branching_pivotFormulas_length (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (hn : NonzeroInternalFrequencies n t) (env : σ → HistoryFormula σ) :
    ((template.branching t hn).pivotFormulas env).length = 2 ^ n - 1 := by
  rw [BranchingWordHistory.pivotFormulas_length, branching_nodeCount]

end Ostmann.WordTransferTemplate

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WeightedWordLeaves.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

structure WeightedWordLeaf (σ : Type*) where
  positive : Bool
  frequency : ℤ
  formula : HistoryFormula σ

namespace WeightedWordLeaf

def flip {σ : Type*} (z : WeightedWordLeaf σ) : WeightedWordLeaf σ :=
  ⟨!z.positive, z.frequency, z.formula⟩

def toSignedFormula {σ : Type*} (z : WeightedWordLeaf σ) : Bool × HistoryFormula σ :=
  (z.positive, z.formula)

noncomputable def evaluate {σ : Type*} (a : σ → ℚ) (z : WeightedWordLeaf σ) : Bool × ℤ × ℚ :=
  (z.positive, z.frequency, z.formula.value a)

end WeightedWordLeaf

noncomputable def WordTransferTemplate.weightedLeaves {σ : Type*} :
    {n : ℕ} → WordTransferTemplate σ n → (t : FrequencyTree ℤ n) →
      NonzeroInternalFrequencies n t → (σ → HistoryFormula σ) → List (WeightedWordLeaf σ)
  | 0, .leaf word, v, _, env => [⟨true, v, HistoryFormula.listProduct (word.map env)⟩]
  | n + 1, .node d l r, t, ht, env =>
      let step := wordTransferStep d t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) ht.1
      l.weightedLeaves t.2.1 ht.2.1 (BranchingWordHistory.updatedFormulas step env) ++
        (r.weightedLeaves t.2.2 ht.2.2 (BranchingWordHistory.updatedFormulas step env)).map WeightedWordLeaf.flip

theorem weightedWordLeaf_flip_projection {σ : Type*} (l : List (WeightedWordLeaf σ)) :
    (l.map WeightedWordLeaf.flip).map WeightedWordLeaf.toSignedFormula =
      (l.map WeightedWordLeaf.toSignedFormula).map BranchingWordHistory.flipSigned := by
  simp only [List.map_map]
  rfl

theorem WordTransferTemplate.weightedLeaves_projection {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (env : σ → HistoryFormula σ) :
    (template.weightedLeaves t hn env).map WeightedWordLeaf.toSignedFormula =
      (template.branching t hn).formulaLeaves env := by
  induction template generalizing env with
  | leaf word => rfl
  | @node n d l r hl hr =>
    simp only [weightedLeaves, branching, BranchingWordHistory.formulaLeaves,
      List.map_append, weightedWordLeaf_flip_projection, hl, hr]

theorem WordTransferTemplate.weightedLeaves_length {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (env : σ → HistoryFormula σ) :
    (template.weightedLeaves t hn env).length = 2 ^ n := by
  have he := congrArg List.length (template.weightedLeaves_projection t hn env)
  rw [List.length_map, template.branching_leafFormulas_length t hn env] at he
  exact he

noncomputable def evaluatedTransferLeaf {σ : Type*}
    (z : (WordTransferState σ × ℤ) × Bool) : Bool × ℤ × ℚ :=
  (z.2, z.1.2, (wordTransferLeafValue z.1.1 : ℚ))

def flipEvaluatedLeaf (z : Bool × ℤ × ℚ) : Bool × ℤ × ℚ := (!z.1, z.2)

theorem weightedWordLeaf_flip_evaluate {σ : Type*} (a : σ → ℚ) (l : List (WeightedWordLeaf σ)) :
    (l.map WeightedWordLeaf.flip).map (WeightedWordLeaf.evaluate a) =
      (l.map (WeightedWordLeaf.evaluate a)).map flipEvaluatedLeaf := by
  simp only [List.map_map]
  rfl

theorem evaluatedTransferLeaf_flip {σ : Type*} (l : List ((WordTransferState σ × ℤ) × Bool)) :
    (l.map (fun z => (z.1, !z.2))).map evaluatedTransferLeaf =
      (l.map evaluatedTransferLeaf).map flipEvaluatedLeaf := by
  simp only [List.map_map]
  rfl

theorem WordTransferTemplate.weightedLeaves_value {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (x : σ → ℕ) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (env : σ → HistoryFormula σ) (a : σ → ℚ)
    (henv : ∀ i, (env i).value a = (x i : ℚ))
    (hv : ValidTransferHistory (wordTransferSystem σ) n (template.state x) t) :
    (template.weightedLeaves t hn env).map (WeightedWordLeaf.evaluate a) =
      (transferLeafList (wordTransferSystem σ) n (template.state x) t).map evaluatedTransferLeaf := by
  induction template generalizing x env with
  | leaf word =>
    simp only [weightedLeaves, transferLeafList, List.map_cons, List.map_nil,
      WeightedWordLeaf.evaluate, evaluatedTransferLeaf, WordTransferTemplate.state, wordTransferLeafValue]
    congr 2
    apply congrArg (fun q : ℚ => (t, q))
    have he := BranchingWordHistory.wordFormula_value word env a (fun i => (x i : ℤ)) (by
      intro i
      simpa only [Int.cast_natCast] using henv i)
    rw [he]
    clear hv he
    induction word with
    | nil => rfl
    | cons i word ih => simp only [List.map_cons, List.prod_cons, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ih]
  | @node n d l r hl hr =>
    obtain ⟨P, hp, hvL, hvR⟩ := hv
    let step := wordTransferStep d t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) hn.1
    have hs : step.Valid (fun i => (x i : ℤ)) :=
      wordTransferStep_valid d l r x _ _ _ P hp
    have he : step.applyInteger (fun i => (x i : ℤ)) = fun i => (Function.update x d.target P i : ℤ) :=
      wordTransferStep_apply d l r x _ _ _ P hp
    have hu := BranchingWordHistory.updatedFormulas_value step env a (fun i => (x i : ℤ))
      (by intro i; simpa only [Int.cast_natCast] using henv i) hs
    rw [he] at hu
    have hu' : ∀ i, (BranchingWordHistory.updatedFormulas step env i).value a =
        (Function.update x d.target P i : ℚ) := by
      intro i
      simpa only [Int.cast_natCast] using hu i
    simp only [weightedLeaves, transferLeafList, List.map_append,
      weightedWordLeaf_flip_evaluate, evaluatedTransferLeaf_flip]
    rw [hp.historyPivot_eq, hl _ _ _ _ hu' hvL, hr _ _ _ _ hu' hvR]
    rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordTransferFormulaBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann.WordTransferTemplate

open scoped Classical

variable {σ : Type*}

def WordsBounded (B : ℕ) : {n : ℕ} → WordTransferTemplate σ n → Prop
  | 0, .leaf word => word.length + 1 ≤ B
  | _ + 1, .node d l r => d.left.length + d.right.length + 4 ≤ B ∧
      l.WordsBounded B ∧ r.WordsBounded B


theorem branching_formula_cost {n : ℕ} (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (hn : NonzeroInternalFrequencies n t)
    (B C : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C) (hwords : template.WordsBounded B)
    (env : σ → HistoryFormula σ) (henv : ∀ i, (env i).cost ≤ C) :
    (∀ z ∈ (template.branching t hn).formulaLeaves env, z.2.cost ≤ C * B ^ (n + 1)) ∧
    (∀ F ∈ (template.branching t hn).pivotFormulas env, F.cost ≤ C * B ^ (n + 1)) := by
  induction template generalizing C env with
  | leaf word =>
    constructor
    · intro z hz
      simp only [branching, BranchingWordHistory.formulaLeaves, List.mem_singleton] at hz
      subst z
      simp only [HistoryFormula.cost_listProduct, List.map_map, Function.comp_def, Nat.zero_add, pow_one]
      have hsum : (word.map (fun i => (env i).cost)).sum ≤ word.length * C := by
        clear hwords
        induction word with
        | nil => simp
        | cons i word ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          exact (Nat.add_le_add (henv i) ih).trans_eq (by ring)
      have hlen : word.length + 1 ≤ B := hwords
      have hb := Nat.mul_le_mul_left C hlen
      nlinarith
    · intro F hF
      simp only [branching, BranchingWordHistory.pivotFormulas, List.not_mem_nil] at hF
  | @node n d l r hl hr =>
    let step := wordTransferStep d t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) hn.1
    have hstep : (step.formula.bind env).cost ≤ C * B := by
      apply (HistoryFormula.cost_bind_le step.formula env C hC henv).trans
      rw [HistoryPivotStep.formula_cost]
      exact Nat.mul_le_mul_left C hwords.1
    have hCB : 1 ≤ C * B := by simpa using Nat.mul_le_mul hC hB
    have hu : ∀ i, (BranchingWordHistory.updatedFormulas step env i).cost ≤ C * B := by
      intro i
      by_cases hi : i = step.target
      · subst i
        simpa only [BranchingWordHistory.updatedFormulas, Function.update_self] using hstep
      · simpa only [BranchingWordHistory.updatedFormulas, Function.update_of_ne hi] using
          (henv i).trans (by simpa using Nat.mul_le_mul_left C hB)
    obtain ⟨hll, hlp⟩ := hl t.2.1 hn.2.1 (C * B) hCB hwords.2.1
      (BranchingWordHistory.updatedFormulas step env) hu
    obtain ⟨hrl, hrp⟩ := hr t.2.2 hn.2.2 (C * B) hCB hwords.2.2
      (BranchingWordHistory.updatedFormulas step env) hu
    have heq : C * B * B ^ (n + 1) = C * B ^ (n + 1 + 1) := by rw [pow_succ]; ring
    have hroot : C * B ≤ C * B ^ (n + 1 + 1) := by
      apply Nat.mul_le_mul_left C
      calc
        B = B ^ 1 := by simp
        _ ≤ _ := Nat.pow_le_pow_right hB (by omega)
    constructor
    · intro z hz
      change z ∈ (l.branching t.2.1 hn.2.1).formulaLeaves (BranchingWordHistory.updatedFormulas step env) ++
        ((r.branching t.2.2 hn.2.2).formulaLeaves (BranchingWordHistory.updatedFormulas step env)).map
          BranchingWordHistory.flipSigned at hz
      rcases List.mem_append.mp hz with hz | hz
      · exact (hll z hz).trans_eq heq
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
        exact (hrl w hw).trans_eq heq
    · intro F hF
      change F ∈ step.formula.bind env ::
        ((l.branching t.2.1 hn.2.1).pivotFormulas (BranchingWordHistory.updatedFormulas step env) ++
          (r.branching t.2.2 hn.2.2).pivotFormulas (BranchingWordHistory.updatedFormulas step env)) at hF
      rcases List.mem_cons.mp hF with rfl | hF
      · exact hstep.trans hroot
      · rcases List.mem_append.mp hF with hF | hF
        · exact (hlp F hF).trans_eq heq
        · exact (hrp F hF).trans_eq heq

end Ostmann.WordTransferTemplate

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordTransferFourier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped SchwartzMap FourierTransform ComplexConjugate Classical


theorem HistoryFormula.realValue_ratCast {σ : Type*} (F : HistoryFormula σ) (x : σ → ℤ) :
    F.realValue x = (F.value (fun i => (x i : ℚ)) : ℝ) := by
  have hr : (MvPolynomial.eval₂Hom (RingHom.id ℤ) x F.cleared.numerator : ℝ) =
      MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => (x i : ℝ)) F.cleared.numerator := by
    simpa [Int.castRingHom] using
      MvPolynomial.map_eval₂Hom (RingHom.id ℤ) x (Int.castRingHom ℝ) F.cleared.numerator
  have hq : (MvPolynomial.eval₂Hom (RingHom.id ℤ) x F.cleared.numerator : ℚ) =
      MvPolynomial.eval₂ (Int.castRingHom ℚ) (fun i => (x i : ℚ)) F.cleared.numerator := by
    simpa [Int.castRingHom] using
      MvPolynomial.map_eval₂Hom (RingHom.id ℤ) x (Int.castRingHom ℚ) F.cleared.numerator
  simp only [realValue, value, ClearedHistoryValue.eval, ← hr, ← hq,
    Rat.cast_div, Rat.cast_intCast]

noncomputable def WeightedWordLeaf.fourierValue {σ : Type*}
    (ψ : ℝ → ℂ) (X : ℝ) (x : σ → ℤ) (z : WeightedWordLeaf σ) : ℂ :=
  normalizedFourierProfile ψ (if z.positive then (z.frequency : ℝ) else -(z.frequency : ℝ))
    (z.formula.realValue x / X)

noncomputable def evaluatedFourierValue (ψ : ℝ → ℂ) (X : ℝ) (z : Bool × ℤ × ℚ) : ℂ :=
  normalizedFourierProfile ψ (if z.1 then (z.2.1 : ℝ) else -(z.2.1 : ℝ)) ((z.2.2 : ℝ) / X)


theorem WordTransferTemplate.fourier_product {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (x : σ → ℕ) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t)
    (hv : ValidTransferHistory (wordTransferSystem σ) n (template.state x) t)
    (ψ : ℝ → ℂ) (X : ℝ) :
    ((template.weightedLeaves t hn .prime).map
      (WeightedWordLeaf.fourierValue ψ X (fun i => (x i : ℤ)))).prod =
    ((transferLeafList (wordTransferSystem σ) n (template.state x) t).map (fun z =>
      normalizedFourierProfile ψ (if z.2 then (z.1.2 : ℝ) else -(z.1.2 : ℝ))
        ((wordTransferLeafValue z.1.1 : ℝ) / X))).prod := by
  have he := template.weightedLeaves_value x t hn .prime (fun i => (x i : ℚ))
    (by intro i; simp only [HistoryFormula.value_prime]) hv
  have hh := congrArg (fun l => (l.map (evaluatedFourierValue ψ X)).prod) he
  simp only [List.map_map, Function.comp_def, evaluatedFourierValue,
    WeightedWordLeaf.evaluate, evaluatedTransferLeaf, Rat.cast_natCast] at hh
  change ((template.weightedLeaves t hn .prime).map (fun z =>
    normalizedFourierProfile ψ (if z.positive then (z.frequency : ℝ) else -(z.frequency : ℝ))
      (z.formula.realValue (fun i => (x i : ℤ)) / X))).prod = _
  simp only [HistoryFormula.realValue_ratCast, Int.cast_natCast]
  exact hh


theorem WordTransferTemplate.recursive_fourier_weight {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (x : σ → ℕ) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t)
    (hv : ValidTransferHistory (wordTransferSystem σ) n (template.state x) t)
    (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ y, conj (ψ y) = ψ y) (X : ℝ)
    (leafCutoff : WordTransferState σ → ℤ → ℝ)
    (cutoff : WordTransferState σ → ℤ → ℤ → ℤ → ℝ) :
    recursiveTransferWeight (wordTransferSystem σ)
      (fun τ v => (leafCutoff τ v : ℂ) * normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v
        ((wordTransferLeafValue τ : ℝ) / X)) cutoff n (template.state x) t =
      (recursiveSupportFactor (wordTransferSystem σ) leafCutoff cutoff n (template.state x) t : ℂ) *
        ((template.weightedLeaves t hn .prime).map
          (WeightedWordLeaf.fourierValue (𝓕 ψ : 𝓢(ℝ, ℂ)) X (fun i => (x i : ℤ)))).prod := by
  rw [recursiveFourierWeight_leaf_expansion, template.fourier_product x t hn hv]
  exact hreal

theorem WordTransferTemplate.weightedLeaves_cost {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (B : ℕ) (hB : 1 ≤ B)
    (hwords : template.WordsBounded B) :
    ∀ z ∈ template.weightedLeaves t hn .prime, z.formula.cost ≤ B ^ (n + 1) := by
  intro z hz
  have hmem : z.toSignedFormula ∈ (template.branching t hn).formulaLeaves .prime := by
    rw [← template.weightedLeaves_projection t hn .prime]
    exact List.mem_map.mpr ⟨z, hz, rfl⟩
  simpa only [Nat.one_mul, WeightedWordLeaf.toSignedFormula] using
    (template.branching_formula_cost t hn B 1 hB (by omega) hwords .prime
      (fun _ => le_rfl)).1 z.toSignedFormula hmem

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordTransferPeriods.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

def internalFrequencyList : (n : ℕ) → FrequencyTree ℤ n → List ℤ
  | 0, _ => []
  | n + 1, t => t.1 :: (internalFrequencyList n t.2.1 ++ internalFrequencyList n t.2.2)

theorem internalFrequencyList_length (n : ℕ) (t : FrequencyTree ℤ n) :
    (internalFrequencyList n t).length = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [internalFrequencyList, List.length_cons, List.length_append, ih, pow_succ]
    have := Nat.one_le_two_pow (n := n)
    omega

theorem internalFrequencyList_nonzero (n : ℕ) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) : ∀ s ∈ internalFrequencyList n t, s ≠ 0 := by
  induction n with
  | zero => simp [internalFrequencyList]
  | succ n ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hn.1
    · rcases List.mem_append.mp hs with hs | hs
      · exact ih _ hn.2.1 _ hs
      · exact ih _ hn.2.2 _ hs

theorem WordTransferTemplate.branching_frequencies_dvd {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (M : ℤ)
    (hfreq : ∀ s ∈ internalFrequencyList n t, s ∣ M)
    (env : σ → HistoryFormula σ)
    (henv : ∀ i s, s ∈ (env i).frequencies → s ∣ M) :
    (∀ z ∈ (template.branching t hn).formulaLeaves env, ∀ s ∈ z.2.frequencies, s ∣ M) ∧
    (∀ F ∈ (template.branching t hn).pivotFormulas env, ∀ s ∈ F.frequencies, s ∣ M) := by
  induction template generalizing env with
  | leaf word =>
    constructor
    · intro z hz
      simp only [branching, BranchingWordHistory.formulaLeaves, List.mem_singleton] at hz
      subst z
      apply HistoryFormula.frequencies_listProduct_dvd
      intro F hF
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hF
      exact henv i
    · intro F hF
      simp only [branching, BranchingWordHistory.pivotFormulas, List.not_mem_nil] at hF
  | @node n d l r hl hr =>
    let step := wordTransferStep d t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) hn.1
    have hs : step.s ∣ M := hfreq _ (List.mem_cons_self ..)
    have hhead := HistoryFormula.frequencies_bind_dvd step.formula env M
      (step.formula_frequencies_dvd M hs) henv
    have hu : ∀ i s, s ∈ (BranchingWordHistory.updatedFormulas step env i).frequencies → s ∣ M := by
      intro i s hi
      by_cases he : i = step.target
      · subst i
        exact hhead s (by simpa only [BranchingWordHistory.updatedFormulas, Function.update_self] using hi)
      · exact henv i s (by simpa only [BranchingWordHistory.updatedFormulas, Function.update_of_ne he] using hi)
    obtain ⟨hll, hlp⟩ := hl t.2.1 hn.2.1
      (fun s hs => hfreq s (List.mem_cons_of_mem _ (List.mem_append_left _ hs))) _ hu
    obtain ⟨hrl, hrp⟩ := hr t.2.2 hn.2.2
      (fun s hs => hfreq s (List.mem_cons_of_mem _ (List.mem_append_right _ hs))) _ hu
    constructor
    · intro z hz
      change z ∈ (l.branching t.2.1 hn.2.1).formulaLeaves (BranchingWordHistory.updatedFormulas step env) ++
        ((r.branching t.2.2 hn.2.2).formulaLeaves (BranchingWordHistory.updatedFormulas step env)).map
          BranchingWordHistory.flipSigned at hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hll z hz
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
        exact hrl w hw
    · intro F hF
      change F ∈ step.formula.bind env ::
        ((l.branching t.2.1 hn.2.1).pivotFormulas (BranchingWordHistory.updatedFormulas step env) ++
          (r.branching t.2.2 hn.2.2).pivotFormulas (BranchingWordHistory.updatedFormulas step env)) at hF
      rcases List.mem_cons.mp hF with rfl | hF
      · exact hhead
      · rcases List.mem_append.mp hF with hF | hF
        · exact hlp F hF
        · exact hrp F hF

theorem WordTransferTemplate.branching_denominator_period {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (B : ℕ) (hB : 1 ≤ B)
    (hwords : template.WordsBounded B) (s : ℤ)
    (hs : s ∣ (historyFrequencyBase (internalFrequencyList n t) : ℤ)) :
    (∀ z ∈ (template.branching t hn).formulaLeaves .prime,
      z.2.cleared.denominator * s ∣
        (historyFrequencyPeriod (internalFrequencyList n t) (B ^ (n + 1) + 1) : ℤ)) ∧
    (∀ F ∈ (template.branching t hn).pivotFormulas .prime,
      F.cleared.denominator * s ∣
        (historyFrequencyPeriod (internalFrequencyList n t) (B ^ (n + 1) + 1) : ℤ)) := by
  have hfreq := template.branching_frequencies_dvd t hn
    (historyFrequencyBase (internalFrequencyList n t) : ℤ)
    (fun s hs => frequency_dvd_historyFrequencyBase _ s hs) .prime
    (by intro i s hs; simp only [HistoryFormula.frequencies, List.not_mem_nil] at hs)
  have hcost := template.branching_formula_cost t hn B 1 hB (by omega) hwords .prime (fun _ => le_rfl)
  have hperiod (F : HistoryFormula σ) (hf : ∀ d ∈ F.frequencies,
      d ∣ (historyFrequencyBase (internalFrequencyList n t) : ℤ))
      (hc : F.cost ≤ B ^ (n + 1)) :
      F.cleared.denominator * s ∣
        (historyFrequencyPeriod (internalFrequencyList n t) (B ^ (n + 1) + 1) : ℤ) := by
    simp only [historyFrequencyPeriod, Nat.cast_pow]
    exact (F.denominator_test_period _ s hf hs).trans
      (pow_dvd_pow _ (Nat.add_le_add_right (F.frequency_count_le_cost.trans hc) 1))
  constructor
  · intro z hz
    exact hperiod z.2 (hfreq.1 z hz) (by simpa only [Nat.one_mul] using hcost.1 z hz)
  · intro F hF
    exact hperiod F (hfreq.2 F hF) (by simpa only [Nat.one_mul] using hcost.2 F hF)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordTransferGuard.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

noncomputable def HistoryFormula.integerValue {σ : Type*} (F : HistoryFormula σ) (x : σ → ℤ) : ℤ :=
  MvPolynomial.eval₂Hom (RingHom.id ℤ) x F.cleared.numerator / F.cleared.denominator

theorem HistoryFormula.smallDivisionTest_of_value {σ : Type*}
    (F : HistoryFormula σ) (x : σ → ℤ) (y : ℤ)
    (hy : F.value (fun i => (x i : ℚ)) = y) (m : ℕ) :
    smallDivisionTest (MvPolynomial.eval₂Hom (RingHom.id ℤ) x F.cleared.numerator)
      F.cleared.denominator m ↔ IsUnit (y : ZMod m) := by
  have he := F.cleared.integer_value_cleared x y hy
  simp only [smallDivisionTest, he, dvd_mul_right, true_and,
    Int.mul_ediv_cancel_left _ F.cleared.denominator_ne_zero]

theorem HistoryFormula.smallDivisionTest_iff {σ : Type*}
    (F : HistoryFormula σ) (x : σ → ℤ) (m : ℕ) :
    smallDivisionTest (MvPolynomial.eval₂Hom (RingHom.id ℤ) x F.cleared.numerator)
      F.cleared.denominator m ↔
      ∃ y : ℤ, F.value (fun i => (x i : ℚ)) = y ∧ IsUnit (y : ZMod m) := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (F.integralAt_iff x).mpr h.1
    exact ⟨y, hy, (F.smallDivisionTest_of_value x y hy m).mp h⟩
  · rintro ⟨y, hy, hu⟩
    exact (F.smallDivisionTest_of_value x y hy m).mpr hu

structure WordTransferGuard (σ : Type*) where
  pivot : HistoryFormula σ
  rightProduct : HistoryFormula σ
  root : ℤ
  left : ℤ
  right : ℤ
  childBound : ℕ
  pivotBound : ℕ

noncomputable def WordTransferGuard.ValidAt {σ : Type*} (g : WordTransferGuard σ) (x : σ → ℤ) : Prop :=
  smallDivisionTest (MvPolynomial.eval₂Hom (RingHom.id ℤ) x g.pivot.cleared.numerator)
    g.pivot.cleared.denominator g.right.natAbs ∧
  smallDivisionTest (MvPolynomial.eval₂Hom (RingHom.id ℤ) x g.rightProduct.cleared.numerator)
    g.rightProduct.cleared.denominator g.root.natAbs ∧
  1 ≤ g.pivot.realValue x ∧ g.pivot.realValue x ≤ g.pivotBound ∧
  (2 * g.pivotBound * g.childBound : ℕ) < g.rightProduct.realValue x ∧
  g.left.natAbs ≤ g.childBound ∧ g.right.natAbs ≤ g.childBound

noncomputable def wordTransferGuard {σ : Type*} (d : WordTransferNode σ)
    (s v w : ℤ) (hs : s ≠ 0) (env : σ → HistoryFormula σ) : WordTransferGuard σ where
  pivot := (wordTransferStep d s v w hs).formula.bind env
  rightProduct := HistoryFormula.listProduct (d.right.map env)
  root := s
  left := v
  right := w
  childBound := d.childBound
  pivotBound := d.pivotBound


theorem wordTransferGuard_iff {σ : Type*} {n : ℕ} (d : WordTransferNode σ)
    (l r : WordTransferTemplate σ n) (s v w : ℤ) (hs : s ≠ 0)
    (env : σ → HistoryFormula σ) (a : σ → ℤ) (x : σ → ℕ)
    (henv : ∀ i, (env i).value (fun j => (a j : ℚ)) = (x i : ℚ)) :
    (wordTransferGuard d s v w hs env).ValidAt a ↔
      ∃ P, ValidTransferNode (wordTransferSystem σ)
        ((WordTransferTemplate.node d l r).state x) s v w P := by
  let step := wordTransferStep d s v w hs
  let f := step.formula.bind env
  let g := HistoryFormula.listProduct (d.right.map env)
  let R := (d.right.map x).prod
  let L := (d.left.map x).prod
  have hcast (word : List σ) : (word.map (fun i => (x i : ℤ))).prod = ((word.map x).prod : ℤ) := by
    induction word with
    | nil => rfl
    | cons i word ih => simp only [List.map_cons, List.prod_cons, Nat.cast_mul, ih]
  have hright : g.value (fun j => (a j : ℚ)) = (R : ℤ) := by
    have hh := BranchingWordHistory.wordFormula_value d.right env (fun j => (a j : ℚ))
      (fun i => (x i : ℤ)) (by intro i; simpa only [Int.cast_natCast] using henv i)
    have hc : (d.right.map (fun i => (x i : ℤ))).prod = (R : ℤ) := hcast d.right
    exact hh.trans (congrArg (fun z : ℤ => (z : ℚ)) hc)
  have hrightR : g.realValue a = (R : ℝ) := by
    rw [HistoryFormula.realValue_ratCast, hright, Rat.cast_intCast, Int.cast_natCast]
  have hf : f.value (fun j => (a j : ℚ)) = ((v * (R : ℤ) - w * (L : ℤ) : ℤ) : ℚ) / s := by
    rw [HistoryFormula.value_bind]
    have he : (fun i => (env i).value (fun j => (a j : ℚ))) = fun i => ((x i : ℤ) : ℚ) := by
      funext i; simpa only [Int.cast_natCast] using henv i
    rw [he, HistoryPivotStep.formula_value, wordTransferStep_numerator]
    rfl
  have hroot : IsUnit ((R : ℤ) : ZMod s.natAbs) ↔ IsCoprime s (R : ℤ) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.natCast_natAbs, IsCoprime.abs_left_iff]
  change (smallDivisionTest (MvPolynomial.eval₂Hom (RingHom.id ℤ) a f.cleared.numerator) f.cleared.denominator w.natAbs ∧
    smallDivisionTest (MvPolynomial.eval₂Hom (RingHom.id ℤ) a g.cleared.numerator) g.cleared.denominator s.natAbs ∧
    1 ≤ f.realValue a ∧ f.realValue a ≤ d.pivotBound ∧
    (2 * d.pivotBound * d.childBound : ℕ) < g.realValue a ∧
    v.natAbs ≤ d.childBound ∧ w.natAbs ≤ d.childBound) ↔ _
  rw [f.smallDivisionTest_iff, g.smallDivisionTest_of_value a (R : ℤ) hright,
    hrightR, hroot]
  constructor
  · rintro ⟨⟨Y, hY, hunit⟩, hcop, hlo, hhi, hgap, hv, hw⟩
    have hreal : f.realValue a = (Y : ℝ) := by
      rw [HistoryFormula.realValue_ratCast, hY, Rat.cast_intCast]
    rw [hreal] at hlo hhi
    have hY0 : 0 ≤ Y := by exact_mod_cast (show (0 : ℝ) ≤ Y by linarith)
    let P := Y.toNat
    have hPY : (P : ℤ) = Y := Int.toNat_of_nonneg hY0
    have hrel : v * (R : ℤ) - w * (L : ℤ) = s * P := by
      have he := (div_eq_iff (Int.cast_ne_zero.mpr hs)).mp (hf.symm.trans hY)
      have hi : v * (R : ℤ) - w * (L : ℤ) = Y * s := by exact_mod_cast he
      rw [hi, hPY, mul_comm]
    refine ⟨P, ⟨hs, hcop, hrel, ?_, ?_, hv, hw, ?_, ?_⟩⟩
    · have : (1 : ℤ) ≤ P := by rw [hPY]; exact_mod_cast hlo
      omega
    · have : (P : ℤ) ≤ d.pivotBound := by rw [hPY]; exact_mod_cast hhi
      exact_mod_cast this
    · exact_mod_cast hgap
    · have hu : IsUnit (P : ZMod w.natAbs) := by
        simpa only [← hPY, Int.cast_natCast] using hunit
      exact (ZMod.isUnit_iff_coprime P w.natAbs).mp hu
  · rintro ⟨P, hp⟩
    have hvalue : f.value (fun j => (a j : ℚ)) = (P : ℤ) := by
      have he : v * (R : ℤ) - w * (L : ℤ) = s * P := hp.relation
      rw [hf, he]
      push_cast
      exact mul_div_cancel_left₀ (P : ℚ) (Int.cast_ne_zero.mpr hs)
    have hreal : f.realValue a = (P : ℝ) := by
      rw [HistoryFormula.realValue_ratCast, hvalue, Rat.cast_intCast, Int.cast_natCast]
    refine ⟨⟨(P : ℤ), hvalue, ?_⟩, hp.root_unit, ?_, ?_, ?_, hp.left_bound, hp.right_bound⟩
    · simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime P w.natAbs).mpr hp.pivot_unit
    · rw [hreal]; exact_mod_cast hp.pivot_pos
    · rw [hreal]; exact_mod_cast hp.pivot_bound
    · exact_mod_cast hp.range_gap

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordTransferGuardReplay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

noncomputable def WordTransferTemplate.guards {σ : Type*} :
    {n : ℕ} → WordTransferTemplate σ n → (t : FrequencyTree ℤ n) →
      NonzeroInternalFrequencies n t → (σ → HistoryFormula σ) → List (WordTransferGuard σ)
  | 0, .leaf _, _, _, _ => []
  | n + 1, .node d l r, t, hn, env =>
      let step := wordTransferStep d t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) hn.1
      wordTransferGuard d t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) hn.1 env ::
        (l.guards t.2.1 hn.2.1 (BranchingWordHistory.updatedFormulas step env) ++
          r.guards t.2.2 hn.2.2 (BranchingWordHistory.updatedFormulas step env))

theorem wordTransferUpdatedFormulas_nat {σ : Type*} {n : ℕ}
    (d : WordTransferNode σ) (l r : WordTransferTemplate σ n) (x : σ → ℕ)
    (s v w : ℤ) (hs : s ≠ 0) (P : ℕ)
    (hp : ValidTransferNode (wordTransferSystem σ) ((WordTransferTemplate.node d l r).state x) s v w P)
    (env : σ → HistoryFormula σ) (a : σ → ℤ)
    (henv : ∀ i, (env i).value (fun j => (a j : ℚ)) = (x i : ℚ)) :
    ∀ i, (BranchingWordHistory.updatedFormulas (wordTransferStep d s v w hs) env i).value
      (fun j => (a j : ℚ)) = (Function.update x d.target P i : ℚ) := by
  have hu := BranchingWordHistory.updatedFormulas_value (wordTransferStep d s v w hs)
    env (fun j => (a j : ℚ)) (fun i => (x i : ℤ))
    (by intro i; simpa only [Int.cast_natCast] using henv i)
    (wordTransferStep_valid d l r x s v w P hp)
  rw [wordTransferStep_apply d l r x s v w P hp] at hu
  intro i
  simpa only [Int.cast_natCast] using hu i


theorem WordTransferTemplate.guards_iff {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (env : σ → HistoryFormula σ)
    (a : σ → ℤ) (x : σ → ℕ)
    (henv : ∀ i, (env i).value (fun j => (a j : ℚ)) = (x i : ℚ)) :
    (∀ g ∈ template.guards t hn env, g.ValidAt a) ↔
      ValidTransferHistory (wordTransferSystem σ) n (template.state x) t := by
  induction template generalizing env x with
  | leaf word => simp [guards, ValidTransferHistory]
  | @node n d l r hl hr =>
    let step := wordTransferStep d t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) hn.1
    change (∀ g ∈ wordTransferGuard d t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) hn.1 env ::
      (l.guards t.2.1 hn.2.1 (BranchingWordHistory.updatedFormulas step env) ++
        r.guards t.2.2 hn.2.2 (BranchingWordHistory.updatedFormulas step env)), g.ValidAt a) ↔ _
    simp only [List.mem_cons, List.mem_append, or_imp, forall_and, forall_eq]
    rw [wordTransferGuard_iff d l r _ _ _ hn.1 env a x henv]
    constructor
    · rintro ⟨⟨P, hp⟩, hL, hR⟩
      have hu := wordTransferUpdatedFormulas_nat d l r x _ _ _ hn.1 P hp env a henv
      exact ⟨P, hp, (hl _ _ _ _ hu).mp hL, (hr _ _ _ _ hu).mp hR⟩
    · rintro ⟨P, hp, hL, hR⟩
      have hu := wordTransferUpdatedFormulas_nat d l r x _ _ _ hn.1 P hp env a henv
      exact ⟨⟨P, hp⟩, (hl _ _ _ _ hu).mpr hL, (hr _ _ _ _ hu).mpr hR⟩

theorem WordTransferTemplate.guards_length {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (env : σ → HistoryFormula σ) :
    (template.guards t hn env).length = 2 ^ n - 1 := by
  induction template generalizing env with
  | leaf word => rfl
  | @node n d l r hl hr =>
    simp only [guards, List.length_cons, List.length_append, hl, hr, pow_succ]
    have := Nat.one_le_two_pow (n := n)
    omega

theorem WordTransferTemplate.guards_pivots {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (env : σ → HistoryFormula σ) :
    (template.guards t hn env).map WordTransferGuard.pivot =
      (template.branching t hn).pivotFormulas env := by
  induction template generalizing env with
  | leaf word => rfl
  | @node n d l r hl hr =>
    simp only [guards, branching, BranchingWordHistory.pivotFormulas,
      List.map_cons, List.map_append, hl, hr]
    rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordTransferGuardPolynomial.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

noncomputable def WordTransferGuard.residueAt {σ : Type*} (g : WordTransferGuard σ) (x : σ → ℤ) : Prop :=
  smallDivisionTest (MvPolynomial.eval₂Hom (RingHom.id ℤ) x g.pivot.cleared.numerator)
    g.pivot.cleared.denominator g.right.natAbs ∧
  smallDivisionTest (MvPolynomial.eval₂Hom (RingHom.id ℤ) x g.rightProduct.cleared.numerator)
    g.rightProduct.cleared.denominator g.root.natAbs

def WordTransferGuard.frequencyBounds {σ : Type*} (g : WordTransferGuard σ) : Prop :=
  g.left.natAbs ≤ g.childBound ∧ g.right.natAbs ≤ g.childBound

noncomputable def WordTransferGuard.polynomials {σ : Type*}
    (g : WordTransferGuard σ) (a : σ → ℤ) (coord : σ) : Fin 3 → Polynomial ℝ :=
  ![formulaPolynomial g.pivot (fun j => (a j : ℝ)) coord - Polynomial.C 1,
    Polynomial.C (g.pivotBound : ℝ) - formulaPolynomial g.pivot (fun j => (a j : ℝ)) coord,
    formulaPolynomial g.rightProduct (fun j => (a j : ℝ)) coord -
      Polynomial.C ((2 * g.pivotBound * g.childBound + 1 : ℕ) : ℝ)]

theorem WordTransferGuard.gap_iff {σ : Type*} (g : WordTransferGuard σ) (x : σ → ℤ)
    (h : g.residueAt x) :
    ((2 * g.pivotBound * g.childBound : ℕ) : ℝ) < g.rightProduct.realValue x ↔
      ((2 * g.pivotBound * g.childBound + 1 : ℕ) : ℝ) ≤ g.rightProduct.realValue x := by
  obtain ⟨y, hy, _⟩ := (g.rightProduct.smallDivisionTest_iff x g.root.natAbs).mp h.2
  have he : g.rightProduct.realValue x = (y : ℝ) := by
    rw [HistoryFormula.realValue_ratCast, hy, Rat.cast_intCast]
  rw [he]
  constructor
  · intro h
    have hi : ((2 * g.pivotBound * g.childBound : ℕ) : ℤ) < y := by exact_mod_cast h
    have hj : ((2 * g.pivotBound * g.childBound + 1 : ℕ) : ℤ) ≤ y := by omega
    exact_mod_cast hj
  · intro h
    have hi : ((2 * g.pivotBound * g.childBound + 1 : ℕ) : ℤ) ≤ y := by exact_mod_cast h
    have hj : ((2 * g.pivotBound * g.childBound : ℕ) : ℤ) < y := by omega
    exact_mod_cast hj


theorem WordTransferGuard.validAt_polynomials {σ : Type*}
    (g : WordTransferGuard σ) (a : σ → ℤ) (coord : σ) (z : ℤ) :
    g.ValidAt (Function.update a coord z) ↔
      g.residueAt (Function.update a coord z) ∧ g.frequencyBounds ∧
        ∀ j, 0 ≤ (g.polynomials a coord j).eval (z : ℝ) := by
  have hrange : (∀ j, 0 ≤ (g.polynomials a coord j).eval (z : ℝ)) ↔
      1 ≤ g.pivot.realValue (Function.update a coord z) ∧
      g.pivot.realValue (Function.update a coord z) ≤ g.pivotBound ∧
      ((2 * g.pivotBound * g.childBound + 1 : ℕ) : ℝ) ≤
        g.rightProduct.realValue (Function.update a coord z) := by
    simp only [polynomials, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_fin_one, Fin.forall_fin_zero, Polynomial.eval_sub, Polynomial.eval_C,
      formulaPolynomial_eval_update, sub_nonneg, and_true]
  rw [hrange]
  constructor
  · rintro ⟨hp, hr, hlo, hhi, hgap, hv, hw⟩
    exact ⟨⟨hp, hr⟩, ⟨hv, hw⟩, hlo, hhi, (g.gap_iff _ ⟨hp, hr⟩).mp hgap⟩
  · rintro ⟨⟨hp, hr⟩, ⟨hv, hw⟩, hlo, hhi, hgap⟩
    exact ⟨hp, hr, hlo, hhi, (g.gap_iff _ ⟨hp, hr⟩).mpr hgap, hv, hw⟩

theorem WordTransferGuard.polynomials_degree {σ : Type*}
    (g : WordTransferGuard σ) (a : σ → ℤ) (coord : σ) :
    ∀ j, (g.polynomials a coord j).natDegree ≤ max g.pivot.cost g.rightProduct.cost := by
  intro j
  fin_cases j
  · apply (Polynomial.natDegree_sub_le _ _).trans
    simp only [Polynomial.natDegree_C, max_zero]
    exact (formulaPolynomial_degree _ _ _).trans (Nat.le_max_left _ _)
  · apply (Polynomial.natDegree_sub_le _ _).trans
    simp only [Polynomial.natDegree_C, zero_max]
    exact (formulaPolynomial_degree _ _ _).trans (Nat.le_max_left _ _)
  · apply (Polynomial.natDegree_sub_le _ _).trans
    simp only [Polynomial.natDegree_C, max_zero]
    exact (formulaPolynomial_degree _ _ _).trans (Nat.le_max_right _ _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordTransferGuardBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem HistoryFormula.bind_listProduct {σ τ : Type*} (fs : List (HistoryFormula σ))
    (env : σ → HistoryFormula τ) :
    (HistoryFormula.listProduct fs).bind env = HistoryFormula.listProduct (fs.map (fun F => F.bind env)) := by
  induction fs with
  | nil => rfl
  | cons F fs ih => simp only [listProduct, bind, List.map_cons, ih]

theorem wordTransferGuard_pivot {σ : Type*} (d : WordTransferNode σ)
    (s v w : ℤ) (hs : s ≠ 0) (env : σ → HistoryFormula σ) :
    (wordTransferGuard d s v w hs env).pivot =
      .solve (HistoryFormula.listProduct (d.left.map env))
        (HistoryFormula.listProduct (d.right.map env)) v w s hs := by
  simp only [wordTransferGuard, HistoryPivotStep.formula, wordTransferStep, HistoryFormula.bind,
    HistoryFormula.bind_listProduct, List.map_map, Function.comp_def]

theorem WordTransferTemplate.guards_right_le_pivot {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (env : σ → HistoryFormula σ) :
    ∀ g ∈ template.guards t hn env,
      g.rightProduct.cost ≤ g.pivot.cost ∧
      ∀ s ∈ g.rightProduct.frequencies, s ∈ g.pivot.frequencies := by
  induction template generalizing env with
  | leaf word => simp [guards]
  | @node n d l r hl hr =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · rw [wordTransferGuard_pivot]
      constructor
      · change (HistoryFormula.listProduct (d.right.map env)).cost ≤
          (HistoryFormula.listProduct (d.left.map env)).cost +
            (HistoryFormula.listProduct (d.right.map env)).cost + 2
        omega
      · intro s hs
        exact List.mem_cons_of_mem _ (List.mem_append_right _ hs)
    · rcases List.mem_append.mp hg with hg | hg
      · exact hl _ _ _ _ hg
      · exact hr _ _ _ _ hg

theorem WordTransferTemplate.guards_cost {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (B : ℕ) (hB : 1 ≤ B)
    (hwords : template.WordsBounded B) :
    ∀ g ∈ template.guards t hn .prime,
      max g.pivot.cost g.rightProduct.cost ≤ B ^ (n + 1) := by
  intro g hg
  have hp : g.pivot ∈ (template.branching t hn).pivotFormulas .prime := by
    rw [← template.guards_pivots]
    exact List.mem_map.mpr ⟨g, hg, rfl⟩
  have hc : g.pivot.cost ≤ B ^ (n + 1) := by
    simpa only [Nat.one_mul] using
      (template.branching_formula_cost t hn B 1 hB (by omega) hwords .prime (fun _ => le_rfl)).2 _ hp
  exact max_le hc ((template.guards_right_le_pivot t hn .prime g hg).1.trans hc)

theorem WordTransferTemplate.guards_denominator_period {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (B : ℕ) (hB : 1 ≤ B)
    (hwords : template.WordsBounded B) (s : ℤ)
    (hs : s ∣ (historyFrequencyBase (internalFrequencyList n t) : ℤ)) :
    ∀ g ∈ template.guards t hn .prime,
      g.pivot.cleared.denominator * s ∣
        (historyFrequencyPeriod (internalFrequencyList n t) (B ^ (n + 1) + 1) : ℤ) ∧
      g.rightProduct.cleared.denominator * s ∣
        (historyFrequencyPeriod (internalFrequencyList n t) (B ^ (n + 1) + 1) : ℤ) := by
  intro g hg
  have hp : g.pivot ∈ (template.branching t hn).pivotFormulas .prime := by
    rw [← template.guards_pivots]
    exact List.mem_map.mpr ⟨g, hg, rfl⟩
  constructor
  · exact (template.branching_denominator_period t hn B hB hwords s hs).2 _ hp
  · have hfreq := (template.branching_frequencies_dvd t hn
      (historyFrequencyBase (internalFrequencyList n t) : ℤ)
      (fun a ha => frequency_dvd_historyFrequencyBase _ a ha) .prime
      (by intro i a ha; simp only [HistoryFormula.frequencies, List.not_mem_nil] at ha)).2 _ hp
    have hright := (template.guards_right_le_pivot t hn .prime g hg).2
    have hc := (le_max_right g.pivot.cost g.rightProduct.cost).trans
      (template.guards_cost t hn B hB hwords g hg)
    simp only [historyFrequencyPeriod, Nat.cast_pow]
    exact (g.rightProduct.denominator_test_period _ s
      (fun a ha => hfreq a (hright a ha)) hs).trans
        (pow_dvd_pow _ (Nat.add_le_add_right (g.rightProduct.frequency_count_le_cost.trans hc) 1))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordTransferGuardFamily.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def wordGuardNumerators {σ : Type*} {k : ℕ} (G : Fin k → WordTransferGuard σ) :
    Fin (k + k) → MvPolynomial σ ℤ :=
  Fin.append (fun i => (G i).pivot.cleared.numerator) (fun i => (G i).rightProduct.cleared.numerator)

noncomputable def wordGuardDenominators {σ : Type*} {k : ℕ} (G : Fin k → WordTransferGuard σ) :
    Fin (k + k) → ℤ :=
  Fin.append (fun i => (G i).pivot.cleared.denominator) (fun i => (G i).rightProduct.cleared.denominator)

def wordGuardModuli {σ : Type*} {k : ℕ} (G : Fin k → WordTransferGuard σ) : Fin (k + k) → ℕ :=
  Fin.append (fun i => (G i).right.natAbs) (fun i => (G i).root.natAbs)

noncomputable def wordGuardPolynomials {σ : Type*} {k : ℕ} (G : Fin k → WordTransferGuard σ)
    (a : σ → ℤ) (coord : σ) : Fin (k + (k + k)) → Polynomial ℝ :=
  Fin.append (fun i => (G i).polynomials a coord 0)
    (Fin.append (fun i => (G i).polynomials a coord 1) (fun i => (G i).polynomials a coord 2))

noncomputable def wordGuardKeep {σ : Type*} {k : ℕ} (G : Fin k → WordTransferGuard σ)
    (code : Fin (k + (k + k)) → Bool) : Bool :=
  decide (∀ i, (G i).frequencyBounds) && decide (∀ j, code j = true)

theorem wordGuard_residue_iff {σ : Type*} {k : ℕ} (G : Fin k → WordTransferGuard σ) (x : σ → ℤ) :
    (∀ j, smallDivisionTest (MvPolynomial.eval₂ (RingHom.id ℤ) x (wordGuardNumerators G j))
      (wordGuardDenominators G j) (wordGuardModuli G j)) ↔ ∀ i, (G i).residueAt x := by
  simp only [wordGuardNumerators, wordGuardDenominators, wordGuardModuli,
    Fin.forall_fin_add, Fin.append_left, Fin.append_right, WordTransferGuard.residueAt,
    MvPolynomial.coe_eval₂Hom, forall_and]

theorem wordGuard_keep_iff {σ : Type*} {k : ℕ} (G : Fin k → WordTransferGuard σ)
    (a : σ → ℤ) (coord : σ) (z : ℝ) :
    wordGuardKeep G (polynomialSupportCode (wordGuardPolynomials G a coord) z) = true ↔
      (∀ i, (G i).frequencyBounds) ∧ ∀ i j, 0 ≤ ((G i).polynomials a coord j).eval z := by
  simp only [wordGuardKeep, Bool.and_eq_true, decide_eq_true_eq, polynomialSupportCode,
    wordGuardPolynomials, Fin.forall_fin_add, Fin.append_left, Fin.append_right]
  constructor
  · rintro ⟨hf, h0, h1, h2⟩
    refine ⟨hf, fun i j => ?_⟩
    fin_cases j
    · exact h0 i
    · exact h1 i
    · exact h2 i
  · rintro ⟨hf, hp⟩
    exact ⟨hf, (fun i => hp i 0), (fun i => hp i 1), (fun i => hp i 2)⟩


theorem wordGuard_family_support {σ : Type*} {k : ℕ} (G : Fin k → WordTransferGuard σ)
    (a : σ → ℤ) (coord : σ) (z : ℤ) :
    (∀ i, (G i).ValidAt (Function.update a coord z)) ↔
      (∀ j, smallDivisionTest
        (MvPolynomial.eval₂ (RingHom.id ℤ) (Function.update a coord z) (wordGuardNumerators G j))
        (wordGuardDenominators G j) (wordGuardModuli G j)) ∧
      wordGuardKeep G (polynomialSupportCode (wordGuardPolynomials G a coord) (z : ℝ)) = true := by
  rw [wordGuard_residue_iff, wordGuard_keep_iff]
  simp only [WordTransferGuard.validAt_polynomials, forall_and]

theorem wordGuard_family_amplitude {σ : Type*} {k n : ℕ} (G : Fin k → WordTransferGuard σ)
    (a : σ → ℤ) (coord : σ) (F : Fin n → ClippedPolynomialFactor) (z : ℤ) :
    guardedHistoryAmplitude (wordGuardNumerators G) (wordGuardDenominators G) (wordGuardModuli G)
      a coord F (wordGuardPolynomials G a coord) (wordGuardKeep G) z =
      (if ∀ i, (G i).ValidAt (Function.update a coord z) then 1 else 0) *
        smoothPolynomialWeight F (z : ℝ) := by
  simp only [wordGuard_family_support]
  unfold guardedHistoryAmplitude polynomialAmplitude
  split_ifs <;> simp_all

theorem wordGuard_family_degree {σ : Type*} {k : ℕ} (G : Fin k → WordTransferGuard σ)
    (a : σ → ℤ) (coord : σ) :
    (∑ j, (wordGuardPolynomials G a coord j).natDegree) ≤
      3 * ∑ i, max (G i).pivot.cost (G i).rightProduct.cost := by
  simp only [wordGuardPolynomials, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have h0 := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
    (G i).polynomials_degree a coord 0)
  have h1 := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
    (G i).polynomials_degree a coord 1)
  have h2 := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
    (G i).polynomials_degree a coord 2)
  omega

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordTransferFullPeriod.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

def allFrequencyList : (n : ℕ) → FrequencyTree ℤ n → List ℤ
  | 0, t => [t]
  | n + 1, t => t.1 :: (allFrequencyList n t.2.1 ++ allFrequencyList n t.2.2)

theorem frequencyRoot_mem_allFrequencyList (n : ℕ) (t : FrequencyTree ℤ n) :
    frequencyRoot n t ∈ allFrequencyList n t := by
  cases n <;> simp [allFrequencyList, frequencyRoot]

theorem internalFrequencyList_subset_all (n : ℕ) (t : FrequencyTree ℤ n) :
    ∀ s ∈ internalFrequencyList n t, s ∈ allFrequencyList n t := by
  induction n with
  | zero => simp [internalFrequencyList]
  | succ n ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact List.mem_cons_self ..
    · rcases List.mem_append.mp hs with hs | hs
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih _ s hs))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih _ s hs))

theorem allFrequencyList_length (n : ℕ) (t : FrequencyTree ℤ n) :
    (allFrequencyList n t).length = 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allFrequencyList, List.length_cons, List.length_append, ih, pow_succ]
    have := Nat.one_le_two_pow (n := n)
    omega

theorem WordTransferTemplate.guards_frequencies_mem {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (env : σ → HistoryFormula σ) :
    ∀ g ∈ template.guards t hn env,
      g.root ∈ allFrequencyList n t ∧ g.right ∈ allFrequencyList n t := by
  induction template generalizing env with
  | leaf word => simp [guards]
  | @node n d l r hl hr =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _
        (List.mem_append_right _ (frequencyRoot_mem_allFrequencyList n t.2.2))⟩
    · rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨hs, hw⟩ := hl _ _ _ g hg
        exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ hs),
          List.mem_cons_of_mem _ (List.mem_append_left _ hw)⟩
      · obtain ⟨hs, hw⟩ := hr _ _ _ g hg
        exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ hs),
          List.mem_cons_of_mem _ (List.mem_append_right _ hw)⟩

def wordTransferFullPeriod (n : ℕ) (t : FrequencyTree ℤ n) (B : ℕ) : ℕ :=
  historyFrequencyPeriod (internalFrequencyList n t) (B ^ (n + 1) + 1) *
    historyFrequencyBase (allFrequencyList n t)

theorem wordTransferFullPeriod_pos (n : ℕ) (t : FrequencyTree ℤ n) (B : ℕ)
    (hz : ∀ s ∈ allFrequencyList n t, s ≠ 0) : 0 < wordTransferFullPeriod n t B := by
  exact Nat.mul_pos (historyFrequencyPeriod_pos _ _
    (fun s hs => hz s (internalFrequencyList_subset_all n t s hs)))
    (historyFrequencyBase_pos _ hz)


theorem WordTransferTemplate.guards_full_period {σ : Type*} {n : ℕ}
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (B : ℕ) (hB : 1 ≤ B)
    (hwords : template.WordsBounded B) :
    ∀ g ∈ template.guards t hn .prime,
      g.pivot.cleared.denominator * g.right.natAbs ∣ (wordTransferFullPeriod n t B : ℤ) ∧
      g.rightProduct.cleared.denominator * g.root.natAbs ∣ (wordTransferFullPeriod n t B : ℤ) := by
  intro g hg
  have hd := template.guards_denominator_period t hn B hB hwords 1 (one_dvd _) g hg
  simp only [mul_one] at hd
  have hf := template.guards_frequencies_mem t hn .prime g hg
  have hmod (s : ℤ) (hs : s ∈ allFrequencyList n t) :
      (s.natAbs : ℤ) ∣ (historyFrequencyBase (allFrequencyList n t) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Int.dvd_natCast.mp (frequency_dvd_historyFrequencyBase _ s hs))
  constructor
  · simpa only [wordTransferFullPeriod, Nat.cast_mul] using mul_dvd_mul hd.1 (hmod _ hf.2)
  · simpa only [wordTransferFullPeriod, Nat.cast_mul] using mul_dvd_mul hd.2 (hmod _ hf.1)

theorem wordTransferFullPeriod_le (n : ℕ) (t : FrequencyTree ℤ n) (B V : ℕ)
    (hV : ∀ s ∈ allFrequencyList n t, s.natAbs ≤ V) :
    wordTransferFullPeriod n t B ≤
      V ^ ((2 ^ n - 1) * (B ^ (n + 1) + 1) + (2 ^ (n + 1) - 1)) := by
  have hi := historyFrequencyPeriod_le (internalFrequencyList n t) V (B ^ (n + 1) + 1)
    (fun s hs => hV s (internalFrequencyList_subset_all n t s hs))
  have ha := historyFrequencyPeriod_le (allFrequencyList n t) V 1 hV
  simp only [historyFrequencyPeriod, pow_one, mul_one] at ha
  rw [internalFrequencyList_length] at hi
  rw [allFrequencyList_length] at ha
  exact (Nat.mul_le_mul hi ha).trans_eq (pow_add _ _ _).symm

theorem prime_coprime_wordTransferFullPeriod (n : ℕ) (t : FrequencyTree ℤ n) (B p : ℕ)
    (hp : p.Prime) (hsmall : ∀ s ∈ allFrequencyList n t, 0 < s.natAbs ∧ s.natAbs < p) :
    p.Coprime (wordTransferFullPeriod n t B) := by
  have hi := prime_coprime_historyFrequencyPeriod (internalFrequencyList n t) (B ^ (n + 1) + 1) p hp
    (fun s hs => hsmall s (internalFrequencyList_subset_all n t s hs))
  have ha := prime_coprime_historyFrequencyPeriod (allFrequencyList n t) 1 p hp hsmall
  simp only [historyFrequencyPeriod, pow_one] at ha
  exact hi.mul_right ha

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordTransferArrays.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann.WordTransferTemplate

open scoped Classical

variable {σ : Type*} {n : ℕ}

noncomputable def guardAt (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (i : Fin (2 ^ n - 1)) : WordTransferGuard σ :=
  (template.guards t hn .prime)[i.val]'(by rw [template.guards_length]; exact i.isLt)

noncomputable def leafAt (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (i : Fin (2 ^ n)) : WeightedWordLeaf σ :=
  (template.weightedLeaves t hn .prime)[i.val]'(by rw [template.weightedLeaves_length]; exact i.isLt)

theorem guardAt_mem (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (i : Fin (2 ^ n - 1)) :
    template.guardAt t hn i ∈ template.guards t hn .prime := List.getElem_mem _

theorem leafAt_mem (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (i : Fin (2 ^ n)) :
    template.leafAt t hn i ∈ template.weightedLeaves t hn .prime := List.getElem_mem _

theorem guardAt_valid_iff (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (x : σ → ℕ) :
    (∀ i, (template.guardAt t hn i).ValidAt (fun j => (x j : ℤ))) ↔
      ValidTransferHistory (wordTransferSystem σ) n (template.state x) t := by
  rw [← template.guards_iff t hn .prime (fun j => (x j : ℤ)) x
    (by intro i; simp only [HistoryFormula.value_prime, Int.cast_natCast])]
  constructor
  · intro h g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    have hib : i < 2 ^ n - 1 := by rwa [template.guards_length] at hi
    exact h ⟨i, hib⟩
  · intro h i
    exact h _ (template.guardAt_mem t hn i)

theorem guardAt_cost (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B)
    (i : Fin (2 ^ n - 1)) :
    max (template.guardAt t hn i).pivot.cost (template.guardAt t hn i).rightProduct.cost ≤ B ^ (n + 1) :=
  template.guards_cost t hn B hB hwords _ (template.guardAt_mem t hn i)

theorem leafAt_cost (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B)
    (i : Fin (2 ^ n)) : (template.leafAt t hn i).formula.cost ≤ B ^ (n + 1) :=
  template.weightedLeaves_cost t hn B hB hwords _ (template.leafAt_mem t hn i)

theorem guardAt_denominators_ne_zero (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) :
    ∀ i, wordGuardDenominators (template.guardAt t hn) i ≠ 0 := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [wordGuardDenominators, Fin.append_left] using
      (template.guardAt t hn j).pivot.cleared.denominator_ne_zero
  · simpa only [wordGuardDenominators, Fin.append_right] using
      (template.guardAt t hn j).rightProduct.cleared.denominator_ne_zero

theorem guardAt_full_period (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) :
    ∀ i, wordGuardDenominators (template.guardAt t hn) i *
      (wordGuardModuli (template.guardAt t hn) i : ℤ) ∣ (wordTransferFullPeriod n t B : ℤ) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [wordGuardDenominators, wordGuardModuli, Fin.append_left] using
      (template.guards_full_period t hn B hB hwords _ (template.guardAt_mem t hn j)).1
  · simpa only [wordGuardDenominators, wordGuardModuli, Fin.append_right] using
      (template.guards_full_period t hn B hB hwords _ (template.guardAt_mem t hn j)).2

end Ostmann.WordTransferTemplate

end OAI

end
