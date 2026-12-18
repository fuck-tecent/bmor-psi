import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingGiantSupportedTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetIndexCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WordRangeBounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.GroupedPhaseFactorization
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingHarmonicKeyMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TwoVertexReindex
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DiagonalTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WholePrimeGrid

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferConjugations.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def transferConjugations : (n : ℕ) → Bool → TreeLeafTuple Bool n
  | 0, b => b
  | n + 1, b => (transferConjugations n b, transferConjugations n (!b))

def transferConjugationList : ℕ → Bool → List Bool
  | 0, b => [b]
  | n + 1, b => transferConjugationList n b ++ transferConjugationList n (!b)

theorem transferConjugationList_flip (n : ℕ) (b : Bool) :
    transferConjugationList n (!b) = (transferConjugationList n b).map Bool.not := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [transferConjugationList, List.map_append, ← ih]

theorem transferLeafList_flags {State : Type*} (sys : TransferHistorySystem State)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) :
    (transferLeafList sys n σ t).map Prod.snd = transferConjugationList n true := by
  induction n generalizing σ with
  | zero => rfl
  | succ n ih =>
    simp only [transferLeafList, List.map_append]
    have hm (l : List ((State × ℤ) × Bool)) :
        (l.map (fun z => (z.1, !z.2))).map Prod.snd =
          (l.map Prod.snd).map Bool.not := by simp only [List.map_map, Function.comp_def]
    rw [hm, ih, ih, ← transferConjugationList_flip]
    rfl

theorem transferLeafList_conjugations {State : Type*} (sys : TransferHistorySystem State)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) :
    (transferLeafList sys n σ t).map (fun z => !z.2) = transferConjugationList n false := by
  rw [show (fun z : (State × ℤ) × Bool => !z.2) = Bool.not ∘ Prod.snd from rfl,
    ← List.map_map, transferLeafList_flags, ← transferConjugationList_flip]
  rfl

def treeLeafTupleList {A : Type*} : (n : ℕ) → TreeLeafTuple A n → List A
  | 0, a => [a]
  | n + 1, a => treeLeafTupleList n a.1 ++ treeLeafTupleList n a.2

theorem transferConjugations_list (n : ℕ) (b : Bool) :
    treeLeafTupleList n (transferConjugations n b) = transferConjugationList n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [transferConjugations, treeLeafTupleList, transferConjugationList, ih]

theorem transferConjugations_quartet (n : ℕ) (b : Bool) (q : TreeLeafIndex n) :
    quartetBlockEquiv Bool n (transferConjugations (n + 2) b) q =
      let c := treeLeafTupleEquiv Bool n (transferConjugations n b) q
      ((c, !c), (!c, c)) := by
  induction n generalizing b with
  | zero => cases q; cases b <;> rfl
  | succ n ih =>
    cases q with
    | inl q => exact ih b q
    | inr q => exact ih (!b) q

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordRangeWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical SchwartzMap FourierTransform ComplexConjugate

noncomputable def WordRangeDecoration.weight {σ : Type*}
    (leaf : WordTransferState σ → ℤ → ℂ) :
    {n : ℕ} → WordRangeDecoration σ n → WordTransferTemplate σ n →
      (σ → ℕ) → FrequencyTree ℤ n → ℂ
  | 0, .leaf ranges, .leaf word, x, v =>
      (if ∀ r ∈ ranges, r.Holds x then 1 else 0) * leaf ((WordTransferTemplate.leaf word).state x) v
  | n + 1, .node ranges L R, .node d l r, x, t =>
      let P := historyPivot (wordTransferSystem σ) ((WordTransferTemplate.node d l r).state x)
        t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
      if ValidTransferNode (wordTransferSystem σ) ((WordTransferTemplate.node d l r).state x)
          t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) P then
        (if ∀ q ∈ ranges, q.Holds x then 1 else 0) *
          L.weight leaf l (Function.update x d.target P) t.2.1 *
          star (R.weight leaf r (Function.update x d.target P) t.2.2)
      else 0

theorem WordRangeDecoration.weight_eq {σ : Type*} {n : ℕ}
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (leaf : WordTransferState σ → ℤ → ℂ) (x : σ → ℕ) (t : FrequencyTree ℤ n) :
    D.weight leaf template x t =
      (if D.ValidAt template x t then 1 else 0) *
        recursiveTransferWeight (wordTransferSystem σ) leaf (fun _ _ _ _ => 1) n (template.state x) t := by
  induction template generalizing x with
  | leaf word =>
    cases D
    simp only [weight, ValidAt, recursiveTransferWeight]
    congr 1
    congr 1
  | @node n d l r ihL ihR =>
    cases D with
    | node ranges L R =>
      let P := historyPivot (wordTransferSystem σ) ((WordTransferTemplate.node d l r).state x)
        t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
      by_cases hp : ValidTransferNode (wordTransferSystem σ) ((WordTransferTemplate.node d l r).state x)
          t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) P
      · rw [recursiveTransferWeight_node _ _ _ n _ t P hp]
        simp only [weight, ValidAt, hp, ite_true, P, ihL, ihR, Complex.ofReal_one, one_mul,
          wordTransferLeftState_node, wordTransferRightState_node]
        split_ifs <;> simp_all
      · simp only [weight, recursiveTransferWeight, P, hp, ite_false, mul_zero]

noncomputable def WordFourierParameters.rangedCoefficient {σ : Type*} {n : ℕ}
    (p : WordFourierParameters n) (D : WordRangeDecoration σ n)
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (ht : NonzeroInternalFrequencies n t) (x : σ → ℤ) : ℂ :=
  (if ∀ r ∈ D.formulas template t ht .prime, r.Holds x then 1 else 0) * p.coefficient template t ht x


theorem WordRangeDecoration.weight_coefficient {σ : Type*} {n : ℕ}
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (x : σ → ℕ) (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
    (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ y, conj (ψ y) = ψ y) (X lo hi : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) :
    D.weight
      (fun τ v => (if (wordTransferLeafValue τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
        normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((wordTransferLeafValue τ : ℝ) / X))
      template x t =
      (WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi).rangedCoefficient
        D template t ht (fun i => (x i : ℤ)) := by
  rw [weight_eq, template.recursive_weight_coefficient x t ht ψ hreal X lo hi hlo hhi,
    WordFourierParameters.rangedCoefficient]
  by_cases hv : ValidTransferHistory (wordTransferSystem σ) n (template.state x) t
  · have he := D.formulas_iff template t ht .prime (fun i => (x i : ℤ)) x
      (fun i => by simp only [HistoryFormula.value_prime, Int.cast_natCast]) hv
    simp only [he]
  · rw [WordFourierParameters.uniform_coefficient]
    simp only [hv, ite_false, mul_zero]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordRangePolynomial.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def WordRangeDecoration.rangeAt {σ : Type*} {n : ℕ}
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (i : Fin D.count) : HistoryRange σ :=
  (D.formulas template t ht .prime)[i.val]'(by rw [D.formulas_length]; exact i.isLt)

theorem WordRangeDecoration.rangeAt_mem {σ : Type*} {n : ℕ}
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (i : Fin D.count) :
    D.rangeAt template t ht i ∈ D.formulas template t ht .prime := List.getElem_mem _

theorem WordRangeDecoration.rangeAt_all {σ : Type*} {n : ℕ}
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (x : σ → ℤ) :
    (∀ i, (D.rangeAt template t ht i).Holds x) ↔
      ∀ r ∈ D.formulas template t ht .prime, r.Holds x := by
  constructor
  · intro h r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi' : i < D.count := by rwa [D.formulas_length] at hi
    exact h ⟨i, hi'⟩
  · intro h i
    exact h _ (D.rangeAt_mem template t ht i)

noncomputable def WordRangeDecoration.polynomials {σ : Type*} {n : ℕ}
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (a : σ → ℤ) (coord : σ) :
    Fin (D.count + D.count) → Polynomial ℝ :=
  formulaRangePolynomials (fun i => (D.rangeAt template t ht i).formula)
    (fun i => (a i : ℝ)) coord (fun i => (D.rangeAt template t ht i).lower)
    (fun i => (D.rangeAt template t ht i).upper)

theorem WordRangeDecoration.polynomials_iff {σ : Type*} {n : ℕ}
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (a : σ → ℤ) (coord : σ) (z : ℤ) :
    polynomialRangeKeep D.count
        (polynomialSupportCode (D.polynomials template t ht a coord) (z : ℝ)) = true ↔
      ∀ r ∈ D.formulas template t ht .prime, r.Holds (Function.update a coord z) := by
  rw [polynomials, formulaRangePolynomials_iff]
  simp only [formulaPolynomial_eval_update]
  exact D.rangeAt_all template t ht _

theorem WordRangeDecoration.polynomials_degree {σ : Type*} {n : ℕ}
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (a : σ → ℤ) (coord : σ)
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hD : D.WordsBounded B) :
    (∑ i, (D.polynomials template t ht a coord i).natDegree) ≤ 2 * D.count * B ^ (n + 1) := by
  apply (formulaRangePolynomials_degree _ _ _ _ _).trans
  have hs : (∑ i, (D.rangeAt template t ht i).formula.cost) ≤ D.count * B ^ (n + 1) := by
    calc
      _ ≤ ∑ _ : Fin D.count, B ^ (n + 1) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [Nat.one_mul] using D.formulas_cost template t ht .prime B 1 hB le_rfl hwords hD
          (fun _ => le_rfl) _ (D.rangeAt_mem template t ht i)
      _ = _ := by simp
  nlinarith


theorem guardedHistoryAmplitude_extra {σ I : Type*} [Fintype I] {n t u : ℕ}
    (N : I → MvPolynomial σ ℤ) (d : I → ℤ) (s : I → ℕ) (a : σ → ℤ) (coord : σ)
    (F : Fin n → ClippedPolynomialFactor) (H : Fin t → Polynomial ℝ) (J : Fin u → Polynomial ℝ)
    (keep : (Fin t → Bool) → Bool) (extra : (Fin u → Bool) → Bool) (z : ℤ) :
    guardedHistoryAmplitude N d s a coord F (Fin.append H J) (pairedPolynomialKeep keep extra) z =
      (if extra (polynomialSupportCode J (z : ℝ)) = true then 1 else 0) *
        guardedHistoryAmplitude N d s a coord F H keep z := by
  have hleft : (fun i => polynomialSupportCode (Fin.append H J) (z : ℝ) (Fin.castAdd u i)) =
      polynomialSupportCode H (z : ℝ) := by
    funext i
    simp only [polynomialSupportCode, Fin.append_left]
  have hright : (fun i => polynomialSupportCode (Fin.append H J) (z : ℝ) (Fin.natAdd t i)) =
      polynomialSupportCode J (z : ℝ) := by
    funext i
    simp only [polynomialSupportCode, Fin.append_right]
  simp only [guardedHistoryAmplitude, polynomialAmplitude, pairedPolynomialKeep,
    hleft, hright, Bool.and_eq_true]
  split_ifs <;> simp_all

namespace WordFourierParameters

noncomputable def rangedPolynomials {σ : Type*} {n : ℕ} (p : WordFourierParameters n)
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (a : σ → ℤ) (coord : σ) :=
  Fin.append (p.polynomials template t ht a coord) (D.polynomials template t ht a coord)

noncomputable def rangedKeep {σ : Type*} {n : ℕ}
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) :=
  pairedPolynomialKeep (keep template t ht) (polynomialRangeKeep D.count)

theorem rangedCoefficient_local {σ : Type*} {n : ℕ} (p : WordFourierParameters n)
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (a : σ → ℤ) (coord : σ) (z : ℤ) :
    p.rangedCoefficient D template t ht (Function.update a coord z) =
      guardedHistoryAmplitude (wordGuardNumerators (template.guardAt t ht))
        (wordGuardDenominators (template.guardAt t ht)) (wordGuardModuli (template.guardAt t ht))
        a coord (p.factors template t ht a coord) (p.rangedPolynomials D template t ht a coord)
        (rangedKeep D template t ht) z := by
  rw [rangedPolynomials, rangedKeep, guardedHistoryAmplitude_extra, ← coefficient_local]
  unfold rangedCoefficient
  simp only [D.polynomials_iff template t ht a coord z]

theorem ranged_complexity_bound {σ : Type*} {n : ℕ} (p : WordFourierParameters n)
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (a : σ → ℤ) (coord : σ)
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hD : D.WordsBounded B) :
    polynomialWeightComplexity (p.factors template t ht a coord)
      (p.rangedPolynomials D template t ht a coord) ≤
      (3 * 2 ^ n + 3 * (2 ^ n - 1) + 2 * D.count) * B ^ (n + 1) := by
  have hbase := p.complexity_bound template t ht a coord B hB hwords
  have hextra := D.polynomials_degree template t ht a coord B hB hwords hD
  simp only [polynomialWeightComplexity, rangedPolynomials, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right] at *
  nlinarith

end WordFourierParameters

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordUnitReplay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

structure HistoryUnitGuard (σ : Type*) where
  formula : HistoryFormula σ
  modulus : ℕ

noncomputable def HistoryUnitGuard.Holds {σ : Type*} (g : HistoryUnitGuard σ) (a : σ → ℤ) : Prop :=
  smallDivisionTest (MvPolynomial.eval₂Hom (RingHom.id ℤ) a g.formula.cleared.numerator)
    g.formula.cleared.denominator g.modulus

noncomputable def WordRange.toUnitGuard {σ : Type*} (r : WordRange σ)
    (env : σ → HistoryFormula σ) (s : ℤ) : HistoryUnitGuard σ :=
  ⟨(r.toHistory env).formula, s.natAbs⟩

theorem WordRange.toUnitGuard_holds {σ : Type*} (r : WordRange σ)
    (env : σ → HistoryFormula σ) (s : ℤ) (a : σ → ℤ) (x : σ → ℕ)
    (henv : ∀ i, (env i).value (fun j => (a j : ℚ)) = (x i : ℚ)) :
    (r.toUnitGuard env s).Holds a ↔ ((r.word.map x).prod).Coprime s.natAbs := by
  have hval := BranchingWordHistory.wordFormula_value r.word env (fun j => (a j : ℚ))
    (fun i => (x i : ℤ)) (fun i => by simpa only [Int.cast_natCast] using henv i)
  have hprod : (r.word.map (fun i => (x i : ℤ))).prod = ((r.word.map x).prod : ℤ) := by
    induction r.word with
    | nil => rfl
    | cons i is ih => simp only [List.map_cons, List.prod_cons, ih, Nat.cast_mul]
  rw [hprod] at hval
  change smallDivisionTest
    (MvPolynomial.eval₂Hom (RingHom.id ℤ) a (r.toHistory env).formula.cleared.numerator)
    (r.toHistory env).formula.cleared.denominator s.natAbs ↔ _
  dsimp only [WordRange.toHistory]
  rw [HistoryFormula.smallDivisionTest_of_value _ a _ hval s.natAbs]
  simpa only [Int.cast_natCast] using ZMod.isUnit_iff_coprime (r.word.map x).prod s.natAbs


noncomputable def WordRangeDecoration.UnitsAt {σ : Type*} :
    {n : ℕ} → WordRangeDecoration σ n → WordTransferTemplate σ n →
      (σ → ℕ) → FrequencyTree ℤ n → Prop
  | 0, .leaf ranges, .leaf _, x, v => ∀ r ∈ ranges, ((r.word.map x).prod).Coprime v.natAbs
  | n + 1, .node ranges L R, .node d l r, x, t =>
      let P := historyPivot (wordTransferSystem σ) ((WordTransferTemplate.node d l r).state x)
        t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
      (∀ q ∈ ranges, ((q.word.map x).prod).Coprime t.1.natAbs) ∧
        L.UnitsAt l (Function.update x d.target P) t.2.1 ∧
        R.UnitsAt r (Function.update x d.target P) t.2.2

noncomputable def WordRangeDecoration.unitGuards {σ : Type*} :
    {n : ℕ} → WordRangeDecoration σ n → WordTransferTemplate σ n →
      (t : FrequencyTree ℤ n) → NonzeroInternalFrequencies n t →
        (σ → HistoryFormula σ) → List (HistoryUnitGuard σ)
  | 0, .leaf ranges, .leaf _, v, _, env => ranges.map (fun r => r.toUnitGuard env v)
  | n + 1, .node ranges L R, .node d l r, t, ht, env =>
      let next := BranchingWordHistory.updatedFormulas
        (wordTransferStep d t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) ht.1) env
      ranges.map (fun q => q.toUnitGuard env t.1) ++
        (L.unitGuards l t.2.1 ht.2.1 next ++ R.unitGuards r t.2.2 ht.2.2 next)


theorem WordRangeDecoration.unitGuards_iff {σ : Type*} {n : ℕ}
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
    (env : σ → HistoryFormula σ) (a : σ → ℤ) (x : σ → ℕ)
    (henv : ∀ i, (env i).value (fun j => (a j : ℚ)) = (x i : ℚ))
    (hv : ValidTransferHistory (wordTransferSystem σ) n (template.state x) t) :
    (∀ g ∈ D.unitGuards template t ht env, g.Holds a) ↔ D.UnitsAt template x t := by
  induction template generalizing env x with
  | leaf word =>
    cases D with
    | leaf ranges =>
      simp only [unitGuards, UnitsAt, List.forall_mem_map]
      exact forall₂_congr fun r _ => r.toUnitGuard_holds env t a x henv
  | @node n d l r ihL ihR =>
    cases D with
    | node ranges L R =>
      obtain ⟨P, hp, hvL, hvR⟩ := hv
      have hu := wordTransferUpdatedFormulas_nat d l r x _ _ _ ht.1 P hp env a henv
      simp only [unitGuards, List.forall_mem_append, List.forall_mem_map, UnitsAt, hp.historyPivot_eq]
      apply and_congr (forall₂_congr fun q _ => q.toUnitGuard_holds env t.1 a x henv)
      exact and_congr (ihL L t.2.1 ht.2.1 _ _ hu hvL) (ihR R t.2.2 ht.2.2 _ _ hu hvR)

theorem WordRangeDecoration.unitGuards_length {σ : Type*} {n : ℕ}
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (env : σ → HistoryFormula σ) :
    (D.unitGuards template t ht env).length = D.count := by
  induction template generalizing env with
  | leaf word => cases D; simp only [unitGuards, count, List.length_map]
  | node d l r ihL ihR =>
    cases D
    simp only [unitGuards, count, List.length_append, List.length_map, ihL, ihR]
    omega

theorem WordRangeDecoration.unitGuards_formulas {σ : Type*} {n : ℕ}
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (env : σ → HistoryFormula σ) :
    (D.unitGuards template t ht env).map HistoryUnitGuard.formula =
      (D.formulas template t ht env).map HistoryRange.formula := by
  induction template generalizing env with
  | leaf word =>
    cases D
    simp only [unitGuards, formulas, List.map_map, Function.comp_def, WordRange.toUnitGuard]
  | node d l r ihL ihR =>
    cases D
    simp only [unitGuards, formulas, List.map_append, ihL, ihR, List.map_map,
      Function.comp_def, WordRange.toUnitGuard]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordUnitPeriod.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem WordRangeDecoration.formulas_frequencies_dvd {σ : Type*} {n : ℕ}
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (M : ℤ)
    (hfreq : ∀ s ∈ internalFrequencyList n t, s ∣ M)
    (env : σ → HistoryFormula σ) (henv : ∀ i s, s ∈ (env i).frequencies → s ∣ M) :
    ∀ r ∈ D.formulas template t ht env, ∀ s ∈ r.formula.frequencies, s ∣ M := by
  induction template generalizing env with
  | leaf word =>
    cases D with
    | leaf ranges =>
      intro r hr
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
      apply HistoryFormula.frequencies_listProduct_dvd
      intro F hF
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hF
      exact henv i
  | @node n d l r ihL ihR =>
    cases D with
    | node ranges L R =>
      let step := wordTransferStep d t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) ht.1
      have hs : step.s ∣ M := hfreq _ (List.mem_cons_self ..)
      have hhead := HistoryFormula.frequencies_bind_dvd step.formula env M
        (step.formula_frequencies_dvd M hs) henv
      have hu : ∀ i s, s ∈ (BranchingWordHistory.updatedFormulas step env i).frequencies → s ∣ M := by
        intro i s hi
        by_cases he : i = step.target
        · subst i
          exact hhead s (by simpa only [BranchingWordHistory.updatedFormulas, Function.update_self] using hi)
        · exact henv i s (by simpa only [BranchingWordHistory.updatedFormulas, Function.update_of_ne he] using hi)
      have hL := ihL L t.2.1 ht.2.1
        (fun s hs => hfreq s (List.mem_cons_of_mem _ (List.mem_append_left _ hs))) _ hu
      have hR := ihR R t.2.2 ht.2.2
        (fun s hs => hfreq s (List.mem_cons_of_mem _ (List.mem_append_right _ hs))) _ hu
      intro q hq
      change q ∈ ranges.map (fun q => q.toHistory env) ++ _ at hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hq
        apply HistoryFormula.frequencies_listProduct_dvd
        intro F hF
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hF
        exact henv i
      · rcases List.mem_append.mp hq with hq | hq
        · exact hL q hq
        · exact hR q hq

theorem WordRangeDecoration.formulas_denominator_period {σ : Type*} {n : ℕ}
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hD : D.WordsBounded B) :
    ∀ r ∈ D.formulas template t ht .prime, r.formula.cleared.denominator ∣
      (historyFrequencyPeriod (internalFrequencyList n t) (B ^ (n + 1) + 1) : ℤ) := by
  have hfreq := D.formulas_frequencies_dvd template t ht
    (historyFrequencyBase (internalFrequencyList n t) : ℤ)
    (fun s hs => frequency_dvd_historyFrequencyBase _ s hs) .prime
    (by intro i s hs; simp only [HistoryFormula.frequencies, List.not_mem_nil] at hs)
  intro r hr
  have hc : r.formula.cost ≤ B ^ (n + 1) := by
    simpa only [Nat.one_mul] using D.formulas_cost template t ht .prime B 1 hB le_rfl
      hwords hD (fun _ => le_rfl) r hr
  have hd := r.formula.denominator_test_period
    (historyFrequencyBase (internalFrequencyList n t) : ℤ) 1 (hfreq r hr) (one_dvd _)
  simp only [mul_one] at hd
  simp only [historyFrequencyPeriod, Nat.cast_pow]
  exact hd.trans (pow_dvd_pow _ (Nat.add_le_add_right (r.formula.frequency_count_le_cost.trans hc) 1))

theorem WordRangeDecoration.unitGuards_modulus {σ : Type*} {n : ℕ}
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (env : σ → HistoryFormula σ) :
    ∀ g ∈ D.unitGuards template t ht env, ∃ s ∈ allFrequencyList n t, g.modulus = s.natAbs := by
  induction template generalizing env with
  | leaf word =>
    cases D with
    | leaf ranges =>
      intro g hg
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
      exact ⟨t, List.mem_singleton_self _, rfl⟩
  | @node n d l r ihL ihR =>
    cases D with
    | node ranges L R =>
      intro g hg
      change g ∈ ranges.map (fun q => q.toUnitGuard env t.1) ++ _ at hg
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
        exact ⟨t.1, List.mem_cons_self .., rfl⟩
      · rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨s, hs, he⟩ := ihL L _ _ _ g hg
          exact ⟨s, List.mem_cons_of_mem _ (List.mem_append_left _ hs), he⟩
        · obtain ⟨s, hs, he⟩ := ihR R _ _ _ g hg
          exact ⟨s, List.mem_cons_of_mem _ (List.mem_append_right _ hs), he⟩


theorem WordRangeDecoration.unitGuards_period {σ : Type*} {n : ℕ}
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hD : D.WordsBounded B) :
    ∀ g ∈ D.unitGuards template t ht .prime,
      g.formula.cleared.denominator * (g.modulus : ℤ) ∣ (wordTransferFullPeriod n t B : ℤ) := by
  intro g hg
  have hF : g.formula ∈ (D.formulas template t ht .prime).map HistoryRange.formula := by
    rw [← D.unitGuards_formulas]
    exact List.mem_map.mpr ⟨g, hg, rfl⟩
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hF
  have hd := D.formulas_denominator_period template t ht B hB hwords hD r hr
  rw [he] at hd
  obtain ⟨s, hs, he⟩ := D.unitGuards_modulus template t ht .prime g hg
  have hm : (g.modulus : ℤ) ∣ (historyFrequencyBase (allFrequencyList n t) : ℤ) := by
    rw [he]
    exact Int.natCast_dvd_natCast.mpr (Int.dvd_natCast.mp (frequency_dvd_historyFrequencyBase _ s hs))
  simpa only [wordTransferFullPeriod, Nat.cast_mul] using mul_dvd_mul hd hm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordUnitCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

noncomputable def WordRangeDecoration.unitAt {σ : Type*} {n : ℕ}
    (U : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (i : Fin U.count) : HistoryUnitGuard σ :=
  (U.unitGuards template t ht .prime)[i.val]'(by rw [U.unitGuards_length]; exact i.isLt)

theorem WordRangeDecoration.unitAt_mem {σ : Type*} {n : ℕ}
    (U : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (i : Fin U.count) :
    U.unitAt template t ht i ∈ U.unitGuards template t ht .prime := List.getElem_mem _

noncomputable def wordUnitNumerators {σ : Type*} {m : ℕ} (G : Fin m → HistoryUnitGuard σ) :=
  fun i => (G i).formula.cleared.numerator

noncomputable def wordUnitDenominators {σ : Type*} {m : ℕ} (G : Fin m → HistoryUnitGuard σ) :=
  fun i => (G i).formula.cleared.denominator

def wordUnitModuli {σ : Type*} {m : ℕ} (G : Fin m → HistoryUnitGuard σ) := fun i => (G i).modulus

theorem WordRangeDecoration.unitAt_all {σ : Type*} {n : ℕ}
    (U : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (x : σ → ℤ) :
    (∀ i, (U.unitAt template t ht i).Holds x) ↔
      ∀ g ∈ U.unitGuards template t ht .prime, g.Holds x := by
  constructor
  · intro h g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    have hi' : i < U.count := by rwa [U.unitGuards_length] at hi
    exact h ⟨i, hi'⟩
  · intro h i
    exact h _ (U.unitAt_mem template t ht i)

theorem WordRangeDecoration.unitAt_period {σ : Type*} {n : ℕ}
    (U : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hU : U.WordsBounded B) :
    ∀ i, wordUnitDenominators (U.unitAt template t ht) i *
      (wordUnitModuli (U.unitAt template t ht) i : ℤ) ∣ (wordTransferFullPeriod n t B : ℤ) := by
  intro i
  exact U.unitGuards_period template t ht B hB hwords hU _ (U.unitAt_mem template t ht i)

theorem guardedHistoryAmplitude_extra_units {σ : Type*} {r s n t : ℕ}
    (N : Fin r → MvPolynomial σ ℤ) (d : Fin r → ℤ) (v : Fin r → ℕ)
    (G : Fin s → HistoryUnitGuard σ) (a : σ → ℤ) (coord : σ)
    (F : Fin n → ClippedPolynomialFactor) (H : Fin t → Polynomial ℝ)
    (keep : (Fin t → Bool) → Bool) (z : ℤ) :
    guardedHistoryAmplitude (Fin.append N (wordUnitNumerators G))
      (Fin.append d (wordUnitDenominators G)) (Fin.append v (wordUnitModuli G)) a coord F H keep z =
      (if ∀ i, (G i).Holds (Function.update a coord z) then 1 else 0) *
        guardedHistoryAmplitude N d v a coord F H keep z := by
  simp only [guardedHistoryAmplitude, Fin.forall_fin_add, Fin.append_left, Fin.append_right,
    wordUnitNumerators, wordUnitDenominators, wordUnitModuli, HistoryUnitGuard.Holds]
  split_ifs <;> simp_all
  all_goals
    left
    apply ite_eq_right
    intro hgood
    aesop

namespace WordFourierParameters

noncomputable def unitRangedCoefficient {σ : Type*} {n : ℕ} (p : WordFourierParameters n)
    (U D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (x : σ → ℤ) : ℂ :=
  (if ∀ g ∈ U.unitGuards template t ht .prime, g.Holds x then 1 else 0) *
    p.rangedCoefficient D template t ht x


theorem unitRangedCoefficient_local {σ : Type*} {n : ℕ} (p : WordFourierParameters n)
    (U D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (a : σ → ℤ) (coord : σ) (z : ℤ) :
    p.unitRangedCoefficient U D template t ht (Function.update a coord z) =
      guardedHistoryAmplitude
        (Fin.append (wordGuardNumerators (template.guardAt t ht)) (wordUnitNumerators (U.unitAt template t ht)))
        (Fin.append (wordGuardDenominators (template.guardAt t ht)) (wordUnitDenominators (U.unitAt template t ht)))
        (Fin.append (wordGuardModuli (template.guardAt t ht)) (wordUnitModuli (U.unitAt template t ht)))
        a coord (p.factors template t ht a coord) (p.rangedPolynomials D template t ht a coord)
        (rangedKeep D template t ht) z := by
  rw [guardedHistoryAmplitude_extra_units, ← rangedCoefficient_local]
  unfold unitRangedCoefficient
  simp only [U.unitAt_all]


theorem unitRangedCoefficient_nat {σ : Type*} {n : ℕ} (p : WordFourierParameters n)
    (U D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (x : σ → ℕ)
    (hv : ValidTransferHistory (wordTransferSystem σ) n (template.state x) t) :
    p.unitRangedCoefficient U D template t ht (fun i => (x i : ℤ)) =
      (if U.UnitsAt template x t then 1 else 0) *
        p.rangedCoefficient D template t ht (fun i => (x i : ℤ)) := by
  unfold unitRangedCoefficient
  have he := U.unitGuards_iff template t ht .prime (fun i => (x i : ℤ)) x
    (fun i => by simp only [HistoryFormula.value_prime, Int.cast_natCast]) hv
  simp only [he]

theorem coefficient_eq_zero_of_not_valid {σ : Type*} {n : ℕ} (p : WordFourierParameters n)
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (ht : NonzeroInternalFrequencies n t) (x : σ → ℕ)
    (hv : ¬ ValidTransferHistory (wordTransferSystem σ) n (template.state x) t) :
    p.coefficient template t ht (fun i => (x i : ℤ)) = 0 := by
  unfold coefficient
  split_ifs with h
  · exact False.elim (hv ((template.guardAt_valid_iff t ht x).mp h.1))
  · exact zero_mul _

theorem unitRangedCoefficient_nat_all {σ : Type*} {n : ℕ} (p : WordFourierParameters n)
    (U D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (x : σ → ℕ) :
    p.unitRangedCoefficient U D template t ht (fun i => (x i : ℤ)) =
      (if U.UnitsAt template x t then 1 else 0) *
        p.rangedCoefficient D template t ht (fun i => (x i : ℤ)) := by
  by_cases hv : ValidTransferHistory (wordTransferSystem σ) n (template.state x) t
  · exact p.unitRangedCoefficient_nat U D template t ht x hv
  · simp only [unitRangedCoefficient, rangedCoefficient,
      p.coefficient_eq_zero_of_not_valid template t ht x hv, mul_zero]

end WordFourierParameters

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordCoefficientNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann.WordFourierParameters

open scoped BigOperators Classical SchwartzMap

theorem coefficient_norm {σ : Type*} {n : ℕ} (p : WordFourierParameters n)
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (ht : NonzeroInternalFrequencies n t) (x : σ → ℤ) :
    ‖p.coefficient template t ht x‖ ≤ (SchwartzMap.seminorm ℝ 0 0 p.profile) ^ (2 ^ n) := by
  have hS : 0 ≤ SchwartzMap.seminorm ℝ 0 0 p.profile :=
    (norm_nonneg (p.profile 0)).trans (p.profile.norm_le_seminorm ℝ 0)
  unfold coefficient
  split_ifs with h
  · simp only [one_mul, norm_prod]
    calc
      _ ≤ ∏ _j : Fin (2 ^ n), SchwartzMap.seminorm ℝ 0 0 p.profile := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro j _
        exact normalizedFourierProfile_norm p.profile _ _ _
          (p.profile.norm_le_seminorm ℝ)
          ((p.lower_one j).trans (h.2 j).1)
      _ = _ := by simp
  · simpa only [zero_mul, norm_zero] using pow_nonneg hS (2 ^ n)

theorem unitRangedCoefficient_norm {σ : Type*} {n : ℕ} (p : WordFourierParameters n)
    (U D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (x : σ → ℤ) :
    ‖p.unitRangedCoefficient U D template t ht x‖ ≤
      (SchwartzMap.seminorm ℝ 0 0 p.profile) ^ (2 ^ n) := by
  have hS : 0 ≤ SchwartzMap.seminorm ℝ 0 0 p.profile :=
    (norm_nonneg (p.profile 0)).trans (p.profile.norm_le_seminorm ℝ 0)
  unfold unitRangedCoefficient rangedCoefficient
  split_ifs <;> simp only [one_mul, zero_mul, norm_zero]
  · exact p.coefficient_norm template t ht x
  all_goals exact pow_nonneg hS (2 ^ n)

theorem unitRangedCoefficient_valid {σ : Type*} {n : ℕ} (p : WordFourierParameters n)
    (U D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (x : σ → ℕ)
    (hx : p.unitRangedCoefficient U D template t ht (fun i => (x i : ℤ)) ≠ 0) :
    ValidTransferHistory (wordTransferSystem σ) n (template.state x) t := by
  by_contra hv
  apply hx
  simp only [unitRangedCoefficient, rangedCoefficient,
    p.coefficient_eq_zero_of_not_valid template t ht x hv, mul_zero]

end Ostmann.WordFourierParameters

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TwoCoordinatePrior.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def twoCoordinateAssignment {V A : Type*} (a b : V) (hab : a ≠ b)
    (outside : OtherVertices a b → A) (q p : A) : V → A :=
  fun v => Sum.elim (fun t => if t then q else p) outside ((twoVertexEquiv a b hab).symm v)

@[simp] theorem twoCoordinateAssignment_short {V A : Type*} (a b : V) (hab : a ≠ b)
    (outside : OtherVertices a b → A) (q p : A) :
    twoCoordinateAssignment a b hab outside q p a = q := by
  change Sum.elim _ outside ((twoVertexEquiv a b hab).symm (twoVertexEquiv a b hab (.inl true))) = q
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem twoCoordinateAssignment_long {V A : Type*} (a b : V) (hab : a ≠ b)
    (outside : OtherVertices a b → A) (q p : A) :
    twoCoordinateAssignment a b hab outside q p b = p := by
  change Sum.elim _ outside ((twoVertexEquiv a b hab).symm (twoVertexEquiv a b hab (.inl false))) = p
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem twoCoordinateAssignment_other {V A : Type*} (a b : V) (hab : a ≠ b)
    (outside : OtherVertices a b → A) (q p : A) (v : OtherVertices a b) :
    twoCoordinateAssignment a b hab outside q p v = outside v := by
  change Sum.elim _ outside ((twoVertexEquiv a b hab).symm (twoVertexEquiv a b hab (.inr v))) = outside v
  rw [Equiv.symm_apply_apply]
  rfl

theorem twoCoordinateAssignment_update_long {V A : Type*} (a b : V) (hab : a ≠ b)
    (outside : OtherVertices a b → A) (q p p' : A) :
    Function.update (twoCoordinateAssignment a b hab outside q p) b p' =
      twoCoordinateAssignment a b hab outside q p' := by
  funext v
  obtain ⟨w, rfl⟩ := (twoVertexEquiv a b hab).surjective v
  cases w with
  | inl t =>
    cases t
    · simp only [twoVertexEquiv_long, Function.update_self, twoCoordinateAssignment_long]
    · simp only [twoVertexEquiv_short, Function.update_of_ne hab, twoCoordinateAssignment_short]
  | inr v =>
    simp only [twoVertexEquiv_other, Function.update_of_ne v.property.2, twoCoordinateAssignment_other]

noncomputable def twoCoordinateEquiv {V A : Type*} (a b : V) (hab : a ≠ b) :
    ((OtherVertices a b → A) × (A × A)) ≃ (V → A) where
  toFun x := twoCoordinateAssignment a b hab x.1 x.2.1 x.2.2
  invFun x := (fun v => x v, x a, x b)
  left_inv x := by
    apply Prod.ext
    · funext v; exact twoCoordinateAssignment_other a b hab _ _ _ v
    · exact Prod.ext (twoCoordinateAssignment_short a b hab _ _ _)
        (twoCoordinateAssignment_long a b hab _ _ _)
  right_inv x := by
    funext v
    obtain ⟨w, rfl⟩ := (twoVertexEquiv a b hab).surjective v
    cases w with
    | inl t => cases t <;> simp
    | inr v => simp

theorem productPrior_twoCoordinates {V A : Type*} [Fintype V]
    (a b : V) (hab : a ≠ b) (μ : V → A → ℝ)
    (outside : OtherVertices a b → A) (q p : A) :
    (∏ v, μ v (twoCoordinateAssignment a b hab outside q p v)) =
      (∏ v : OtherVertices a b, μ v (outside v)) * (μ a q * μ b p) := by
  rw [← (twoVertexEquiv a b hab).prod_comp (fun v => μ v (twoCoordinateAssignment a b hab outside q p v))]
  rw [Fintype.prod_sum_type, Fintype.prod_bool]
  simp only [twoVertexEquiv_short, twoVertexEquiv_long, twoVertexEquiv_other,
    twoCoordinateAssignment_short, twoCoordinateAssignment_long, twoCoordinateAssignment_other]
  ring

theorem sum_productPrior_twoCoordinates {V A : Type*} [Fintype V] [Fintype A]
    (a b : V) (hab : a ≠ b) (μ : V → A → ℝ) (F : (V → A) → ℂ) :
    (∑ x, ((∏ v, μ v (x v) : ℝ) : ℂ) * F x) =
      ∑ outside : OtherVertices a b → A,
        ((∏ v : OtherVertices a b, μ v (outside v) : ℝ) : ℂ) *
          ∑ q, (μ a q : ℂ) * ∑ p, (μ b p : ℂ) *
            F (twoCoordinateAssignment a b hab outside q p) := by
  rw [← (twoCoordinateEquiv (A := A) a b hab).sum_comp
    (fun x => ((∏ v, μ v (x v) : ℝ) : ℂ) * F x)]
  simp only [Fintype.sum_prod_type, twoCoordinateEquiv]
  apply Finset.sum_congr rfl
  intro outside _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  change ((∏ v, μ v (twoCoordinateAssignment a b hab outside q p v) : ℝ) : ℂ) *
    F (twoCoordinateAssignment a b hab outside q p) = _
  rw [productPrior_twoCoordinates, Complex.ofReal_mul, Complex.ofReal_mul]
  ring


theorem original_prior_twoCoordinate_bound {V A : Type*} [Fintype V] [Fintype A]
    (a b : V) (hab : a ≠ b) (μ : V → A → ℝ)
    (hμ : ∀ v x, 0 ≤ μ v x) (hmass : ∀ v, ∑ x, μ v x ≤ 1)
    (F : (V → A) → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsection : ∀ outside : OtherVertices a b → A,
      ‖∑ q, (μ a q : ℂ) * ∑ p, (μ b p : ℂ) *
        F (twoCoordinateAssignment a b hab outside q p)‖ ≤ δ) :
    ‖∑ x, ((∏ v, μ v (x v) : ℝ) : ℂ) * F x‖ ≤ δ := by
  have hprod (outside : OtherVertices a b → A) : 0 ≤ ∏ v : OtherVertices a b, μ v (outside v) :=
    Finset.prod_nonneg fun v _ => hμ v _
  have hm : (∑ outside : OtherVertices a b → A, ∏ v : OtherVertices a b, μ v (outside v)) ≤ 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_le_one₀ (fun v _ => Finset.sum_nonneg fun x _ => hμ v x)
      (fun v _ => hmass v)
  rw [sum_productPrior_twoCoordinates a b hab μ F]
  calc
    _ ≤ ∑ outside : OtherVertices a b → A,
        ‖((∏ v : OtherVertices a b, μ v (outside v) : ℝ) : ℂ) *
          ∑ q, (μ a q : ℂ) * ∑ p, (μ b p : ℂ) *
            F (twoCoordinateAssignment a b hab outside q p)‖ := norm_sum_le _ _
    _ ≤ ∑ outside : OtherVertices a b → A, (∏ v : OtherVertices a b, μ v (outside v)) * δ := by
      apply Finset.sum_le_sum
      intro outside _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hprod outside)]
      exact mul_le_mul_of_nonneg_left (hsection outside) (hprod outside)
    _ = (∑ outside : OtherVertices a b → A, ∏ v : OtherVertices a b, μ v (outside v)) * δ :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hm hδ
    _ = δ := one_mul _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalHarmonicPair.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem primeSubsetPrior_restrict_sum (P Q : Finset ℕ) (hQP : Q ⊆ P) (F : ℕ → ℂ) :
    (∑ p : P, (primeSubsetPrior P Q p : ℂ) * F p) =
      ∑ q : Q, (primeSubsetPrior Q Q q : ℂ) * F q := by
  rw [primeSubsetPrior_mean P Q hQP F, primeSubsetPrior_mean Q Q (by rfl) F]

theorem twoCoordinateAssignment_map {V A B : Type*} (a b : V) (hab : a ≠ b)
    (f : A → B) (outside : OtherVertices a b → A) (q p : A) :
    (fun v => f (twoCoordinateAssignment a b hab outside q p v)) =
      twoCoordinateAssignment a b hab (fun v => f (outside v)) (f q) (f p) := by
  funext v
  unfold twoCoordinateAssignment
  cases (twoVertexEquiv a b hab).symm v with
  | inl t => cases t <;> rfl
  | inr v => rfl


theorem original_harmonic_pair_bound {V : Type*} [Fintype V]
    (a b : V) (hab : a ≠ b) (P : Finset ℕ) (Q : V → Finset ℕ)
    (hQP : ∀ v, Q v ⊆ P) (hQmass : ∀ v, (∑ q ∈ Q v, (q : ℝ)⁻¹) ≠ 0)
    (F : (V → ℕ) → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsection : ∀ outside : OtherVertices a b → P,
      ‖∑ p : Q b, (primeSubsetPrior (Q b) (Q b) p : ℂ) *
        ∑ q : Q a, (primeSubsetPrior (Q a) (Q a) q : ℂ) *
          F (twoCoordinateAssignment a b hab (fun v => (outside v : ℕ)) (q : ℕ) (p : ℕ))‖ ≤ δ) :
    ‖∑ x : V → P, ((∏ v, primeSubsetPrior P (Q v) (x v) : ℝ) : ℂ) *
      F (fun v => (x v : ℕ))‖ ≤ δ := by
  apply original_prior_twoCoordinate_bound a b hab (fun v => primeSubsetPrior P (Q v))
    (fun v p => primeSubsetPrior_nonneg P (Q v) p)
    (fun v => (primeSubsetPrior_mass P (Q v) (hQP v) (hQmass v)).le)
    (fun x => F (fun v => (x v : ℕ))) δ hδ
  intro outside
  simp_rw [twoCoordinateAssignment_map]
  let outside' : OtherVertices a b → ℕ := fun v => (outside v : ℕ)
  have hp (q : ℕ) :
      (∑ p : P, (primeSubsetPrior P (Q b) p : ℂ) *
        F (twoCoordinateAssignment a b hab outside' q (p : ℕ))) =
      ∑ p : Q b, (primeSubsetPrior (Q b) (Q b) p : ℂ) *
        F (twoCoordinateAssignment a b hab outside' q (p : ℕ)) :=
    primeSubsetPrior_restrict_sum P (Q b) (hQP b)
      (fun p : ℕ => F (twoCoordinateAssignment a b hab outside' q p))
  change ‖∑ q : P, (primeSubsetPrior P (Q a) q : ℂ) *
    ∑ p : P, (primeSubsetPrior P (Q b) p : ℂ) *
      F (twoCoordinateAssignment a b hab outside' (q : ℕ) (p : ℕ))‖ ≤ δ
  simp_rw [hp]
  rw [primeSubsetPrior_restrict_sum P (Q a) (hQP a)
    (fun q : ℕ => ∑ p : Q b, (primeSubsetPrior (Q b) (Q b) p : ℂ) *
      F (twoCoordinateAssignment a b hab outside' q (p : ℕ)))]
  have he : (∑ q : Q a, (primeSubsetPrior (Q a) (Q a) q : ℂ) *
      ∑ p : Q b, (primeSubsetPrior (Q b) (Q b) p : ℂ) *
        F (twoCoordinateAssignment a b hab outside' (q : ℕ) (p : ℕ))) =
      ∑ p : Q b, (primeSubsetPrior (Q b) (Q b) p : ℂ) *
        ∑ q : Q a, (primeSubsetPrior (Q a) (Q a) q : ℂ) *
          F (twoCoordinateAssignment a b hab outside' (q : ℕ) (p : ℕ)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [he]
  exact hsection outside

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ExpandedWordPairBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

def expandedPrimeValues {V : Type*} (n : ℕ) (x : V → ℤ) : ExpandedScheduledVariable V n → ℤ
  | .inl v => x v
  | .inr _ => 1

theorem expandedPrimeValues_update {V : Type*} [DecidableEq V]
    (n : ℕ) (x : V → ℤ) (v : V) (z : ℤ) :
    expandedPrimeValues n (Function.update x v z) =
      Function.update (expandedPrimeValues n x) (.inl v) z := by
  funext i
  cases i with
  | inl w =>
    by_cases hw : w = v <;> simp [expandedPrimeValues, hw]
  | inr w => simp [expandedPrimeValues]

noncomputable def wordCoordinateUpdate {σ : Type*} (x : σ → ℤ) (v : σ) (z : ℤ) : σ → ℤ :=
  Function.update x v z

theorem expandedPrimeValues_twoCoordinate {V : Type*} (a b : V) (hab : a ≠ b)
    (n : ℕ) (outside : OtherVertices a b → ℕ) (q p : ℕ) :
    expandedPrimeValues n
      (fun i => ((twoCoordinateAssignment a b hab outside q p i : ℕ) : ℤ)) =
      wordCoordinateUpdate (expandedPrimeValues n
        (twoCoordinateAssignment a b hab (fun i => (outside i : ℤ)) q 0)) (.inl b) p := by
  rw [twoCoordinateAssignment_map,
    ← twoCoordinateAssignment_update_long a b hab (fun i => (outside i : ℤ)) q 0 p]
  rw [expandedPrimeValues_update]
  funext i
  by_cases hi : i = Sum.inl b <;> simp only [wordCoordinateUpdate, Function.update_apply, hi, ite_true, ite_false]

theorem finiteEdgeWeight_twoCoordinate_reindex {V : Type*} [Fintype V]
    (a b : V) (hab : a ≠ b)
    (χ : V → ∀ p : ℕ, DirichletCharacter ℂ p) (graph : V → V → ℤ)
    (unary : V → ℕ → ℂ) (outside : OtherVertices a b → ℕ) (q p : ℕ) :
    finiteEdgeWeight (dirichletGraphEdge χ graph) unary
        (twoCoordinateAssignment a b hab outside q p) =
      finiteEdgeWeight
        (dirichletGraphEdge (fun i => χ (twoVertexEquiv a b hab i))
          (fun i j => graph (twoVertexEquiv a b hab i) (twoVertexEquiv a b hab j)))
        (fun i => unary (twoVertexEquiv a b hab i)) (twoVertexLabels outside q p) := by
  rw [finiteEdgeWeight_two_vertices]
  congr 1
  funext i
  unfold twoCoordinateAssignment
  cases (twoVertexEquiv a b hab).symm i with
  | inl v => cases v <;> rfl
  | inr v => rfl

noncomputable def wordTransferPairBound {σ : Type*} {n : ℕ}
    (template template' : WordTransferTemplate σ n) (t t' : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (hn' : NonzeroInternalFrequencies n t')
    (B : ℕ) (f f' : WordFourierParameters n) (A E : ℕ)
    (P Q : Finset ℕ) (b : ℝ) (Bq : ℕ) : ℝ :=
  let M := wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B
  let R := (3 * 2 ^ n + 3 * (2 ^ n - 1)) * B ^ (n + 1)
  let C := f.budget template t hn * f'.budget template' t' hn'
  ((Nat.log 2 E + 1 : ℕ) : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹)⁻¹ *
    (((∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * b⁻¹) * (2 * C ^ 2) +
      (M : ℝ) * ((3 ^ (2 * (R + R)) : ℕ) * (2 * (A : ℝ)⁻¹ * C ^ 2)) * (Bq : ℝ) ^ 2)

theorem selected_expanded_word_pair_bound {V : Type*} [Fintype V]
    (a b : V) (hab : a ≠ b) {n : ℕ}
    (template template' : WordTransferTemplate (ExpandedScheduledVariable V n) n)
    (t t' : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (hn' : NonzeroInternalFrequencies n t')
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hwords' : template'.WordsBounded B)
    (hz : ∀ s ∈ allFrequencyList n t, s ≠ 0) (hz' : ∀ s ∈ allFrequencyList n t', s ≠ 0)
    (f f' : WordFourierParameters n)
    (χ : V → ∀ p : ℕ, DirichletCharacter ℂ p) (graph : V → V → ℤ)
    (unary : V → ℕ → ℂ) (hunary : ∀ i x, ‖unary i x‖ ≤ 1)
    (hself : graph a a = 0 ∧ graph b b = 0) (hreverse : graph b a = 0)
    (P Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime)
    (hnonprincipal : ∀ q ∈ Q, χ a q ^ graph a b ≠ 1)
    (A E : ℕ) (hA : 0 < A)
    (hMA : wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A)
    (hsmall : ∀ q ∈ Q, ∀ s ∈ allFrequencyList n t, s.natAbs < q)
    (hsmall' : ∀ q ∈ Q, ∀ s ∈ allFrequencyList n t', s.natAbs < q)
    (hlow : ∀ p ∈ P, 2 * A ≤ p) (hhigh : ∀ p ∈ P, p ≤ E)
    (lower : ℝ) (hlower : 0 < lower) (hlowerQ : ∀ q ∈ Q, lower ≤ (q : ℝ))
    (hPmass : 0 < ∑ p ∈ P, (p : ℝ)⁻¹) (hQmass : 0 < ∑ q ∈ Q, (q : ℝ)⁻¹)
    (Bq : ℕ) (hBq : ∀ q : Q, (q : ℕ) ≤ Bq) (outside : OtherVertices a b → ℕ) :
    ‖∑ p : P, (primeSubsetPrior P P p : ℂ) *
      ∑ q : Q, (primeSubsetPrior Q Q q : ℂ) *
        (let x := twoCoordinateAssignment a b hab outside (q : ℕ) (p : ℕ)
         finiteEdgeWeight (dirichletGraphEdge χ graph) unary x *
           (f.coefficient template t hn (expandedPrimeValues n (fun i => (x i : ℤ))) *
             conj (f'.coefficient template' t' hn' (expandedPrimeValues n (fun i => (x i : ℤ))))))‖ ^ 2 ≤
      wordTransferPairBound template template' t t' hn hn' B f f' A E P Q lower Bq := by
  let e := twoVertexEquiv a b hab
  let fixed (q : Q) := expandedPrimeValues n
    (twoCoordinateAssignment a b hab (fun i => (outside i : ℤ)) (q : ℕ) 0)
  have hh := wordTransfer_pair_dyadic_bound template template' t t' hn hn' B hB hwords hwords'
    hz hz' f f' (fun i => χ (e i)) (fun i j => graph (e i) (e j))
    (fun i => unary (e i)) outside (fun i x => hunary (e i) x) hself hreverse
    P Q hprime hnonprincipal A E hA hMA hsmall hsmall' hlow hhigh lower hlower hlowerQ
    hPmass hQmass fixed (.inl b) Bq hBq
  simp_rw [finiteEdgeWeight_twoCoordinate_reindex a b hab,
    expandedPrimeValues_twoCoordinate a b hab n]
  exact hh


theorem expanded_word_pair_original_bound {V : Type*} [Fintype V]
    (a b : V) (hab : a ≠ b) {n : ℕ}
    (template template' : WordTransferTemplate (ExpandedScheduledVariable V n) n)
    (t t' : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (hn' : NonzeroInternalFrequencies n t')
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hwords' : template'.WordsBounded B)
    (hz : ∀ s ∈ allFrequencyList n t, s ≠ 0) (hz' : ∀ s ∈ allFrequencyList n t', s ≠ 0)
    (f f' : WordFourierParameters n)
    (χ : V → ∀ p : ℕ, DirichletCharacter ℂ p) (graph : V → V → ℤ)
    (unary : V → ℕ → ℂ) (hunary : ∀ i x, ‖unary i x‖ ≤ 1)
    (hself : graph a a = 0 ∧ graph b b = 0) (hreverse : graph b a = 0)
    (P : Finset ℕ) (Q : V → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQmass : ∀ i, 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹)
    (hprime : ∀ q ∈ Q a, q.Prime)
    (hnonprincipal : ∀ q ∈ Q a, χ a q ^ graph a b ≠ 1)
    (A E : ℕ) (hA : 0 < A)
    (hMA : wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A)
    (hsmall : ∀ q ∈ Q a, ∀ s ∈ allFrequencyList n t, s.natAbs < q)
    (hsmall' : ∀ q ∈ Q a, ∀ s ∈ allFrequencyList n t', s.natAbs < q)
    (hlow : ∀ p ∈ Q b, 2 * A ≤ p) (hhigh : ∀ p ∈ Q b, p ≤ E)
    (lower : ℝ) (hlower : 0 < lower) (hlowerQ : ∀ q ∈ Q a, lower ≤ (q : ℝ))
    (Bq : ℕ) (hBq : ∀ q : Q a, (q : ℕ) ≤ Bq)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnum : wordTransferPairBound template template' t t' hn hn' B f f' A E (Q b) (Q a) lower Bq ≤ δ ^ 2) :
    ‖∑ x : V → P, ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
      (finiteEdgeWeight (dirichletGraphEdge χ graph) unary (fun i => (x i : ℕ)) *
        (f.coefficient template t hn (expandedPrimeValues n (fun i => (x i : ℤ))) *
          conj (f'.coefficient template' t' hn' (expandedPrimeValues n (fun i => (x i : ℤ))))))‖ ≤ δ := by
  apply original_harmonic_pair_bound a b hab P Q hQP (fun i => (hQmass i).ne')
    (fun x => finiteEdgeWeight (dirichletGraphEdge χ graph) unary x *
      (f.coefficient template t hn (expandedPrimeValues n (fun i => (x i : ℤ))) *
        conj (f'.coefficient template' t' hn' (expandedPrimeValues n (fun i => (x i : ℤ)))))) δ hδ
  intro outside
  have hs := selected_expanded_word_pair_bound a b hab template template' t t' hn hn' B hB
    hwords hwords' hz hz' f f' χ graph unary hunary hself hreverse (Q b) (Q a) hprime
    hnonprincipal A E hA hMA hsmall hsmall' hlow hhigh lower hlower hlowerQ
    (hQmass b) (hQmass a) Bq hBq (fun i => (outside i : ℕ))
  exact (sq_le_sq₀ (norm_nonneg _) hδ).mp (hs.trans hnum)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ExpandedHistoryFormula.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

namespace HistoryFormula

def originalPrimes {V : Type*} {n : ℕ}
    (F : HistoryFormula (ExpandedScheduledVariable V n)) : HistoryFormula V :=
  F.bind (Sum.elim prime (fun _ => external 1))

theorem originalPrimes_value {V : Type*} {n : ℕ}
    (F : HistoryFormula (ExpandedScheduledVariable V n)) (x : V → ℤ) :
    F.originalPrimes.value (fun i => (x i : ℚ)) =
      F.value (fun i => (expandedPrimeValues n x i : ℚ)) := by
  rw [originalPrimes, value_bind]
  congr 1
  funext i
  cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, value_prime,
    value_external, expandedPrimeValues, Int.cast_one]

theorem originalPrimes_cost {V : Type*} {n : ℕ}
    (F : HistoryFormula (ExpandedScheduledVariable V n)) :
    F.originalPrimes.cost = F.cost := by
  induction F with
  | prime i => cases i <;> rfl
  | external z => rfl
  | product f g ihf ihg => exact congrArg₂ (· + ·) ihf ihg
  | solve f g v w s hs ihf ihg =>
    change f.originalPrimes.cost + g.originalPrimes.cost + 2 = f.cost + g.cost + 2
    rw [ihf, ihg]

theorem originalPrimes_frequencies {V : Type*} {n : ℕ}
    (F : HistoryFormula (ExpandedScheduledVariable V n)) :
    F.originalPrimes.frequencies = F.frequencies := by
  induction F with
  | prime i => cases i <;> rfl
  | external z => rfl
  | product f g ihf ihg => exact congrArg₂ List.append ihf ihg
  | solve f g v w s hs ihf ihg => exact congrArg (s :: ·) (congrArg₂ List.append ihf ihg)

theorem originalPrimes_denominator {V : Type*} {n : ℕ}
    (F : HistoryFormula (ExpandedScheduledVariable V n)) :
    F.originalPrimes.cleared.denominator = F.cleared.denominator := by
  rw [denominator_eq_frequency_product, originalPrimes_frequencies,
    denominator_eq_frequency_product]

theorem originalPrimes_inputs {V : Type*} {n : ℕ}
    (F : HistoryFormula (ExpandedScheduledVariable V n)) (R : ℝ) (hR : 1 ≤ R)
    (hF : F.InputsBounded R) : F.originalPrimes.InputsBounded R := by
  apply inputsBounded_bind F _ R hF
  intro i
  cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, InputsBounded, Int.cast_one, abs_one]
  exact hR


theorem originalPrimes_integer_value {V : Type*} {n : ℕ}
    (F : HistoryFormula (ExpandedScheduledVariable V n)) (x : V → ℤ) (y : ℤ)
    (hy : F.value (fun i => (expandedPrimeValues n x i : ℚ)) = y) :
    MvPolynomial.eval₂Hom (RingHom.id ℤ) x F.originalPrimes.cleared.numerator =
      F.cleared.denominator * y := by
  rw [← originalPrimes_denominator]
  apply ClearedHistoryValue.integer_value_cleared
  exact (F.originalPrimes_value x).trans hy

theorem originalPrimes_coprime {V : Type*} {n : ℕ}
    (F : HistoryFormula (ExpandedScheduledVariable V n)) (x : V → ℤ)
    (p : ℕ) (hp : p.Prime) (hd : ¬p ∣ F.cleared.denominator.natAbs) (y : ℤ)
    (hy : F.value (fun i => (expandedPrimeValues n x i : ℚ)) = y) :
    p.Coprime y.natAbs ↔ ¬p ∣
      (MvPolynomial.eval₂Hom (RingHom.id ℤ) x F.originalPrimes.cleared.numerator).natAbs := by
  rw [hp.coprime_iff_not_dvd,
    prime_dvd_cleared_iff p hp _ _ y (F.originalPrimes_integer_value x y hy) hd]

end HistoryFormula

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FixedPivotFormulas.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann.HistoryFormula

open scoped Classical

def fixNone {V : Type*} (M : ℤ) (F : HistoryFormula (Option V)) : HistoryFormula V :=
  F.bind (fun i => match i with | none => .external M | some v => .prime v)

theorem fixNone_value {V : Type*} (M : ℤ) (F : HistoryFormula (Option V)) (x : V → ℤ) :
    (F.fixNone M).value (fun i => (x i : ℚ)) =
      F.value (fun i => match i with | none => (M : ℚ) | some v => (x v : ℚ)) := by
  rw [fixNone, value_bind]
  congr 1
  funext i
  cases i <;> simp only [value_external, value_prime]

theorem fixNone_cost {V : Type*} (M : ℤ) (F : HistoryFormula (Option V)) :
    (F.fixNone M).cost = F.cost := by
  induction F with
  | prime i => cases i <;> rfl
  | external z => rfl
  | product f g ihf ihg => exact congrArg₂ (· + ·) ihf ihg
  | solve f g v w s hs ihf ihg =>
    change (f.fixNone M).cost + (g.fixNone M).cost + 2 = f.cost + g.cost + 2
    rw [ihf, ihg]

theorem fixNone_frequencies {V : Type*} (M : ℤ) (F : HistoryFormula (Option V)) :
    (F.fixNone M).frequencies = F.frequencies := by
  induction F with
  | prime i => cases i <;> rfl
  | external z => rfl
  | product f g ihf ihg => exact congrArg₂ List.append ihf ihg
  | solve f g v w s hs ihf ihg => exact congrArg (s :: ·) (congrArg₂ List.append ihf ihg)

theorem fixNone_denominator {V : Type*} (M : ℤ) (F : HistoryFormula (Option V)) :
    (F.fixNone M).cleared.denominator = F.cleared.denominator := by
  rw [denominator_eq_frequency_product, fixNone_frequencies, denominator_eq_frequency_product]

theorem fixNone_inputs {V : Type*} (M : ℤ) (F : HistoryFormula (Option V))
    (R : ℝ) (hM : |(M : ℝ)| ≤ R) (hF : F.InputsBounded R) :
    (F.fixNone M).InputsBounded R := by
  apply inputsBounded_bind F _ R hF
  intro i
  cases i
  · exact hM
  · trivial

def fixedOriginalPrimes {V : Type*} {n : ℕ} (M : ℤ)
    (F : HistoryFormula (ExpandedScheduledVariable (Option V) n)) : HistoryFormula V :=
  F.originalPrimes.fixNone M

theorem fixedOriginalPrimes_value {V : Type*} {n : ℕ} (M : ℤ)
    (F : HistoryFormula (ExpandedScheduledVariable (Option V) n)) (x : V → ℤ) :
    (F.fixedOriginalPrimes M).value (fun i => (x i : ℚ)) =
      F.value (fun i => (expandedPrimeValues n (fun i => match i with
        | none => M | some v => x v) i : ℚ)) := by
  rw [fixedOriginalPrimes, fixNone_value]
  have he : (fun i : Option V => match i with | none => (M : ℚ) | some v => (x v : ℚ)) =
      (fun i : Option V => (((match i with | none => M | some v => x v) : ℤ) : ℚ)) := by
    funext i
    cases i <;> rfl
  rw [he]
  exact F.originalPrimes_value (fun i => match i with | none => M | some v => x v)

theorem fixedOriginalPrimes_cost {V : Type*} {n : ℕ} (M : ℤ)
    (F : HistoryFormula (ExpandedScheduledVariable (Option V) n)) :
    (F.fixedOriginalPrimes M).cost = F.cost := by
  rw [fixedOriginalPrimes, fixNone_cost, originalPrimes_cost]

theorem fixedOriginalPrimes_denominator {V : Type*} {n : ℕ} (M : ℤ)
    (F : HistoryFormula (ExpandedScheduledVariable (Option V) n)) :
    (F.fixedOriginalPrimes M).cleared.denominator = F.cleared.denominator := by
  rw [fixedOriginalPrimes, fixNone_denominator, originalPrimes_denominator]

theorem fixedOriginalPrimes_inputs {V : Type*} {n : ℕ} (M : ℤ)
    (F : HistoryFormula (ExpandedScheduledVariable (Option V) n))
    (R : ℝ) (hR : 1 ≤ R) (hM : |(M : ℝ)| ≤ R) (hF : F.InputsBounded R) :
    (F.fixedOriginalPrimes M).InputsBounded R :=
  F.originalPrimes.fixNone_inputs M R hM (F.originalPrimes_inputs R hR hF)

theorem fixedOriginalPrimes_integer_value {V : Type*} {n : ℕ} (M : ℤ)
    (F : HistoryFormula (ExpandedScheduledVariable (Option V) n)) (x : V → ℤ) (y : ℤ)
    (hy : F.value (fun i => (expandedPrimeValues n (fun i => match i with
      | none => M | some v => x v) i : ℚ)) = y) :
    MvPolynomial.eval₂Hom (RingHom.id ℤ) x (F.fixedOriginalPrimes M).cleared.numerator =
      F.cleared.denominator * y := by
  rw [← fixedOriginalPrimes_denominator M F]
  apply ClearedHistoryValue.integer_value_cleared
  exact (F.fixedOriginalPrimes_value M x).trans hy

end Ostmann.HistoryFormula

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ExpandedScheduleRanges.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

structure ScheduleAtomRange {I : Type*} (role : I → CopyScheduleRole) (n : ℕ) where
  atoms : List (CopyScheduleAtoms role n)
  lower : ℝ
  upper : ℝ

noncomputable def ScheduleAtomRange.Holds {I : Type*} {role : I → CopyScheduleRole} {n : ℕ}
    (r : ScheduleAtomRange role n) (x : CopyScheduleAtoms role n → ℕ) : Prop :=
  ((r.atoms.map x).prod : ℝ) ∈ Set.Icc r.lower r.upper

noncomputable def ScheduleAtomRange.toWord {I σ : Type*} {role : I → CopyScheduleRole} {n : ℕ}
    (r : ScheduleAtomRange role n) (current : CopyScheduleAtoms role n → List σ) : WordRange σ :=
  ⟨r.atoms.flatMap current, r.lower, r.upper⟩

theorem ScheduleAtomRange.toWord_holds {I σ : Type*} {role : I → CopyScheduleRole} {n : ℕ}
    (r : ScheduleAtomRange role n) (current : CopyScheduleAtoms role n → List σ) (x : σ → ℕ) :
    (r.toWord current).Holds x ↔ r.Holds (expandedAtomValues role n current x) := by
  unfold WordRange.Holds ScheduleAtomRange.Holds toWord
  rw [list_flatMap_product]
  rfl

theorem ScheduleAtomRange.toWord_length {I σ : Type*} {role : I → CopyScheduleRole} {n : ℕ}
    (r : ScheduleAtomRange role n) (current : CopyScheduleAtoms role n → List σ)
    (A M : ℕ) (hr : r.atoms.length ≤ A) (hc : ∀ i, (current i).length ≤ M) :
    (r.toWord current).word.length ≤ A * M := by
  exact (list_flatMap_length_bound r.atoms current M (fun i _ => hc i)).trans
    (Nat.mul_le_mul_right M hr)

noncomputable def expandedScheduleRanges {I σ : Type*} (role : I → CopyScheduleRole)
    (address : ℕ → List Bool → σ) (ranges : (n : ℕ) → List (ScheduleAtomRange role n)) :
    (n : ℕ) → List Bool → (CopyScheduleAtoms role n → List σ) → WordRangeDecoration σ n
  | 0, _, current => .leaf ((ranges 0).map fun r => r.toWord current)
  | n + 1, path, current => .node ((ranges (n + 1)).map fun r => r.toWord current)
      (expandedScheduleRanges role address ranges n (true :: path)
        (reverseCopyLabelMap role n true [address n path] current))
      (expandedScheduleRanges role address ranges n (false :: path)
        (reverseCopyLabelMap role n false [address n path] current))

theorem expandedScheduleRanges_count_bounded {I σ : Type*} (role : I → CopyScheduleRole)
    (address : ℕ → List Bool → σ) (ranges : (n : ℕ) → List (ScheduleAtomRange role n))
    (n K : ℕ) (hK : ∀ j ≤ n, (ranges j).length ≤ K)
    (path : List Bool) (current : CopyScheduleAtoms role n → List σ) :
    (expandedScheduleRanges role address ranges n path current).CountBounded K := by
  induction n generalizing path with
  | zero => simpa only [expandedScheduleRanges, WordRangeDecoration.CountBounded, List.length_map]
      using hK 0 le_rfl
  | succ n ih =>
    exact ⟨by simpa only [List.length_map] using hK (n + 1) le_rfl,
      ih (fun j hj => hK j (by omega)) _ _, ih (fun j hj => hK j (by omega)) _ _⟩


theorem expandedScheduleRanges_words_bounded {I σ : Type*} (role : I → CopyScheduleRole)
    (address : ℕ → List Bool → σ) (ranges : (n : ℕ) → List (ScheduleAtomRange role n))
    (n A M : ℕ) (hM : 1 ≤ M)
    (hA : ∀ j ≤ n, ∀ r ∈ ranges j, r.atoms.length ≤ A)
    (path : List Bool) (current : CopyScheduleAtoms role n → List σ)
    (hc : ∀ i, (current i).length ≤ M) :
    (expandedScheduleRanges role address ranges n path current).WordsBounded (A * M + 1) := by
  induction n generalizing path with
  | zero =>
    intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact Nat.add_le_add_right (q.toWord_length current A M (hA 0 le_rfl q hq) hc) 1
  | succ n ih =>
    refine ⟨?_, ih (fun j hj => hA j (by omega)) _ _
      (reverseCopyLabelMap_list_length role n true _ current M hM hc),
      ih (fun j hj => hA j (by omega)) _ _
      (reverseCopyLabelMap_list_length role n false _ current M hM hc)⟩
    intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact Nat.add_le_add_right (q.toWord_length current A M (hA (n + 1) le_rfl q hq) hc) 1

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ExpandedRangeReplay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem expanded_schedule_pivot_eq {I σ : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (address : ℕ → List Bool → σ)
    (childBound pivotBound : ℕ → ℕ) (n : ℕ) (path : List Bool)
    (current : CopyScheduleAtoms role (n + 1) → List σ) (x : σ → ℕ) (s v w : ℤ) :
    historyPivot (wordTransferSystem σ)
      ((expandedScheduledTemplate role address childBound pivotBound (n + 1) path current).state x) s v w =
    historyPivot (scheduleAtomSystem role childBound pivotBound)
      ⟨n + 1, expandedAtomValues role (n + 1) current x⟩ s v w := by
  simp only [historyPivot, expandedScheduledTemplate, WordTransferTemplate.state,
    wordTransferSystem, wordTransferLeft, wordTransferRight, expandedHWord_product,
    scheduleAtomSystem, scheduleAtomLeft, scheduleAtomRight, expandedAtomValues]

noncomputable def scheduleAtomRangesValid {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (n : ℕ) → List (ScheduleAtomRange role n)) :
    (n : ℕ) → (CopyScheduleAtoms role n → ℕ) → FrequencyTree ℤ n → Prop
  | 0, x, _ => ∀ r ∈ ranges 0, r.Holds x
  | n + 1, x, t =>
      let P := historyPivot (scheduleAtomSystem role childBound pivotBound) ⟨n + 1, x⟩
        t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
      (∀ r ∈ ranges (n + 1), r.Holds x) ∧
        scheduleAtomRangesValid role childBound pivotBound ranges n (reverseCopyLabelMap role n true P x) t.2.1 ∧
        scheduleAtomRangesValid role childBound pivotBound ranges n (reverseCopyLabelMap role n false P x) t.2.2

theorem expandedScheduleRanges_valid_iff {I α : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (n : ℕ) → List (ScheduleAtomRange role n))
    (depth n : ℕ) (hn : n ≤ depth) (path : List Bool)
    (current : CopyScheduleAtoms role n → List (ExpandedScheduledVariable α depth))
    (hc : ∀ i v, v ∈ current i → ExpandedCoordinateAfter n v)
    (x : ExpandedScheduledVariable α depth → ℕ) (t : FrequencyTree ℤ n) :
    (expandedScheduleRanges role (expandedPivotAddress α depth) ranges n path current).ValidAt
        (expandedScheduledTemplate role (expandedPivotAddress α depth) childBound pivotBound n path current) x t ↔
      scheduleAtomRangesValid role childBound pivotBound ranges n (expandedAtomValues role n current x) t := by
  induction n generalizing path x with
  | zero =>
    simp only [expandedScheduleRanges, expandedScheduledTemplate, WordRangeDecoration.ValidAt,
      scheduleAtomRangesValid, List.forall_mem_map]
    exact forall₂_congr fun r _ => r.toWord_holds current x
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
    simp only [expandedScheduleRanges, expandedScheduledTemplate, WordRangeDecoration.ValidAt,
      hp, scheduleAtomRangesValid, List.forall_mem_map]
    apply and_congr (forall₂_congr fun r _ => r.toWord_holds current x)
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
