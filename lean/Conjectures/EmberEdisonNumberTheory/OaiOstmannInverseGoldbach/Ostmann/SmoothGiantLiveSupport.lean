import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FinitePairCells
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ReciprocalPolynomialFactor
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkIntegrands
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkBoxReassembly
import Mathlib.Algebra.BigOperators.Ring.Finset
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Mathlib.Algebra.Order.Floor.Ring
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLogBlockMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FiniteEmbeddingPrior.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def embeddingExtend {A B C : Type*} [Zero C] (e : A ↪ B) (f : A → C) (b : B) : C :=
  if h : ∃ a, e a = b then f h.choose else 0

theorem embeddingExtend_apply {A B C : Type*} [Zero C] (e : A ↪ B) (f : A → C) (a : A) :
    embeddingExtend e f (e a) = f a := by
  have h : ∃ x, e x = e a := ⟨a, rfl⟩
  unfold embeddingExtend
  rw [dite_eq_left h]
  have he : h.choose = a := e.injective h.choose_spec
  rw [he]

theorem embeddingExtend_norm_le {A B : Type*} (e : A ↪ B) (f : A → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ a, ‖f a‖ ≤ C) (b : B) :
    ‖embeddingExtend e f b‖ ≤ C := by
  unfold embeddingExtend
  split_ifs with h
  · exact hf h.choose
  · simpa only [norm_zero] using hC

theorem cellPrior_embedding {A B : Type*} [Fintype A] (e : A ↪ B) (ρ : A → ℝ) (a : A) :
    cellPrior ρ e (e a) = ρ a := by
  unfold cellPrior
  have he (x : A) : e x = e a ↔ x = a := e.injective.eq_iff
  simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem cellPrior_embedding_le {A B : Type*} [Fintype A] (e : A ↪ B) (ρ : A → ℝ)
    (w : B → ℝ) (hw : ∀ b, 0 ≤ w b) (hρ : ∀ a, ρ a ≤ w (e a)) (b : B) :
    cellPrior ρ e b ≤ w b := by
  by_cases h : ∃ a, e a = b
  · obtain ⟨a, rfl⟩ := h
    rw [cellPrior_embedding]
    exact hρ a
  · have he : cellPrior ρ e b = 0 := by
      unfold cellPrior
      apply Finset.sum_eq_zero
      intro a _
      exact ite_eq_right (fun ha => h ⟨a, ha⟩)
    rw [he]
    exact hw b

def intervalSampleEmbedding {A : Type*} (value : A → ℕ) (hinj : Function.Injective value)
    (a N : ℕ) (hlow : ∀ x, a ≤ value x) (hhigh : ∀ x, value x < a + N) : A ↪ Fin N where
  toFun := fun x => ⟨value x - a, by have h₁ := hlow x; have h₂ := hhigh x; omega⟩
  inj' := by
    intro x y hxy
    apply hinj
    have he := congrArg Fin.val hxy
    have hx := hlow x
    have hy := hlow y
    dsimp at he
    omega

theorem intervalSampleEmbedding_value {A : Type*} (value : A → ℕ) (hinj : Function.Injective value)
    (a N : ℕ) (hlow : ∀ x, a ≤ value x) (hhigh : ∀ x, value x < a + N) (x : A) :
    a + (intervalSampleEmbedding value hinj a N hlow hhigh x).val = value x := by
  exact Nat.add_sub_of_le (hlow x)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalPriorPeriodicBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


theorem original_prior_periodic_polynomial_one_sided_bound {A : Type*} [Fintype A]
    (value : A → ℕ) (hinj : Function.Injective value)
    (Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime)
    (χ : ∀ q : Q, DirichletCharacter ℂ (q : ℕ)) (hnonprincipal : ∀ q, χ q ≠ 1)
    (a M K : ℕ) (ha : 0 < a) (hM : ∀ q : Q, M.Coprime (q : ℕ))
    (gate : Q → ZMod M → ℂ) (hgate : ∀ q z, ‖gate q z‖ ≤ 1)
    (hlow : ∀ x, a ≤ value x) (hhigh : ∀ x, value x < a + K * M)
    {n t : ℕ} (F : Q → Fin n → ClippedPolynomialFactor)
    (H : Q → Fin t → Polynomial ℝ) (keep : Q → (Fin t → Bool) → Bool)
    (B : ℝ) (R Bq : ℕ) (hB : 0 ≤ B)
    (hbudget : ∀ q, smoothPolynomialBudget (F q) ≤ B)
    (hcomplexity : ∀ q, polynomialWeightComplexity (F q) (H q) ≤ R)
    (hBq : ∀ q : Q, (q : ℕ) ≤ Bq)
    (ρ : A → ℝ) (ν : Q → ℝ) (U : A → ℂ) (V : Q → ℂ)
    (C α : ℝ) (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hρ : ∀ x, 0 ≤ ρ x) (hmassρ : ∑ x, ρ x ≤ 1)
    (hdom : ∀ x, ρ x ≤ C * (value x : ℝ)⁻¹)
    (hν : ∀ q, 0 ≤ ν q) (hmassν : ∑ q, ν q ≤ 1) (hatom : ∀ q, ν q ≤ α)
    (hU : ∀ x, ‖U x‖ ≤ 1) (hV : ∀ q, ‖V q‖ ≤ 1) :
    ‖∑ x, (ρ x : ℂ) * (U x * ∑ q : Q, (ν q : ℂ) * V q *
      (χ q (value x : ZMod (q : ℕ)) *
        (gate q (value x : ZMod M) * polynomialAmplitude (F q) (H q) (keep q) (value x : ℝ))))‖ ^ 2 ≤
      C * (α * (((K * M : ℕ) : ℝ) / a * B ^ 2) +
        (M : ℝ) * ((3 ^ (2 * R) : ℕ) * (2 * (a : ℝ)⁻¹ * B ^ 2)) * (Bq : ℝ) ^ 2) := by
  let e := intervalSampleEmbedding value hinj a (K * M) hlow hhigh
  let μ := cellPrior ρ e
  let U' := embeddingExtend e U
  have he (x : A) : a + (e x).val = value x :=
    intervalSampleEmbedding_value value hinj a (K * M) hlow hhigh x
  have hμ : ∀ j, 0 ≤ μ j := cellPrior_nonneg ρ e hρ
  have hμmass : ∑ j, μ j ≤ 1 := by
    change ∑ j, cellPrior ρ e j ≤ 1
    rw [cellPrior_mass]
    exact hmassρ
  have hμdom : ∀ j, μ j ≤ C * ((a + j.val : ℕ) : ℝ)⁻¹ := by
    apply cellPrior_embedding_le e ρ _ (fun j => by positivity)
    intro x
    rw [he]
    exact hdom x
  have hU' : ∀ j, ‖U' j‖ ≤ 1 := embeddingExtend_norm_le e U 1 (by norm_num) hU
  have hb := periodic_polynomial_one_sided_bound Q hprime χ hnonprincipal a M K ha hM gate hgate F H keep B R Bq
    hB hbudget hcomplexity hBq μ ν U' V C α hC hα hμ hμmass hμdom hν hmassν hatom hU' hV
  let f : Fin (K * M) → ℂ := fun j => U' j * ∑ q : Q, (ν q : ℂ) * V q *
    (χ q ((a + j.val : ℕ) : ZMod (q : ℕ)) *
      (gate q ((a + j.val : ℕ) : ZMod M) * polynomialAmplitude (F q) (H q) (keep q) ((a + j.val : ℕ) : ℝ)))
  have hs := sum_cellPrior_mul ρ e f
  have hf (x : A) : f (e x) = U x * ∑ q : Q, (ν q : ℂ) * V q *
      (χ q (value x : ZMod (q : ℕ)) * (gate q (value x : ZMod M) * polynomialAmplitude (F q) (H q) (keep q) (value x : ℝ))) := by
    dsimp only [f, U']
    rw [embeddingExtend_apply, he]
  simp only [hf] at hs
  rw [hs]
  exact hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/BranchingHistoryReplay.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

open scoped Classical

inductive BranchingWordHistory (σ : Type*) where
  | leaf (word : List σ)
  | node (step : HistoryPivotStep σ) (left right : BranchingWordHistory σ)

namespace BranchingWordHistory

variable {σ : Type*}

def Valid : BranchingWordHistory σ → (σ → ℤ) → Prop
  | .leaf _, _ => True
  | .node step left right, x =>
      step.Valid x ∧ left.Valid (step.applyInteger x) ∧ right.Valid (step.applyInteger x)

def flipSigned {α : Type*} (z : Bool × α) : Bool × α := (!z.1, z.2)

def mapSigned {α β : Type*} (f : α → β) (z : Bool × α) : Bool × β := (z.1, f z.2)

noncomputable def integerLeaves : BranchingWordHistory σ → (σ → ℤ) → List (Bool × ℤ)
  | .leaf word, x => [(true, (word.map x).prod)]
  | .node step left right, x =>
      left.integerLeaves (step.applyInteger x) ++
        (right.integerLeaves (step.applyInteger x)).map flipSigned

noncomputable def updatedFormulas (step : HistoryPivotStep σ) (env : σ → HistoryFormula σ) :
    σ → HistoryFormula σ :=
  Function.update env step.target (step.formula.bind env)

noncomputable def formulaLeaves : BranchingWordHistory σ → (σ → HistoryFormula σ) →
    List (Bool × HistoryFormula σ)
  | .leaf word, env => [(true, HistoryFormula.listProduct (word.map env))]
  | .node step left right, env =>
      left.formulaLeaves (updatedFormulas step env) ++
        (right.formulaLeaves (updatedFormulas step env)).map flipSigned

noncomputable def pivotFormulas : BranchingWordHistory σ → (σ → HistoryFormula σ) →
    List (HistoryFormula σ)
  | .leaf _, _ => []
  | .node step left right, env =>
      step.formula.bind env ::
        (left.pivotFormulas (updatedFormulas step env) ++
          right.pivotFormulas (updatedFormulas step env))

theorem wordFormula_value (word : List σ) (env : σ → HistoryFormula σ)
    (a : σ → ℚ) (x : σ → ℤ) (he : ∀ i, (env i).value a = x i) :
    (HistoryFormula.listProduct (word.map env)).value a = ((word.map x).prod : ℚ) := by
  rw [HistoryFormula.value_listProduct, List.map_map]
  simp only [Function.comp_def]
  have hmap : word.map (fun i => (env i).value a) = word.map (fun i => (x i : ℚ)) := by
    apply List.map_congr_left
    intro i _
    exact he i
  rw [hmap]
  clear hmap
  induction word with
  | nil => simp
  | cons i word ih => simpa only [List.map_cons, List.prod_cons, Int.cast_mul] using congrArg (fun z => (x i : ℚ) * z) ih

theorem updatedFormulas_value (step : HistoryPivotStep σ) (env : σ → HistoryFormula σ)
    (a : σ → ℚ) (x : σ → ℤ) (he : ∀ i, (env i).value a = x i) (hx : step.Valid x) :
    ∀ i, (updatedFormulas step env i).value a = (step.applyInteger x i : ℚ) := by
  have hstep : (step.formula.bind env).value a = (step.numerator x / step.s : ℤ) := by
    rw [HistoryFormula.value_bind]
    have he' : (fun i => (env i).value a) = fun i => (x i : ℚ) := funext he
    rw [he']
    exact step.formula_value_integer x hx
  intro i
  by_cases hi : i = step.target
  · subst i
    simpa only [updatedFormulas, HistoryPivotStep.applyInteger, Function.update_self] using hstep
  · simpa only [updatedFormulas, HistoryPivotStep.applyInteger, Function.update_of_ne hi] using he i

theorem mapSigned_flip {α β : Type*} (f : α → β) (l : List (Bool × α)) :
    (l.map flipSigned).map (mapSigned f) = (l.map (mapSigned f)).map flipSigned := by
  simp only [List.map_map]
  rfl


theorem formulaLeaves_value (history : BranchingWordHistory σ) (env : σ → HistoryFormula σ)
    (a : σ → ℚ) (x : σ → ℤ) (he : ∀ i, (env i).value a = x i) (hx : history.Valid x) :
    (history.formulaLeaves env).map (mapSigned (fun F => F.value a)) =
      (history.integerLeaves x).map (mapSigned (fun z : ℤ => (z : ℚ))) := by
  induction history generalizing env x with
  | leaf word =>
    simp only [formulaLeaves, integerLeaves, List.map_cons, List.map_nil, mapSigned]
    rw [wordFormula_value word env a x he]
  | node step left right hl hr =>
    have hu := updatedFormulas_value step env a x he hx.1
    simp only [formulaLeaves, integerLeaves, List.map_append, mapSigned_flip]
    rw [hl _ _ hu hx.2.1, hr _ _ hu hx.2.2]

def leafCount : BranchingWordHistory σ → ℕ
  | .leaf _ => 1
  | .node _ left right => left.leafCount + right.leafCount

def nodeCount : BranchingWordHistory σ → ℕ
  | .leaf _ => 0
  | .node _ left right => 1 + left.nodeCount + right.nodeCount

theorem formulaLeaves_length (history : BranchingWordHistory σ) (env : σ → HistoryFormula σ) :
    (history.formulaLeaves env).length = history.leafCount := by
  induction history generalizing env with
  | leaf word => rfl
  | node step left right hl hr => simp only [formulaLeaves, List.length_append, List.length_map, hl, hr, leafCount]

theorem pivotFormulas_length (history : BranchingWordHistory σ) (env : σ → HistoryFormula σ) :
    (history.pivotFormulas env).length = history.nodeCount := by
  induction history generalizing env with
  | leaf word => rfl
  | node step left right hl hr =>
    simp only [pivotFormulas, List.length_cons, List.length_append, hl, hr, nodeCount]
    omega

end BranchingWordHistory
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/BranchingHistoryIntegrality.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann.BranchingWordHistory

open scoped Classical

variable {σ : Type*}

theorem updatedFormula_integral_iff (step : HistoryPivotStep σ) (env : σ → HistoryFormula σ)
    (a x : σ → ℤ) (he : ∀ i, (env i).value (fun j => (a j : ℚ)) = x i) :
    (step.formula.bind env).IntegralAt a ↔ step.Valid x := by
  have hv : (step.formula.bind env).value (fun j => (a j : ℚ)) =
      step.formula.value (fun j => (x j : ℚ)) := by
    rw [HistoryFormula.value_bind]
    congr 1
    funext i
    exact he i
  rw [step.valid_iff_integral]
  simp only [HistoryFormula.IntegralAt, hv]


theorem pivotFormulas_integral_iff (history : BranchingWordHistory σ)
    (env : σ → HistoryFormula σ) (a x : σ → ℤ)
    (he : ∀ i, (env i).value (fun j => (a j : ℚ)) = x i) :
    (∀ F ∈ history.pivotFormulas env, F.IntegralAt a) ↔ history.Valid x := by
  induction history generalizing env x with
  | leaf word => simp [pivotFormulas, Valid]
  | node step left right hl hr =>
    have hh := updatedFormula_integral_iff step env a x he
    simp only [pivotFormulas, List.mem_cons, List.mem_append, or_imp, forall_and, forall_eq, Valid]
    rw [hh]
    constructor
    · rintro ⟨hs, hleft, hright⟩
      have hu := updatedFormulas_value step env (fun j => (a j : ℚ)) x he hs
      exact ⟨hs, (hl _ _ hu).mp hleft, (hr _ _ hu).mp hright⟩
    · rintro ⟨hs, hleft, hright⟩
      have hu := updatedFormulas_value step env (fun j => (a j : ℚ)) x he hs
      exact ⟨hs, (hl _ _ hu).mpr hleft, (hr _ _ hu).mpr hright⟩


theorem branching_integer_polynomial_tests (history : BranchingWordHistory σ) (x : σ → ℤ) :
    history.Valid x ↔ ∀ F ∈ history.pivotFormulas .prime,
      F.cleared.denominator ∣ MvPolynomial.eval₂Hom (RingHom.id ℤ) x F.cleared.numerator := by
  rw [← pivotFormulas_integral_iff history .prime x x (by intro i; simp)]
  simp only [HistoryFormula.integralAt_iff]

end Ostmann.BranchingWordHistory

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/AncestorPivotPrecision.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

def ancestorCoefficient {N : ℕ} (C : ℤ) (A : Finset (Fin N)) (p : Fin N → ℤ) : ℤ :=
  C * ∏ i ∈ A, p i

theorem ancestorCoefficient_modEq {N : ℕ} (m C : ℤ) (A : Finset (Fin N))
    (p q : Fin N → ℤ) (h : ∀ i ∈ A, p i ≡ q i [ZMOD m]) :
    ancestorCoefficient C A p ≡ ancestorCoefficient C A q [ZMOD m] := by
  have hp : (∏ i ∈ A, p i) ≡ (∏ i ∈ A, q i) [ZMOD m] := by
    induction A using Finset.induction_on with
    | empty => exact .rfl
    | @insert i A hi ih =>
      simp only [Finset.prod_insert hi]
      exact (h i (Finset.mem_insert_self i A)).mul
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
  exact hp.mul_left C


structure PivotDependencyScheme (N : ℕ) where
  frequencies : Fin N → NodeFrequencies
  depth : Fin N → ℕ
  fixedLeft : Fin N → ℤ
  fixedRight : Fin N → ℤ
  ancestorsLeft : Fin N → Finset (Fin N)
  ancestorsRight : Fin N → Finset (Fin N)
  earlierLeft : ∀ j i, i ∈ ancestorsLeft j → i.val < j.val ∧ depth i < depth j
  earlierRight : ∀ j i, i ∈ ancestorsRight j → i.val < j.val ∧ depth i < depth j

def PivotDependencyScheme.leftCoefficient {N : ℕ} (D : PivotDependencyScheme N)
    (p : Fin N → ℤ) (j : Fin N) : ℤ := ancestorCoefficient (D.fixedLeft j) (D.ancestorsLeft j) p

def PivotDependencyScheme.rightCoefficient {N : ℕ} (D : PivotDependencyScheme N)
    (p : Fin N → ℤ) (j : Fin N) : ℤ := ancestorCoefficient (D.fixedRight j) (D.ancestorsRight j) p

def PivotDependencyScheme.equations {N : ℕ} (D : PivotDependencyScheme N)
    (L R p : Fin N → ℤ) : Prop :=
  ∀ j, (D.frequencies j).left * D.leftCoefficient p j * R j -
    (D.frequencies j).right * D.rightCoefficient p j * L j = (D.frequencies j).root * p j


theorem PivotDependencyScheme.pivot_prefix_precision {N : ℕ} (D : PivotDependencyScheme N)
    (R k J : ℕ) (hdepth : ∀ j, D.depth j ≤ k)
    (hs : ∀ j, (D.frequencies j).root ≠ 0)
    (hsR : ∀ j, (D.frequencies j).root.natAbs ∣ R)
    (L₁ R₁ p₁ L₂ R₂ p₂ : Fin N → ℤ)
    (heq₁ : D.equations L₁ R₁ p₁) (heq₂ : D.equations L₂ R₂ p₂)
    (hL : ∀ j, j.val < J → L₁ j ≡ L₂ j [ZMOD (R : ℤ) ^ (k + 2)])
    (hR : ∀ j, j.val < J → R₁ j ≡ R₂ j [ZMOD (R : ℤ) ^ (k + 2)]) :
    ∀ j, j.val < J → p₁ j ≡ p₂ j [ZMOD (R : ℤ) ^ (k + 1 - D.depth j)] := by
  intro j hj
  have hall : ∀ a : ℕ, ∀ j : Fin N, j.val = a → j.val < J →
      p₁ j ≡ p₂ j [ZMOD (R : ℤ) ^ (k + 1 - D.depth j)] := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro j hja hj
      have hcoeff (C : ℤ) (A : Finset (Fin N))
          (hA : ∀ i ∈ A, i.val < j.val ∧ D.depth i < D.depth j) :
          ancestorCoefficient C A p₁ ≡ ancestorCoefficient C A p₂
            [ZMOD (R : ℤ) ^ (k + 2 - D.depth j)] := by
        apply ancestorCoefficient_modEq
        intro i hi
        obtain ⟨hij, hdij⟩ := hA i hi
        have hp := ih i.val (by omega) i rfl (by omega)
        exact hp.of_dvd (pow_dvd_pow (R : ℤ) (by have := hdepth i; have := hdepth j; omega))
      have hcL := hcoeff (D.fixedLeft j) (D.ancestorsLeft j) (D.earlierLeft j)
      have hcR := hcoeff (D.fixedRight j) (D.ancestorsRight j) (D.earlierRight j)
      have hlj := (hL j hj).of_dvd (pow_dvd_pow (R : ℤ) (Nat.sub_le (k + 2) (D.depth j)))
      have hrj := (hR j hj).of_dvd (pow_dvd_pow (R : ℤ) (Nat.sub_le (k + 2) (D.depth j)))
      have hnum := ((hcL.mul_left (D.frequencies j).left).mul hrj).sub
        ((hcR.mul_left (D.frequencies j).right).mul hlj)
      have hroot : (D.frequencies j).root ∣ (R : ℤ) :=
        Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr (hsR j))
      have hx := reversal_residue_precision (R : ℤ) (D.frequencies j).root 1 1
        ((D.frequencies j).left * D.leftCoefficient p₁ j * R₁ j -
          (D.frequencies j).right * D.rightCoefficient p₁ j * L₁ j)
        ((D.frequencies j).left * D.leftCoefficient p₂ j * R₂ j -
          (D.frequencies j).right * D.rightCoefficient p₂ j * L₂ j)
        (p₁ j) (p₂ j) (k + 1 - D.depth j) (hs j) hroot (isCoprime_one_left)
        (by simpa only [mul_one] using heq₁ j) (by simpa only [mul_one] using heq₂ j)
        (by
          have he : k + 1 - D.depth j + 1 = k + 2 - D.depth j := by have := hdepth j; omega
          rw [he]
          exact hnum) (.refl 1)
      exact hx
  exact hall j.val j rfl hj


theorem PivotDependencyScheme.coefficients_prefix_precision {N : ℕ}
    (D : PivotDependencyScheme N) (R k : ℕ) (j : Fin N)
    (hdepth : ∀ i, D.depth i ≤ k) (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (L₁ R₁ p₁ L₂ R₂ p₂ : Fin N → ℤ)
    (heq₁ : D.equations L₁ R₁ p₁) (heq₂ : D.equations L₂ R₂ p₂)
    (hL : ∀ i, i.val < j.val → L₁ i ≡ L₂ i [ZMOD (R : ℤ) ^ (k + 2)])
    (hR : ∀ i, i.val < j.val → R₁ i ≡ R₂ i [ZMOD (R : ℤ) ^ (k + 2)]) :
    D.leftCoefficient p₁ j ≡ D.leftCoefficient p₂ j [ZMOD (D.frequencies j).root.natAbs] ∧
      D.rightCoefficient p₁ j ≡ D.rightCoefficient p₂ j [ZMOD (D.frequencies j).root.natAbs] := by
  have hp := D.pivot_prefix_precision R k j.val hdepth hs hsR L₁ R₁ p₁ L₂ R₂ p₂ heq₁ heq₂ hL hR
  have hcoeff (C : ℤ) (A : Finset (Fin N))
      (hA : ∀ i ∈ A, i.val < j.val ∧ D.depth i < D.depth j) :
      ancestorCoefficient C A p₁ ≡ ancestorCoefficient C A p₂
        [ZMOD (D.frequencies j).root.natAbs] := by
    apply ancestorCoefficient_modEq
    intro i hi
    obtain ⟨hij, _⟩ := hA i hi
    apply (hp i hij).of_dvd
    exact (Int.natCast_dvd_natCast.mpr (hsR j)).trans
      (dvd_pow_self (R : ℤ) (by have := hdepth i; omega))
  exact ⟨hcoeff _ _ (D.earlierLeft j), hcoeff _ _ (D.earlierRight j)⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FinalPermutationComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem final_permutation_comparison {X : Type*} [Fintype X] (n m : ℕ)
    (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (T B E : ℝ) (hT : ∑ x, μ x ≤ T) (hE : 0 ≤ E)
    (A : FinalParityReassignments n m → X → ℂ) (η : ℂ)
    (hmean : ∀ e, ∑ x, (μ x : ℂ) * A e x = η)
    (hpair : ∀ e f, ‖∑ x, (μ x : ℂ) * (A e x * star (A f x))‖ ≤ if e = f then B else E) :
    ‖η‖ ^ 2 ≤ T * (B / (((Nat.factorial (2 ^ n)) ^ 2) ^ m : ℕ) + E) := by
  classical
  let J := FinalParityReassignments n m
  have hcard : (Fintype.card J : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := J)
  have hmeanAvg : ∑ x, (μ x : ℂ) * finiteFamilyAverage A x = η := by
    calc
      _ = (Fintype.card J : ℂ)⁻¹ * ∑ e : J, ∑ x, (μ x : ℂ) * A e x := by
        simp only [finiteFamilyAverage, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = η := by
        simp only [hmean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
  have henergy := finiteFamilyAverage_good_bad_bound μ A (fun e : J => e = 1) B E hE
    (fun e f => by simpa only [inv_mul_eq_one] using hpair e f)
  have henergy' : (∑ x, μ x * ‖finiteFamilyAverage A x‖ ^ 2) ≤
      B / (Fintype.card J : ℝ) + E := by
    simpa only [Fintype.card_subtype, Finset.filter_eq', Finset.mem_univ, ite_true,
      Finset.card_singleton, Nat.cast_one, one_div, one_mul, div_eq_mul_inv, mul_comm B] using henergy
  have hCS : ‖∑ x, (μ x : ℂ) * finiteFamilyAverage A x‖ ^ 2 ≤
      (∑ x, μ x) * ∑ x, μ x * ‖finiteFamilyAverage A x‖ ^ 2 := by
    have hs (x : X) : Real.sqrt (μ x) ^ 2 = μ x := Real.sq_sqrt (hμ x)
    have hp (x : X) : (Real.sqrt (μ x) : ℂ) *
        ((Real.sqrt (μ x) : ℂ) * finiteFamilyAverage A x) = (μ x : ℂ) * finiteFamilyAverage A x := by
      rw [← mul_assoc, ← pow_two, ← Complex.ofReal_pow, hs]
    have h := complex_pairing_sq_le (fun x : X => (Real.sqrt (μ x) : ℂ))
      (fun x : X => (Real.sqrt (μ x) : ℂ) * finiteFamilyAverage A x)
    simpa only [hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, hs] using h
  rw [hmeanAvg] at hCS
  have hnonneg : 0 ≤ ∑ x, μ x * ‖finiteFamilyAverage A x‖ ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)
  have hT0 : 0 ≤ T := (Finset.sum_nonneg fun x _ => hμ x).trans hT
  apply hCS.trans
  have hh := mul_le_mul hT henergy' hnonneg hT0
  simpa only [J, card_finalParityReassignments] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FinalActualPrior.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def finalBulkPrior {Y A : Type*} (n m : ℕ)
    (ν : Y → ℝ) (μ : A → ℝ) (x : Y × ((ParityPathSum n × Fin m) → A)) : ℝ :=
  ν x.1 * identicalBulkPrior μ x.2

def finalSamplePerm {Y A : Type*} {n m : ℕ} (e : FinalParityReassignments n m) :
    (Y × ((ParityPathSum n × Fin m) → A)) ≃ (Y × ((ParityPathSum n × Fin m) → A)) :=
  Equiv.prodCongr (Equiv.refl Y) (bulkArrayEquiv (paritySlotPerm e))

def finalReassignedValue {Y A : Type*} {n m : ℕ}
    (F : (Y × ((ParityPathSum n × Fin m) → A)) → ℂ)
    (e : FinalParityReassignments n m) (x : Y × ((ParityPathSum n × Fin m) → A)) : ℂ :=
  F (finalSamplePerm e x)

theorem finalBulkPrior_preserved {Y A : Type*} {n m : ℕ}
    (ν : Y → ℝ) (μ : A → ℝ) (e : FinalParityReassignments n m)
    (x : Y × ((ParityPathSum n × Fin m) → A)) :
    finalBulkPrior n m ν μ (finalSamplePerm e x) = finalBulkPrior n m ν μ x := by
  exact congrArg (fun t => ν x.1 * t) (identicalBulkPrior_permute μ (paritySlotPerm e) x.2)

theorem finalBulkPrior_nonneg {Y A : Type*} {n m : ℕ}
    (ν : Y → ℝ) (μ : A → ℝ) (hν : ∀ y, 0 ≤ ν y) (hμ : ∀ a, 0 ≤ μ a)
    (x : Y × ((ParityPathSum n × Fin m) → A)) : 0 ≤ finalBulkPrior n m ν μ x :=
  mul_nonneg (hν x.1) (Finset.prod_nonneg fun i _ => hμ (x.2 i))

theorem finalBulkPrior_mass {Y A : Type*} [Fintype Y] [Fintype A] (n m : ℕ)
    (ν : Y → ℝ) (μ : A → ℝ) (hμ : ∑ a, μ a = 1) :
    (∑ x, finalBulkPrior n m ν μ x) = ∑ y, ν y := by
  have hbulk : (∑ x : (ParityPathSum n × Fin m) → A, identicalBulkPrior μ x) = 1 := by
    simp only [identicalBulkPrior, ← Fintype.prod_sum, hμ, Finset.prod_const_one]
  simp only [finalBulkPrior, Fintype.sum_prod_type, ← Finset.mul_sum, hbulk, mul_one]

theorem finalReassignedValue_mean {Y A : Type*} [Fintype Y] [Fintype A] {n m : ℕ}
    (ν : Y → ℝ) (μ : A → ℝ)
    (F : (Y × ((ParityPathSum n × Fin m) → A)) → ℂ)
    (e : FinalParityReassignments n m) :
    (∑ x, (finalBulkPrior n m ν μ x : ℂ) * finalReassignedValue F e x) =
      ∑ x, (finalBulkPrior n m ν μ x : ℂ) * F x := by
  have h := (finalSamplePerm (Y := Y) (A := A) e).sum_comp
    (fun x => (finalBulkPrior n m ν μ x : ℂ) * F x)
  simpa only [finalBulkPrior_preserved, finalReassignedValue] using h

theorem finalReassignedValue_energy {Y A : Type*} [Fintype Y] [Fintype A] {n m : ℕ}
    (ν : Y → ℝ) (μ : A → ℝ)
    (F : (Y × ((ParityPathSum n × Fin m) → A)) → ℂ)
    (e : FinalParityReassignments n m) :
    (∑ x, finalBulkPrior n m ν μ x * ‖finalReassignedValue F e x‖ ^ 2) =
      ∑ x, finalBulkPrior n m ν μ x * ‖F x‖ ^ 2 := by
  have h := (finalSamplePerm (Y := Y) (A := A) e).sum_comp
    (fun x => finalBulkPrior n m ν μ x * ‖F x‖ ^ 2)
  simpa only [finalBulkPrior_preserved, finalReassignedValue] using h

theorem final_actual_prior_comparison {Y A : Type*} [Fintype Y] [Fintype A] (n m : ℕ)
    (ν : Y → ℝ) (μ : A → ℝ) (hν : ∀ y, 0 ≤ ν y) (hμ : ∀ a, 0 ≤ μ a)
    (hμmass : ∑ a, μ a = 1) (T B E : ℝ) (hT : ∑ y, ν y ≤ T) (hE : 0 ≤ E)
    (F : (Y × ((ParityPathSum n × Fin m) → A)) → ℂ)
    (hpair : ∀ e f : FinalParityReassignments n m,
      ‖∑ x, (finalBulkPrior n m ν μ x : ℂ) *
        (finalReassignedValue F e x * star (finalReassignedValue F f x))‖ ≤
          if e = f then B else E) :
    ‖∑ x, (finalBulkPrior n m ν μ x : ℂ) * F x‖ ^ 2 ≤
      T * (B / (((Nat.factorial (2 ^ n)) ^ 2) ^ m : ℕ) + E) := by
  apply final_permutation_comparison n m (finalBulkPrior n m ν μ)
    (finalBulkPrior_nonneg ν μ hν hμ) T B E
    (by simpa only [finalBulkPrior_mass n m ν μ hμmass] using hT) hE
    (finalReassignedValue F) _ (finalReassignedValue_mean ν μ F) hpair

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SmoothGiantPrior.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def smoothGiantMass (P : Finset ℕ) (φ : ℝ → ℝ) (G : ℝ) : ℝ :=
  ∑ p ∈ P, φ (Real.log p - G) / p

noncomputable def smoothGiantLogNormalizer (P : Finset ℕ) (φ : ℝ → ℝ) (G : ℝ) : ℝ :=
  -Real.log (smoothGiantMass P φ G)

noncomputable def smoothGiantPrior (P : Finset ℕ) (φ : ℝ → ℝ) (G : ℝ) (p : P) : ℝ :=
  Real.exp (smoothGiantLogNormalizer P φ G) * φ (Real.log p - G) / p

theorem smoothGiantPrior_nonneg (P : Finset ℕ) (φ : ℝ → ℝ) (G : ℝ)
    (hφ : ∀ x, 0 ≤ φ x) (p : P) : 0 ≤ smoothGiantPrior P φ G p :=
  div_nonneg (mul_nonneg (Real.exp_nonneg _) (hφ _)) (Nat.cast_nonneg _)

theorem smoothGiantPrior_mass (P : Finset ℕ) (φ : ℝ → ℝ) (G : ℝ)
    (hpos : 0 < smoothGiantMass P φ G) : ∑ p : P, smoothGiantPrior P φ G p = 1 := by
  have hs : (∑ p : P, φ (Real.log p - G) / (p : ℝ)) = smoothGiantMass P φ G := by
    simpa only [finite_univ_canonical, smoothGiantMass] using
      (Finset.sum_coe_sort P (fun p => φ (Real.log p - G) / (p : ℝ)))
  simp only [smoothGiantPrior, mul_div_assoc, ← Finset.mul_sum]
  rw [hs, smoothGiantLogNormalizer, Real.exp_neg, Real.exp_log hpos]
  exact inv_mul_cancel₀ hpos.ne'


theorem smoothGiantPrior_cancel_prime (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (φ : ℝ → ℝ) (G : ℝ) (p : P) :
    (p : ℝ) * smoothGiantPrior P φ G p =
      Real.exp (smoothGiantLogNormalizer P φ G) * φ (Real.log p - G) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hP p p.property).ne_zero
  unfold smoothGiantPrior
  field_simp

theorem smoothGiantPrior_row_transfer {A : Type*} [Fintype A]
    (P I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPI : P ⊆ I)
    (φ : ℝ → ℝ) (G : ℝ) (hφ : ∀ x, 0 ≤ φ x)
    (hpos : 0 < smoothGiantMass P φ G)
    (μ : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hμmass : ∑ a, μ a = 1)
    (U : A → ℕ)
    (row : ∀ a, (p : P) → Fin ((p : ℕ) * U a) → ℂ)
    (B : ∀ a p, Fin (p * U a) → ℂ)
    (hrow : ∀ a p, (∑ t, ‖row a p t‖ ^ 2) ≤ (p : ℕ) * (U a : ℝ)) :
    ‖∑ a, (μ a : ℂ) * ∑ p : P, (smoothGiantPrior P φ G p : ℂ) *
        ∑ t, row a p t * B a p t‖ ^ 2 ≤
      Real.exp (smoothGiantLogNormalizer P φ G) *
        ∑ a, μ a * (U a : ℝ) *
          ∑ p ∈ I, φ (Real.log p - G) * ∑ t, ‖B a p t‖ ^ 2 :=
  moving_prime_row_transfer P I hP hPI μ hμ hμmass
    (fun p => φ (Real.log p - G)) (fun _ _ => hφ _)
    (Real.exp (smoothGiantLogNormalizer P φ G)) (Real.exp_nonneg _)
    (smoothGiantPrior_mass P φ G hpos) U row B hrow

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SmoothGiantSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def smoothGiantIntegerRange (G : ℝ) : Finset ℕ :=
  Finset.Icc 1 ⌈Real.exp (G + 1)⌉₊

noncomputable def smoothGiantPrimeRange (G : ℝ) : Finset ℕ :=
  (smoothGiantIntegerRange G).filter Nat.Prime

theorem smoothGiantPrimeRange_prime (G : ℝ) :
    ∀ p ∈ smoothGiantPrimeRange G, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).2

theorem smoothGiantPrimeRange_subset (G : ℝ) :
    smoothGiantPrimeRange G ⊆ smoothGiantIntegerRange G := Finset.filter_subset _ _

theorem smoothGiantIntegerRange_pos (G : ℝ) :
    ∀ p ∈ smoothGiantIntegerRange G, 0 < p := by
  intro p hp
  exact (Finset.mem_Icc.mp hp).1


theorem smoothGiant_weight_zero_outside (φ : ℝ → ℝ) (G : ℝ)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (p : ℕ) (hp : 0 < p)
    (hpI : p ∉ smoothGiantIntegerRange G) : φ (Real.log p - G) = 0 := by
  have hceil : ⌈Real.exp (G + 1)⌉₊ < p := by
    have hn : ¬(1 ≤ p ∧ p ≤ ⌈Real.exp (G + 1)⌉₊) := by
      simpa only [smoothGiantIntegerRange, Finset.mem_Icc] using hpI
    omega
  have hexp : Real.exp (G + 1) < (p : ℝ) :=
    (Nat.le_ceil (Real.exp (G + 1))).trans_lt (by exact_mod_cast hceil)
  have hlog : G + 1 < Real.log p := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp
  exact hout _ (le_trans (by linarith) (le_abs_self _))

theorem smoothGiant_prime_support (φ : ℝ → ℝ) (G : ℝ)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (p : ℕ) (hp : p.Prime)
    (hφp : φ (Real.log p - G) ≠ 0) : p ∈ smoothGiantPrimeRange G := by
  apply Finset.mem_filter.mpr
  refine ⟨?_, hp⟩
  by_contra hn
  exact hφp (smoothGiant_weight_zero_outside φ G hout p hp.pos hn)


theorem smoothGiantMass_lower (P S : Finset ℕ) (hSP : S ⊆ P)
    (φ : ℝ → ℝ) (G a : ℝ) (hφ : ∀ x, 0 ≤ φ x)
    (ha : ∀ p ∈ S, a ≤ φ (Real.log p - G)) :
    a * (∑ p ∈ S, (p : ℝ)⁻¹) ≤ smoothGiantMass P φ G := by
  calc
    _ = ∑ p ∈ S, a / (p : ℝ) := by simp only [Finset.mul_sum, div_eq_mul_inv]
    _ ≤ ∑ p ∈ S, φ (Real.log p - G) / (p : ℝ) :=
      Finset.sum_le_sum fun p hp => div_le_div_of_nonneg_right (ha p hp) (Nat.cast_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSP
      (fun p _ _ => div_nonneg (hφ _) (Nat.cast_nonneg _))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SmoothGiantAmbientPrior.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem smoothGiantMass_ambient (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (φ : ℝ → ℝ) (G : ℝ) (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (hsub : smoothGiantPrimeRange G ⊆ P) :
    smoothGiantMass P φ G = smoothGiantMass (smoothGiantPrimeRange G) φ G := by
  symm
  apply Finset.sum_subset hsub
  intro p hp hn
  have hz : φ (Real.log p - G) = 0 := by
    by_contra hne
    exact hn (smoothGiant_prime_support φ G hout p (hP p hp) hne)
  simp only [hz, zero_div]

theorem smoothGiantPrior_ambient_zero (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (φ : ℝ → ℝ) (G : ℝ) (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (p : P) (hp : (p : ℕ) ∉ smoothGiantPrimeRange G) :
    smoothGiantPrior P φ G p = 0 := by
  have hz : φ (Real.log (p : ℕ) - G) = 0 := by
    by_contra hne
    exact hp (smoothGiant_prime_support φ G hout p (hP p p.property) hne)
  simp only [smoothGiantPrior, hz, mul_zero, zero_div]

theorem smoothGiantPrior_ambient_mean (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (φ : ℝ → ℝ) (G : ℝ) (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (hsub : smoothGiantPrimeRange G ⊆ P) (f : P → ℝ) :
    (∑ p : P, smoothGiantPrior P φ G p * f p) =
      ∑ q : smoothGiantPrimeRange G, smoothGiantPrior (smoothGiantPrimeRange G) φ G q *
        f ⟨q, hsub q.property⟩ := by
  have hm := smoothGiantMass_ambient P hP φ G hout hsub
  let e : smoothGiantPrimeRange G → P := fun q => ⟨q, hsub q.property⟩
  have hprior (q : smoothGiantPrimeRange G) : smoothGiantPrior P φ G (e q) =
      smoothGiantPrior (smoothGiantPrimeRange G) φ G q := by
    simp only [smoothGiantPrior, smoothGiantLogNormalizer, hm, e]
  have hz (p : P) (hp : (p : ℕ) ∉ smoothGiantPrimeRange G) :
      smoothGiantPrior P φ G p * f p = 0 := by
    rw [smoothGiantPrior_ambient_zero P hP φ G hout p hp, zero_mul]
  calc
    _ = ∑ p ∈ (Finset.univ : Finset P).filter (fun p : P => (p : ℕ) ∈ smoothGiantPrimeRange G),
        smoothGiantPrior P φ G p * f p := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : (p : ℕ) ∈ smoothGiantPrimeRange G
      · simp only [hp, ite_true]
      · simp only [hp, ite_false, hz p hp]
    _ = ∑ q : smoothGiantPrimeRange G, smoothGiantPrior P φ G (e q) * f (e q) := by
      symm
      apply Finset.sum_bij (fun q _ => e q)
      · intro q _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.property⟩
      · intro q _ r _ hqr
        exact Subtype.ext (congrArg (fun p : P => p.val) hqr)
      · intro p hp
        refine ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, ?_⟩
        rfl
      · intro q _
        rfl
    _ = _ := by simp only [hprior, e]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FinalExponentialContradiction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem final_exponential_contradiction (n m : ℕ) (B₁ D C δ T B E : ℝ) (η : ℂ)
    (hT : T ≤ Real.exp (D * (2 ^ (n + 1) : ℝ) * m))
    (hB0 : 0 ≤ B) (hE0 : 0 ≤ E)
    (hB : B ≤ Real.exp (C * (2 ^ (n + 1) : ℝ) * m))
    (hE : E ≤ Real.exp (-(D + 2 * B₁ + δ) * (2 ^ (n + 1) : ℝ) * m))
    (hentropy : C + D + 2 * B₁ + δ ≤ (n : ℝ) * Real.log 2 - 1)
    (hmargin : Real.log 2 < δ * (2 ^ (n + 1) : ℝ) * m)
    (hlower : Real.exp (-B₁ * (2 ^ (n + 1) : ℝ) * m) ≤ ‖η‖)
    (hcompare : ‖η‖ ^ 2 ≤ T *
      (B / (Fintype.card (FinalParityReassignments n m) : ℝ) + E)) : False := by
  let s : ℝ := (2 ^ (n + 1) : ℝ) * m
  have hcard : 0 < (Fintype.card (FinalParityReassignments n m) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := FinalParityReassignments n m)
  have hdiag : B / (Fintype.card (FinalParityReassignments n m) : ℝ) ≤
      Real.exp (-(D + 2 * B₁ + δ) * s) := by
    apply (div_le_div_of_nonneg_right hB hcard.le).trans
    simpa only [s, mul_assoc] using
      final_diagonal_entropy_bound n m (D + 2 * B₁ + δ) C (by linarith)
  have hsum : B / (Fintype.card (FinalParityReassignments n m) : ℝ) + E ≤
      2 * Real.exp (-(D + 2 * B₁ + δ) * s) := by
    have he : E ≤ Real.exp (-(D + 2 * B₁ + δ) * s) := by
      simpa only [s, mul_assoc] using hE
    linarith
  have hu : ‖η‖ ^ 2 ≤ 2 * Real.exp (-(2 * B₁ + δ) * s) := by
    apply hcompare.trans
    calc
      _ ≤ Real.exp (D * s) * (2 * Real.exp (-(D + 2 * B₁ + δ) * s)) := by
        apply mul_le_mul (by simpa only [s, mul_assoc] using hT) hsum
          (add_nonneg (div_nonneg hB0 hcard.le) hE0) (Real.exp_nonneg _)
      _ = _ := by rw [show Real.exp (D * s) * (2 * Real.exp (-(D + 2 * B₁ + δ) * s)) =
          2 * (Real.exp (D * s) * Real.exp (-(D + 2 * B₁ + δ) * s)) by ring,
          ← Real.exp_add]; congr 2; ring
  have hl : Real.exp (-(2 * B₁) * s) ≤ ‖η‖ ^ 2 := by
    have hl' : Real.exp (-B₁ * s) ≤ ‖η‖ := by simpa only [s, mul_assoc] using hlower
    have h := pow_le_pow_left₀ (Real.exp_nonneg _) hl' 2
    rw [← Real.exp_nat_mul] at h
    convert h using 1
    congr 1
    ring
  have hstrict : 2 * Real.exp (-(2 * B₁ + δ) * s) < Real.exp (-(2 * B₁) * s) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    apply Real.exp_lt_exp.mpr
    have hm' : Real.log 2 < δ * s := by simpa only [s, mul_assoc] using hmargin
    nlinarith
  exact (not_lt_of_ge (hl.trans hu)) hstrict

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeAlphabet.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

def primeAlphabetEmbedding {P Q : Finset ℕ} (h : Q ⊆ P) : Q ↪ P :=
  ⟨fun q => ⟨q.val, h q.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun p : P => p.val) he)⟩

theorem primeAlphabetEmbedding_range {P Q : Finset ℕ} (h : Q ⊆ P) (p : P) :
    p ∈ Set.range (primeAlphabetEmbedding h) ↔ (p : ℕ) ∈ Q := by
  constructor
  · rintro ⟨q, rfl⟩
    exact q.property
  · intro hp
    exact ⟨⟨p.val, hp⟩, Subtype.ext rfl⟩

theorem primeSubsetPrior_alphabet {P Q S : Finset ℕ} (h : Q ⊆ P) (q : Q) :
    primeSubsetPrior P S (primeAlphabetEmbedding h q) = primeSubsetPrior Q S q := rfl

theorem primeSubsetPrior_alphabet_support {P Q S : Finset ℕ} (h : Q ⊆ P)
    (hS : S ⊆ Q) (p : P) (hp : primeSubsetPrior P S p ≠ 0) :
    p ∈ Set.range (primeAlphabetEmbedding h) :=
  (primeAlphabetEmbedding_range h p).mpr (hS (primeSubsetPrior_support P S p hp))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SmoothGiantActiveSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem smoothGiantPrior_active_bounds (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (φ : ℝ → ℝ) (G : ℝ) (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (p : P) (hp : smoothGiantPrior P φ G p ≠ 0) :
    Real.exp (G - 1) < (p : ℝ) ∧ (p : ℝ) < Real.exp (G + 1) := by
  have hφ : φ (Real.log (p : ℕ) - G) ≠ 0 := by
    intro h
    apply hp
    simp only [smoothGiantPrior, h, mul_zero, zero_div]
  have habs : |Real.log (p : ℕ) - G| < 1 := lt_of_not_ge (fun h => hφ (hout _ h))
  have hpos : (0 : ℝ) < (p : ℕ) := by exact_mod_cast (hP _ p.property).pos
  constructor
  · apply (Real.exp_lt_exp.mpr (show G - 1 < Real.log (p : ℕ) by linarith [(abs_lt.mp habs).1])).trans_eq
    exact Real.exp_log hpos
  · rw [← Real.exp_log hpos]
    exact Real.exp_lt_exp.mpr (by linarith [(abs_lt.mp habs).2])

theorem smoothGiantPrior_active_separation (P Q : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (φ : ℝ → ℝ) (G : ℝ) (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (N : ℕ) (hN : (N : ℝ) ≤ Real.exp (G - 1))
    (hQ : ∀ q : Q, (q : ℝ) ≤ Real.exp (G - 1)) :
    (∀ p : P, smoothGiantPrior P φ G p ≠ 0 → N < (p : ℕ)) ∧
      (∀ p : P, smoothGiantPrior P φ G p ≠ 0 → ∀ q : Q, (p : ℕ) ≠ (q : ℕ)) := by
  constructor
  · intro p hp
    exact_mod_cast hN.trans_lt (smoothGiantPrior_active_bounds P hP φ G hout p hp).1
  · intro p hp q heq
    have hb := (hQ q).trans_lt (smoothGiantPrior_active_bounds P hP φ G hout p hp).1
    exact (ne_of_lt hb) (by exact_mod_cast heq.symm)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SmoothGiantLiveSupport.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def smoothGiantLivePrimes (P : Finset ℕ) (φ : ℝ → ℝ) (G : ℝ) : Finset ℕ :=
  P.filter (fun p => φ (Real.log p - G) ≠ 0)

theorem smoothGiantLivePrimes_subset (P : Finset ℕ) (φ : ℝ → ℝ) (G : ℝ) :
    smoothGiantLivePrimes P φ G ⊆ P := Finset.filter_subset _ _

theorem smoothGiantMass_live (P : Finset ℕ) (φ : ℝ → ℝ) (G : ℝ) :
    smoothGiantMass (smoothGiantLivePrimes P φ G) φ G = smoothGiantMass P φ G := by
  unfold smoothGiantMass smoothGiantLivePrimes
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : φ (Real.log p - G) = 0 <;> simp only [h, ne_eq, not_true_eq_false,
    ite_false, zero_div, not_false_eq_true, ite_true]

theorem smoothGiantPrior_live_nonzero (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (φ : ℝ → ℝ) (G : ℝ) (p : smoothGiantLivePrimes P φ G) :
    smoothGiantPrior (smoothGiantLivePrimes P φ G) φ G p ≠ 0 := by
  apply div_ne_zero
  · exact mul_ne_zero (Real.exp_ne_zero _) (Finset.mem_filter.mp p.property).2
  · exact_mod_cast (hP _ (smoothGiantLivePrimes_subset P φ G p.property)).ne_zero

theorem smoothGiantLivePrimes_bounds (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (φ : ℝ → ℝ) (G : ℝ) (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (p : smoothGiantLivePrimes P φ G) :
    Real.exp (G - 1) < (p : ℝ) ∧ (p : ℝ) < Real.exp (G + 1) :=
  smoothGiantPrior_active_bounds _ (fun q hq => hP q (smoothGiantLivePrimes_subset P φ G hq))
    φ G hout p (smoothGiantPrior_live_nonzero P hP φ G p)

theorem smoothGiantPrior_sum_live (P : Finset ℕ) (φ : ℝ → ℝ) (G : ℝ) (f : ℕ → ℂ) :
    (∑ p : P, (smoothGiantPrior P φ G p : ℂ) * f p) =
      ∑ p : smoothGiantLivePrimes P φ G,
        (smoothGiantPrior (smoothGiantLivePrimes P φ G) φ G p : ℂ) * f p := by
  have hh (Q : Finset ℕ) :
      (∑ p : Q, (smoothGiantPrior Q φ G p : ℂ) * f p) =
        ∑ p ∈ Q, ((Real.exp (smoothGiantLogNormalizer Q φ G) * φ (Real.log p - G) /
          (p : ℝ) : ℝ) : ℂ) * f p := by
    exact Finset.sum_coe_sort Q (fun p : ℕ =>
      ((Real.exp (smoothGiantLogNormalizer Q φ G) * φ (Real.log p - G) /
        (p : ℝ) : ℝ) : ℂ) * f p)
  rw [hh P, hh (smoothGiantLivePrimes P φ G)]
  simp only [smoothGiantLogNormalizer, smoothGiantMass_live]
  symm
  unfold smoothGiantLivePrimes
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : φ (Real.log p - G) = 0 <;> simp [h]

theorem smoothGiantPrior_double_sum_live (P : Finset ℕ) (φ : ℝ → ℝ) (G : ℝ)
    (f : ℕ → ℕ → ℂ) :
    (∑ x : P, (smoothGiantPrior P φ G x : ℂ) *
      ∑ y : P, (smoothGiantPrior P φ G y : ℂ) * f x y) =
    ∑ x : smoothGiantLivePrimes P φ G,
      (smoothGiantPrior (smoothGiantLivePrimes P φ G) φ G x : ℂ) *
      ∑ y : smoothGiantLivePrimes P φ G,
        (smoothGiantPrior (smoothGiantLivePrimes P φ G) φ G y : ℂ) * f x y := by
  rw [smoothGiantPrior_sum_live P φ G
    (fun x => ∑ y : P, (smoothGiantPrior P φ G y : ℂ) * f x y)]
  apply Finset.sum_congr rfl
  intro x _
  rw [smoothGiantPrior_sum_live P φ G (f x)]

end Ostmann

end OAI

end
