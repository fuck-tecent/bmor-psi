import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ReciprocalPolynomialFactor
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkIntegrands
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.List.FinRange
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkSymmetrization
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PairPopulationFibers
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HermitianEigenvector
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ClearedPolynomialRanges.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def clearedIntervalPolynomials (P : Polynomial ℝ) (d lo hi : ℝ) :
    Fin 2 → Polynomial ℝ :=
  ![Polynomial.C d * (P - Polynomial.C (lo * d)),
    Polynomial.C d * (Polynomial.C (hi * d) - P)]

def clearedIntervalKeep (code : Fin 2 → Bool) : Bool := code 0 && code 1

theorem cleared_interval_test (N d lo hi : ℝ) (hd : d ≠ 0) :
    (0 ≤ d * (N - lo * d) ∧ 0 ≤ d * (hi * d - N)) ↔ N / d ∈ Set.Icc lo hi := by
  have hsq : 0 < d ^ 2 := sq_pos_of_ne_zero hd
  have hl : d * (N - lo * d) = d ^ 2 * (N / d - lo) := by field_simp
  have hu : d * (hi * d - N) = d ^ 2 * (hi - N / d) := by field_simp
  rw [hl, hu, mul_nonneg_iff_of_pos_left hsq, mul_nonneg_iff_of_pos_left hsq]
  exact ⟨fun h => ⟨sub_nonneg.mp h.1, sub_nonneg.mp h.2⟩,
    fun h => ⟨sub_nonneg.mpr h.1, sub_nonneg.mpr h.2⟩⟩

theorem clearedIntervalKeep_iff (P : Polynomial ℝ) (d lo hi x : ℝ) (hd : d ≠ 0) :
    clearedIntervalKeep (polynomialSupportCode (clearedIntervalPolynomials P d lo hi) x) = true ↔
      P.eval x / d ∈ Set.Icc lo hi := by
  simp only [clearedIntervalKeep, Bool.and_eq_true, polynomialSupportCode,
    decide_eq_true_eq, clearedIntervalPolynomials, Matrix.cons_val_zero,
    Matrix.cons_val_one, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C]
  exact cleared_interval_test (P.eval x) d lo hi hd

theorem clearedIntervalPolynomials_degree (P : Polynomial ℝ) (d lo hi : ℝ) :
    (∑ j, (clearedIntervalPolynomials P d lo hi j).natDegree) ≤ 2 * P.natDegree := by
  have hleft : (Polynomial.C d * (P - Polynomial.C (lo * d))).natDegree ≤ P.natDegree :=
    Polynomial.natDegree_mul_le.trans (by
      simpa only [Polynomial.natDegree_C, zero_add, max_eq_left (Nat.zero_le _)] using
        Polynomial.natDegree_sub_le P (Polynomial.C (lo * d)))
  have hright : (Polynomial.C d * (Polynomial.C (hi * d) - P)).natDegree ≤ P.natDegree :=
    Polynomial.natDegree_mul_le.trans (by
      simpa only [Polynomial.natDegree_C, zero_add, max_eq_right (Nat.zero_le _)] using
        Polynomial.natDegree_sub_le (Polynomial.C (hi * d)) P)
  simp only [Fin.sum_univ_two, clearedIntervalPolynomials, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega


theorem specialized_cleared_interval_test {σ : Type*} (P : MvPolynomial σ ℤ)
    (a : σ → ℝ) (i : σ) (d lo hi x : ℝ) (hd : d ≠ 0) :
    clearedIntervalKeep (polynomialSupportCode
      (clearedIntervalPolynomials (specializeHistoryVariable a i P) d lo hi) x) = true ↔
    MvPolynomial.eval₂ (Int.castRingHom ℝ) (Function.update a i x) P / d ∈ Set.Icc lo hi := by
  rw [clearedIntervalKeep_iff _ d lo hi x hd, specializeHistoryVariable_eval]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ReconstructedHistoryTests.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical


theorem ClearedHistoryValue.real_value_of_integer {σ : Type*} (F : ClearedHistoryValue σ)
    (x : σ → ℤ) (y : ℤ) (hy : F.eval (fun i => (x i : ℚ)) = y) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => (x i : ℝ)) F.numerator /
      (F.denominator : ℝ) = y := by
  have he : (MvPolynomial.eval₂Hom (RingHom.id ℤ) x F.numerator : ℝ) =
      MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => (x i : ℝ)) F.numerator := by
    simpa [Int.castRingHom] using
      (MvPolynomial.map_eval₂Hom (RingHom.id ℤ) x (Int.castRingHom ℝ) F.numerator)
  have hint := F.integer_value_cleared x y hy
  have hr := congrArg (fun z : ℤ => (z : ℝ)) hint
  rw [he, Int.cast_mul] at hr
  rw [hr]
  have hd : (F.denominator : ℝ) ≠ 0 := Int.cast_ne_zero.mpr F.denominator_ne_zero
  exact mul_div_cancel_left₀ (y : ℝ) hd

theorem reconstructed_integer_coprimality {σ : Type*} (steps : List (HistoryPivotStep σ))
    (x : σ → ℤ) (hx : ValidIntegerReconstruction steps x) (i : σ)
    (p : ℕ) (hp : p.Prime)
    (hden : ¬p ∣ (integerReconstructionFormulas steps i).cleared.denominator.natAbs) :
    p.Coprime (reconstructIntegers steps x i).natAbs ↔
      ¬p ∣ (MvPolynomial.eval₂Hom (RingHom.id ℤ) x
        (integerReconstructionFormulas steps i).cleared.numerator).natAbs := by
  exact (integerReconstructionFormulas steps i).cleared.prime_coprime_integer_value x p hp hden
    (reconstructIntegers steps x i) (integerReconstructionFormulas_value steps x hx i)

theorem reconstructed_integer_real {σ : Type*} (steps : List (HistoryPivotStep σ))
    (x : σ → ℤ) (hx : ValidIntegerReconstruction steps x) (i : σ) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun j => (x j : ℝ))
        (integerReconstructionFormulas steps i).cleared.numerator /
      ((integerReconstructionFormulas steps i).cleared.denominator : ℝ) =
      (reconstructIntegers steps x i : ℝ) :=
  (integerReconstructionFormulas steps i).cleared.real_value_of_integer x
    (reconstructIntegers steps x i) (integerReconstructionFormulas_value steps x hx i)


theorem reconstructed_integer_range {σ : Type*} (steps : List (HistoryPivotStep σ))
    (x : σ → ℤ) (i coord : σ) (lo hi : ℝ) (z : ℤ)
    (hx : ValidIntegerReconstruction steps (Function.update x coord z)) :
    clearedIntervalKeep (polynomialSupportCode
      (clearedIntervalPolynomials
        (specializeHistoryVariable (fun j => (x j : ℝ)) coord
          (integerReconstructionFormulas steps i).cleared.numerator)
        ((integerReconstructionFormulas steps i).cleared.denominator : ℝ) lo hi) z) = true ↔
      (reconstructIntegers steps (Function.update x coord z) i : ℝ) ∈ Set.Icc lo hi := by
  rw [specialized_cleared_interval_test _ _ coord _ lo hi z
    (Int.cast_ne_zero.mpr (integerReconstructionFormulas steps i).cleared.denominator_ne_zero)]
  have hupdate : Function.update (fun j => (x j : ℝ)) coord (z : ℝ) =
      (fun j => (Function.update x coord z j : ℝ)) := by
    funext j
    by_cases hj : j = coord
    · subst j; simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
  rw [hupdate, reconstructed_integer_real steps _ hx i]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ReconstructionIntegrality.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

def HistoryFormula.IntegralAt {σ : Type*} (F : HistoryFormula σ) (x : σ → ℤ) : Prop :=
  ∃ y : ℤ, F.value (fun i => (x i : ℚ)) = y

theorem HistoryFormula.integralAt_iff {σ : Type*} (F : HistoryFormula σ) (x : σ → ℤ) :
    F.IntegralAt x ↔ F.cleared.denominator ∣
      MvPolynomial.eval₂Hom (RingHom.id ℤ) x F.cleared.numerator := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, F.cleared.integer_value_cleared x y hy⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    apply (div_eq_iff (Int.cast_ne_zero.mpr F.cleared.denominator_ne_zero)).mpr
    have he : (MvPolynomial.eval₂Hom (RingHom.id ℤ) x F.cleared.numerator : ℚ) =
        MvPolynomial.eval₂ (Int.castRingHom ℚ) (fun i => (x i : ℚ)) F.cleared.numerator := by
      simpa [Int.castRingHom] using
        (MvPolynomial.map_eval₂Hom (RingHom.id ℤ) x (Int.castRingHom ℚ) F.cleared.numerator)
    rw [← he, hy, Int.cast_mul, mul_comm]

theorem HistoryPivotStep.valid_iff_integral {σ : Type*} (step : HistoryPivotStep σ) (x : σ → ℤ) :
    step.Valid x ↔ step.formula.IntegralAt x := by
  constructor
  · intro hx
    exact ⟨step.numerator x / step.s, step.formula_value_integer x hx⟩
  · rintro ⟨y, hy⟩
    rw [step.formula_value] at hy
    have he : (step.numerator x : ℚ) = (y : ℚ) * step.s :=
      (div_eq_iff (Int.cast_ne_zero.mpr step.s_ne_zero)).mp hy
    have hi : step.numerator x = step.s * y := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_mul, he, mul_comm]
    exact ⟨y, hi⟩

noncomputable def reconstructionTests {σ : Type*} :
    List (HistoryPivotStep σ) → (σ → HistoryFormula σ) → List (HistoryFormula σ)
  | [], _ => []
  | step :: rest, env =>
      (step.formula.bind env) ::
        reconstructionTests rest (Function.update env step.target (step.formula.bind env))


theorem reconstructionTests_iff {σ : Type*} (steps : List (HistoryPivotStep σ))
    (env : σ → HistoryFormula σ) (x₀ x : σ → ℤ)
    (henv : ∀ i, (env i).value (fun j => (x₀ j : ℚ)) = x i) :
    (∀ F ∈ reconstructionTests steps env, F.IntegralAt x₀) ↔ ValidIntegerReconstruction steps x := by
  induction steps generalizing env x with
  | nil => simp [reconstructionTests, ValidIntegerReconstruction]
  | cons step rest ih =>
    have hev : (step.formula.bind env).value (fun j => (x₀ j : ℚ)) =
        step.formula.value (fun j => (x j : ℚ)) := by
      rw [HistoryFormula.value_bind]
      congr 1
      funext i
      exact henv i
    have hhead : (step.formula.bind env).IntegralAt x₀ ↔ step.Valid x := by
      rw [step.valid_iff_integral]
      simp only [HistoryFormula.IntegralAt, hev]
    simp only [reconstructionTests, List.mem_cons, forall_eq_or_imp, ValidIntegerReconstruction]
    rw [hhead]
    constructor
    · rintro ⟨hs, hrest⟩
      refine ⟨hs, (ih _ _ ?_).mp hrest⟩
      intro i
      by_cases hi : i = step.target
      · subst i
        simp only [Function.update_self, HistoryPivotStep.applyInteger, hev, step.formula_value_integer x hs]
      · simp only [Function.update_of_ne hi, HistoryPivotStep.applyInteger, henv]
    · rintro ⟨hs, hrest⟩
      refine ⟨hs, (ih _ _ ?_).mpr hrest⟩
      intro i
      by_cases hi : i = step.target
      · subst i
        simp only [Function.update_self, HistoryPivotStep.applyInteger, hev, step.formula_value_integer x hs]
      · simp only [Function.update_of_ne hi, HistoryPivotStep.applyInteger, henv]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ReconstructionFrequencyPeriod.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

namespace HistoryFormula

variable {σ τ : Type*}

theorem frequencies_bind_dvd (F : HistoryFormula σ) (env : σ → HistoryFormula τ) (M : ℤ)
    (hF : ∀ d ∈ F.frequencies, d ∣ M)
    (henv : ∀ i d, d ∈ (env i).frequencies → d ∣ M) :
    ∀ d ∈ (F.bind env).frequencies, d ∣ M := by
  induction F with
  | prime i => exact henv i
  | external z => simp only [bind, frequencies, List.not_mem_nil, false_implies, implies_true]
  | product l r hl hr =>
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hl (fun a ha => hF a (List.mem_append_left _ ha)) d hd
    · exact hr (fun a ha => hF a (List.mem_append_right _ ha)) d hd
  | solve l r v w s hs hl hr =>
    intro d hd
    rcases List.mem_cons.mp hd with hds | hd
    · subst d; exact hF s (by simp [frequencies])
    · rcases List.mem_append.mp hd with hd | hd
      · exact hl (fun a ha => hF a (by simp only [frequencies, List.mem_cons, List.mem_append]; exact Or.inr (Or.inl ha))) d hd
      · exact hr (fun a ha => hF a (by simp only [frequencies, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr ha))) d hd

theorem frequencies_listProduct_dvd (fs : List (HistoryFormula σ)) (M : ℤ)
    (h : ∀ F ∈ fs, ∀ d ∈ F.frequencies, d ∣ M) :
    ∀ d ∈ (listProduct fs).frequencies, d ∣ M := by
  induction fs with
  | nil => simp only [listProduct, frequencies, List.not_mem_nil, false_implies, implies_true]
  | cons F fs ih =>
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact h F (by simp) d hd
    · exact ih (fun G hG => h G (by simp [hG])) d hd

theorem replay_frequencies_dvd (steps : List (σ × HistoryFormula σ))
    (env : σ → HistoryFormula σ) (M : ℤ)
    (hsteps : ∀ step ∈ steps, ∀ d ∈ step.2.frequencies, d ∣ M)
    (henv : ∀ i d, d ∈ (env i).frequencies → d ∣ M) (i : σ) :
    ∀ d ∈ (replayFormulas steps env i).frequencies, d ∣ M := by
  induction steps generalizing env with
  | nil => exact henv i
  | cons step rest ih =>
    apply ih _ (fun s hs => hsteps s (by simp [hs]))
    intro j d hd
    by_cases hj : j = step.1
    · subst j
      simp only [Function.update_self] at hd
      exact frequencies_bind_dvd step.2 env M (hsteps step (by simp)) henv d hd
    · simp only [Function.update_of_ne hj] at hd
      exact henv j d hd

end HistoryFormula

theorem HistoryPivotStep.formula_frequencies_dvd {σ : Type*}
    (step : HistoryPivotStep σ) (M : ℤ) (hs : step.s ∣ M) :
    ∀ d ∈ step.formula.frequencies, d ∣ M := by
  intro d hd
  have hprime (l : List σ) : ∀ a ∈ (HistoryFormula.listProduct (l.map .prime)).frequencies, a ∣ M := by
    apply HistoryFormula.frequencies_listProduct_dvd
    intro F hF
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hF
    simp only [HistoryFormula.frequencies, List.not_mem_nil, false_implies, implies_true]
  rcases List.mem_cons.mp hd with he | hd
  · subst d; exact hs
  · rcases List.mem_append.mp hd with hd | hd
    · exact hprime step.left d hd
    · exact hprime step.right d hd

theorem integerReconstructionFormulas_frequencies_dvd {σ : Type*}
    (steps : List (HistoryPivotStep σ)) (M : ℤ)
    (hsteps : ∀ step ∈ steps, step.s ∣ M) (i : σ) :
    ∀ d ∈ (integerReconstructionFormulas steps i).frequencies, d ∣ M := by
  apply HistoryFormula.replay_frequencies_dvd
  · intro step hstep
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hstep
    exact a.formula_frequencies_dvd M (hsteps a ha)
  · intro _ d hd
    simp only [HistoryFormula.frequencies, List.not_mem_nil] at hd

theorem integerReconstructionFormulas_period {σ : Type*}
    (steps : List (HistoryPivotStep σ)) (M s : ℤ) (C : ℕ) (hC : 1 ≤ C)
    (hsteps : ∀ step ∈ steps, step.s ∣ M)
    (hsize : ∀ step ∈ steps, step.left.length + step.right.length + 4 ≤ C)
    (hs : s ∣ M) (i : σ) :
    (integerReconstructionFormulas steps i).cleared.denominator * s ∣ M ^ (C ^ steps.length + 1) := by
  have hc : (integerReconstructionFormulas steps i).cost ≤ C ^ steps.length := by
    have hb := HistoryFormula.reconstructedFormulas_cost
      (steps.map fun step => (step.target, step.formula)) C hC
      (by
        intro step hstep
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hstep
        simpa only [a.formula_cost] using hsize a ha) i
    simpa only [integerReconstructionFormulas, List.length_map] using hb
  have hf := (integerReconstructionFormulas steps i).frequency_count_le_cost
  apply ((integerReconstructionFormulas steps i).denominator_test_period M s
    (integerReconstructionFormulas_frequencies_dvd steps M hsteps i) hs).trans
  exact pow_dvd_pow M (Nat.add_le_add_right (hf.trans hc) 1)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ReconstructionTestBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem reconstructionTests_cost {σ : Type*} (steps : List (HistoryPivotStep σ))
    (env : σ → HistoryFormula σ) (C B : ℕ) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (henv : ∀ i, (env i).cost ≤ B)
    (hsteps : ∀ step ∈ steps, step.formula.cost ≤ C) :
    ∀ F ∈ reconstructionTests steps env, F.cost ≤ C ^ steps.length * B := by
  induction steps generalizing env B with
  | nil => simp only [reconstructionTests, List.not_mem_nil, false_implies, implies_true]
  | cons step rest ih =>
    have hhead : (step.formula.bind env).cost ≤ C * B := by
      exact (HistoryFormula.cost_bind_le step.formula env B hB henv).trans
        (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left B (hsteps step (by simp)))
    have henv' : ∀ i, (Function.update env step.target (step.formula.bind env) i).cost ≤ C * B := by
      intro i
      by_cases hi : i = step.target
      · subst i; simpa only [Function.update_self] using hhead
      · simpa only [Function.update_of_ne hi] using
          (henv i).trans (by nlinarith)
    intro F hF
    rcases List.mem_cons.mp hF with rfl | hF
    · have hp : 1 ≤ C ^ rest.length := Nat.one_le_pow rest.length C (by omega)
      simp only [List.length_cons, pow_succ]
      nlinarith
    · have hh := ih _ (C * B) (by nlinarith) henv'
        (fun s hs => hsteps s (by simp [hs])) F hF
      simpa only [List.length_cons, pow_succ, Nat.mul_assoc] using hh

theorem reconstructionTests_frequencies_dvd {σ : Type*} (steps : List (HistoryPivotStep σ))
    (env : σ → HistoryFormula σ) (M : ℤ)
    (henv : ∀ i d, d ∈ (env i).frequencies → d ∣ M)
    (hsteps : ∀ step ∈ steps, step.s ∣ M) :
    ∀ F ∈ reconstructionTests steps env, ∀ d ∈ F.frequencies, d ∣ M := by
  induction steps generalizing env with
  | nil => simp only [reconstructionTests, List.not_mem_nil, false_implies, implies_true]
  | cons step rest ih =>
    have hhead := HistoryFormula.frequencies_bind_dvd step.formula env M
      (step.formula_frequencies_dvd M (hsteps step (by simp))) henv
    have henv' : ∀ i d, d ∈ (Function.update env step.target (step.formula.bind env) i).frequencies → d ∣ M := by
      intro i d hd
      by_cases hi : i = step.target
      · subst i; simp only [Function.update_self] at hd; exact hhead d hd
      · simp only [Function.update_of_ne hi] at hd; exact henv i d hd
    intro F hF
    rcases List.mem_cons.mp hF with rfl | hF
    · exact hhead
    · exact ih _ henv' (fun s hs => hsteps s (by simp [hs])) F hF

theorem reconstructionTests_prime_period {σ : Type*} (steps : List (HistoryPivotStep σ))
    (M s : ℤ) (C : ℕ) (hC : 1 ≤ C)
    (hsteps : ∀ step ∈ steps, step.s ∣ M)
    (hsize : ∀ step ∈ steps, step.left.length + step.right.length + 4 ≤ C)
    (hs : s ∣ M) (F : HistoryFormula σ)
    (hF : F ∈ reconstructionTests steps HistoryFormula.prime) :
    F.cleared.denominator * s ∣ M ^ (C ^ steps.length + 1) := by
  have hc : F.cost ≤ C ^ steps.length := by
    simpa only [Nat.mul_one] using reconstructionTests_cost steps .prime C 1 hC (by omega)
      (fun _ => le_rfl) (fun step hstep => by simpa only [step.formula_cost] using hsize step hstep) F hF
  have hf := reconstructionTests_frequencies_dvd steps .prime M
    (by intro i d hd; simp only [HistoryFormula.frequencies, List.not_mem_nil] at hd) hsteps F hF
  exact (F.denominator_test_period M s hf hs).trans
    (pow_dvd_pow M (Nat.add_le_add_right (F.frequency_count_le_cost.trans hc) 1))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/CommonHistoryPeriod.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def historyFrequencyBase (frequencies : List ℤ) : ℕ := (frequencies.map Int.natAbs).prod

def historyFrequencyPeriod (frequencies : List ℤ) (degree : ℕ) : ℕ :=
  historyFrequencyBase frequencies ^ degree

theorem historyFrequencyBase_pos (frequencies : List ℤ)
    (h : ∀ s ∈ frequencies, s ≠ 0) : 0 < historyFrequencyBase frequencies := by
  induction frequencies with
  | nil => simp [historyFrequencyBase]
  | cons s rest ih =>
    simp only [historyFrequencyBase, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (Int.natAbs_pos.mpr (h s (by simp)))
      (ih (fun t ht => h t (by simp [ht])))

theorem historyFrequencyPeriod_pos (frequencies : List ℤ) (degree : ℕ)
    (h : ∀ s ∈ frequencies, s ≠ 0) : 0 < historyFrequencyPeriod frequencies degree :=
  pow_pos (historyFrequencyBase_pos frequencies h) degree

theorem frequency_dvd_historyFrequencyBase (frequencies : List ℤ) (s : ℤ)
    (hs : s ∈ frequencies) : s ∣ (historyFrequencyBase frequencies : ℤ) := by
  apply Int.dvd_natCast.mpr
  exact List.dvd_prod (List.mem_map.mpr ⟨s, hs, rfl⟩)

theorem prime_coprime_historyFrequencyPeriod (frequencies : List ℤ) (degree p : ℕ)
    (hp : p.Prime) (hsmall : ∀ s ∈ frequencies, 0 < s.natAbs ∧ s.natAbs < p) :
    p.Coprime (historyFrequencyPeriod frequencies degree) := by
  apply Nat.Coprime.pow_right
  apply Nat.coprime_list_prod_right_iff.mpr
  intro n hn
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hn
  exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (hsmall s hs).1 (hsmall s hs).2)

theorem constructed_history_test_period {σ : Type*} (steps : List (HistoryPivotStep σ))
    (frequencies : List ℤ) (C : ℕ) (hC : 1 ≤ C)
    (hsteps : ∀ step ∈ steps, step.s ∈ frequencies)
    (hsize : ∀ step ∈ steps, step.left.length + step.right.length + 4 ≤ C)
    (s : ℤ) (hs : s ∈ frequencies) (F : HistoryFormula σ)
    (hF : F ∈ reconstructionTests steps HistoryFormula.prime) :
    F.cleared.denominator * s ∣
      (historyFrequencyPeriod frequencies (C ^ steps.length + 1) : ℤ) := by
  simpa only [historyFrequencyPeriod, Nat.cast_pow] using
    reconstructionTests_prime_period steps (historyFrequencyBase frequencies) s C hC
      (fun step hstep => frequency_dvd_historyFrequencyBase frequencies step.s (hsteps step hstep))
      hsize (frequency_dvd_historyFrequencyBase frequencies s hs) F hF

theorem constructed_history_test_period_of_dvd {σ : Type*} (steps : List (HistoryPivotStep σ))
    (frequencies : List ℤ) (C : ℕ) (hC : 1 ≤ C)
    (hsteps : ∀ step ∈ steps, step.s ∈ frequencies)
    (hsize : ∀ step ∈ steps, step.left.length + step.right.length + 4 ≤ C)
    (s : ℤ) (hs : s ∣ (historyFrequencyBase frequencies : ℤ)) (F : HistoryFormula σ)
    (hF : F ∈ reconstructionTests steps HistoryFormula.prime) :
    F.cleared.denominator * s ∣
      (historyFrequencyPeriod frequencies (C ^ steps.length + 1) : ℤ) := by
  simpa only [historyFrequencyPeriod, Nat.cast_pow] using
    reconstructionTests_prime_period steps (historyFrequencyBase frequencies) s C hC
      (fun step hstep => frequency_dvd_historyFrequencyBase frequencies step.s (hsteps step hstep))
      hsize hs F hF

theorem historyFrequencyPeriod_le (frequencies : List ℤ) (V degree : ℕ)
    (hV : ∀ s ∈ frequencies, s.natAbs ≤ V) :
    historyFrequencyPeriod frequencies degree ≤ V ^ (frequencies.length * degree) := by
  have hb : historyFrequencyBase frequencies ≤ V ^ frequencies.length := by
    induction frequencies with
    | nil => simp [historyFrequencyBase]
    | cons s rest ih =>
      simp only [historyFrequencyBase, List.map_cons, List.prod_cons, List.length_cons, pow_succ]
      exact (Nat.mul_le_mul (hV s (by simp))
        (ih (fun t ht => hV t (by simp [ht])))).trans_eq (Nat.mul_comm _ _)
  exact (Nat.pow_le_pow_left hb degree).trans_eq (pow_mul V frequencies.length degree).symm

theorem constructed_history_test_period_of_length {σ : Type*}
    (steps : List (HistoryPivotStep σ)) (frequencies : List ℤ) (C N : ℕ) (hC : 1 ≤ C)
    (hlen : steps.length ≤ N) (hsteps : ∀ step ∈ steps, step.s ∈ frequencies)
    (hsize : ∀ step ∈ steps, step.left.length + step.right.length + 4 ≤ C)
    (s : ℤ) (hs : s ∣ (historyFrequencyBase frequencies : ℤ)) (F : HistoryFormula σ)
    (hF : F ∈ reconstructionTests steps HistoryFormula.prime) :
    F.cleared.denominator * s ∣ (historyFrequencyPeriod frequencies (C ^ N + 1) : ℤ) := by
  have hd := constructed_history_test_period_of_dvd steps frequencies C hC hsteps hsize s hs F hF
  simp only [historyFrequencyPeriod, Nat.cast_pow] at hd ⊢
  exact hd.trans (pow_dvd_pow _ (Nat.add_le_add_right (pow_le_pow_right₀ hC hlen) 1))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/IndexedHistoryReconstruction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

noncomputable def reconstructionFormulaAt {σ : Type*} :
    (steps : List (HistoryPivotStep σ)) → (σ → HistoryFormula σ) →
      Fin steps.length → HistoryFormula σ
  | [], _, i => Fin.elim0 i
  | step :: rest, env, i => Fin.cases (step.formula.bind env)
      (reconstructionFormulaAt rest (Function.update env step.target (step.formula.bind env))) i

noncomputable def reconstructedPivotAt {σ : Type*} :
    (steps : List (HistoryPivotStep σ)) → (σ → ℤ) → Fin steps.length → ℤ
  | [], _, i => Fin.elim0 i
  | step :: rest, x, i => Fin.cases (step.numerator x / step.s)
      (reconstructedPivotAt rest (step.applyInteger x)) i

theorem reconstructionFormulaAt_mem {σ : Type*} (steps : List (HistoryPivotStep σ))
    (env : σ → HistoryFormula σ) (i : Fin steps.length) :
    reconstructionFormulaAt steps env i ∈ reconstructionTests steps env := by
  induction steps generalizing env with
  | nil => exact Fin.elim0 i
  | cons step rest ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [reconstructionFormulaAt, reconstructionTests]
    · simpa only [reconstructionFormulaAt, Fin.cases_succ, reconstructionTests,
        List.mem_cons] using Or.inr (ih _ j)

theorem mem_reconstructionTests_iff {σ : Type*} (steps : List (HistoryPivotStep σ))
    (env : σ → HistoryFormula σ) (F : HistoryFormula σ) :
    F ∈ reconstructionTests steps env ↔ ∃ i, reconstructionFormulaAt steps env i = F := by
  constructor
  · induction steps generalizing env with
    | nil => simp [reconstructionTests]
    | cons step rest ih =>
      intro hF
      rcases List.mem_cons.mp hF with rfl | hF
      · exact ⟨0, rfl⟩
      · obtain ⟨i, hi⟩ := ih _ hF
        exact ⟨i.succ, hi⟩
  · rintro ⟨i, rfl⟩
    exact reconstructionFormulaAt_mem steps env i

theorem reconstructionFormulaAt_value {σ : Type*} (steps : List (HistoryPivotStep σ))
    (env : σ → HistoryFormula σ) (x₀ x : σ → ℤ)
    (henv : ∀ i, (env i).value (fun j => (x₀ j : ℚ)) = x i)
    (hx : ValidIntegerReconstruction steps x) (i : Fin steps.length) :
    (reconstructionFormulaAt steps env i).value (fun j => (x₀ j : ℚ)) =
      (reconstructedPivotAt steps x i : ℚ) := by
  induction steps generalizing env x with
  | nil => exact Fin.elim0 i
  | cons step rest ih =>
    have hev : (step.formula.bind env).value (fun j => (x₀ j : ℚ)) =
        (step.numerator x / step.s : ℤ) := by
      rw [HistoryFormula.value_bind]
      have he : (fun j => (env j).value (fun k => (x₀ k : ℚ))) =
          (fun j => (x j : ℚ)) := funext henv
      rw [he, step.formula_value_integer x hx.1]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hev
    · apply ih _ (step.applyInteger x) _ hx.2 j
      intro j
      by_cases hj : j = step.target
      · subst j
        simp only [Function.update_self, HistoryPivotStep.applyInteger, hev]
      · simp only [Function.update_of_ne hj, HistoryPivotStep.applyInteger, henv]

theorem smallDivisionTest_of_integer_value {σ : Type*} (F : HistoryFormula σ)
    (x : σ → ℤ) (y : ℤ) (hy : F.value (fun i => (x i : ℚ)) = y) (s : ℕ) :
    smallDivisionTest (MvPolynomial.eval₂Hom (RingHom.id ℤ) x F.cleared.numerator)
      F.cleared.denominator s ↔ IsUnit (y : ZMod s) := by
  rw [F.cleared.integer_value_cleared x y hy]
  simp only [smallDivisionTest, dvd_mul_right, true_and,
    Int.mul_ediv_cancel_left y F.cleared.denominator_ne_zero]


theorem reconstruction_small_tests_iff {σ : Type*} (steps : List (HistoryPivotStep σ))
    (x : σ → ℤ) (s : Fin steps.length → ℕ) :
    (∀ i, smallDivisionTest
      (MvPolynomial.eval₂Hom (RingHom.id ℤ) x
        (reconstructionFormulaAt steps HistoryFormula.prime i).cleared.numerator)
      (reconstructionFormulaAt steps HistoryFormula.prime i).cleared.denominator (s i)) ↔
    ValidIntegerReconstruction steps x ∧
      ∀ i, IsUnit ((reconstructedPivotAt steps x i : ℤ) : ZMod (s i)) := by
  have henv (i : σ) : (HistoryFormula.prime i).value (fun j => (x j : ℚ)) = x i :=
    HistoryFormula.value_prime i _
  constructor
  · intro h
    have hx : ValidIntegerReconstruction steps x := by
      apply (reconstructionTests_iff steps .prime x x henv).mp
      intro F hF
      obtain ⟨i, rfl⟩ := (mem_reconstructionTests_iff steps .prime F).mp hF
      exact (HistoryFormula.integralAt_iff _ x).mpr (h i).1
    refine ⟨hx, fun i => ?_⟩
    exact (smallDivisionTest_of_integer_value _ x _
      (reconstructionFormulaAt_value steps .prime x x henv hx i) (s i)).mp (h i)
  · rintro ⟨hx, hu⟩ i
    exact (smallDivisionTest_of_integer_value _ x _
      (reconstructionFormulaAt_value steps .prime x x henv hx i) (s i)).mpr (hu i)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkPiIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

noncomputable def BulkIntegrand.headSlice {n : ℕ}
    (f : BulkIntegrand (Fin (n + 1))) (a : ℝ) : BulkIntegrand (Fin n) where
  toFun x := f (Fin.cons a x)
  measurable := f.measurable.comp (Measurable.of_eval (fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_const
    · exact measurable_pi_apply j))
  bounded := by
    obtain ⟨C, hC, hf⟩ := f.bounded
    exact ⟨C, hC, fun x => hf _⟩

theorem fin_cons_update {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (show Fin (n + 1) → ℝ from Fin.cons a
      (@Function.update (Fin n) (fun _ => ℝ) (Classical.decEq _) x i b)) =
      @Function.update (Fin (n + 1)) (fun _ => ℝ) (Classical.decEq _)
        (Fin.cons a x) i.succ b := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Function.update, Ne.symm (Fin.succ_ne_zero i)]
  · by_cases hj : j = i
    · subst j; simp [Function.update]
    · simp [Function.update, hj]

theorem BulkIntegrand.headSlice_average {n : ℕ} (f : BulkIntegrand (Fin (n + 1)))
    (μ : Measure ℝ) [IsFiniteMeasure μ] (i : Fin n) (a : ℝ) :
    (f.average μ i.succ).headSlice a = (f.headSlice a).average μ i := by
  apply BulkIntegrand.ext
  intro x
  dsimp only [headSlice, average]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun b => congrArg f (fin_cons_update a b x i).symm

theorem BulkIntegrand.headSlice_averages {n : ℕ} (f : BulkIntegrand (Fin (n + 1)))
    (μ : Fin (n + 1) → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (l : List (Fin n)) (a : ℝ) :
    (f.averages μ (l.map Fin.succ)).headSlice a =
      (f.headSlice a).averages (fun i => μ i.succ) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, averages, headSlice_average, ih]

theorem BulkIntegrand.integral_headSlice {n : ℕ} (f : BulkIntegrand (Fin (n + 1)))
    (μ : Fin (n + 1) → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] :
    (∫ x, f x ∂Measure.pi μ) =
      ∫ a, ∫ x, f.headSlice a x ∂Measure.pi (fun i => μ i.succ) ∂μ 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have he := (measurePreserving_piFinSuccAbove μ 0).symm
  have hi := (he.integrable_comp_emb e.symm.measurableEmbedding).mpr (f.integrable (Measure.pi μ))
  rw [← he.integral_comp' (fun x => f x)]
  change (∫ z, (f ∘ e.symm) z ∂(μ 0).prod (Measure.pi (fun j => μ (Fin.succAbove 0 j)))) = _
  rw [integral_prod (f ∘ e.symm) hi]
  congr 1
  funext a
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero, headSlice, Function.comp_apply, Equiv.coe_fn_mk, cast_eq]

theorem BulkIntegrand.averages_finRange {n : ℕ} (f : BulkIntegrand (Fin n))
    (μ : Fin n → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] (x : Fin n → ℝ) :
    f.averages μ (List.finRange n) x = ∫ y, f y ∂Measure.pi μ := by
  induction n with
  | zero =>
    have hf (y : Fin 0 → ℝ) : f y = f x := congrArg f (Subsingleton.elim _ _)
    simp only [List.finRange_zero, averages]
    simp_rw [hf]
    have hm : (Measure.pi μ).real Set.univ = 1 := by
      rw [Measure.real, Measure.pi_univ]
      simp
    simp only [integral_const, Complex.real_smul, hm, Complex.ofReal_one, one_mul]
  | succ n ih =>
    rw [f.integral_headSlice μ, List.finRange_succ]
    dsimp only [averages, average]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun a => ?_
    have hx : @Function.update (Fin (n + 1)) (fun _ => ℝ) (Classical.decEq _)
        x 0 a = Fin.cons a (fun i => x i.succ) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    dsimp only
    calc
      _ = (f.averages μ ((List.finRange n).map Fin.succ)) (Fin.cons a (fun i => x i.succ)) :=
        congrArg (fun z => (f.averages μ ((List.finRange n).map Fin.succ)) z) hx
      _ = _ := by
        change ((f.averages μ ((List.finRange n).map Fin.succ)).headSlice a) (fun i => x i.succ) = _
        rw [f.headSlice_averages]
        exact ih _ _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkCoordinateInsertion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical

noncomputable def bulkCoordinateInsert {σ J : Type*}
    (base : σ → ℝ) (e : J ↪ σ) (y : J → ℝ) (i : σ) : ℝ :=
  if h : ∃ j, e j = i then y h.choose else base i

theorem bulkCoordinateInsert_at {σ J : Type*}
    (base : σ → ℝ) (e : J ↪ σ) (y : J → ℝ) (j : J) :
    bulkCoordinateInsert base e y (e j) = y j := by
  have h : ∃ k, e k = e j := ⟨j, rfl⟩
  rw [bulkCoordinateInsert, dite_eq_left h]
  congr 1
  exact e.injective h.choose_spec

theorem bulkCoordinateInsert_update {σ J : Type*}
    (base : σ → ℝ) (e : J ↪ σ) (y : J → ℝ) (j : J) (a : ℝ) :
    bulkCoordinateInsert base e (Function.update y j a) =
      Function.update (bulkCoordinateInsert base e y) (e j) a := by
  funext i
  by_cases h : ∃ k, e k = i
  · obtain ⟨k, rfl⟩ := h
    rw [bulkCoordinateInsert_at]
    by_cases hkj : k = j
    · subst k
      simp
    · rw [Function.update_of_ne hkj, Function.update_of_ne (fun h => hkj (e.injective h)),
        bulkCoordinateInsert_at]
  · have hne : i ≠ e j := fun hi => h ⟨j, hi.symm⟩
    rw [Function.update_of_ne hne]
    simp only [bulkCoordinateInsert, dite_eq_right h]

noncomputable def BulkIntegrand.pullBulk {σ J : Type*} [Fintype σ] [Fintype J]
    (f : BulkIntegrand σ) (base : σ → ℝ) (e : J ↪ σ) : BulkIntegrand J where
  toFun y := f (bulkCoordinateInsert base e y)
  measurable := f.measurable.comp (Measurable.of_eval fun i => by
    by_cases h : ∃ j, e j = i
    · simpa only [bulkCoordinateInsert, dite_eq_left h] using (measurable_pi_apply h.choose :
        Measurable (fun y : J → ℝ => y h.choose))
    · simpa only [bulkCoordinateInsert, dite_eq_right h] using (measurable_const :
        Measurable (fun _ : J → ℝ => base i)))
  bounded := by
    obtain ⟨C, hC, hf⟩ := f.bounded
    exact ⟨C, hC, fun y => hf _⟩

theorem BulkIntegrand.pullBulk_average {σ J : Type*} [Fintype σ] [Fintype J]
    (f : BulkIntegrand σ) (base : σ → ℝ) (e : J ↪ σ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (j : J) :
    (f.average μ (e j)).pullBulk base e = (f.pullBulk base e).average μ j := by
  apply BulkIntegrand.ext
  intro y
  change (∫ a, f (Function.update (bulkCoordinateInsert base e y) (e j) a) ∂μ) =
    ∫ a, f (bulkCoordinateInsert base e (Function.update y j a)) ∂μ
  simp_rw [bulkCoordinateInsert_update]

theorem BulkIntegrand.pullBulk_averages {σ J : Type*} [Fintype σ] [Fintype J]
    (f : BulkIntegrand σ) (base : σ → ℝ) (e : J ↪ σ)
    (μ : σ → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] (l : List J) :
    (f.averages μ (l.map e)).pullBulk base e =
      (f.pullBulk base e).averages (fun j => μ (e j)) l := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [List.map_cons, averages, pullBulk_average, ih]

theorem BulkIntegrand.selected_bulk_integral {σ : Type*} [Fintype σ]
    {k : ℕ} (f : BulkIntegrand σ) (base : σ → ℝ) (e : Fin k ↪ σ)
    (μ : σ → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] (y : Fin k → ℝ) :
    f.averages μ ((List.finRange k).map e) (bulkCoordinateInsert base e y) =
      ∫ z, f (bulkCoordinateInsert base e z) ∂Measure.pi (fun j => μ (e j)) := by
  have h := congrArg (fun g : BulkIntegrand (Fin k) => g y)
    (f.pullBulk_averages base e μ (List.finRange k))
  rw [BulkIntegrand.averages_finRange] at h
  exact h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkCoordinateEnumeration.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical

theorem bulkCoordinateInsert_reindex {σ J K : Type*}
    (base : σ → ℝ) (e : J ↪ σ) (g : K ≃ J) (y : J → ℝ) :
    bulkCoordinateInsert base (g.toEmbedding.trans e) (y ∘ g) =
      bulkCoordinateInsert base e y := by
  funext i
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := hi
    obtain ⟨k, rfl⟩ := g.surjective j
    change bulkCoordinateInsert base (g.toEmbedding.trans e) (y ∘ g)
      ((g.toEmbedding.trans e) k) = _
    rw [bulkCoordinateInsert_at, bulkCoordinateInsert_at]
    rfl
  · have hk : ¬∃ k, (g.toEmbedding.trans e) k = i := by
      rintro ⟨k, hk⟩
      exact hi ⟨g k, hk⟩
    simp only [bulkCoordinateInsert, dite_eq_right hi, dite_eq_right hk]


theorem BulkIntegrand.selected_bulk_integral_enum {σ J : Type*} [Fintype σ] [Fintype J]
    {k : ℕ} (f : BulkIntegrand σ) (base : σ → ℝ) (e : J ↪ σ) (g : Fin k ≃ J)
    (μ : σ → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] (y : J → ℝ) :
    f.averages μ ((List.finRange k).map (fun j => e (g j))) (bulkCoordinateInsert base e y) =
      ∫ z, f (bulkCoordinateInsert base e z) ∂Measure.pi (fun j => μ (e j)) := by
  let eg := g.toEmbedding.trans e
  have h := f.selected_bulk_integral base eg μ (y ∘ g)
  rw [bulkCoordinateInsert_reindex] at h
  refine h.trans ?_
  have he := ((measurePreserving_piCongrLeft (fun j => μ (e j)) g).symm).integral_comp'
    (fun z => f (bulkCoordinateInsert base eg z))
  refine he.symm.trans ?_
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    change f (bulkCoordinateInsert base eg (z ∘ g)) = f (bulkCoordinateInsert base e z)
    exact congrArg f (bulkCoordinateInsert_reindex base e g z)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SymmetrizedPairBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def finiteFamilyAverage {J X : Type*} [Fintype J]
    (A : J → X → ℂ) (x : X) : ℂ :=
  (Fintype.card J : ℂ)⁻¹ * ∑ j, A j x

theorem finiteFamilyAverage_norm_sq {J X : Type*} [Fintype J]
    (A : J → X → ℂ) (x : X) :
    ‖finiteFamilyAverage A x‖ ^ 2 =
      ((Fintype.card J : ℝ)⁻¹) ^ 2 *
        (∑ i : J, ∑ j : J, A i x * star (A j x)).re := by
  have hs : (∑ i : J, ∑ j : J, A i x * star (A j x)) =
      (∑ i, A i x) * star (∑ j, A j x) := by
    rw [star_sum, Finset.sum_mul_sum]
  rw [hs, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  unfold finiteFamilyAverage
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]

theorem finiteFamilyAverage_energy_le {J X : Type*} [Fintype J] [Fintype X]
    (μ : X → ℝ) (A : J → X → ℂ) :
    (∑ x, μ x * ‖finiteFamilyAverage A x‖ ^ 2) ≤
      ((Fintype.card J : ℝ)⁻¹) ^ 2 *
        ∑ i : J, ∑ j : J, ‖∑ x, (μ x : ℂ) * (A i x * star (A j x))‖ := by
  simp_rw [finiteFamilyAverage_norm_sq A]
  have hs :
      (∑ x, μ x * (∑ i : J, ∑ j : J, A i x * star (A j x)).re) =
        ∑ i : J, ∑ j : J, (∑ x, (μ x : ℂ) * (A i x * star (A j x))).re := by
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  calc
    _ = ((Fintype.card J : ℝ)⁻¹) ^ 2 *
        ∑ x, μ x * (∑ i : J, ∑ j : J, A i x * star (A j x)).re := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := congrArg (fun z => ((Fintype.card J : ℝ)⁻¹) ^ 2 * z) hs
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Complex.re_le_norm _)
      (sq_nonneg _)

theorem sum_relative_function {J : Type*} [Group J] [Fintype J]
    (f : J → ℝ) (i : J) : (∑ j, f (i⁻¹ * j)) = ∑ j, f j :=
  (Equiv.mulLeft i⁻¹).bijective.sum_comp f


theorem finiteFamilyAverage_good_bad_bound {J X : Type*} [Group J] [Fintype J]
    [Fintype X] (μ : X → ℝ) (A : J → X → ℂ)
    (bad : J → Prop) (B E : ℝ) (hE : 0 ≤ E)
    (hpair : ∀ i j, ‖∑ x, (μ x : ℂ) * (A i x * star (A j x))‖ ≤
      if bad (i⁻¹ * j) then B else E) :
    (∑ x, μ x * ‖finiteFamilyAverage A x‖ ^ 2) ≤
      (Fintype.card {j : J // bad j} : ℝ) / Fintype.card J * B + E := by
  have hc : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc0 : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum : (∑ j : J, if bad j then B else E) ≤
      (Fintype.card {j : J // bad j} : ℝ) * B + (Fintype.card J : ℝ) * E := by
    calc
      _ ≤ ∑ j : J, ((if bad j then B else 0) + E) := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs <;> linarith
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          Finset.card_univ, Fintype.card_subtype]
  apply (finiteFamilyAverage_energy_le μ A).trans
  calc
    _ ≤ ((Fintype.card J : ℝ)⁻¹) ^ 2 *
        ∑ i : J, ∑ j : J, if bad (i⁻¹ * j) then B else E := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = ((Fintype.card J : ℝ)⁻¹) ^ 2 *
        ((Fintype.card J : ℝ) * ∑ j : J, if bad j then B else E) := by
      simp only [sum_relative_function (fun j => if bad j then B else E),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((Fintype.card J : ℝ)⁻¹) ^ 2 *
        ((Fintype.card J : ℝ) *
          ((Fintype.card {j : J // bad j} : ℝ) * B + (Fintype.card J : ℝ) * E)) := by
      gcongr
    _ = _ := by field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPrimeRowTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem moving_prime_row_transfer {A : Type*} [Fintype A]
    (P I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPI : P ⊆ I)
    (μ : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hμmass : ∑ a, μ a = 1)
    (w : ℕ → ℝ) (hw : ∀ p ∈ I, 0 ≤ w p) (Z : ℝ) (hZ : 0 ≤ Z)
    (hmass : ∑ p : P, Z * w p / (p : ℝ) = 1)
    (U : A → ℕ)
    (row : ∀ a, (p : P) → Fin ((p : ℕ) * U a) → ℂ)
    (B : ∀ a p, Fin (p * U a) → ℂ)
    (hrow : ∀ a p, (∑ t, ‖row a p t‖ ^ 2) ≤ (p : ℕ) * (U a : ℝ)) :
    ‖∑ a, (μ a : ℂ) * ∑ p : P, ((Z * w p / (p : ℝ) : ℝ) : ℂ) *
        ∑ t, row a p t * B a p t‖ ^ 2 ≤
      Z * ∑ a, μ a * (U a : ℝ) * ∑ p ∈ I, w p * ∑ t, ‖B a p t‖ ^ 2 := by
  let ν := fun ap : A × P => μ ap.1 * (Z * w ap.2 / (ap.2 : ℝ))
  have hν (ap) : 0 ≤ ν ap :=
    mul_nonneg (hμ ap.1) (div_nonneg (mul_nonneg hZ (hw _ (hPI ap.2.property)))
      (Nat.cast_nonneg _))
  have hνmass : ∑ ap, ν ap = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [ν, ← Finset.mul_sum, hmass, mul_one, hμmass]
  have hh := finite_transfer_row_bound ν hν hνmass
    (fun ap => row ap.1 ap.2) (fun ap => B ap.1 ap.2)
    (fun ap => (ap.2 : ℕ) * (U ap.1 : ℝ)) (fun ap => hrow ap.1 ap.2)
  have hleft : (∑ ap : A × P, (ν ap : ℂ) * ∑ t, row ap.1 ap.2 t * B ap.1 ap.2 t) =
      ∑ a, (μ a : ℂ) * ∑ p : P, ((Z * w p / (p : ℝ) : ℝ) : ℂ) *
        ∑ t, row a p t * B a p t := by
    rw [Fintype.sum_prod_type]
    simp only [ν, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]
  rw [hleft] at hh
  apply hh.trans
  have hcancel (a) (p : P) :
      (Z * w p / (p : ℝ)) * ((p : ℕ) * (U a : ℝ)) = Z * (U a : ℝ) * w p := by
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hP _ p.property).ne_zero
    field_simp
  rw [Fintype.sum_prod_type]
  calc
    (∑ a, ∑ p : P, ν (a, p) * ((p : ℕ) * (U a : ℝ) * ∑ t, ‖B a p t‖ ^ 2)) =
        Z * ∑ a, μ a * (U a : ℝ) * ∑ p ∈ P, w p * ∑ t, ‖B a p t‖ ^ 2 := by
      simp only [ν]
      simp_rw [show ∀ a (p : P), μ a * (Z * w p / (p : ℝ)) *
          ((p : ℕ) * (U a : ℝ) * ∑ t, ‖B a p t‖ ^ 2) =
          Z * (μ a * (U a : ℝ) * (w p * ∑ t, ‖B a p t‖ ^ 2)) from fun a p => by
            calc
              _ = μ a * ((Z * w p / (p : ℝ)) * ((p : ℕ) * (U a : ℝ))) *
                  (∑ t, ‖B a p t‖ ^ 2) := by ring
              _ = _ := by rw [hcancel]; ring]
      simp only [← Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      simpa only [finite_univ_canonical] using
        (Finset.sum_coe_sort P (fun p => w p * ∑ t, ‖B a p t‖ ^ 2))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hZ
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hμ a) (Nat.cast_nonneg _))
      apply Finset.sum_le_sum_of_subset_of_nonneg hPI
      intro p hp _
      exact mul_nonneg (hw p hp) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkCellMixtures.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

noncomputable def bulkCellMixture {C : Type*} [Fintype C]
    (Z : ℝ) (μ : C → Measure ℝ) : Measure ℝ := ENNReal.ofReal Z • ∑ c, μ c

instance finite_bulkCellMixture {C : Type*} [Fintype C]
    (Z : ℝ) (μ : C → Measure ℝ) [∀ c, IsFiniteMeasure (μ c)] :
    IsFiniteMeasure (bulkCellMixture Z μ) := by
  unfold bulkCellMixture
  exact (∑ c, μ c).smul_finite ENNReal.ofReal_ne_top

theorem BulkIntegrand.average_cellMixture {σ C : Type*} [Fintype σ] [Fintype C]
    (f : BulkIntegrand σ) (Z : ℝ) (hZ : 0 ≤ Z)
    (μ : C → Measure ℝ) [∀ c, IsFiniteMeasure (μ c)] (i : σ) (x : σ → ℝ) :
    f.average (bulkCellMixture Z μ) i x = (Z : ℂ) * ∑ c, f.average (μ c) i x := by
  change (∫ t, f (Function.update x i t) ∂bulkCellMixture Z μ) = _
  rw [bulkCellMixture, integral_smul_measure, ENNReal.toReal_ofReal hZ,
    integral_finsetSum_measure]
  · rfl
  · intro c _
    exact f.slice_integrable (μ c) i x


theorem BulkIntegrand.cellMixture_comparison {σ C : Type*} [Fintype σ] [Fintype C]
    (f : BulkIntegrand σ) (Z : ℝ) (hZ : 0 ≤ Z)
    (μ ν : C → Measure ℝ) [∀ c, IsFiniteMeasure (μ c)] [∀ c, IsFiniteMeasure (ν c)]
    (i : σ) (ε : C → ℝ)
    (hε : ∀ c x, ‖f.average (μ c) i x - f.average (ν c) i x‖ ≤ ε c) (x : σ → ℝ) :
    ‖f.average (bulkCellMixture Z μ) i x - f.average (bulkCellMixture Z ν) i x‖ ≤
      Z * ∑ c, ε c := by
  rw [f.average_cellMixture Z hZ, f.average_cellMixture Z hZ, ← mul_sub,
    ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_of_nonneg hZ]
  apply mul_le_mul_of_nonneg_left _ hZ
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => hε c x)


theorem BulkIntegrand.cellMixtures_joint_comparison {σ C : Type*} [Fintype σ] [Fintype C]
    (f : BulkIntegrand σ) (Z : σ → ℝ) (hZ : ∀ i, 0 ≤ Z i)
    (μ ν : σ → C → Measure ℝ)
    [∀ i c, IsFiniteMeasure (μ i c)] [∀ i c, IsFiniteMeasure (ν i c)]
    (order : List σ) (horder : order.Nodup)
    (hμ : ∀ i ∈ order, (bulkCellMixture (Z i) (μ i)).real Set.univ ≤ 2)
    (hν : ∀ i ∈ order, (bulkCellMixture (Z i) (ν i)).real Set.univ ≤ 2)
    (ε : σ → C → ℝ) (hε : ∀ i ∈ order, ∀ c, 0 ≤ ε i c)
    (herr : ∀ i ∈ order, ∀ c x,
      ‖f.average (μ i c) i x - f.average (ν i c) i x‖ ≤ ε i c) :
    ∀ x, ‖f.averages (fun i => bulkCellMixture (Z i) (μ i)) order x -
      f.averages (fun i => bulkCellMixture (Z i) (ν i)) order x‖ ≤
      2 ^ order.length * (order.map (fun i => Z i * ∑ c, ε i c)).sum := by
  apply f.averages_comparison _ _ order horder hμ hν
  · intro i hi
    exact mul_nonneg (hZ i) (Finset.sum_nonneg fun c _ => hε i hi c)
  · intro i hi x
    exact f.cellMixture_comparison (Z i) (hZ i) (μ i) (ν i) i (ε i) (herr i hi) x

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkProductMixtures.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators


theorem bulk_product_mixtures {J C : Type*} [Fintype J] [Fintype C]
    (Z : J → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (μ : J → C → Measure ℝ) [∀ j c, IsFiniteMeasure (μ j c)] :
    Measure.pi (fun j => bulkCellMixture (Z j) (μ j)) =
      ENNReal.ofReal (∏ j, Z j) • ∑ c : J → C, Measure.pi (fun j => μ j (c j)) := by
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.smul_apply, Measure.finsetSum_apply, Measure.pi_pi,
    bulkCellMixture, smul_eq_mul]
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => hZ j), Finset.prod_mul_distrib,
    Fintype.prod_sum]


theorem BulkIntegrand.integral_product_mixtures {J C : Type*} [Fintype J] [Fintype C]
    (f : BulkIntegrand J) (Z : J → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (μ : J → C → Measure ℝ) [∀ j c, IsFiniteMeasure (μ j c)] :
    (∫ x, f x ∂Measure.pi (fun j => bulkCellMixture (Z j) (μ j))) =
      ((∏ j, Z j : ℝ) : ℂ) * ∑ c : J → C, ∫ x, f x ∂Measure.pi (fun j => μ j (c j)) := by
  rw [bulk_product_mixtures Z hZ μ, integral_smul_measure,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ => hZ j), Complex.real_smul,
    integral_finsetSum_measure]
  intro c _
  exact f.integrable _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkAtomicProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

theorem bulk_pi_scaled_dirac {J : Type*} [Fintype J]
    (x : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    Measure.pi (fun j => ENNReal.ofReal (w j) • Measure.dirac (x j)) =
      ENNReal.ofReal (∏ j, w j) • Measure.dirac x := by
  let _ : ∀ j, IsFiniteMeasure (ENNReal.ofReal (w j) • Measure.dirac (x j)) :=
    fun j => (Measure.dirac (x j)).smul_finite ENNReal.ofReal_ne_top
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.smul_apply, Measure.dirac_apply' _ (MeasurableSet.univ_pi hs),
    Measure.dirac_apply' _ (hs _), smul_eq_mul]
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => hw j), Finset.prod_mul_distrib]
  by_cases h : ∀ j, x j ∈ s j
  · simp [h]
  · have hex : ∃ j, x j ∉ s j := not_forall.mp h
    obtain ⟨j, hj⟩ := hex
    have hz : (∏ i, (s i).indicator (fun _ => (1 : ENNReal)) (x i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)
    change (∏ i, ENNReal.ofReal (w i)) *
        (Set.univ.pi s).indicator (fun _ => (1 : ENNReal)) x =
      (∏ i, ENNReal.ofReal (w i)) * ∏ i, (s i).indicator (fun _ => (1 : ENNReal)) (x i)
    rw [hz, Set.indicator_of_notMem (by simpa only [Set.mem_univ_pi] using h)]

theorem BulkIntegrand.integral_atomic_product {J A : Type*} [Fintype J] [Fintype A]
    (f : BulkIntegrand J) (x : J → A → ℝ) (w : J → A → ℝ)
    (hw : ∀ j a, 0 ≤ w j a) :
    (∫ y, f y ∂Measure.pi (fun j => ∑ a, ENNReal.ofReal (w j a) • Measure.dirac (x j a))) =
      ∑ a : J → A, ((∏ j, w j (a j) : ℝ) : ℂ) * f (fun j => x j (a j)) := by
  let _ : ∀ j a, IsFiniteMeasure (ENNReal.ofReal (w j a) • Measure.dirac (x j a)) :=
    fun j a => (Measure.dirac (x j a)).smul_finite ENNReal.ofReal_ne_top
  have he := f.integral_product_mixtures (fun _ => 1) (fun _ => zero_le_one)
    (fun j a => ENNReal.ofReal (w j a) • Measure.dirac (x j a))
  simp only [bulkCellMixture, ENNReal.ofReal_one, one_smul, Finset.prod_const_one,
    Complex.ofReal_one, one_mul] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro a _
  rw [bulk_pi_scaled_dirac (fun j => x j (a j)) (fun j => w j (a j)) (fun j => hw j (a j)),
    integral_smul_measure, ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ => hw j (a j)),
    integral_dirac, Complex.real_smul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkBoxReassembly.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators


theorem bulk_box_sum_bound {J C : Type*} [Fintype J] [Fintype C]
    (Z : J → ℝ) (hZ : ∀ j, 0 ≤ Z j) (H : J → C → ℝ)
    (hH : ∀ j c, 0 ≤ H j c) (hmass : ∀ j, Z j * ∑ c, H j c ≤ 2)
    (B : ℝ) (hB : 0 ≤ B) (E : (J → C) → ℂ)
    (hE : ∀ c, ‖E c‖ ≤ B * ∏ j, H j (c j)) :
    ‖((∏ j, Z j : ℝ) : ℂ) * ∑ c, E c‖ ≤ B * 2 ^ Fintype.card J := by
  have hZp : 0 ≤ ∏ j, Z j := Finset.prod_nonneg fun j _ => hZ j
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hZp]
  calc
    _ ≤ (∏ j, Z j) * ∑ c : J → C, B * ∏ j, H j (c j) := by
      apply mul_le_mul_of_nonneg_left _ hZp
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => hE c)
    _ = B * ∏ j, (Z j * ∑ c, H j c) := by
      rw [← Finset.mul_sum, ← Fintype.prod_sum, Finset.prod_mul_distrib]
      ring
    _ ≤ B * 2 ^ Fintype.card J := by
      apply mul_le_mul_of_nonneg_left _ hB
      calc
        _ ≤ ∏ _j : J, (2 : ℝ) := Finset.prod_le_prod₀
          (fun j _ => mul_nonneg (hZ j) (Finset.sum_nonneg fun c _ => hH j c))
          (fun j _ => hmass j)
        _ = _ := by simp only [Finset.prod_const, Finset.card_univ]

theorem BulkIntegrand.integral_product_mixtures_bound {J C : Type*} [Fintype J] [Fintype C]
    (f : BulkIntegrand J) (Z : J → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (μ : J → C → Measure ℝ) [∀ j c, IsFiniteMeasure (μ j c)]
    (H : J → C → ℝ) (hH : ∀ j c, 0 ≤ H j c)
    (hmass : ∀ j, Z j * ∑ c, H j c ≤ 2)
    (B : ℝ) (hB : 0 ≤ B)
    (hbox : ∀ c : J → C,
      ‖∫ x, f x ∂Measure.pi (fun j => μ j (c j))‖ ≤ B * ∏ j, H j (c j)) :
    ‖∫ x, f x ∂Measure.pi (fun j => bulkCellMixture (Z j) (μ j))‖ ≤ B * 2 ^ Fintype.card J := by
  rw [f.integral_product_mixtures Z hZ μ]
  exact bulk_box_sum_bound Z hZ H hH hmass B hB _ hbox

end Ostmann

end OAI

end
