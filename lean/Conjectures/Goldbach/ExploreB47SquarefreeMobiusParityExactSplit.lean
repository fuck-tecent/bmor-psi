import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExploreB47SquarefreeMobiusParityExactSplit : (letI := Classical.propDecidable;
∀ (S : Finset ℕ) (delta : ℝ),
  (∀ n ∈ S, Squarefree n ∧ 0 < n) → 0 ≤ delta →
  let S_even : Finset ℕ := S.filter (fun n => Even n.primeFactors.card);
  let S_odd : Finset ℕ := S.filter (fun n => ¬ Even n.primeFactors.card);
  let M_sum : ℝ := Finset.sum S (fun n => (ArithmeticFunction.moebius n : ℝ));
  (S_even.card + S_odd.card = S.card) ∧
  (M_sum = (S_even.card : ℝ) - (S_odd.card : ℝ)) ∧
  (|M_sum| ≤ delta * (S.card : ℝ) →
    ((1 - delta) / 2) * (S.card : ℝ) ≤ (S_even.card : ℝ) ∧
    ((1 - delta) / 2) * (S.card : ℝ) ≤ (S_odd.card : ℝ) ∧
    (S_even.card : ℝ) ≤ ((1 + delta) / 2) * (S.card : ℝ) ∧
    (S_odd.card : ℝ) ≤ ((1 + delta) / 2) * (S.card : ℝ))) := by
  letI := Classical.propDecidable
  intro S delta hS _
  let E := S.filter (fun n => Even n.primeFactors.card)
  let O := S.filter (fun n => ¬ Even n.primeFactors.card)
  let M : ℝ := ∑ n ∈ S, (ArithmeticFunction.moebius n : ℝ)
  change (E.card + O.card = S.card) ∧
    (M = (E.card : ℝ) - (O.card : ℝ)) ∧
    (|M| ≤ delta * (S.card : ℝ) →
      ((1 - delta) / 2) * (S.card : ℝ) ≤ (E.card : ℝ) ∧
      ((1 - delta) / 2) * (S.card : ℝ) ≤ (O.card : ℝ) ∧
      (E.card : ℝ) ≤ ((1 + delta) / 2) * (S.card : ℝ) ∧
      (O.card : ℝ) ≤ ((1 + delta) / 2) * (S.card : ℝ))
  have hc : E.card + O.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) _
  have point (n : ℕ) (hn : n ∈ S) :
      ArithmeticFunction.moebius n = if Even n.primeFactors.card then 1 else -1 := by
    have hs := (hS n hn).1
    have h0 := (hS n hn).2.ne'
    have hω := (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree h0).2 hs
    rw [ArithmeticFunction.moebius_apply_of_squarefree hs, ← hω,
      ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, neg_one_pow_eq_ite]
    by_cases he : Even n.primeFactors.card <;> simp [he]
  have hE : (∑ n ∈ E, (ArithmeticFunction.moebius n : ℝ)) = (E.card : ℝ) := by
    trans ∑ _n ∈ E, (1 : ℝ)
    · apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨hnS, hnE⟩ := Finset.mem_filter.mp hn
      simp [point n hnS, hnE]
    · simp
  have hO : (∑ n ∈ O, (ArithmeticFunction.moebius n : ℝ)) = -(O.card : ℝ) := by
    trans ∑ _n ∈ O, (-1 : ℝ)
    · apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨hnS, hnO⟩ := Finset.mem_filter.mp hn
      simp [point n hnS, hnO]
    · simp
  have hm : M = (E.card : ℝ) - (O.card : ℝ) := by
    change (∑ n ∈ S, (ArithmeticFunction.moebius n : ℝ)) = _
    rw [← Finset.sum_filter_add_sum_filter_not S (fun n => Even n.primeFactors.card)]
    change (∑ n ∈ E, (ArithmeticFunction.moebius n : ℝ)) +
      (∑ n ∈ O, (ArithmeticFunction.moebius n : ℝ)) = _
    rw [hE, hO, sub_eq_add_neg]
  refine ⟨hc, hm, ?_⟩
  intro hh
  have hcr : (E.card : ℝ) + (O.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hc
  rw [hm, abs_le] at hh
  exact ⟨by nlinarith only [hcr, hh.1], by nlinarith only [hcr, hh.2],
    by nlinarith only [hcr, hh.2], by nlinarith only [hcr, hh.1]⟩
