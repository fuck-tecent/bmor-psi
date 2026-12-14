import Conjectures.Goldbach.KcOmegaNestedSieveBound.FiniteFactors

namespace KcNestedSieve

open Finset
open scoped BigOperators Classical

noncomputable section

def countingRows (r K : ℕ) (b : ℤ) (Y : ℝ) (W Wp : ℕ → Finset ℕ) : Finset ℕ :=
  (range (⌊Y⌋₊ + 1)).filter
    (fun d => valid b d ∧ ArithmeticFunction.cardFactors d = r ∧ ¬ hit K W Wp d)

def countingFiber (b σ : ℤ) (d : ℕ) (Y : ℝ) : Finset ℕ :=
  (range (⌊Y⌋₊ + 1)).filter (fun q : ℕ =>
    q.Prime ∧ (∀ p ∈ d.primeFactors, p ≤ q) ∧ (d : ℝ) * (q : ℝ) ≤ Y ∧
      (b + σ * (d : ℤ) * (q : ℤ)).toNat.Prime)

lemma countingFiber_le_pairCount (b σ : ℤ) {d : ℕ} (hd : 0 < d) (Y : ℝ) :
    ((countingFiber b σ d Y).card : ℝ) ≤ pairCount b σ d (Y / (d : ℝ)) := by
  unfold pairCount
  exact_mod_cast Finset.card_le_card (by
    intro q hq
    obtain ⟨_, hpr, _, hcut, hp⟩ := mem_filter.mp hq
    have hqd : (q : ℝ) ≤ Y / (d : ℝ) :=
      (le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr (by simpa only [mul_comm] using hcut)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hqd)), hpr, hp⟩)

lemma countingFiber_power_bound {b σ : ℤ} {d r : ℕ} {Y : ℝ} (hd : 0 < d)
    (hr : ArithmeticFunction.cardFactors d = r) (hne : (countingFiber b σ d Y).Nonempty) :
    Y ≤ (Y / (d : ℝ)) ^ (r + 1) := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨_, hpr, hfac, hcut, _⟩ := mem_filter.mp hq
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hqR : (q : ℝ) ≤ Y / (d : ℝ) :=
    (le_div_iff₀ hdR).mpr (by simpa only [mul_comm] using hcut)
  have hX : 0 ≤ Y / (d : ℝ) := (Nat.cast_nonneg q).trans hqR
  have hdX := le_pow_cardFactors hd (fun p hp => (Nat.cast_le.mpr (hfac p hp)).trans hqR)
  rw [hr] at hdX
  calc
    Y = (d : ℝ) * (Y / (d : ℝ)) := by field_simp
    _ ≤ (Y / (d : ℝ)) ^ r * (Y / (d : ℝ)) := mul_le_mul_of_nonneg_right hdX hX
    _ = _ := (pow_succ _ _).symm

lemma invalid_countingFiber_bounded {b : ℤ} {d q r : ℕ} {Y : ℝ} (hb : b ≠ 0)
    (hd : 1 ≤ d) (hr : ArithmeticFunction.cardFactors d = r) (hv : ¬ valid b d)
    (hq : q ∈ countingFiber b 1 d Y) :
    d * q ≤ max (2 ^ (r + 1)) (2 * b.natAbs + 2) := by
  obtain ⟨_, hqpr, hfac, _, hprime⟩ := mem_filter.mp hq
  have hprime' : (b + (d : ℤ) * (q : ℤ)).toNat.Prime := by simpa only [one_mul] using hprime
  by_cases hcop : d.Coprime b.natAbs
  · have hnEven : ¬ Even (b * (d : ℤ)) := fun hEven => hv ⟨hd, hcop, hEven⟩
    by_cases hq2 : q = 2
    · subst q
      have hd2 := le_pow_cardFactors hd (R := 2) (fun p hp => by exact_mod_cast hfac p hp)
      rw [hr] at hd2
      have hcast : d ≤ 2 ^ r := by exact_mod_cast hd2
      have hprod : d * 2 ≤ 2 ^ (r + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right 2 hcast
      exact hprod.trans (le_max_left _ _)
    · exact (parity_exception hnEven hqpr hq2 hprime').trans
        ((by omega : b.natAbs + 2 ≤ 2 * b.natAbs + 2).trans (le_max_right _ _))
  · exact (non_coprime_exception hb hcop hprime').trans
      ((Nat.le_add_right ..).trans (le_max_right _ _))

lemma nestedCount_neg_le (b : ℤ) (r K : ℕ) (Y : ℝ) (W Wp : ℕ → Finset ℕ) :
    nestedCount r K b (-1) Y W Wp ≤ ((b.natAbs : ℝ) + 1) ^ 2 := by
  unfold nestedCount
  apply count_exception
  intro d _ q _ h
  have hcut := nonpos_shift_exception (b := b) (d := d) (q := q) (by
    simpa only [neg_one_mul, neg_mul, one_mul, sub_eq_add_neg] using h.2.2.2.2.2.2)
  have hq := h.2.1.one_le
  exact ⟨(Nat.le_mul_of_pos_right d hq).trans hcut, (Nat.le_mul_of_pos_left q h.1).trans hcut⟩

lemma nestedCount_pos_le (b : ℤ) (r K : ℕ) (Y : ℝ) (W Wp : ℕ → Finset ℕ) (hb : b ≠ 0) :
    nestedCount r K b 1 Y W Wp ≤
      (∑ d ∈ countingRows r K b Y W Wp, ((countingFiber b 1 d Y).card : ℝ)) +
        ((max (2 ^ (r + 1)) (2 * b.natAbs + 2) : ℕ) + 1 : ℝ) ^ 2 := by
  let D := range (⌊Y⌋₊ + 1)
  let Extra (d q : ℕ) := 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r ∧
    ¬ valid b d ∧ q ∈ countingFiber b 1 d Y
  have hsplit : nestedCount r K b 1 Y W Wp ≤
      (∑ d ∈ countingRows r K b Y W Wp, ((countingFiber b 1 d Y).card : ℝ)) +
        ∑ d ∈ D, ∑ q ∈ D, if Extra d q then (1 : ℝ) else 0 := by
    unfold nestedCount countingRows
    rw [sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have hcard : ((countingFiber b 1 d Y).card : ℝ) =
        ∑ q ∈ D, if q ∈ countingFiber b 1 d Y then (1 : ℝ) else 0 := by
      rw [← sum_filter]
      have heq : D.filter (fun q => q ∈ countingFiber b 1 d Y) =
          countingFiber b 1 d Y := by
        ext q
        exact ⟨fun h => (mem_filter.mp h).2,
          fun h => mem_filter.mpr ⟨(mem_filter.mp h).1, h⟩⟩
      rw [heq]
      simp
    rw [hcard]
    by_cases hdv : valid b d
    · by_cases hrow : ArithmeticFunction.cardFactors d = r ∧ ¬ hit K W Wp d
      · simp only [hdv, hrow, and_self, ite_true, Extra, not_true_eq_false,
          false_and, and_false, ite_false, sum_const_zero, add_zero]
        refine sum_le_sum fun q hq => ?_
        split_ifs with hf hmem
        · exact le_rfl
        · exact (hmem (mem_filter.mpr ⟨hq, hf.2.1, hf.2.2.1, hf.2.2.2.1,
              hf.2.2.2.2.2.2⟩)).elim
        · norm_num
        · exact le_rfl
      · have hz :
          (∑ q ∈ D, if 1 ≤ d ∧ Nat.Prime q ∧ (∀ p ∈ d.primeFactors, p ≤ q) ∧
            (d : ℝ) * (q : ℝ) ≤ Y ∧ ArithmeticFunction.cardFactors d = r ∧
            ¬ hit K W Wp d ∧ (b + (1 : ℤ) * (d : ℤ) * (q : ℤ)).toNat.Prime
            then (1 : ℝ) else 0) = 0 := by
          refine sum_eq_zero fun q _ => if_neg fun h => hrow ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
        rw [hz]
        positivity
    · simp only [hdv, false_and, ite_false, zero_add]
      refine sum_le_sum fun q hq => ?_
      split_ifs with hf hmem
      · exact le_rfl
      · exact (hmem ⟨hf.1, hf.2.2.2.2.1, hdv,
            mem_filter.mpr ⟨hq, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.2.2⟩⟩).elim
      · norm_num
      · exact le_rfl
  refine hsplit.trans (add_le_add le_rfl (count_exception (F := Extra) D _ ?_))
  intro d hd q hq h
  have hbound := invalid_countingFiber_bounded hb h.1 h.2.1 h.2.2.1 h.2.2.2
  have hqpos := (mem_filter.mp h.2.2.2).2.1.one_le
  exact ⟨(Nat.le_mul_of_pos_right d hqpos).trans hbound,
    (Nat.le_mul_of_pos_left q h.1).trans hbound⟩

end
end KcNestedSieve
