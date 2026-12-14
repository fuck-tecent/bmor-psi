import Mathlib
-- Adapted from Khintchine1924MetricDiophantineApproximation/TotientSum.lean, Apache-2.0.

open MeasureTheory Filter Topology

namespace Khinchin1924Aux

open Finset

private lemma totient_product_bound (s : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ p ∈ s, 0 ≤ a p ∧ a p ≤ 1) :
    1 - ∑ p ∈ s, a p ≤ ∏ p ∈ s, (1 - a p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [sum_insert hp, prod_insert hp]
    have hs := fun q (hq : q ∈ s) => ha q (mem_insert_of_mem hq)
    obtain ⟨hp0, hp1⟩ := ha p (mem_insert_self p s)
    have hsum := sum_nonneg fun q hq => (hs q hq).1
    nlinarith only [mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr hp1),
      mul_nonneg hp0 hsum]

private lemma totient_deficit_le {q N : ℕ} (hq : q ∈ Icc 1 N) :
    1 - (q.totient : ℝ) / q ≤
      ∑ d ∈ Icc 2 N, if d ∣ q then (1 : ℝ) / d else 0 := by
  obtain ⟨hq1, hqN⟩ := mem_Icc.mp hq
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq1
  have hprod : (q.totient : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa [Rat.cast_prod] using congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors q)
  have hbound := totient_product_bound q.primeFactors (fun p => (1 : ℝ) / p) (by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    exact ⟨by positivity, (div_le_one (by linarith)).mpr hp1⟩)
  rw [hprod, mul_div_cancel_left₀ _ hqpos.ne']
  rw [← sum_filter]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := q.primeFactors) ?_ ?_)
  · simp only [one_div] at hbound ⊢
    linarith
  · intro p hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
      (Nat.le_of_dvd hq1 hd).trans hqN⟩, hd⟩
  · intros
    positivity

private lemma reciprocal_square_sum_bound (N : ℕ) :
    ∑ d ∈ Icc 2 N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 3 / 4 := by
  by_cases hN : 2 ≤ N
  · suffices h : ∑ d ∈ Icc 2 N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 3 / 4 - 1 / N by
      linarith [show (0 : ℝ) ≤ 1 / N by positivity]
    induction N, hN using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [sum_Icc_succ_top (by omega)]
      push_cast
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hstep : 1 / ((k : ℝ) + 1) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
        field_simp
        nlinarith
      linarith
  · norm_num [Icc_eq_empty_of_lt (by omega : N < 2)]

private lemma totient_sum_lower (N : ℕ) :
    (N : ℝ) / 4 ≤ ∑ q ∈ Icc 1 N, (q.totient : ℝ) / q := by
  have hcount (d : ℕ) :
      (∑ q ∈ Icc 1 N, if d ∣ q then (1 : ℝ) / d else 0) ≤ N * (1 / (d : ℝ) ^ 2) := by
    have hI : Icc 1 N = Ioc 0 N := Finset.Icc_succ_left_eq_Ioc 0 N
    rw [← sum_filter, hI, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
    calc
      _ ≤ ((N : ℝ) / d) * (1 / d) := mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
      _ = _ := by simp only [div_eq_mul_inv, ← inv_pow]; ring
  have hdef := calc
    (∑ q ∈ Icc 1 N, (1 - (q.totient : ℝ) / q)) ≤
        ∑ q ∈ Icc 1 N, ∑ d ∈ Icc 2 N, if d ∣ q then (1 : ℝ) / d else 0 :=
      sum_le_sum fun _ hq => totient_deficit_le hq
    _ = ∑ d ∈ Icc 2 N, ∑ q ∈ Icc 1 N, if d ∣ q then (1 : ℝ) / d else 0 := sum_comm
    _ ≤ ∑ d ∈ Icc 2 N, (N : ℝ) * (1 / (d : ℝ) ^ 2) := sum_le_sum fun d _ => hcount d
    _ ≤ (N : ℝ) * (3 / 4) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (reciprocal_square_sum_bound N) (Nat.cast_nonneg N)
  simp [sum_sub_distrib, Nat.card_Icc] at hdef
  linarith

private lemma antitone_weighted_nonneg (g ψ : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ ∑ q ∈ Icc 1 n, g q) (hψ0 : ∀ n, 0 ≤ ψ n) (hψ : Antitone ψ) (N : ℕ) :
    0 ≤ ∑ q ∈ Icc 1 N, ψ q * g q := by
  suffices h : ψ N * (∑ q ∈ Icc 1 N, g q) ≤ ∑ q ∈ Icc 1 N, ψ q * g q from
    (mul_nonneg (hψ0 N) (hg N)).trans h
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right (hψ (Nat.le_succ n)) (hg n)).trans ih) le_rfl

theorem antitone_totient_sum : ∃ c : ℝ, 0 < c ∧ ∀ ψ : ℕ → ℝ, (∀ q : ℕ, 0 ≤ ψ q) → Antitone ψ →
    ∀ N : ℕ, c * ∑ q ∈ Finset.Icc 1 N, ψ q ≤
      ∑ q ∈ Finset.Icc 1 N, ψ q * (Nat.totient q : ℝ) / (q : ℝ) := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro ψ hψ0 hanti N
  let g (q : ℕ) := (q.totient : ℝ) / q - 1 / 4
  have hg (n : ℕ) : 0 ≤ ∑ q ∈ Icc 1 n, g q := by
    simp [g, sum_sub_distrib, Nat.card_Icc, nsmul_eq_mul]
    linarith [totient_sum_lower n]
  have hw := antitone_weighted_nonneg g ψ hg hψ0 hanti N
  simp only [g, mul_sub, ← mul_div_assoc, mul_one, sum_sub_distrib, ← sum_div] at hw
  linarith

end Khinchin1924Aux
