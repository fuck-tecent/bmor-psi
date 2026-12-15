import Conjectures.Erdos.P398.Rates
import Conjectures.Erdos.P398.Awards
import Conjectures.Erdos.P398.Quotient
import Conjectures.Erdos.P398.Weight
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.IntervalCases

-- Alex Berish, Azerite Labs
-- SPDX-License-Identifier: Apache-2.0

/-! Prime-by-prime accounting for the two signed rational points. -/

namespace Brocard.FiberCalc

open Finset Real Brocard.Kernel
noncomputable section

def total (n U V : ℕ) : ℝ :=
  ∑ p ∈ (range (n + 1)).filter Nat.Prime,
    award (U.factorization p) (V.factorization p) * log p

lemma prime_le_of_dvd {n p : ℕ} (hp : p.Prime) (h : p ∣ n.factorial) : p ≤ n := by
  induction n with
  | zero => exact False.elim (hp.not_dvd_one (by simpa using h))
  | succ n ih =>
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h | h
    · exact Nat.le_of_dvd (by omega) h
    · exact (ih h).trans (Nat.le_succ _)

private lemma log_on_range {n U : ℕ} (h : U ∣ n.factorial) :
    log U = ∑ p ∈ (range (n + 1)).filter Nat.Prime,
      (U.factorization p : ℝ) * log p := by
  rw [log_nat_eq_sum_factorization, Finsupp.sum]
  apply sum_subset
  · intro p hp
    have ne := Finsupp.mem_support_iff.mp hp
    have prime : p.Prime := by
      by_contra bad
      exact ne (Nat.factorization_eq_zero_of_not_prime _ bad)
    have dvd : p ∣ U := by
      by_contra bad
      exact ne (Nat.factorization_eq_zero_of_not_dvd bad)
    exact mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (prime_le_of_dvd prime (dvd.trans h))), prime⟩
  · intro p _ hp
    simp [Finsupp.notMem_support_iff.mp hp]

lemma atom_or {U V : ℕ} (h : U = V + 1) (p : ℕ) (hp : p.Prime) :
    U.factorization p = 0 ∨ V.factorization p = 0 := by
  by_cases hd : p ∣ U
  · right
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hv
    rw [h] at hd
    exact hp.not_dvd_one ((Nat.dvd_add_right hv).mp hd)
  · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hd)


lemma pointwise {x t d : ℕ} (sep : x = 0 ∨ t = 0)
    (cut : 12 ≤ x+t ∨ x+t = d) :
    0.46 * ((x:ℝ) + t) ≤ award x t + award t x + W d := by
  have a : 0.46 * (↑(x+t) : ℝ) ≤ award 0 (x+t) + award (x+t) 0 + W d := by
    rcases lt_or_ge (x+t) 12 with lt | ge
    · rw [← (cut.resolve_left (by omega))]
      exact paired_small _ lt
    · exact le_trans (paired_large _ ge) (le_add_of_nonneg_right (W_nonneg d))
  rcases sep with rfl | rfl
  · simpa only [Nat.zero_add,Nat.cast_zero,zero_add] using a
  · simpa only [Nat.add_zero,Nat.cast_zero,add_zero,add_comm (award x 0)] using a

lemma prime_le_cost (n : ℕ) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, W (n/p) * log p ≤ cost n := by
  refine le_trans (b := ∑ p ∈ (range (n+1)).filter Nat.Prime,
    W (n/p) * ArithmeticFunction.vonMangoldt p) ?_ ?_
  · refine le_of_eq (sum_congr rfl fun p h => ?_)
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp h).2]
  unfold cost
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hr, prime⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨prime.pos, Nat.le_of_lt_succ (mem_range.mp hr)⟩
  · exact fun _ _ _ => mul_nonneg (W_nonneg _) ArithmeticFunction.vonMangoldt_nonneg

lemma paired {U V n : ℕ} (hn : 49152 ≤ n) (he : 4 * (U * V) = n.factorial)
    (hv : 0 < V) (h : U = V + 1)
    (hu : U ∣ n.factorial) (hw : V ∣ n.factorial) :
    0.46 * log ((U : ℝ) * V) ≤ total n U V + total n V U +
      cost n := by
  have up : 0 < U := by omega
  rw [log_mul (by positivity) (by positivity), log_on_range hu, log_on_range hw]
  refine le_trans ?_ (add_le_add le_rfl (prime_le_cost n))
  simp only [total, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have pr := (mem_filter.mp hp).2
  have h1 := pointwise (atom_or h p pr) (first_quotient hn pr up hv he)
  have h2 := mul_le_mul_of_nonneg_right h1 (log_natCast_nonneg p)
  linarith only [h2]

/-- This is the entire estimate needed from the two six-sheeted tests. -/
def SignedBound : Prop :=
  ∀ {n U V : ℕ} (X : ℤ), X.natAbs = U → (X - 1).natAbs = V →
    1 < U → 0 < V → U ∣ n.factorial → V ∣ n.factorial →
    27 ≤ log U → total n U V ≤ 1/3 * log U + 5

theorem finish (bound : SignedBound)
    {U V n : ℕ} (hn : 49152 ≤ n) (hv : 0 < V) (h : U = V + 1) (he : 4 * (U * V) = n.factorial) :
    0.46 * log ((U : ℝ) * V) ≤ 1/3 * log ((U : ℝ) * V) +
      cost n + 16 := by
  have hu : 1 < U := by omega
  have hu' : 0 < U := by omega
  have hpos := cost_nonneg n
  have hd : U * V ∣ n.factorial := he ▸ dvd_mul_left (U * V) 4
  have du := (dvd_mul_right U V).trans hd
  have dv := (dvd_mul_left V U).trans hd
  have hp := paired hn he hv h du dv
  rw [log_mul (by positivity) (by positivity)] at hp ⊢
  by_cases small : log U + log V ≤ 60
  · linarith only [hpos, small]
  have le : log V ≤ log U :=
    log_le_log (by positivity) (by exact_mod_cast show V ≤ U from by omega)
  have le' : log U ≤ log 2 + log V := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast show U ≤ 2 * V from by omega)
  have big : 27 ≤ log V := by linarith only [small, le', log_two_lt_d9]
  have v2 : 1 < V := by
    by_contra bad
    have e : V = 1 := by omega
    norm_num [e] at big
  have pos := bound U (by simp) (by omega) hu hv du dv (big.trans le)
  have neg := bound (-(V : ℤ)) (by simp) (by omega) v2 hu' dv du big
  linarith only [hp, pos, neg]

end
end Brocard.FiberCalc
