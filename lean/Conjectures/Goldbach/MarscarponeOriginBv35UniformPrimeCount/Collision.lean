import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.Common

namespace OriginBV
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
noncomputable section

def energy (S : Finset ℕ) (q : ℕ) : ℝ :=
  ∑ n ∈ S, ∑ m ∈ S, if Nat.ModEq q n m then vonMangoldt n * vonMangoldt m else 0

lemma energy_le (S : Finset ℕ) (Q : ℕ) {D L : ℝ} (hD : 0 ≤ D)
    (hdiv : ∀ n ∈ S, ∀ m ∈ S, n < m → ((m - n).divisors.card : ℝ) ≤ D)
    (hlog : ∀ n ∈ S, vonMangoldt n ≤ L) :
    ∑ q ∈ Icc 1 Q, energy S q ≤
      (∑ n ∈ S, vonMangoldt n) * (D * (∑ n ∈ S, vonMangoldt n) + Q * L) := by
  have hc (n : ℕ) (hn : n ∈ S) (m : ℕ) (hm : m ∈ S) (hne : n ≠ m) :
      (((Icc 1 Q).filter (fun q => Nat.ModEq q n m)).card : ℝ) ≤ D := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine le_trans ?_ (hdiv n hn m hm h)
      exact Nat.cast_le.mpr (card_le_card fun q hq => Nat.mem_divisors.mpr
        ⟨(Nat.modEq_iff_dvd' h.le).mp (mem_filter.mp hq).2, by omega⟩)
    · refine le_trans ?_ (hdiv m hm n hn h)
      exact Nat.cast_le.mpr (card_le_card fun q hq => Nat.mem_divisors.mpr
        ⟨(Nat.modEq_iff_dvd' h.le).mp (Nat.ModEq.symm (mem_filter.mp hq).2), by omega⟩)
  unfold energy
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun n hn => ?_
  rw [sum_comm, mul_add, mul_sum, mul_sum]
  have eq : vonMangoldt n * (Q * L) =
      ∑ m ∈ S, if n = m then vonMangoldt n * (Q * L) else 0 := by
    rw [sum_ite_eq, ite_eq_left hn]
  rw [eq]
  rw [← sum_add_distrib]
  refine sum_le_sum fun m hm => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hn0 : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  have hm0 : 0 ≤ vonMangoldt m := vonMangoldt_nonneg
  by_cases he : n = m
  · subst m
    rw [ite_eq_left rfl]
    have hcard : (((Icc 1 Q).filter (fun q => Nat.ModEq q n n)).card : ℝ) ≤ Q := by
      apply Nat.cast_le.mpr
      exact (card_filter_le _ _).trans (by simp)
    apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_left_comm (vonMangoldt n)]
    exact mul_le_mul hcard (mul_le_mul_of_nonneg_left (hlog n hn) hn0)
      (by positivity) (by positivity)
  · rw [ite_eq_right he, add_zero, mul_left_comm (vonMangoldt n)]
    exact mul_le_mul_of_nonneg_right (hc n hn m hm he) (by positivity)

lemma class_sq (S : Finset ℕ) (q a : ℕ) :
    (∑ n ∈ S.filter (fun n => Nat.ModEq q n a), vonMangoldt n) ^ 2 ≤ energy S q := by
  rw [sq, sum_mul]
  unfold energy
  have hnonneg (n m : ℕ) :
      0 ≤ if Nat.ModEq q n m then vonMangoldt n * vonMangoldt m else 0 :=
    ite_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg) le_rfl
  refine le_trans (b := ∑ n ∈ S.filter (fun n => Nat.ModEq q n a),
      ∑ m ∈ S, if Nat.ModEq q n m then vonMangoldt n * vonMangoldt m else 0)
    (sum_le_sum fun n hn => ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => sum_nonneg fun m _ => hnonneg n m)
  rw [mul_sum]
  refine le_trans (b := ∑ m ∈ S.filter (fun m => Nat.ModEq q m a),
      if Nat.ModEq q n m then vonMangoldt n * vonMangoldt m else 0)
    (sum_le_sum fun m hm => ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ => hnonneg n m)
  rw [ite_eq_left (Nat.ModEq.trans (mem_filter.mp hn).2 (Nat.ModEq.symm (mem_filter.mp hm).2))]

end
end OriginBV
