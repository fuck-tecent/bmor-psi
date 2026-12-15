import Mathlib

set_option maxHeartbeats 800000 in
theorem Conjectures.PrimeCertificates.OrderBudget : (by
  classical
  exact
    ∀ (n b T : ℕ) (S : Finset ℕ), 2 ≤ n → n < 2 ^ b → 1 ≤ T →
      (∀ r ∈ S, Nat.Prime r ∧ ¬ r ∣ n) →
      2 * (∑ r ∈ S, (T / orderOf (n : ZMod r)) * (Nat.size r - 1))
        < b * T * (T + 1)) := by
  classical
  intro n b T S hn hb hT hS
  let D (i : ℕ) := S.filter fun r => orderOf (n : ZMod r) ∣ i + 1
  let w (r : ℕ) := Nat.size r - 1
  have row (i : ℕ) : (∑ r ∈ D i, w r) < b * (i + 1) := by
    have hp (r : ℕ) (hr : r ∈ D i) := (hS r (Finset.mem_filter.mp hr).1).1
    have hn' : 1 < n ^ (i + 1) := one_lt_pow₀ (by omega) (by omega)
    have hd : (∏ r ∈ D i, r) ∣ n ^ (i + 1) - 1 := by
      refine Finset.prod_primes_dvd _ (fun r hr => (hp r hr).prime) ?_
      intro r hr
      have he : (n : ZMod r) ^ (i + 1) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (Finset.mem_filter.mp hr).2
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hn'.le, Nat.cast_pow, Nat.cast_one, he, sub_self]
    have hpow : 2 ^ (∑ r ∈ D i, w r) < 2 ^ (b * (i + 1)) := by
      calc
        _ = ∏ r ∈ D i, 2 ^ w r := (Finset.prod_pow_eq_pow_sum _ _ _).symm
        _ ≤ ∏ r ∈ D i, r := by
          refine Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) ?_
          intro r hr
          exact Nat.lt_size.mp (Nat.sub_lt (Nat.size_pos.mpr (hp r hr).pos) (by decide))
        _ ≤ n ^ (i + 1) - 1 := Nat.le_of_dvd (by omega) hd
        _ < n ^ (i + 1) := by omega
        _ ≤ (2 ^ b) ^ (i + 1) := Nat.pow_le_pow_left hb.le _
        _ = _ := (pow_mul _ _ _).symm
    exact lt_of_not_ge fun h => (not_le_of_gt hpow) (Nat.pow_le_pow_right (by decide) h)
  have swap : (∑ r ∈ S, (T / orderOf (n : ZMod r)) * w r) =
      ∑ i ∈ Finset.range T, ∑ r ∈ D i, w r := by
    simp only [D, Finset.sum_filter]
    rw [Finset.sum_comm (s := Finset.range T)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, Nat.card_multiples, smul_eq_mul]
  have bound (u : ℕ) : 2 * (∑ i ∈ Finset.range u, b * (i + 1)) = b * u * (u + 1) := by
    induction u with
    | zero => simp
    | succ u ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [swap, ← bound T]
  exact Nat.mul_lt_mul_of_pos_left
    (Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) (fun i _ => row i))
    (by decide)
