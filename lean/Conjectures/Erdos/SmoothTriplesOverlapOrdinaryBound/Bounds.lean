import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.Basic

namespace Ordinary
open Finset

private theorem totalU (X : ℝ) (hX : 1 < X) (n : ℕ) (hn : 0 < n) (hnX : (n:ℝ) ≤ X) :
    (∑ p ∈ n.primeFactors, (n.factorization p:ℝ) * u X p) ≤ 1 := by
  have he : (∏ p ∈ n.primeFactors, (p:ℝ) ^ n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Nat.cast_pow] using
      congrArg (fun x : ℕ => (x:ℝ)) (Nat.prod_factorization_pow_eq_self hn.ne')
  have hl := Real.log_prod (s:=n.primeFactors) (f:=fun p => (p:ℝ)^n.factorization p)
    (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero))
  rw [he] at hl
  simp only [Real.log_pow] at hl
  simp only [u, ← mul_div_assoc, ← sum_div, ← hl]
  exact (div_le_one (Real.log_pos hX)).mpr (Real.log_le_log (by positivity) hnX)

private theorem factorOne {n p : ℕ} (hp : p ∈ n.primeFactors) :
    1 ≤ (n.factorization p:ℝ) := by
  obtain ⟨h,d,z⟩ := Nat.mem_primeFactors.mp hp
  exact_mod_cast (show 1 ≤ n.factorization p from h.factorization_pos_of_dvd z d)

theorem pointwise (X : ℝ) (hx : 1 < X) (n : ℕ) (hn : 0 < n) (hnX : (n:ℝ) ≤ X) :
    |Z X n| ≤ 1/2 ∧ 0 ≤ gap X n ∧ 1/2 - 2 * gap X n ≤ Z X n := by
  have hu (p : ℕ) (hp : p ∈ n.primeFactors) : 0 ≤ u X p ∧ u X p ≤ 1 := by
    have h := Nat.prime_of_mem_primeFactors hp
    exact ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast h.one_lt.le)) (Real.log_pos hx).le,
      (div_le_one (Real.log_pos hx)).mpr (Real.log_le_log (by exact_mod_cast h.pos)
        (le_trans (by exact_mod_cast Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)) hnX))⟩
  have hb : Z X n + 1/2 ≤ 1 := by
    unfold Z
    rw [sub_add_cancel]
    refine le_trans (sum_le_sum fun p hp => ?_) (totalU X hx n hn hnX)
    exact mul_le_mul_of_nonneg_left (sq_le (hu p hp).1 (hu p hp).2) (by positivity)
  have hl : 0 ≤ Z X n + 1/2 := by
    unfold Z
    rw [sub_add_cancel]
    exact sum_nonneg fun p _ => by positivity
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  by_cases hs : n.primeFactors.Nonempty
  · obtain ⟨p,hp,eq⟩ := Finset.exists_mem_eq_sup _ hs id
    have he : gap X n = 1 - u X p := by unfold gap; rw [eq]; rfl
    have ht : u X p ^ 2 ≤ Z X n + 1/2 := by
      unfold Z
      rw [sub_add_cancel]
      exact (le_mul_of_one_le_left (sq_nonneg _) (factorOne hp)).trans
        (single_le_sum (f:=fun q => (n.factorization q:ℝ) * u X q ^ 2)
          (fun _ _ => by positivity) hp)
    rw [he]
    exact ⟨sub_nonneg.mpr (hu p hp).2, by nlinarith [sq_nonneg (1 - u X p)]⟩
  · have he : gap X n = 1 := by simp [gap, not_nonempty_iff_eq_empty.mp hs]
    rw [he]
    exact ⟨by norm_num, by linarith⟩

end Ordinary
