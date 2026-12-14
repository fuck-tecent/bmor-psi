import Mathlib

open scoped BigOperators

namespace IsolatedGoldbach.TernaryMajor

private lemma sum_inverse_squares (m : ℕ) :
    (∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) ≤ 2 := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    calc
      _ ≤ (∑ k ∈ Finset.range m, ((1 : ℝ) / ((k : ℝ) + 1) -
          1 / ((k : ℝ) + 2))) + 1 := by
        simp only [Nat.cast_zero, zero_add, one_pow, div_one]
        gcongr with k
        push_cast
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        field_simp
        nlinarith
      _ ≤ 2 := by
        have h := Finset.sum_range_sub (fun k : ℕ => -(1 : ℝ) / ((k : ℝ) + 1)) m
        have he (k : ℕ) : (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
            -(1 : ℝ) / ((k + 1 : ℕ) + 1) - (-(1 : ℝ) / ((k : ℝ) + 1)) := by
          push_cast
          ring
        simp_rw [he]
        rw [h]
        norm_num
        have hnonneg : (-(1 : ℝ)) / ((m : ℝ) + 1) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
        linarith

private noncomputable def localBound (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1) ^ 2

private lemma localBound_nonneg (p : ℕ) : 0 ≤ localBound p := by
  unfold localBound
  positivity

private lemma sum_localBound_le_half (P : Finset ℕ) (hP : ∀ p ∈ P, 3 ≤ p ∧ Odd p) :
    (∑ p ∈ P, localBound p) ≤ 1 / 2 := by
  let m := P.sup id
  have hle (p : ℕ) (hp : p ∈ P) : p ≤ m := Finset.le_sup (f := id) hp
  have he (p : ℕ) (hp : p ∈ P) : p = 2 * ((p - 3) / 2) + 3 := by
    obtain ⟨k, hk⟩ := (hP p hp).2
    have := (hP p hp).1
    omega
  calc
    _ ≤ ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / (2 * ((k : ℝ) + 1)) ^ 2 := by
      refine Finset.sum_le_sum_of_injOn (fun p => (p - 3) / 2) ?_ ?_ ?_ ?_
      · intro p hp q hq hpq
        exact (he p hp).trans ((congrArg (fun k => 2 * k + 3) hpq).trans (he q hq).symm)
      · intro k hk
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
        have := hle p hp
        exact Finset.mem_range.mpr (by omega)
      · intro p hp
        unfold localBound
        nth_rw 1 [he p hp]
        push_cast
        ring_nf
        exact le_rfl
      · intro k _ _
        positivity
    _ = (∑ k ∈ Finset.range (m + 1), (1 : ℝ) / ((k : ℝ) + 1) ^ 2) / 4 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_pow, div_div, mul_comm (2 ^ 2 : ℝ)]
      norm_num
    _ ≤ _ := by linarith [sum_inverse_squares (m + 1)]

private lemma prod_one_add_localBound (P : Finset ℕ) (hP : ∀ p ∈ P, 3 ≤ p ∧ Odd p) :
    (∏ p ∈ P, (1 + localBound p)) ≤ 7 / 4 := by
  calc
    _ ≤ ∏ p ∈ P, Real.exp (localBound p) := by
      exact Finset.prod_le_prod₀ (fun p _ => by linarith [localBound_nonneg p])
        (fun p _ => (Real.add_one_le_exp _).trans_eq' (add_comm _ 1))
    _ = Real.exp (∑ p ∈ P, localBound p) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (sum_localBound_le_half P hP)
    _ ≤ _ := by
      have hs : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]
        norm_num
      nlinarith [Real.exp_one_lt_three, Real.exp_pos (1 / 2)]

private lemma inv_totient_sq_eq_prod {q : ℕ} (hs : Squarefree q) :
    (1 : ℝ) / (q.totient : ℝ) ^ 2 = ∏ p ∈ q.primeFactors, localBound p := by
  have hq := hs.ne_zero
  have hφ : q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self (Nat.pos_of_ne_zero hq), one_mul]
  rw [hφ, Nat.cast_prod, ← Finset.prod_pow, one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl ?_
  intro p hp
  have hp1 := (Nat.prime_of_mem_primeFactors hp).one_le
  rw [localBound, Nat.cast_sub hp1, Nat.cast_one, one_div]



theorem sum_inverse_totient_sq_le (S : Finset ℕ)
    (hS : ∀ q ∈ S, 1 < q ∧ Odd q ∧ Squarefree q) :
    (∑ q ∈ S, (1 : ℝ) / (q.totient : ℝ) ^ 2) ≤ 3 / 4 := by
  let P := S.biUnion Nat.primeFactors
  have hP (p : ℕ) (hp : p ∈ P) : 3 ≤ p ∧ Odd p := by
    obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.mp hp
    have hp' := Nat.prime_of_mem_primeFactors hpq
    have hp2 : p ≠ 2 := by
      rintro rfl
      have hdiv := Nat.dvd_of_mem_primeFactors hpq
      obtain ⟨k, hk⟩ := (hS q hq).2.1
      omega
    exact ⟨by have := hp'.two_le; omega, hp'.odd_of_ne_two hp2⟩
  have himage (q : ℕ) (hq : q ∈ S) : q.primeFactors ∈ P.powerset.erase ∅ := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr ?_⟩
    · intro hz
      have he := Nat.prod_primeFactors_of_squarefree (hS q hq).2.2
      rw [hz, Finset.prod_empty] at he
      exact (ne_of_gt (hS q hq).1) he.symm
    · intro p hp
      exact Finset.mem_biUnion.mpr ⟨q, hq, hp⟩
  have hsum : (∑ q ∈ S, (1 : ℝ) / (q.totient : ℝ) ^ 2) ≤
      ∑ T ∈ P.powerset.erase ∅, ∏ p ∈ T, localBound p := by
    refine Finset.sum_le_sum_of_injOn Nat.primeFactors ?_ ?_ ?_ ?_
    · intro q hq r hr heq
      rw [← Nat.prod_primeFactors_of_squarefree (hS q hq).2.2, heq,
        Nat.prod_primeFactors_of_squarefree (hS r hr).2.2]
    · intro T hT
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hT
      exact himage q hq
    · intro q hq
      exact (inv_totient_sq_eq_prod (hS q hq).2.2).le
    · intro T _ _
      exact Finset.prod_nonneg fun p _ => localBound_nonneg p
  rw [Finset.sum_erase_eq_sub (Finset.empty_mem_powerset _), Finset.prod_empty,
    ← Finset.prod_one_add] at hsum
  linarith [prod_one_add_localBound P hP]

end IsolatedGoldbach.TernaryMajor
