import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MahlerRecurrenceAux

open Polynomial Finset

noncomputable def P (k m N : ℕ) : Polynomial ℤ :=
  Finset.prod (Finset.range N) (fun j => ((1 : Polynomial ℤ) - Polynomial.X ^ (k ^ j)) ^ m)

lemma one_sub_X_pow_dvd (d m : ℕ) :
    ∃ Q : Polynomial ℤ, ((1 : Polynomial ℤ) - Polynomial.X ^ d) ^ m = 1 + Polynomial.X ^ d * Q := by
  induction m with
  | zero =>
    exact ⟨0, by simp⟩
  | succ m ih =>
    rcases ih with ⟨Q, hQ⟩
    refine ⟨Q - 1 - Polynomial.X ^ d * Q, ?_⟩
    rw [pow_succ, hQ]
    ring

lemma coeff_mul_X_pow_of_lt (A : Polynomial ℤ) {d a : ℕ} (ha : a < d) :
    (Polynomial.X ^ d * A).coeff a = 0 := by
  rw [mul_comm, Polynomial.coeff_mul_X_pow']
  split_ifs with h
  · omega
  · rfl

lemma P_coeff_succ_of_lt (k m N a : ℕ) (ha : a < k ^ N) :
    (P k m (N + 1)).coeff a = (P k m N).coeff a := by
  unfold P
  rw [Finset.prod_range_succ]
  rcases one_sub_X_pow_dvd (k ^ N) m with ⟨Q, hQ⟩
  set A := Finset.prod (Finset.range N) (fun j => ((1 : Polynomial ℤ) - Polynomial.X ^ (k ^ j)) ^ m)
  have hmul : A * (Polynomial.X ^ (k ^ N) * Q) = Polynomial.X ^ (k ^ N) * (A * Q) := by ring
  rw [hQ, mul_add, mul_one, Polynomial.coeff_add, hmul, coeff_mul_X_pow_of_lt _ ha, add_zero]

lemma P_coeff_stabilize (k m : ℕ) (hk : 2 ≤ k) {N M a : ℕ} (hNM : N ≤ M) (ha : a < k ^ N) :
    (P k m M).coeff a = (P k m N).coeff a := by
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ M hNM ih =>
    have hk1 : 1 ≤ k := by omega
    have haM : a < k ^ M := lt_of_lt_of_le ha (Nat.pow_le_pow_right hk1 hNM)
    rw [P_coeff_succ_of_lt k m M a haM, ih]

lemma lt_pow_succ_of_two_le {k a : ℕ} (hk : 2 ≤ k) : a < k ^ (a + 1) := by
  have h1 : a < 2 ^ a := Nat.lt_pow_self (by norm_num : 1 < 2)
  have h2 : 2 ^ a ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ a)
  have h3 : 2 ^ (a + 1) ≤ k ^ (a + 1) := Nat.pow_le_pow_left hk (a + 1)
  omega

lemma coeff_comp_X_pow (f : Polynomial ℤ) {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (f.comp (Polynomial.X ^ k)).coeff t = if k ∣ t then f.coeff (t / k) else 0 := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, Polynomial.coeff_add]
    split_ifs <;> ring
  | monomial d c =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hdvd : k ∣ t
    · simp only [hdvd, ↓reduceIte]
      rcases hdvd with ⟨q, rfl⟩
      rw [Nat.mul_div_right q hk]
      by_cases hdq : d = q
      · subst hdq
        simp
      · have hne : k * d ≠ k * q := fun h => hdq (Nat.eq_of_mul_eq_mul_left hk h)
        simp [hdq, hne]
    · simp only [hdvd, ↓reduceIte]
      have hne : k * d ≠ t := fun heq => hdvd ⟨d, heq.symm⟩
      simp [hne]

lemma P_succ_decomp (k m n : ℕ) :
    P k m (n + 1) = ((1 : Polynomial ℤ) - Polynomial.X) ^ m * (P k m n).comp (Polynomial.X ^ k) := by
  unfold P
  rw [Finset.prod_range_succ', pow_zero, pow_one, mul_comm]
  congr 1
  rw [Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_pow_comp,
    ← pow_mul, pow_succ']

lemma one_sub_X_pow_expand (m : ℕ) :
    ((1 : Polynomial ℤ) - Polynomial.X) ^ m =
      Finset.sum (Finset.range (m + 1)) (fun r =>
        Polynomial.C (((-1 : ℤ) ^ r) * ((Nat.choose m r : ℕ) : ℤ)) * Polynomial.X ^ r) := by
  have heq : (1 : Polynomial ℤ) - Polynomial.X = (-Polynomial.X) + 1 := by ring
  rw [heq, add_pow]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hneg : (-Polynomial.X : Polynomial ℤ) ^ r = Polynomial.C ((-1 : ℤ) ^ r) * Polynomial.X ^ r := by
    have h1 : (-Polynomial.X : Polynomial ℤ) = Polynomial.C (-1 : ℤ) * Polynomial.X := by simp
    rw [h1, mul_pow, ← Polynomial.C_pow]
  rw [one_pow, mul_one, hneg]
  have hcast : ((Nat.choose m r : Polynomial ℤ)) = Polynomial.C ((Nat.choose m r : ℕ) : ℤ) := by
    simp
  rw [mul_comm _ ((Nat.choose m r : Polynomial ℤ)), hcast, ← mul_assoc, ← Polynomial.C_mul, mul_comm ((Nat.choose m r : ℕ) : ℤ)]

lemma coeff_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → Polynomial ℤ) (n : ℕ) :
    (Finset.sum s g).coeff n = Finset.sum s (fun i => (g i).coeff n) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

end MahlerRecurrenceAux

theorem Conjectures.Erdos.MahlerCarryRecurrence : (let mahlerCoeff (k m n : ℕ) : ℤ := (Finset.prod (Finset.range (n + 1)) (fun j => ((1 : Polynomial ℤ) - Polynomial.X ^ (k ^ j)) ^ m)).coeff n; ∀ k m n : ℕ, 2 ≤ k → 1 ≤ m → mahlerCoeff k m n = Finset.sum (Finset.range (m + 1)) (fun r => if r ≤ n ∧ k ∣ (n - r) then ((-1 : ℤ) ^ r) * ((Nat.choose m r : ℕ) : ℤ) * mahlerCoeff k m ((n - r) / k) else 0)) := by
  intro mahlerCoeff k m n hk _hm
  change (MahlerRecurrenceAux.P k m (n + 1)).coeff n = _
  by_cases hn0 : n = 0
  · subst hn0
    have h0_mem : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
    rw [Finset.sum_eq_single 0]
    · simp [mahlerCoeff, MahlerRecurrenceAux.P]
    · intro r _ hr0
      have hr_not_le : ¬ (r ≤ 0) := by omega
      simp [hr_not_le]
    · intro habs
      exact False.elim (habs h0_mem)
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hk0 : 0 < k := by omega
    rw [MahlerRecurrenceAux.P_succ_decomp, MahlerRecurrenceAux.one_sub_X_pow_expand,
      Finset.sum_mul, MahlerRecurrenceAux.coeff_finset_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc, Polynomial.coeff_C_mul]
    have hXmul : (Polynomial.X ^ r * (MahlerRecurrenceAux.P k m n).comp (Polynomial.X ^ k)).coeff n =
        if r ≤ n then ((MahlerRecurrenceAux.P k m n).comp (Polynomial.X ^ k)).coeff (n - r) else 0 := by
      rw [mul_comm, Polynomial.coeff_mul_X_pow']
    rw [hXmul]
    by_cases hrn : r ≤ n
    · simp only [hrn, ↓reduceIte, true_and]
      rw [MahlerRecurrenceAux.coeff_comp_X_pow _ hk0 (n - r)]
      by_cases hdvd : k ∣ (n - r)
      · simp only [hdvd, ↓reduceIte]
        congr 1
        have hdiv_lt : (n - r) / k < n := by
          have h1 : n - r ≤ n := Nat.sub_le n r
          have h2 : n / k < n := Nat.div_lt_self hn1 (by omega)
          exact lt_of_le_of_lt (Nat.div_le_div_right h1) h2
        have hle_n : (n - r) / k + 1 ≤ n := by omega
        exact MahlerRecurrenceAux.P_coeff_stabilize k m hk hle_n
          (MahlerRecurrenceAux.lt_pow_succ_of_two_le hk)
      · simp [hdvd]
    · simp [hrn]
