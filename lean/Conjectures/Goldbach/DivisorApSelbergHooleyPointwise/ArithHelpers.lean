import Mathlib

noncomputable section
open Finset

namespace DivisorApSelbergHooley

private lemma log_le_rpow_const {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → Real.log x ≤ C * x ^ δ := by
  refine ⟨1 / δ, div_pos one_pos hδ, fun x hx => ?_⟩
  have hxpos : 0 < x := lt_of_lt_of_le one_pos hx
  have h1 : δ * Real.log x ≤ Real.exp (δ * Real.log x) := by
    have := Real.add_one_le_exp (δ * Real.log x)
    linarith
  have h2 : Real.exp (δ * Real.log x) = x ^ δ := by
    rw [Real.rpow_def_of_pos hxpos, mul_comm]
  rw [h2] at h1
  calc Real.log x = (1 / δ) * (δ * Real.log x) := by field_simp [hδ.ne']
    _ ≤ (1 / δ) * x ^ δ := mul_le_mul_of_nonneg_left h1 (by positivity)

lemma one_add_log_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → 1 + Real.log x ≤ C * x ^ δ := by
  obtain ⟨C, hC, hlog⟩ := log_le_rpow_const hδ
  refine ⟨1 + C, by positivity, fun x hx => ?_⟩
  have h1 : (1 : ℝ) ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  nlinarith [hlog x hx]

private lemma prime_power_div_bound {δ : ℝ} (hδ : 0 < δ) (p k : ℕ) (hp : p.Prime) :
    ((k + 1 : ℕ) : ℝ) / ((p : ℝ) ^ k) ^ δ ≤
      if (p : ℝ) ^ δ < 2 then 2 / (δ * Real.log 2) else 1 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hppos : (0 : ℝ) < p := by linarith
  have hpow : ((p : ℝ) ^ k) ^ δ = ((p : ℝ) ^ δ) ^ k := by
    rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hppos.le, mul_comm,
      Real.rpow_mul hppos.le, Real.rpow_natCast]
  rw [hpow]
  split_ifs with hlt
  · have hlogp : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hbase : 1 + δ * Real.log 2 ≤ (p : ℝ) ^ δ := by
      rw [Real.rpow_def_of_pos hppos]
      have h3 := Real.add_one_le_exp (Real.log (p : ℝ) * δ)
      nlinarith
    have hstep : ((k : ℝ) * (δ * Real.log 2)) + 1 ≤ ((p : ℝ) ^ δ) ^ k := by
      have h4 : (1 + δ * Real.log 2) ^ k ≤ ((p : ℝ) ^ δ) ^ k :=
        pow_le_pow_left₀ (by positivity) hbase k
      have h5 : 1 + (k : ℝ) * (δ * Real.log 2) ≤ (1 + δ * Real.log 2) ^ k := by
        have hnn : (-2 : ℝ) ≤ δ * Real.log 2 := by
          have : 0 ≤ δ * Real.log 2 := by positivity
          linarith
        exact one_add_mul_le_pow hnn k
      linarith
    have hdenpos : 0 < ((p : ℝ) ^ δ) ^ k := by positivity
    rw [div_le_iff₀ hdenpos]
    have hdl : 0 < δ * Real.log 2 := by positivity
    have hlt2 : δ * Real.log 2 < 1 := by
      have : 1 + δ * Real.log 2 < 2 := lt_of_le_of_lt hbase hlt
      linarith
    have hcalc : (2 / (δ * Real.log 2)) * (((k : ℝ) * (δ * Real.log 2)) + 1) =
        2 * (k : ℝ) + 2 / (δ * Real.log 2) := by
      field_simp [hdl.ne']
    have hge2 : (2 : ℝ) ≤ 2 / (δ * Real.log 2) := by
      rw [le_div_iff₀ hdl]
      linarith
    have hgoal : ((k + 1 : ℕ) : ℝ) ≤ (2 / (δ * Real.log 2)) * (((k : ℝ) * (δ * Real.log 2)) + 1) := by
      rw [hcalc]
      push_cast
      linarith
    exact hgoal.trans (mul_le_mul_of_nonneg_left hstep (by positivity))
  · push Not at hlt
    have hdenpos : 0 < ((p : ℝ) ^ δ) ^ k := by positivity
    rw [div_le_one hdenpos]
    have h2k : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k)))
    exact h2k.trans (pow_le_pow_left₀ (by norm_num) hlt k)

private lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (δ : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ δ = ∏ i ∈ s, (f i) ^ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma divisor_card_rpow_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  let B : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / δ)) + 1
  let M : ℝ := max 1 (2 / (δ * Real.log 2))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := by positivity
  refine ⟨M ^ B, pow_pos hMpos B, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hcard : ((Nat.divisors n).card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    have hnat : (Nat.divisors n).card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
      rw [Nat.card_divisors hn0]
    exact_mod_cast hnat
  have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    have hnat : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self hn0).symm
    exact_mod_cast hnat
  have hrpow : (n : ℝ) ^ δ = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ δ := by
    rw [hprod, finset_prod_rpow_eq _ _ _ (fun p _ => by positivity)]
  have hrpowpos : 0 < (n : ℝ) ^ δ := by positivity
  rw [← div_le_iff₀ hrpowpos, hcard, hrpow, ← Finset.prod_div_distrib]
  let S : Finset ℕ := n.primeFactors.filter (fun p : ℕ => (p : ℝ) ^ δ < 2)
  have hterm : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (n.factorization p)) ^ δ ≤
        if (p : ℝ) ^ δ < 2 then M else 1 := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hb := prime_power_div_bound hδ p (n.factorization p) hprime
    split_ifs at hb ⊢
    · exact hb.trans (le_max_right _ _)
    · exact hb
  calc
    ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (n.factorization p)) ^ δ
      ≤ ∏ p ∈ n.primeFactors, (if (p : ℝ) ^ δ < 2 then M else 1) := by
        gcongr with p hp
        exact hterm p hp
    _ = M ^ S.card := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    _ ≤ M ^ B := by
        apply pow_le_pow_right₀ hM1
        have hsub : S ⊆ Finset.range B := by
          intro p hp
          have hp' := Finset.mem_filter.mp hp
          have hprime := Nat.prime_of_mem_primeFactors hp'.1
          have hppos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
          have hlt : (p : ℝ) < (2 : ℝ) ^ (1 / δ) := by
            have h1 := Real.rpow_lt_rpow (by positivity) hp'.2 (div_pos one_pos hδ)
            rw [← Real.rpow_mul hppos.le, mul_one_div_cancel hδ.ne', Real.rpow_one] at h1
            exact h1
          have hle : p ≤ Nat.ceil ((2 : ℝ) ^ (1 / δ)) := by
            exact_mod_cast hlt.le.trans (Nat.le_ceil _)
          rw [Finset.mem_range]
          omega
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range B)

lemma sum_inv_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      have h1 : 0 < ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by positivity
      have h2 := Real.one_sub_inv_le_log_of_pos (div_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)) hn0)
      rw [Real.log_div (by positivity) hn0.ne', inv_div] at h2
      have h3 : 1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      linarith
    linarith

lemma sum_inv_sq_Ioc_le (A B : ℕ) :
    ∑ m ∈ Finset.Ioc A B, (1 : ℝ) / ((m : ℝ) ^ 2) ≤
      if A = 0 then 2 else 2 / (A : ℝ) := by
  by_cases hA : A = 0
  · subst hA
    simp only [ite_true]
    have hle : ∀ N : ℕ, ∑ m ∈ Finset.Ioc 0 N, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 - if N = 0 then 2 else 1 / (N : ℝ) := by
      intro N
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Ioc_succ_top (Nat.zero_le n)]
        cases n with
        | zero => simp; norm_num
        | succ k =>
          simp only [Nat.succ_ne_zero, ite_false] at ih ⊢
          have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
          have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
          have hstep : (1 : ℝ) / (((k + 2 : ℕ) : ℝ) ^ 2) ≤
              1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
            push_cast
            field_simp
            nlinarith
          linarith
    have h0 := hle B
    split_ifs at h0 with hB
    · linarith
    · have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
      linarith
  · simp only [hA, ite_false]
    have hA1 : 1 ≤ A := Nat.pos_of_ne_zero hA
    have hle : ∀ N : ℕ, A ≤ N →
        ∑ m ∈ Finset.Ioc A N, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / (A : ℝ) - 1 / (N : ℝ) := by
      intro N hAN
      induction N, hAN using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [Finset.sum_Ioc_succ_top (by omega)]
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (hA1.trans hn)
        have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        have hstep : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2) ≤
            1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp
          nlinarith
        linarith
    by_cases hAB : A ≤ B
    · have h0 := hle B hAB
      have h1 : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ 1 / (A : ℝ) := by positivity
      have h2eq : 2 / (A : ℝ) = 2 * (1 / (A : ℝ)) := by ring
      linarith
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
      positivity

lemma sum_inv_sqrt_Icc_le (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hstep : (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt (n : ℝ) := by
      have hs1 : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hs0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      have hsum : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) := by linarith
      have hdiff : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
          (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        push_cast
        ring
      have hle : Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        have : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
        linarith
      rw [div_le_iff₀ hs1]
      nlinarith
    linarith

lemma sum_inv_three_halves_Ioc_le (A B : ℕ) :
    ∑ m ∈ Finset.Ioc A B, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
      if A = 0 then 3 else 2 / Real.sqrt (A : ℝ) := by
  by_cases hA : A = 0
  · subst hA
    simp only [ite_true]
    have hle : ∀ N : ℕ, ∑ m ∈ Finset.Ioc 0 N, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
        3 - if N = 0 then 3 else 2 / Real.sqrt (N : ℝ) := by
      intro N
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Ioc_succ_top (Nat.zero_le n)]
        cases n with
        | zero => simp; norm_num
        | succ k =>
          simp only [Nat.succ_ne_zero, ite_false] at ih ⊢
          have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
          have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
          have hs1 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1
          have hs2 : 0 < Real.sqrt ((k + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk2
          have hstep : (1 : ℝ) / (((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ)) ≤
              2 / Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 / Real.sqrt ((k + 2 : ℕ) : ℝ) := by
            have hdiff : Real.sqrt ((k + 2 : ℕ) : ℝ) - Real.sqrt ((k + 1 : ℕ) : ℝ) =
                1 / (Real.sqrt ((k + 2 : ℕ) : ℝ) + Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
              rw [eq_div_iff (by positivity)]
              rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hk2.le, Real.sq_sqrt hk1.le]
              push_cast
              ring
            have hsub : 2 / Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 / Real.sqrt ((k + 2 : ℕ) : ℝ) =
                2 * (Real.sqrt ((k + 2 : ℕ) : ℝ) - Real.sqrt ((k + 1 : ℕ) : ℝ)) /
                  (Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ)) := by
              field_simp [hs1.ne', hs2.ne']
            rw [hsub, hdiff]
            have hsle : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ Real.sqrt ((k + 2 : ℕ) : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (k + 1))
            have hsq : Real.sqrt ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) :=
              Real.mul_self_sqrt hk2.le
            have hprod : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) *
                (Real.sqrt ((k + 2 : ℕ) : ℝ) + Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
                2 * (((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ)) := by
              have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
                nlinarith
              have h2 : Real.sqrt ((k + 2 : ℕ) : ℝ) + Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((k + 2 : ℕ) : ℝ) := by
                linarith
              calc Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) *
                    (Real.sqrt ((k + 2 : ℕ) : ℝ) + Real.sqrt ((k + 1 : ℕ) : ℝ))
                  ≤ ((k + 2 : ℕ) : ℝ) * (2 * Real.sqrt ((k + 2 : ℕ) : ℝ)) :=
                    mul_le_mul h1 h2 (by positivity) (by positivity)
                _ = 2 * (((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ)) := by ring
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : 1 * (Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ)) *
                (Real.sqrt ((k + 2 : ℕ) : ℝ) + Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
                2 * (((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ)) := by linarith
            rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            linarith
          linarith
    have h0 := hle B
    split_ifs at h0 with hB
    · linarith
    · have : (0 : ℝ) ≤ 2 / Real.sqrt (B : ℝ) := by positivity
      linarith
  · simp only [hA, ite_false]
    have hA1 : 1 ≤ A := Nat.pos_of_ne_zero hA
    have hle : ∀ N : ℕ, A ≤ N →
        ∑ m ∈ Finset.Ioc A N, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
          2 / Real.sqrt (A : ℝ) - 2 / Real.sqrt (N : ℝ) := by
      intro N hAN
      induction N, hAN using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [Finset.sum_Ioc_succ_top (by omega)]
        have hn1 : (0 : ℝ) < n := by exact_mod_cast (hA1.trans hn)
        have hn2 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        have hs1 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn1
        have hs2 : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn2
        have hstep : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤
            2 / Real.sqrt (n : ℝ) - 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
          have hdiff : Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ) =
              1 / (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) := by
            rw [eq_div_iff (by positivity)]
            rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hn2.le, Real.sq_sqrt hn1.le]
            push_cast
            ring
          have hsub : 2 / Real.sqrt (n : ℝ) - 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) =
              2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) /
                (Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
            field_simp [hs1.ne', hs2.ne']
          rw [hsub, hdiff]
          have hsle : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
          have hsq : Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) :=
            Real.mul_self_sqrt hn2.le
          have hprod : Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) *
              (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) ≤
              2 * (((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
            have h1 : Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
              nlinarith
            have h2 : Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
              linarith
            calc Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) *
                  (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ))
                ≤ ((n + 1 : ℕ) : ℝ) * (2 * Real.sqrt ((n + 1 : ℕ) : ℝ)) :=
                  mul_le_mul h1 h2 (by positivity) (by positivity)
              _ = 2 * (((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)) := by ring
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          linarith
        linarith
    by_cases hAB : A ≤ B
    · have h0 := hle B hAB
      have h1 : (0 : ℝ) ≤ 2 / Real.sqrt (B : ℝ) := by positivity
      linarith
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
      positivity

private lemma sum_gcd_split {q : ℕ} (hq : 1 ≤ q) (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ h ∈ s, 0 ≤ f h) :
    ∑ h ∈ s, Real.sqrt (Nat.gcd h q : ℝ) * f h ≤
      ∑ d ∈ q.divisors, Real.sqrt (d : ℝ) *
        ∑ h ∈ s.filter (fun h => d ∣ h), f h := by
  have h1 : ∑ h ∈ s, Real.sqrt (Nat.gcd h q : ℝ) * f h ≤
      ∑ h ∈ s, ∑ d ∈ q.divisors, if d ∣ h then Real.sqrt (d : ℝ) * f h else 0 := by
    refine Finset.sum_le_sum fun h hh => ?_
    have hdmem : Nat.gcd h q ∈ q.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right h q, by omega⟩
    have hddvd : Nat.gcd h q ∣ h := Nat.gcd_dvd_left h q
    have hnonneg : ∀ d ∈ q.divisors, 0 ≤ if d ∣ h then Real.sqrt (d : ℝ) * f h else 0 := by
      intro d _
      split_ifs
      · exact mul_nonneg (Real.sqrt_nonneg _) (hf h hh)
      · exact le_rfl
    have hsingle := Finset.single_le_sum hnonneg hdmem
    simpa [hddvd] using hsingle
  refine h1.trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter, Finset.mul_sum]

private lemma filter_dvd_Icc (d N : ℕ) (hd : 1 ≤ d) :
    (Finset.Icc 1 N).filter (fun h => d ∣ h) =
      (Finset.Icc 1 (N / d)).image (fun m => d * m) := by
  ext h
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, hN⟩, ⟨m, rfl⟩⟩
    refine ⟨m, ⟨?_, ?_⟩, rfl⟩
    · by_contra hm
      have : m = 0 := by omega
      subst this; omega
    · exact (Nat.le_div_iff_mul_le hd).2 (by simpa [mul_comm] using hN)
  · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
    refine ⟨⟨by nlinarith, ?_⟩, ⟨m, rfl⟩⟩
    simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).1 hmN

private lemma filter_dvd_Ioc (d K H : ℕ) (hd : 1 ≤ d) :
    (Finset.Ioc K H).filter (fun h => d ∣ h) =
      (Finset.Ioc (K / d) (H / d)).image (fun m => d * m) := by
  ext h
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hK, hH⟩, ⟨m, rfl⟩⟩
    refine ⟨m, ⟨?_, ?_⟩, rfl⟩
    · exact (Nat.div_lt_iff_lt_mul hd).2 (by simpa [mul_comm] using hK)
    · exact (Nat.le_div_iff_mul_le hd).2 (by simpa [mul_comm] using hH)
  · rintro ⟨m, ⟨hmK, hmH⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, ⟨m, rfl⟩⟩
    · simpa [mul_comm] using (Nat.div_lt_iff_lt_mul hd).1 hmK
    · simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).1 hmH

lemma gcd_harmonic_sum_Icc_le {q K : ℕ} (hq : 1 ≤ q) (hK : 1 ≤ K) :
    ∑ h ∈ Finset.Icc 1 K, Real.sqrt (Nat.gcd h q : ℝ) / (h : ℝ) ≤
      ((Nat.divisors q).card : ℝ) * (1 + Real.log (K : ℝ)) := by
  have h0 := sum_gcd_split hq (Finset.Icc 1 K) (fun h => 1 / (h : ℝ)) (fun _ _ => by positivity)
  simp only [mul_one_div] at h0
  refine h0.trans ?_
  calc
    ∑ d ∈ q.divisors, Real.sqrt (d : ℝ) * ∑ h ∈ (Finset.Icc 1 K).filter (fun h => d ∣ h), (1 : ℝ) / (h : ℝ)
      ≤ ∑ _d ∈ q.divisors, (1 + Real.log (K : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
        rw [filter_dvd_Icc d K hd1, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hd1 hxy)]
        have hpull : ∑ m ∈ Finset.Icc 1 (K / d), (1 : ℝ) / ((d * m : ℕ) : ℝ) =
            (1 / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 (K / d), (1 : ℝ) / (m : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          push_cast
          ring
        rw [hpull]
        have hcoef : Real.sqrt (d : ℝ) * (1 / (d : ℝ)) ≤ 1 := by
          have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
          have hs : 1 ≤ Real.sqrt (d : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hdR
          have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt (by positivity)
          rw [mul_one_div, div_le_one (by positivity)]
          nlinarith
        by_cases hKd : 1 ≤ K / d
        · have hlog : 1 + Real.log ((K / d : ℕ) : ℝ) ≤ 1 + Real.log (K : ℝ) := by
            have hle : ((K / d : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.div_le_self K d
            linarith [Real.log_le_log (by exact_mod_cast hKd) hle]
          have hs := (sum_inv_Icc_le (K / d) hKd).trans hlog
          have hnonneg : 0 ≤ ∑ m ∈ Finset.Icc 1 (K / d), (1 : ℝ) / (m : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          calc Real.sqrt (d : ℝ) * ((1 / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 (K / d), (1 : ℝ) / (m : ℝ))
              = (Real.sqrt (d : ℝ) * (1 / (d : ℝ))) * ∑ m ∈ Finset.Icc 1 (K / d), (1 : ℝ) / (m : ℝ) := by ring
            _ ≤ 1 * (1 + Real.log (K : ℝ)) := by
                exact mul_le_mul hcoef hs hnonneg (by norm_num)
            _ = _ := one_mul _
        · have hKd0 : K / d = 0 := Nat.eq_zero_of_not_pos hKd
          simp only [hKd0]
          rw [Finset.Icc_eq_empty (by decide), Finset.sum_empty, mul_zero, mul_zero]
          have : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
          linarith
    _ = ((Nat.divisors q).card : ℝ) * (1 + Real.log (K : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

lemma gcd_sq_tail_sum_Ioc_le {q K H : ℕ} (hq : 1 ≤ q) (hK : 1 ≤ K) :
    ∑ h ∈ Finset.Ioc K H, (K : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) / ((h : ℝ) ^ 2) ≤
      4 * ((Nat.divisors q).card : ℝ) := by
  have hrew : ∑ h ∈ Finset.Ioc K H, (K : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) / ((h : ℝ) ^ 2) =
      ∑ h ∈ Finset.Ioc K H, Real.sqrt (Nat.gcd h q : ℝ) * ((K : ℝ) / ((h : ℝ) ^ 2)) := by
    refine Finset.sum_congr rfl fun h _ => by ring
  rw [hrew]
  refine (sum_gcd_split hq (Finset.Ioc K H) (fun h => (K : ℝ) / ((h : ℝ) ^ 2)) (fun _ _ => by positivity)).trans ?_
  calc
    ∑ d ∈ q.divisors, Real.sqrt (d : ℝ) * ∑ h ∈ (Finset.Ioc K H).filter (fun h => d ∣ h), (K : ℝ) / ((h : ℝ) ^ 2)
      ≤ ∑ _d ∈ q.divisors, (4 : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
        rw [filter_dvd_Ioc d K H hd1, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hd1 hxy)]
        have hpull : ∑ m ∈ Finset.Ioc (K / d) (H / d), (K : ℝ) / (((d * m : ℕ) : ℝ) ^ 2) =
            ((K : ℝ) / ((d : ℝ) ^ 2)) * ∑ m ∈ Finset.Ioc (K / d) (H / d), (1 : ℝ) / ((m : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          push_cast
          ring
        rw [hpull]
        have htail := sum_inv_sq_Ioc_le (K / d) (H / d)
        by_cases hKd : K / d = 0
        · simp only [hKd, ite_true] at htail
          have hKlt : K < d := (Nat.div_eq_zero_iff.mp hKd).resolve_left (by omega)
          have hKR : (K : ℝ) ≤ (d : ℝ) := by exact_mod_cast hKlt.le
          have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          have hs : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
            have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt (by positivity)
            nlinarith [Real.sqrt_nonneg (d : ℝ)]
          have hbound : Real.sqrt (d : ℝ) * ((K : ℝ) / ((d : ℝ) ^ 2)) * 2 ≤ 4 := by
            have hd2pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
            have h1 : Real.sqrt (d : ℝ) * (K : ℝ) * 2 ≤ 2 * (d : ℝ) ^ 2 := by nlinarith
            calc Real.sqrt (d : ℝ) * ((K : ℝ) / ((d : ℝ) ^ 2)) * 2
                = (Real.sqrt (d : ℝ) * (K : ℝ) * 2) / ((d : ℝ) ^ 2) := by ring
              _ ≤ (2 * (d : ℝ) ^ 2) / ((d : ℝ) ^ 2) := div_le_div_of_nonneg_right h1 hd2pos.le
              _ = 2 := by field_simp [hd2pos.ne']
              _ ≤ 4 := by norm_num
          rw [hKd]
          calc Real.sqrt (d : ℝ) * (((K : ℝ) / ((d : ℝ) ^ 2)) * ∑ m ∈ Finset.Ioc 0 (H / d), (1 : ℝ) / ((m : ℝ) ^ 2))
              ≤ Real.sqrt (d : ℝ) * (((K : ℝ) / ((d : ℝ) ^ 2)) * 2) := by gcongr
            _ = Real.sqrt (d : ℝ) * ((K : ℝ) / ((d : ℝ) ^ 2)) * 2 := by ring
            _ ≤ 4 := hbound
        · simp only [hKd, ite_false] at htail
          have hKd1 : 1 ≤ K / d := Nat.pos_of_ne_zero hKd
          have hKle : (K : ℝ) ≤ 2 * (d : ℝ) * ((K / d : ℕ) : ℝ) := by
            have hmod := Nat.div_add_mod K d
            have hrem : K % d < d := Nat.mod_lt K hd1
            have hnat : K ≤ 2 * d * (K / d) := by
              have : d ≤ d * (K / d) := Nat.le_mul_of_pos_right d hKd1
              nlinarith
            exact_mod_cast hnat
          have hs : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
            have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
            have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt (by positivity)
            nlinarith [Real.sqrt_nonneg (d : ℝ)]
          have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
          have hKdR : (0 : ℝ) < (K / d : ℕ) := by exact_mod_cast hKd1
          calc Real.sqrt (d : ℝ) * (((K : ℝ) / ((d : ℝ) ^ 2)) * ∑ m ∈ Finset.Ioc (K / d) (H / d), (1 : ℝ) / ((m : ℝ) ^ 2))
              ≤ Real.sqrt (d : ℝ) * (((K : ℝ) / ((d : ℝ) ^ 2)) * (2 / ((K / d : ℕ) : ℝ))) := by gcongr
            _ = (2 * Real.sqrt (d : ℝ) * (K : ℝ)) / ((d : ℝ) ^ 2 * ((K / d : ℕ) : ℝ)) := by ring
            _ ≤ (2 * (d : ℝ) * (2 * (d : ℝ) * ((K / d : ℕ) : ℝ))) / ((d : ℝ) ^ 2 * ((K / d : ℕ) : ℝ)) := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                have h1 : 2 * Real.sqrt (d : ℝ) ≤ 2 * (d : ℝ) := by linarith
                exact mul_le_mul h1 hKle (by positivity) (by positivity)
            _ = 4 := by
                field_simp [hdR.ne', hKdR.ne']
                ring
    _ = 4 * ((Nat.divisors q).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma gcd_inv_sqrt_sum_Icc_le {q K : ℕ} (hq : 1 ≤ q) :
    ∑ h ∈ Finset.Icc 1 K, Real.sqrt (Nat.gcd h q : ℝ) / Real.sqrt (h : ℝ) ≤
      2 * ((Nat.divisors q).card : ℝ) * Real.sqrt (K : ℝ) := by
  have h0 := sum_gcd_split hq (Finset.Icc 1 K) (fun h => 1 / Real.sqrt (h : ℝ)) (fun _ _ => by positivity)
  simp only [mul_one_div] at h0
  refine h0.trans ?_
  calc
    ∑ d ∈ q.divisors, Real.sqrt (d : ℝ) * ∑ h ∈ (Finset.Icc 1 K).filter (fun h => d ∣ h), (1 : ℝ) / Real.sqrt (h : ℝ)
      ≤ ∑ _d ∈ q.divisors, (2 * Real.sqrt (K : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
        rw [filter_dvd_Icc d K hd1, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hd1 hxy)]
        have hpull : ∑ m ∈ Finset.Icc 1 (K / d), (1 : ℝ) / Real.sqrt ((d * m : ℕ) : ℝ) =
            (1 / Real.sqrt (d : ℝ)) * ∑ m ∈ Finset.Icc 1 (K / d), (1 : ℝ) / Real.sqrt (m : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
          ring
        rw [hpull]
        have hsd : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hd1)).ne'
        have hcancel : Real.sqrt (d : ℝ) * ((1 / Real.sqrt (d : ℝ)) *
            ∑ m ∈ Finset.Icc 1 (K / d), (1 : ℝ) / Real.sqrt (m : ℝ)) =
            ∑ m ∈ Finset.Icc 1 (K / d), (1 : ℝ) / Real.sqrt (m : ℝ) := by
          field_simp [hsd]
        rw [hcancel]
        calc ∑ m ∈ Finset.Icc 1 (K / d), (1 : ℝ) / Real.sqrt (m : ℝ)
            ≤ 2 * Real.sqrt ((K / d : ℕ) : ℝ) := sum_inv_sqrt_Icc_le (K / d)
          _ ≤ 2 * Real.sqrt (K : ℝ) := by
              gcongr
              exact_mod_cast Nat.div_le_self K d
    _ = 2 * ((Nat.divisors q).card : ℝ) * Real.sqrt (K : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

lemma gcd_three_halves_tail_Ioc_le {q K H : ℕ} (hq : 1 ≤ q) (hK : 1 ≤ K) :
    ∑ h ∈ Finset.Ioc K H, (K : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) / ((h : ℝ) * Real.sqrt (h : ℝ)) ≤
      4 * ((Nat.divisors q).card : ℝ) * Real.sqrt (K : ℝ) := by
  have hrew : ∑ h ∈ Finset.Ioc K H, (K : ℝ) * Real.sqrt (Nat.gcd h q : ℝ) / ((h : ℝ) * Real.sqrt (h : ℝ)) =
      ∑ h ∈ Finset.Ioc K H, Real.sqrt (Nat.gcd h q : ℝ) * ((K : ℝ) / ((h : ℝ) * Real.sqrt (h : ℝ))) := by
    refine Finset.sum_congr rfl fun h _ => by ring
  rw [hrew]
  refine (sum_gcd_split hq (Finset.Ioc K H) (fun h => (K : ℝ) / ((h : ℝ) * Real.sqrt (h : ℝ)))
    (fun _ _ => by positivity)).trans ?_
  calc
    ∑ d ∈ q.divisors, Real.sqrt (d : ℝ) *
        ∑ h ∈ (Finset.Ioc K H).filter (fun h => d ∣ h), (K : ℝ) / ((h : ℝ) * Real.sqrt (h : ℝ))
      ≤ ∑ _d ∈ q.divisors, (4 * Real.sqrt (K : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
        rw [filter_dvd_Ioc d K H hd1, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hd1 hxy)]
        have hpull : ∑ m ∈ Finset.Ioc (K / d) (H / d), (K : ℝ) / (((d * m : ℕ) : ℝ) * Real.sqrt ((d * m : ℕ) : ℝ)) =
            ((K : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) *
              ∑ m ∈ Finset.Ioc (K / d) (H / d), (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
          ring
        rw [hpull]
        have hsd : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hd1)).ne'
        have hsimp : Real.sqrt (d : ℝ) * (((K : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) *
            ∑ m ∈ Finset.Ioc (K / d) (H / d), (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ))) =
            ((K : ℝ) / (d : ℝ)) * ∑ m ∈ Finset.Ioc (K / d) (H / d), (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
          field_simp [hsd]
        rw [hsimp]
        have htail := sum_inv_three_halves_Ioc_le (K / d) (H / d)
        by_cases hKd : K / d = 0
        · simp only [hKd, ite_true] at htail
          have hKlt : K < d := (Nat.div_eq_zero_iff.mp hKd).resolve_left (by omega)
          have hKR : (K : ℝ) ≤ (d : ℝ) := by exact_mod_cast hKlt.le
          have hdiv1 : (K : ℝ) / (d : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hd1)).2 hKR
          have hsK : 1 ≤ Real.sqrt (K : ℝ) := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt (by exact_mod_cast hK)
          rw [hKd]
          calc ((K : ℝ) / (d : ℝ)) * ∑ m ∈ Finset.Ioc 0 (H / d), (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ))
              ≤ ((K : ℝ) / (d : ℝ)) * 3 := by gcongr
            _ ≤ 1 * 3 := by gcongr
            _ ≤ 4 * Real.sqrt (K : ℝ) := by linarith
        · simp only [hKd, ite_false] at htail
          have hKd1 : 1 ≤ K / d := Nat.pos_of_ne_zero hKd
          have hKle : (K : ℝ) ≤ 2 * (d : ℝ) * ((K / d : ℕ) : ℝ) := by
            have hmod := Nat.div_add_mod K d
            have hrem : K % d < d := Nat.mod_lt K hd1
            have hnat : K ≤ 2 * d * (K / d) := by
              have : d ≤ d * (K / d) := Nat.le_mul_of_pos_right d hKd1
              nlinarith
            exact_mod_cast hnat
          have hsq : Real.sqrt (K : ℝ) ≤ Real.sqrt (2 : ℝ) * Real.sqrt (d : ℝ) * Real.sqrt ((K / d : ℕ) : ℝ) := by
            calc Real.sqrt (K : ℝ) ≤ Real.sqrt (2 * (d : ℝ) * ((K / d : ℕ) : ℝ)) := Real.sqrt_le_sqrt hKle
              _ = Real.sqrt (2 * (d : ℝ)) * Real.sqrt ((K / d : ℕ) : ℝ) := Real.sqrt_mul (by positivity) _
              _ = Real.sqrt 2 * Real.sqrt (d : ℝ) * Real.sqrt ((K / d : ℕ) : ℝ) := by rw [Real.sqrt_mul (by norm_num)]
          have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
          have hKdR : (0 : ℝ) < (K / d : ℕ) := by exact_mod_cast hKd1
          have hsKd : (0 : ℝ) < Real.sqrt ((K / d : ℕ) : ℝ) := Real.sqrt_pos.mpr hKdR
          have h1 : (K : ℝ) / ((d : ℝ) * Real.sqrt ((K / d : ℕ) : ℝ)) ≤ 2 * Real.sqrt (K : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            have hmul : (K : ℝ) = Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) := (Real.mul_self_sqrt (by positivity)).symm
            have h2le : Real.sqrt 2 * Real.sqrt (d : ℝ) ≤ 2 * (d : ℝ) := by
              have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd1
              have hsdle : Real.sqrt (d : ℝ) ≤ d := by
                have := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ d)
                nlinarith [Real.sqrt_nonneg (d : ℝ)]
              have hs2le : Real.sqrt 2 ≤ 2 := by
                have := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
                nlinarith [Real.sqrt_nonneg (2 : ℝ)]
              exact mul_le_mul hs2le hsdle (Real.sqrt_nonneg _) (by norm_num)
            have hstep1 : Real.sqrt (K : ℝ) ≤ 2 * (d : ℝ) * Real.sqrt ((K / d : ℕ) : ℝ) := by
              calc Real.sqrt (K : ℝ) ≤ (Real.sqrt 2 * Real.sqrt (d : ℝ)) * Real.sqrt ((K / d : ℕ) : ℝ) := hsq
                _ ≤ (2 * (d : ℝ)) * Real.sqrt ((K / d : ℕ) : ℝ) := mul_le_mul_of_nonneg_right h2le hsKd.le
            calc (K : ℝ) = Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) := hmul
              _ ≤ Real.sqrt (K : ℝ) * (2 * (d : ℝ) * Real.sqrt ((K / d : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hstep1 (Real.sqrt_nonneg _)
              _ = 2 * Real.sqrt (K : ℝ) * ((d : ℝ) * Real.sqrt ((K / d : ℕ) : ℝ)) := by ring
          calc ((K : ℝ) / (d : ℝ)) * ∑ m ∈ Finset.Ioc (K / d) (H / d), (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ))
              ≤ ((K : ℝ) / (d : ℝ)) * (2 / Real.sqrt ((K / d : ℕ) : ℝ)) := by gcongr
            _ = 2 * ((K : ℝ) / ((d : ℝ) * Real.sqrt ((K / d : ℕ) : ℝ))) := by ring
            _ ≤ 2 * (2 * Real.sqrt (K : ℝ)) := by gcongr
            _ = 4 * Real.sqrt (K : ℝ) := by ring
    _ = 4 * ((Nat.divisors q).card : ℝ) * Real.sqrt (K : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

end DivisorApSelbergHooley
