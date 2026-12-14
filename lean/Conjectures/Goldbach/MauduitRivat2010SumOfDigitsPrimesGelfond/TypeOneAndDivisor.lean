import Mathlib
import Conjectures.Goldbach.MauduitRivat2010SumOfDigitsPrimesGelfond.FourierDigits
import Conjectures.Goldbach.MauduitRivat2010SumOfDigitsPrimesGelfond.CosetL2
import Conjectures.Goldbach.MauduitRivat2010SumOfDigitsPrimesGelfond.SumTools

open scoped BigOperators
open Finset

namespace MauduitRivat2010

noncomputable section

-- Elementary divisor bound: d(n) ≤ C * n ^ ε for any ε > 0
lemma divisor_card_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  have h2ε_gt1 : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  set r : ℝ := (2 : ℝ) ^ ε - 1
  have hr_pos : 0 < r := by linarith
  set B : ℝ := max 1 (1 / r) + 1
  have hB_ge1 : 1 ≤ B := by
    have : 1 ≤ max 1 (1 / r) := le_max_left _ _
    linarith
  set P : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε)) + 1
  refine ⟨B ^ P, by positivity, ?_⟩
  intro n hn
  have hnne : n ≠ 0 := by omega
  have hcard_prod : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    have hnat : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
      simpa only [Finsupp.prod, Nat.support_factorization] using Nat.card_divisors hnne
    exact_mod_cast hnat
  have hn_prod : (n : ℝ) ^ ε =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    have hfac : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      have h := Nat.prod_factorization_pow_eq_self hnne
      rw [Finsupp.prod, Nat.support_factorization] at h
      exact h.symm
    have hnR : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
      conv_lhs => rw [hfac]
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun p _ => Nat.cast_pow p _
    have hprod_rpow : ∀ (s : Finset ℕ) (g : ℕ → ℝ), (∀ p ∈ s, 0 ≤ g p) →
        (∏ p ∈ s, g p) ^ ε = ∏ p ∈ s, (g p) ^ ε := by
      intro s g hg
      induction s using Finset.cons_induction with
      | empty => simp [Real.one_rpow]
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons,
          Real.mul_rpow (hg a (Finset.mem_cons_self a s))
            (Finset.prod_nonneg fun p hp => hg p (Finset.mem_cons_of_mem hp)),
          ih (fun p hp => hg p (Finset.mem_cons_of_mem hp))]
    rw [hnR, hprod_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm,
      Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  have hratio : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) ≤
        (if p < P then B else 1) * ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    set e := n.factorization p
    split_ifs with hplt
    · have hpε_ge : 1 + r ≤ (p : ℝ) ^ ε := by
        have h1 : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 (le_of_lt hε)
        linarith
      have hbern : 1 + (e : ℝ) * r ≤ ((p : ℝ) ^ ε) ^ e := by
        calc 1 + (e : ℝ) * r ≤ (1 + r) ^ e := one_add_mul_le_pow (by linarith) e
          _ ≤ ((p : ℝ) ^ ε) ^ e := pow_le_pow_left₀ (by linarith) hpε_ge e
      have hB_ge_1r : 1 / r ≤ B := by
        have : 1 / r ≤ max 1 (1 / r) := le_max_right _ _
        linarith
      have hBr : 1 ≤ B * r := by
        have h1 := mul_le_mul_of_nonneg_right hB_ge_1r (le_of_lt hr_pos)
        rwa [one_div_mul_cancel (ne_of_gt hr_pos)] at h1
      have hlin : ((e + 1 : ℕ) : ℝ) ≤ B * (1 + (e : ℝ) * r) := by
        rw [Nat.cast_add, Nat.cast_one]
        nlinarith [show (0 : ℝ) ≤ (e : ℝ) by positivity]
      exact le_trans hlin (mul_le_mul_of_nonneg_left hbern (by linarith))
    · rw [one_mul]
      have hp_ge : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
        have hceil : Nat.ceil ((2 : ℝ) ^ (1 / ε)) ≤ p := by omega
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
      have hpε_ge2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        have h1 : ((2 : ℝ) ^ (1 / ε)) ^ ε ≤ (p : ℝ) ^ ε :=
          Real.rpow_le_rpow (by positivity) hp_ge (le_of_lt hε)
        have h2 : ((2 : ℝ) ^ (1 / ε)) ^ ε = 2 := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hε), Real.rpow_one]
        linarith
      have hpow_ge : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by
        have hnat : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self (n := e)
        exact_mod_cast hnat
      exact le_trans hpow_ge (pow_le_pow_left₀ (by norm_num) hpε_ge2 e)
  have hprod_le : (n.divisors.card : ℝ) ≤
      (∏ p ∈ n.primeFactors, (if p < P then B else 1)) * (n : ℝ) ^ ε := by
    rw [hcard_prod, hn_prod, ← Finset.prod_mul_distrib]
    have hple : ∀ (s : Finset ℕ) (f g : ℕ → ℝ), (∀ x ∈ s, 0 ≤ f x) → (∀ x ∈ s, f x ≤ g x) →
        ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
      intro s f g hf hfg
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        exact mul_le_mul (hfg a (Finset.mem_cons_self a s))
          (ih (fun x hx => hf x (Finset.mem_cons_of_mem hx)) (fun x hx => hfg x (Finset.mem_cons_of_mem hx)))
          (Finset.prod_nonneg fun x hx => hf x (Finset.mem_cons_of_mem hx))
          (le_trans (hf a (Finset.mem_cons_self a s)) (hfg a (Finset.mem_cons_self a s)))
    exact hple _ _ _ (fun _ _ => by positivity) hratio
  have hB_prod : (∏ p ∈ n.primeFactors, (if p < P then B else 1)) ≤ B ^ P := by
    have h1 : (∏ p ∈ n.primeFactors, (if p < P then B else 1)) =
        ∏ _p ∈ n.primeFactors.filter (· < P), B := by
      rw [← Finset.prod_filter]
    rw [h1, Finset.prod_const]
    have hcard_le : (n.primeFactors.filter (· < P)).card ≤ P := by
      have hsub : n.primeFactors.filter (· < P) ⊆ range P := by
        intro p hp; exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      exact le_trans (Finset.card_le_card hsub) (by simp)
    exact pow_le_pow_right₀ hB_ge1 hcard_le
  exact le_trans hprod_le (mul_le_mul_of_nonneg_right hB_prod (Real.rpow_nonneg (Nat.cast_nonneg n) _))

-- Exact Vaughan's identity for Λ(n)
lemma vaughan_identity {U V n : ℕ} (hV : 1 ≤ V) (hn : 1 ≤ n) :
    ArithmeticFunction.vonMangoldt n =
      (if n ≤ U then ArithmeticFunction.vonMangoldt n else 0) +
      (∑ d ∈ n.divisors.filter (· ≤ V),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ)) -
      (∑ k ∈ n.divisors.filter (· ≤ U),
        ∑ d ∈ (n / k).divisors.filter (· ≤ V),
          ArithmeticFunction.vonMangoldt k * ((ArithmeticFunction.moebius d : ℤ) : ℝ)) -
      (∑ k ∈ n.divisors.filter (fun k => U < k ∧ V < n / k),
        ArithmeticFunction.vonMangoldt k *
          ∑ d ∈ (n / k).divisors.filter (· ≤ V), ((ArithmeticFunction.moebius d : ℤ) : ℝ)) := by
  have hnne : n ≠ 0 := by omega
  -- Key identity: ∑_{k ∣ n} Λ(k) * (∑_{d ∣ n/k, d ≤ V} μ(d)) = ∑_{d ∣ n, d ≤ V} μ(d) * log(n/d)
  have hswap :
      ∑ k ∈ n.divisors,
        ArithmeticFunction.vonMangoldt k *
          ∑ d ∈ (n / k).divisors.filter (· ≤ V), ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
      ∑ d ∈ n.divisors.filter (· ≤ V),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ) := by
    have hlog : ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ m.divisors, ArithmeticFunction.vonMangoldt k = Real.log (m : ℝ) := by
      intro m hm
      have h1 := ArithmeticFunction.vonMangoldt_sum (n := m)
      exact h1
    have hlhs :
        ∑ k ∈ n.divisors,
          ArithmeticFunction.vonMangoldt k *
            ∑ d ∈ (n / k).divisors.filter (· ≤ V), ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
        ∑ d ∈ n.divisors.filter (· ≤ V),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ k ∈ (n / d).divisors, ArithmeticFunction.vonMangoldt k := by
      have hexp1 :
          ∑ k ∈ n.divisors,
            ArithmeticFunction.vonMangoldt k *
              ∑ d ∈ (n / k).divisors.filter (· ≤ V), ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
          ∑ k ∈ n.divisors, ∑ d ∈ n.divisors.filter (· ≤ V),
            if k * d ∣ n then ArithmeticFunction.vonMangoldt k * ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkdvd : k ∣ n := (Nat.mem_divisors.mp hk).1
        have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkdvd (by omega)
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hd_dvd, _⟩, hdV⟩
          have hkd : k * d ∣ n := by
            rcases hd_dvd with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            have hkm := Nat.mul_div_cancel' hkdvd
            calc n = k * (n / k) := hkm.symm
              _ = k * (d * c) := by rw [hc]
              _ = k * d * c := by ring
          exact ⟨⟨⟨dvd_trans (dvd_mul_left d k) hkd, hnne⟩, hdV⟩, hkd⟩
        · rintro ⟨⟨⟨_, _⟩, hdV⟩, hkd⟩
          refine ⟨⟨?_, by exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hkdvd) hkpos)⟩, hdV⟩
          rcases hkd with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          have h1 : k * (n / k) = k * (d * c) := by rw [Nat.mul_div_cancel' hkdvd, hc]; ring
          exact Nat.eq_of_mul_eq_mul_left hkpos h1
      have hexp2 :
          ∑ d ∈ n.divisors.filter (· ≤ V),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ k ∈ (n / d).divisors, ArithmeticFunction.vonMangoldt k =
          ∑ d ∈ n.divisors.filter (· ≤ V), ∑ k ∈ n.divisors,
            if k * d ∣ n then ArithmeticFunction.vonMangoldt k * ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hddvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hddvd (by omega)
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => mul_comm _ _)
        ext k
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨hk_dvd, _⟩
          have hkd : k * d ∣ n := by
            rcases hk_dvd with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            have hdm := Nat.mul_div_cancel' hddvd
            calc n = d * (n / d) := hdm.symm
              _ = d * (k * c) := by rw [hc]
              _ = k * d * c := by ring
          exact ⟨⟨dvd_trans (dvd_mul_right k d) hkd, hnne⟩, hkd⟩
        · rintro ⟨⟨_, _⟩, hkd⟩
          refine ⟨?_, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hddvd) hdpos)⟩
          rcases hkd with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          have h1 : d * (n / d) = d * (k * c) := by rw [Nat.mul_div_cancel' hddvd, hc]; ring
          exact Nat.eq_of_mul_eq_mul_left hdpos h1
      rw [hexp1, Finset.sum_comm, ← hexp2]
    rw [hlhs]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hddvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hddvd (by omega)
    have hnd_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hddvd) hdpos
    rw [hlog (n / d) hnd_pos]
  -- Split n.divisors into (k ≤ U), (U < k ∧ n/k ≤ V), (U < k ∧ V < n/k)
  have hsplit :
      ∑ k ∈ n.divisors,
        ArithmeticFunction.vonMangoldt k *
          ∑ d ∈ (n / k).divisors.filter (· ≤ V), ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
      (∑ k ∈ n.divisors.filter (· ≤ U),
        ArithmeticFunction.vonMangoldt k *
          ∑ d ∈ (n / k).divisors.filter (· ≤ V), ((ArithmeticFunction.moebius d : ℤ) : ℝ)) +
      (∑ k ∈ n.divisors.filter (fun k => U < k ∧ n / k ≤ V),
        ArithmeticFunction.vonMangoldt k *
          ∑ d ∈ (n / k).divisors.filter (· ≤ V), ((ArithmeticFunction.moebius d : ℤ) : ℝ)) +
      (∑ k ∈ n.divisors.filter (fun k => U < k ∧ V < n / k),
        ArithmeticFunction.vonMangoldt k *
          ∑ d ∈ (n / k).divisors.filter (· ≤ V), ((ArithmeticFunction.moebius d : ℤ) : ℝ)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not n.divisors (· ≤ U)
      (fun k => ArithmeticFunction.vonMangoldt k *
        ∑ d ∈ (n / k).divisors.filter (· ≤ V), ((ArithmeticFunction.moebius d : ℤ) : ℝ))).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (n.divisors.filter (fun k => ¬ k ≤ U))
      (fun k => n / k ≤ V)
      (fun k => ArithmeticFunction.vonMangoldt k *
        ∑ d ∈ (n / k).divisors.filter (· ≤ V), ((ArithmeticFunction.moebius d : ℤ) : ℝ))).symm
    rw [h1, h2, ← add_assoc]
    congr 1
    · congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_filter, not_le, and_assoc]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_filter, not_le, and_assoc]
  -- Evaluate the middle sum: for n/k ≤ V, filter (· ≤ V) is all of (n/k).divisors, so ∑ μ(d) = [n/k = 1] = [k = n]
  have hmid :
      ∑ k ∈ n.divisors.filter (fun k => U < k ∧ n / k ≤ V),
        ArithmeticFunction.vonMangoldt k *
          ∑ d ∈ (n / k).divisors.filter (· ≤ V), ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
      if U < n then ArithmeticFunction.vonMangoldt n else 0 := by
    have hterm : ∀ k ∈ n.divisors.filter (fun k => U < k ∧ n / k ≤ V),
        ArithmeticFunction.vonMangoldt k *
          ∑ d ∈ (n / k).divisors.filter (· ≤ V), ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
        if k = n then ArithmeticFunction.vonMangoldt n else 0 := by
      intro k hk
      simp only [Finset.mem_filter, Nat.mem_divisors] at hk
      have hkdvd : k ∣ n := hk.1.1
      have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkdvd (by omega)
      have hnk_pos : 0 < n / k := Nat.div_pos (Nat.le_of_dvd (by omega) hkdvd) hkpos
      have hall : (n / k).divisors.filter (· ≤ V) = (n / k).divisors := by
        refine Finset.filter_true_of_mem fun d hd => ?_
        have hd_le : d ≤ n / k := Nat.le_of_dvd hnk_pos (Nat.mem_divisors.mp hd).1
        omega
      rw [hall]
      have hmu : ∑ d ∈ (n / k).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
          if n / k = 1 then 1 else 0 := by
        have hZ : ∑ d ∈ (n / k).divisors, (ArithmeticFunction.moebius d : ℤ) =
            if n / k = 1 then 1 else 0 := by
          have h1 := congrArg (fun f : ArithmeticFunction ℤ => f (n / k))
            ArithmeticFunction.moebius_mul_coe_zeta
          rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h1
          exact h1
        have hR : ((∑ d ∈ (n / k).divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℝ) =
            ((if n / k = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast hZ
        rw [Int.cast_sum] at hR
        split_ifs at hR ⊢ <;> simpa using hR
      rw [hmu]
      have hiff : n / k = 1 ↔ k = n := by
        constructor
        · intro h1
          have h2 := Nat.mul_div_cancel' hkdvd
          rw [h1, mul_one] at h2; exact h2
        · intro h1; subst h1; exact Nat.div_self (by omega)
      by_cases hkn : k = n
      · subst hkn; simp [hiff]
      · have hne : n / k ≠ 1 := fun h => hkn (hiff.mp h)
        simp [hkn, hne]
    rw [Finset.sum_congr rfl hterm]
    by_cases hUn : U < n
    · have hn_mem : n ∈ n.divisors.filter (fun k => U < k ∧ n / k ≤ V) := by
        simp only [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨dvd_rfl, hnne⟩, hUn, ?_⟩
        rw [Nat.div_self (by omega)]
        exact hV
      simp [hUn, hn_mem]
    · have hnot : n ∉ n.divisors.filter (fun k => U < k ∧ n / k ≤ V) := by
        simp only [Finset.mem_filter]; omega
      simp [hUn, hnot]
  have h1st :
      ∑ k ∈ n.divisors.filter (· ≤ U),
        ArithmeticFunction.vonMangoldt k *
          ∑ d ∈ (n / k).divisors.filter (· ≤ V), ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
      ∑ k ∈ n.divisors.filter (· ≤ U),
        ∑ d ∈ (n / k).divisors.filter (· ≤ V),
          ArithmeticFunction.vonMangoldt k * ((ArithmeticFunction.moebius d : ℤ) : ℝ) :=
    Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  have hU_split : ArithmeticFunction.vonMangoldt n =
      (if n ≤ U then ArithmeticFunction.vonMangoldt n else 0) +
      (if U < n then ArithmeticFunction.vonMangoldt n else 0) := by
    by_cases hle : n ≤ U
    · simp [hle, not_lt.mpr hle]
    · simp [hle, lt_of_not_ge hle]
  linarith

-- Elementary Abel summation for ∑_{m=1}^M (log m) * g m
lemma abel_log_sum_le (g : ℕ → ℂ) {M : ℕ} (hM : 1 ≤ M) {B : ℝ} (hB : 0 ≤ B)
    (hg0 : ‖g 0‖ ≤ 1)
    (hpref : ∀ M' ≤ M + 1, ‖∑ m ∈ range M', g m‖ ≤ B) :
    ‖∑ m ∈ Finset.Icc 1 M, (Real.log (m : ℝ) : ℂ) * g m‖ ≤
      2 * Real.log (M : ℝ) * (B + 1) := by
  let S : ℕ → ℂ := fun k => ∑ m ∈ Finset.Icc 1 k, g m
  have hS_bd : ∀ k ≤ M, ‖S k‖ ≤ B + 1 := by
    intro k hk
    have hsplit : range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0not : (0 : ℕ) ∉ Finset.Icc 1 k := by simp
    have hsum_eq : ∑ m ∈ range (k + 1), g m = g 0 + S k := by
      rw [hsplit, Finset.sum_insert h0not]
    have hSk_eq : S k = (∑ m ∈ range (k + 1), g m) - g 0 := by rw [hsum_eq]; ring
    rw [hSk_eq]
    calc ‖(∑ m ∈ range (k + 1), g m) - g 0‖
        ≤ ‖∑ m ∈ range (k + 1), g m‖ + ‖g 0‖ := norm_sub_le _ _
      _ ≤ B + 1 := add_le_add (hpref (k + 1) (by omega)) hg0
  have habel : ∀ N : ℕ, 1 ≤ N →
      ∑ m ∈ Finset.Icc 1 N, (Real.log (m : ℝ) : ℂ) * g m =
      (Real.log (N : ℝ) : ℂ) * S N -
        ∑ k ∈ Finset.Ico 1 N, ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) : ℝ) : ℂ) * S k := by
    intro N hN
    induction N with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0; simp [S]
      · have hn1 : 1 ≤ n := by omega
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIco : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hSn1 : S (n + 1) = g (n + 1) + S n := by
          simp only [S, hIcc, Finset.sum_insert (by simp : n + 1 ∉ Finset.Icc 1 n)]
        rw [hIcc, Finset.sum_insert (by simp : n + 1 ∉ Finset.Icc 1 n), ih hn1,
          hIco, Finset.sum_insert (by simp : n ∉ Finset.Ico 1 n), hSn1]
        push_cast
        ring
  rw [habel M hM]
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have htele_gen : ∀ K : ℕ, 1 ≤ K →
      ∑ k ∈ Finset.Ico 1 K, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) = Real.log (K : ℝ) := by
    intro K hK
    induction K with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hn1 : 1 ≤ n := by omega
        have hIco : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp : n ∉ Finset.Ico 1 n), ih hn1]
        ring
  have htele : ∑ k ∈ Finset.Ico 1 M, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) = Real.log (M : ℝ) :=
    htele_gen M hM
  have hsum_bd :
      ‖∑ k ∈ Finset.Ico 1 M, ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) : ℝ) : ℂ) * S k‖ ≤
        Real.log (M : ℝ) * (B + 1) := by
    calc _ ≤ ∑ k ∈ Finset.Ico 1 M,
            ‖((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) : ℝ) : ℂ) * S k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico 1 M, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * (B + 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [Finset.mem_Ico] at hk
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hdiff_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
            have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
            linarith [Real.log_le_log hkpos hle]
          rw [abs_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_left (hS_bd k (by omega)) hdiff_nn
      _ = (∑ k ∈ Finset.Ico 1 M, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) * (B + 1) :=
          (Finset.sum_mul _ _ _).symm
      _ = Real.log (M : ℝ) * (B + 1) := by rw [htele]
  calc ‖(Real.log (M : ℝ) : ℂ) * S M -
          ∑ k ∈ Finset.Ico 1 M, ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) : ℝ) : ℂ) * S k‖
      ≤ ‖(Real.log (M : ℝ) : ℂ) * S M‖ +
          ‖∑ k ∈ Finset.Ico 1 M, ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) : ℝ) : ℂ) * S k‖ :=
        norm_sub_le _ _
    _ ≤ Real.log (M : ℝ) * (B + 1) + Real.log (M : ℝ) * (B + 1) := by
        apply add_le_add _ hsum_bd
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogM_nn]
        exact mul_le_mul_of_nonneg_left (hS_bd M le_rfl) hlogM_nn
    _ = 2 * Real.log (M : ℝ) * (B + 1) := by ring


-- Vaughan decomposition of ∑_{n=1}^N Λ(n) * f(n) into Type I + Type II
lemma vaughan_sum_bound (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {U V N : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hUVN : U * V ≤ N)
    {B₁ : ℝ} (hB₁ : 0 ≤ B₁)
    (hType1 : ∀ d ∈ Finset.Icc 1 (U * V), ∀ M' ≤ N / d + 1, ‖∑ m ∈ range M', f (d * m)‖ ≤ B₁) :
    ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * f n‖ ≤
      (U : ℝ) * Real.log (N : ℝ) +
      3 * ((U * V : ℕ) : ℝ) * Real.log (N : ℝ) * (B₁ + 1) +
      ‖∑ k ∈ Finset.Ioc U (N / V), (ArithmeticFunction.vonMangoldt k : ℂ) *
        ∑ l ∈ Finset.Ioc V (N / k),
          ((∑ d ∈ l.divisors.filter (· ≤ V), (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ) * f (k * l)‖ := by
  have hN1 : 1 ≤ N := by nlinarith
  have hU_le_N : U ≤ N := by nlinarith
  have hV_le_N : V ≤ N := by nlinarith
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hmu_le1 : ∀ d : ℕ, ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
    intro d
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  -- Expand using vaughan_identity pointwise
  have hpoint : ∀ n ∈ Finset.Icc 1 N,
      (ArithmeticFunction.vonMangoldt n : ℂ) * f n =
      ((if n ≤ U then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * f n) +
      ((∑ d ∈ n.divisors.filter (· ≤ V),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ)) * f n) -
      ((∑ k ∈ n.divisors.filter (· ≤ U),
        ∑ d ∈ (n / k).divisors.filter (· ≤ V),
          (ArithmeticFunction.vonMangoldt k : ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ)) * f n) -
      ((∑ k ∈ n.divisors.filter (fun k => U < k ∧ V < n / k),
        (ArithmeticFunction.vonMangoldt k : ℂ) *
          ∑ d ∈ (n / k).divisors.filter (· ≤ V), ((ArithmeticFunction.moebius d : ℤ) : ℂ)) * f n) := by
    intro n hn
    have hv := vaughan_identity (U := U) (V := V) hV (Finset.mem_Icc.mp hn).1
    have hvC : (ArithmeticFunction.vonMangoldt n : ℂ) =
        (if n ≤ U then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) +
        (∑ d ∈ n.divisors.filter (· ≤ V),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ)) -
        (∑ k ∈ n.divisors.filter (· ≤ U),
          ∑ d ∈ (n / k).divisors.filter (· ≤ V),
            (ArithmeticFunction.vonMangoldt k : ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ)) -
        (∑ k ∈ n.divisors.filter (fun k => U < k ∧ V < n / k),
          (ArithmeticFunction.vonMangoldt k : ℂ) *
            ∑ d ∈ (n / k).divisors.filter (· ≤ V), ((ArithmeticFunction.moebius d : ℤ) : ℂ)) := by
      have h := congrArg (fun x : ℝ => (x : ℂ)) hv
      simpa only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_intCast, apply_ite Complex.ofReal, Complex.ofReal_zero] using h
    conv_lhs => rw [hvC]
    ring
  rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  -- Term 0: n ≤ U
  have hT0 : ‖∑ n ∈ Finset.Icc 1 N, (if n ≤ U then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * f n‖ ≤
      (U : ℝ) * Real.log (N : ℝ) := by
    calc _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖(if n ≤ U then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * f n‖ :=
            norm_sum_le _ _
      _ = ∑ n ∈ (Finset.Icc 1 N).filter (· ≤ U), ‖(ArithmeticFunction.vonMangoldt n : ℂ) * f n‖ := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
      _ ≤ ∑ _n ∈ Finset.Icc 1 U, Real.log (N : ℝ) := by
            have hfilt : (Finset.Icc 1 N).filter (· ≤ U) = Finset.Icc 1 U := by
              ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
            rw [hfilt]
            refine Finset.sum_le_sum fun n hn => ?_
            simp only [Finset.mem_Icc] at hn
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            calc ArithmeticFunction.vonMangoldt n * ‖f n‖
                ≤ ArithmeticFunction.vonMangoldt n * 1 :=
                  mul_le_mul_of_nonneg_left (hf n) ArithmeticFunction.vonMangoldt_nonneg
              _ = ArithmeticFunction.vonMangoldt n := mul_one _
              _ ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
              _ ≤ Real.log (N : ℝ) := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast (by omega : n ≤ N))
      _ = (U : ℝ) * Real.log (N : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, show U + 1 - 1 = U by omega, nsmul_eq_mul]
  -- Term 1: ∑_{n=1}^N ∑_{d ∣ n, d ≤ V} μ(d) log(n/d) f(n) = ∑_{d=1}^V μ(d) ∑_{m=1}^{N/d} log m * f(d * m)
  have hT1_eq :
      ∑ n ∈ Finset.Icc 1 N,
        (∑ d ∈ n.divisors.filter (· ≤ V),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ)) * f n =
      ∑ d ∈ Finset.Icc 1 V, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 (N / d), (Real.log (m : ℝ) : ℂ) * f (d * m) := by
    have h1 : ∀ n ∈ Finset.Icc 1 N,
        (∑ d ∈ n.divisors.filter (· ≤ V),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ)) * f n =
        ∑ d ∈ Finset.Icc 1 V,
          if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ) * f n else 0 := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hd, _⟩, hdV⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), hdV⟩, hd⟩
      · rintro ⟨⟨_, hdV⟩, hd⟩; exact ⟨⟨hd, by omega⟩, hdV⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_Icc] at hd
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) (by omega), Nat.div_le_div_right hn.1.2⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
      calc n₁ = d * (n₁ / d) := (Nat.mul_div_cancel' hn₁.2).symm
        _ = d * (n₂ / d) := by rw [heq]
        _ = n₂ := Nat.mul_div_cancel' hn₂.2
    · intro m hm; simp only [Finset.mem_Icc] at hm
      refine ⟨d * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, dvd_mul_right d m⟩,
        Nat.mul_div_cancel_left m (by omega)⟩
      exact le_trans (Nat.mul_le_mul_left d hm.2) (Nat.mul_div_le N d)
    · intro n hn
      simp only [Finset.mem_filter] at hn
      rw [Nat.mul_div_cancel' hn.2]; ring
  have hT1 :
      ‖∑ n ∈ Finset.Icc 1 N,
        (∑ d ∈ n.divisors.filter (· ≤ V),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ)) * f n‖ ≤
      2 * ((U * V : ℕ) : ℝ) * Real.log (N : ℝ) * (B₁ + 1) := by
    rw [hT1_eq]
    calc _ ≤ ∑ d ∈ Finset.Icc 1 V,
            ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
              ∑ m ∈ Finset.Icc 1 (N / d), (Real.log (m : ℝ) : ℂ) * f (d * m)‖ := norm_sum_le _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 V, 2 * Real.log (N : ℝ) * (B₁ + 1) := by
            refine Finset.sum_le_sum fun d hd => ?_
            simp only [Finset.mem_Icc] at hd
            have hd_UV : d ∈ Finset.Icc 1 (U * V) := Finset.mem_Icc.mpr ⟨hd.1, by nlinarith⟩
            have hNd_pos : 1 ≤ N / d := Nat.div_pos (by nlinarith) (by omega)
            rw [norm_mul]
            have habel := abel_log_sum_le (fun m => f (d * m)) hNd_pos hB₁ (hf 0)
              (fun M' hM' => hType1 d hd_UV M' hM')
            have hlog_le : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
              Real.log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self N d)
            calc ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ *
                  ‖∑ m ∈ Finset.Icc 1 (N / d), (Real.log (m : ℝ) : ℂ) * f (d * m)‖
                ≤ 1 * (2 * Real.log ((N / d : ℕ) : ℝ) * (B₁ + 1)) :=
                  mul_le_mul (hmu_le1 d) habel (norm_nonneg _) zero_le_one
              _ = 2 * Real.log ((N / d : ℕ) : ℝ) * (B₁ + 1) := one_mul _
              _ ≤ 2 * Real.log (N : ℝ) * (B₁ + 1) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) (by linarith)
      _ = (V : ℝ) * (2 * Real.log (N : ℝ) * (B₁ + 1)) := by
            rw [Finset.sum_const, Nat.card_Icc, show V + 1 - 1 = V by omega, nsmul_eq_mul]
      _ ≤ ((U * V : ℕ) : ℝ) * (2 * Real.log (N : ℝ) * (B₁ + 1)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast (show V ≤ U * V by nlinarith)
      _ = 2 * ((U * V : ℕ) : ℝ) * Real.log (N : ℝ) * (B₁ + 1) := by ring
  -- Term 2: group by t = k * d ≤ U * V
  let aCoeff : ℕ → ℂ := fun t =>
    ∑ k ∈ t.divisors.filter (fun k => k ≤ U ∧ t / k ≤ V),
      (ArithmeticFunction.vonMangoldt k : ℂ) * ((ArithmeticFunction.moebius (t / k) : ℤ) : ℂ)
  have ha_bd : ∀ t ∈ Finset.Icc 1 (U * V), ‖aCoeff t‖ ≤ Real.log (N : ℝ) := by
    intro t ht
    simp only [Finset.mem_Icc] at ht
    calc ‖aCoeff t‖
        ≤ ∑ k ∈ t.divisors.filter (fun k => k ≤ U ∧ t / k ≤ V),
            ‖(ArithmeticFunction.vonMangoldt k : ℂ) * ((ArithmeticFunction.moebius (t / k) : ℤ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ t.divisors, ArithmeticFunction.vonMangoldt k := by
          refine le_trans (Finset.sum_le_sum fun k _ => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          calc ArithmeticFunction.vonMangoldt k * ‖((ArithmeticFunction.moebius (t / k) : ℤ) : ℂ)‖
              ≤ ArithmeticFunction.vonMangoldt k * 1 :=
                mul_le_mul_of_nonneg_left (hmu_le1 _) ArithmeticFunction.vonMangoldt_nonneg
            _ = ArithmeticFunction.vonMangoldt k := mul_one _
      _ = Real.log (t : ℝ) := ArithmeticFunction.vonMangoldt_sum
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by exact_mod_cast (by omega : 0 < t)) (by exact_mod_cast (by omega : t ≤ N))
  have hT2_eq :
      ∑ n ∈ Finset.Icc 1 N,
        (∑ k ∈ n.divisors.filter (· ≤ U),
          ∑ d ∈ (n / k).divisors.filter (· ≤ V),
            (ArithmeticFunction.vonMangoldt k : ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ)) * f n =
      ∑ t ∈ Finset.Icc 1 (U * V), aCoeff t * ∑ m ∈ Finset.Icc 1 (N / t), f (t * m) := by
    have hinner : ∀ n ∈ Finset.Icc 1 N,
        ∑ k ∈ n.divisors.filter (· ≤ U),
          ∑ d ∈ (n / k).divisors.filter (· ≤ V),
            (ArithmeticFunction.vonMangoldt k : ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ) =
        ∑ t ∈ Finset.Icc 1 (U * V), if t ∣ n then aCoeff t else 0 := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      -- Both sides equal ∑ k ∈ Icc 1 U, ∑ d ∈ Icc 1 V, if k * d ∣ n then Λ(k) μ(d) else 0
      have hlhs :
          ∑ k ∈ n.divisors.filter (· ≤ U),
            ∑ d ∈ (n / k).divisors.filter (· ≤ V),
              (ArithmeticFunction.vonMangoldt k : ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ) =
          ∑ k ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 V,
            if k * d ∣ n then (ArithmeticFunction.vonMangoldt k : ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
        rw [Finset.sum_comm]
        have hstep1 :
            ∑ k ∈ n.divisors.filter (· ≤ U),
              ∑ d ∈ (n / k).divisors.filter (· ≤ V),
                (ArithmeticFunction.vonMangoldt k : ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ) =
            ∑ k ∈ Finset.Icc 1 U,
              if k ∣ n then
                ∑ d ∈ Finset.Icc 1 V,
                  if k * d ∣ n then (ArithmeticFunction.vonMangoldt k : ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0
              else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun k hk => ?_
          · ext k; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hkd, _⟩, hkU⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hkd (by omega), hkU⟩, hkd⟩
            · rintro ⟨⟨_, hkU⟩, hkd⟩; exact ⟨⟨hkd, by omega⟩, hkU⟩
          · simp only [Finset.mem_filter] at hk
            have hkd : k ∣ n := hk.2
            have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkd (by omega)
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hdd, _⟩, hdV⟩
              have hkd' : k * d ∣ n := by
                rcases hdd with ⟨c, hc⟩
                exact ⟨c, by calc n = k * (n / k) := (Nat.mul_div_cancel' hkd).symm
                  _ = k * (d * c) := by rw [hc]
                  _ = k * d * c := by ring⟩
              exact ⟨⟨Nat.pos_of_dvd_of_pos hdd (Nat.div_pos (Nat.le_of_dvd (by omega) hkd) hkpos), hdV⟩, hkd'⟩
            · rintro ⟨⟨_, hdV⟩, hkd'⟩
              refine ⟨⟨?_, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hkd) hkpos)⟩, hdV⟩
              rcases hkd' with ⟨c, hc⟩
              refine ⟨c, Nat.eq_of_mul_eq_mul_left hkpos ?_⟩
              rw [Nat.mul_div_cancel' hkd, hc]; ring
        rw [hstep1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hkd : k ∣ n
        · simp [hkd]
        · simp only [hkd, ite_false]
          symm
          refine Finset.sum_eq_zero fun d _ => ?_
          have hnd : ¬ k * d ∣ n := fun h => hkd (dvd_trans (dvd_mul_right k d) h)
          simp [hnd]
      have hrhs :
          ∑ t ∈ Finset.Icc 1 (U * V), (if t ∣ n then aCoeff t else 0) =
          ∑ k ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 V,
            if k * d ∣ n then (ArithmeticFunction.vonMangoldt k : ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
        have hre : ∀ t ∈ Finset.Icc 1 (U * V),
            (if t ∣ n then aCoeff t else 0) =
            ∑ k ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 V,
              if k * d = t ∧ k * d ∣ n then (ArithmeticFunction.vonMangoldt k : ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
          intro t ht
          simp only [Finset.mem_Icc] at ht
          by_cases htd : t ∣ n
          · simp only [htd, ite_true, aCoeff]
            have h1 : ∀ k ∈ Finset.Icc 1 U,
                ∑ d ∈ Finset.Icc 1 V,
                  (if k * d = t ∧ k * d ∣ n then (ArithmeticFunction.vonMangoldt k : ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) =
                if k ∣ t ∧ t / k ≤ V then (ArithmeticFunction.vonMangoldt k : ℂ) * ((ArithmeticFunction.moebius (t / k) : ℤ) : ℂ) else 0 := by
              intro k hk
              simp only [Finset.mem_Icc] at hk
              by_cases hcond : k ∣ t ∧ t / k ≤ V
              · simp only [hcond, and_self, ite_true]
                have htk_mem : t / k ∈ Finset.Icc 1 V :=
                  Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hcond.1) (by omega), hcond.2⟩
                rw [Finset.sum_eq_single (t / k)]
                · rw [Nat.mul_div_cancel' hcond.1]; simp [htd]
                · intro d _ hne
                  have hne' : k * d ≠ t := by
                    intro heq; apply hne
                    have : k * d / k = t / k := congrArg (· / k) heq
                    rwa [Nat.mul_div_cancel_left d (by omega)] at this
                  simp [hne']
                · intro hnot; exact (hnot htk_mem).elim
              · simp only [hcond, ite_false]
                refine Finset.sum_eq_zero fun d hd => ?_
                simp only [Finset.mem_Icc] at hd
                have hnot : ¬ (k * d = t ∧ k * d ∣ n) := by
                  rintro ⟨heq, _⟩
                  apply hcond
                  refine ⟨⟨d, heq.symm⟩, ?_⟩
                  rw [← heq, Nat.mul_div_cancel_left d (by omega)]; exact hd.2
                simp [hnot]
            rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext k; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hkt, _⟩, hkU, htkV⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hkt (by omega), hkU⟩, hkt, htkV⟩
            · rintro ⟨⟨_, hkU⟩, hkt, htkV⟩; exact ⟨⟨hkt, by omega⟩, hkU, htkV⟩
          · simp only [htd, ite_false]
            symm
            refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun d _ => ?_
            have hnot : ¬ (k * d = t ∧ k * d ∣ n) := by rintro ⟨rfl, h⟩; exact htd h
            simp [hnot]
        rw [Finset.sum_congr rfl hre, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d hd => ?_
        simp only [Finset.mem_Icc] at hk hd
        have hkd_mem : k * d ∈ Finset.Icc 1 (U * V) :=
          Finset.mem_Icc.mpr ⟨by nlinarith, Nat.mul_le_mul hk.2 hd.2⟩
        rw [Finset.sum_eq_single (k * d)]
        · simp
        · intro t _ hne; simp [Ne.symm hne]
        · intro hnot; exact (hnot hkd_mem).elim
      rw [hlhs, hrhs]
    have hre1 : ∀ n ∈ Finset.Icc 1 N,
        (∑ k ∈ n.divisors.filter (· ≤ U),
          ∑ d ∈ (n / k).divisors.filter (· ≤ V),
            (ArithmeticFunction.vonMangoldt k : ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ)) * f n =
        ∑ t ∈ Finset.Icc 1 (U * V), if t ∣ n then aCoeff t * f n else 0 := by
      intro n hn
      rw [hinner n hn, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl hre1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Finset.mem_Icc] at ht
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun n _ => n / t) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) (by omega), Nat.div_le_div_right hn.1.2⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
      calc n₁ = t * (n₁ / t) := (Nat.mul_div_cancel' hn₁.2).symm
        _ = t * (n₂ / t) := by rw [heq]
        _ = n₂ := Nat.mul_div_cancel' hn₂.2
    · intro m hm; simp only [Finset.mem_Icc] at hm
      refine ⟨t * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, dvd_mul_right t m⟩,
        Nat.mul_div_cancel_left m (by omega)⟩
      exact le_trans (Nat.mul_le_mul_left t hm.2) (Nat.mul_div_le N t)
    · intro n hn
      simp only [Finset.mem_filter] at hn
      rw [Nat.mul_div_cancel' hn.2]
  have hT2 :
      ‖∑ n ∈ Finset.Icc 1 N,
        (∑ k ∈ n.divisors.filter (· ≤ U),
          ∑ d ∈ (n / k).divisors.filter (· ≤ V),
            (ArithmeticFunction.vonMangoldt k : ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ)) * f n‖ ≤
      ((U * V : ℕ) : ℝ) * Real.log (N : ℝ) * (B₁ + 1) := by
    rw [hT2_eq]
    calc _ ≤ ∑ t ∈ Finset.Icc 1 (U * V), ‖aCoeff t * ∑ m ∈ Finset.Icc 1 (N / t), f (t * m)‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ Finset.Icc 1 (U * V), Real.log (N : ℝ) * (B₁ + 1) := by
            refine Finset.sum_le_sum fun t ht => ?_
            rw [norm_mul]
            have hsum_m : ‖∑ m ∈ Finset.Icc 1 (N / t), f (t * m)‖ ≤ B₁ + 1 := by
              have hsp_gen : ∀ m0 : ℕ, range (m0 + 1) = insert 0 (Finset.Icc 1 m0) := by
                intro m0; ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
              have hsp : range (N / t + 1) = insert 0 (Finset.Icc 1 (N / t)) := hsp_gen (N / t)
              have heq : ∑ m ∈ Finset.Icc 1 (N / t), f (t * m) =
                  (∑ m ∈ range (N / t + 1), f (t * m)) - f 0 := by
                rw [hsp, Finset.sum_insert (by simp)]; simp
              rw [heq]
              exact le_trans (norm_sub_le _ _) (add_le_add (hType1 t ht (N / t + 1) le_rfl) (hf 0))
            exact mul_le_mul (ha_bd t ht) hsum_m (norm_nonneg _) hlogN_nn
      _ = ((U * V : ℕ) : ℝ) * Real.log (N : ℝ) * (B₁ + 1) := by
            rw [Finset.sum_const, Nat.card_Icc, show U * V + 1 - 1 = U * V by omega, nsmul_eq_mul]; ring
  -- Term 3: rewrite as double sum over k ∈ Ioc U (N/V), l ∈ Ioc V (N/k)
  have hT3_eq :
      ∑ n ∈ Finset.Icc 1 N,
        (∑ k ∈ n.divisors.filter (fun k => U < k ∧ V < n / k),
          (ArithmeticFunction.vonMangoldt k : ℂ) *
            ∑ d ∈ (n / k).divisors.filter (· ≤ V), ((ArithmeticFunction.moebius d : ℤ) : ℂ)) * f n =
      ∑ k ∈ Finset.Ioc U (N / V), (ArithmeticFunction.vonMangoldt k : ℂ) *
        ∑ l ∈ Finset.Ioc V (N / k),
          ((∑ d ∈ l.divisors.filter (· ≤ V), (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ) * f (k * l) := by
    have hre : ∀ n ∈ Finset.Icc 1 N,
        (∑ k ∈ n.divisors.filter (fun k => U < k ∧ V < n / k),
          (ArithmeticFunction.vonMangoldt k : ℂ) *
            ∑ d ∈ (n / k).divisors.filter (· ≤ V), ((ArithmeticFunction.moebius d : ℤ) : ℂ)) * f n =
        ∑ k ∈ Finset.Ioc U (N / V),
          if k ∣ n ∧ V < n / k then
            (ArithmeticFunction.vonMangoldt k : ℂ) *
              (((∑ d ∈ (n / k).divisors.filter (· ≤ V), (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ) * f n)
          else 0 := by
      intro n hn
      simp only [Finset.mem_Icc] at hn
      rw [Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun k _ => ?_
      · ext k; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨hkd, _⟩, hkU, hnkV⟩
          have hk_le : k ≤ N / V := by
            rw [Nat.le_div_iff_mul_le (by omega)]
            have h1 : k * V ≤ k * (n / k) := Nat.mul_le_mul_left k (by omega)
            rw [Nat.mul_div_cancel' hkd] at h1; omega
          exact ⟨⟨hkU, hk_le⟩, hkd, hnkV⟩
        · rintro ⟨⟨hkU, _⟩, hkd, hnkV⟩
          exact ⟨⟨hkd, by omega⟩, hkU, hnkV⟩
      · rw [Int.cast_sum]; ring
    rw [Finset.sum_congr rfl hre, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ioc] at hk
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun n _ => n / k) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hn ⊢
      exact ⟨hn.2.2, Nat.div_le_div_right hn.1.2⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter] at hn₁ hn₂
      calc n₁ = k * (n₁ / k) := (Nat.mul_div_cancel' hn₁.2.1).symm
        _ = k * (n₂ / k) := by rw [heq]
        _ = n₂ := Nat.mul_div_cancel' hn₂.2.1
    · intro l hl; simp only [Finset.mem_Ioc] at hl
      refine ⟨k * l, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩,
        dvd_mul_right k l, by rw [Nat.mul_div_cancel_left l (by omega)]; exact hl.1⟩,
        Nat.mul_div_cancel_left l (by omega)⟩
      exact le_trans (Nat.mul_le_mul_left k hl.2) (Nat.mul_div_le N k)
    · intro n hn
      simp only [Finset.mem_filter] at hn
      rw [Nat.mul_div_cancel' hn.2.1]
  rw [hT3_eq]
  have htri1 := norm_sub_le
    ((∑ n ∈ Finset.Icc 1 N, (if n ≤ U then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * f n) +
     (∑ n ∈ Finset.Icc 1 N, (∑ d ∈ n.divisors.filter (· ≤ V),
       ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ)) * f n) -
     (∑ n ∈ Finset.Icc 1 N, (∑ k ∈ n.divisors.filter (· ≤ U), ∑ d ∈ (n / k).divisors.filter (· ≤ V),
       (ArithmeticFunction.vonMangoldt k : ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ)) * f n))
    (∑ k ∈ Finset.Ioc U (N / V), (ArithmeticFunction.vonMangoldt k : ℂ) *
      ∑ l ∈ Finset.Ioc V (N / k),
        ((∑ d ∈ l.divisors.filter (· ≤ V), (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ) * f (k * l))
  have htri2 := norm_sub_le
    ((∑ n ∈ Finset.Icc 1 N, (if n ≤ U then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * f n) +
     (∑ n ∈ Finset.Icc 1 N, (∑ d ∈ n.divisors.filter (· ≤ V),
       ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ)) * f n))
    (∑ n ∈ Finset.Icc 1 N, (∑ k ∈ n.divisors.filter (· ≤ U), ∑ d ∈ (n / k).divisors.filter (· ≤ V),
      (ArithmeticFunction.vonMangoldt k : ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ)) * f n)
  have htri3 := norm_add_le
    (∑ n ∈ Finset.Icc 1 N, (if n ≤ U then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * f n)
    (∑ n ∈ Finset.Icc 1 N, (∑ d ∈ n.divisors.filter (· ≤ V),
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ)) * f n)
  linarith

-- Single-divisor Type I exponential sum bound for fDigit q α (d * m)
lemma type1_single_bound {q : ℕ} (hq : 2 ≤ q) (α : ℝ) {lam d M : ℕ}
    (hd : 1 ≤ d) (hdM : d * M ≤ q ^ lam) (_hdQ : d ≤ q ^ lam)
    {C₂ η₂ : ℝ} (hC₂ : 0 ≤ C₂) (hη₂ : 0 < η₂)
    (hL2 : ∀ (w h₀ : ℕ), w ∣ q ^ lam → 1 ≤ w →
      ∑ x ∈ (range (q ^ lam)).filter (fun x => x % w = h₀ % w),
        ‖fHat q α lam (x : ℤ)‖ ^ 2 ≤ C₂ * (w : ℝ) ^ (-η₂)) :
    let Q := q ^ lam
    ‖∑ m ∈ range M, fDigit q α (d * m)‖ ≤
      10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * Real.sqrt C₂ * (Q : ℝ) *
        ((Q : ℝ) / (d : ℝ)) ^ (-η₂ / 2) := by
  intro Q
  have hQpos : 0 < Q := pow_pos (by omega) lam
  have hQ1 : 1 ≤ Q := hQpos
  have hQposR : (0 : ℝ) < Q := by positivity
  have hQne : (Q : ℝ) ≠ 0 := ne_of_gt hQposR
  by_cases hM0 : M = 0
  · subst hM0
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    have : 0 ≤ ((Q : ℝ) / (d : ℝ)) ^ (-η₂ / 2) := Real.rpow_nonneg (by positivity) _
    positivity
  have hM1 : 1 ≤ M := by omega
  have hMQ : M ≤ Q := by
    have hdM' : d * M ≤ Q := hdM
    nlinarith
  -- Step 1: Exact Fourier expansion (no carries since d * m < Q for all m < M)
  have hf_eq : ∀ m ∈ range M, fDigit q α (d * m) = fTrunc q α lam (d * m) := by
    intro m hm
    have hlt : d * m < Q := by
      have hm_lt : m < M := Finset.mem_range.mp hm
      have h1 : d * m < d * M := Nat.mul_lt_mul_of_pos_left hm_lt (by omega)
      omega
    unfold fTrunc
    rw [Nat.mod_eq_of_lt hlt]
  have hexpand :
      ∑ m ∈ range M, fDigit q α (d * m) =
      ∑ h ∈ range Q, fHat q α lam (h : ℤ) *
        ∑ m ∈ range M, eAdd ((m : ℝ) * (((h * d : ℕ) : ℝ) / (Q : ℝ))) := by
    rw [Finset.sum_congr rfl hf_eq]
    have hterm : ∀ m ∈ range M,
        fTrunc q α lam (d * m) =
        ∑ h ∈ range Q, fHat q α lam (h : ℤ) * eAdd ((m : ℝ) * (((h * d : ℕ) : ℝ) / (Q : ℝ))) := by
      intro m _
      rw [fTrunc_eq_sum_fHat hq α lam (d * m)]
      refine Finset.sum_congr rfl fun h _ => ?_
      congr 1
      refine congrArg eAdd ?_
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
  -- Step 2: Bound inner geometric sum by mainCosetTerm Q M Q (h * d)
  have hgeom_le : ∀ h ∈ range Q,
      ‖∑ m ∈ range M, eAdd ((m : ℝ) * (((h * d : ℕ) : ℝ) / (Q : ℝ)))‖ ≤
      mainCosetTerm Q M Q ((h : ℤ) * (d : ℤ)) := by
    intro h _
    set u : ℕ := (h * d) % Q
    have hu_lt : u < Q := Nat.mod_lt _ hQpos
    have hshift :
        ∑ m ∈ range M, eAdd ((m : ℝ) * (((h * d : ℕ) : ℝ) / (Q : ℝ))) =
        ∑ m ∈ range M, eAdd ((m : ℝ) * ((u : ℝ) / (Q : ℝ))) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have hdm := Nat.div_add_mod (h * d) Q
      have harg : (m : ℝ) * (((h * d : ℕ) : ℝ) / (Q : ℝ)) =
          (m : ℝ) * ((u : ℝ) / (Q : ℝ)) + ((m * ((h * d) / Q) : ℕ) : ℝ) := by
        have hdmR : ((h * d : ℕ) : ℝ) = (Q : ℝ) * (((h * d) / Q : ℕ) : ℝ) + (u : ℝ) := by
          exact_mod_cast hdm.symm
        rw [hdmR, Nat.cast_mul]
        field_simp [hQne]
        ring
      rw [harg]
      have hint : ((m * ((h * d) / Q) : ℕ) : ℝ) = (((m * ((h * d) / Q) : ℕ) : ℤ) : ℝ) := by norm_cast
      rw [hint, eAdd_add_int]
    rw [hshift]
    have hdm_eq : distMod Q ((h : ℤ) * (d : ℤ)) = min u (Q - u) := by
      have hmodZ : ((h : ℤ) * (d : ℤ)) % (Q : ℤ) = (u : ℤ) := by
        have : ((h : ℤ) * (d : ℤ)) = ((h * d : ℕ) : ℤ) := by push_cast; ring
        rw [this, ← Int.natCast_emod]
      simp only [distMod, hmodZ, Int.toNat_natCast]
    unfold mainCosetTerm
    split_ifs with h0
    · exact norm_geom_eAdd_le M _
    · apply le_min (norm_geom_eAdd_le M _)
      rw [hdm_eq]
      have hmin_pos : 0 < min u (Q - u) := Nat.pos_of_ne_zero (by rwa [← hdm_eq])
      have hdist : ((min u (Q - u) : ℕ) : ℝ) / (Q : ℝ) ≤ distInt ((u : ℝ) / (Q : ℝ)) := by
        unfold distInt
        set k := round ((u : ℝ) / (Q : ℝ))
        have huR : 0 ≤ (u : ℝ) / (Q : ℝ) := by positivity
        have hu1 : (u : ℝ) / (Q : ℝ) < 1 := by rw [div_lt_one hQposR]; exact_mod_cast hu_lt
        have hk01 : k = 0 ∨ k = 1 := by
          have h1 : |((u : ℝ) / (Q : ℝ)) - (k : ℝ)| ≤ 1 / 2 := abs_sub_round _
          rw [abs_le] at h1
          have hge : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
          have hle : k < (2 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 2)
          omega
        rcases hk01 with hk0 | hk1
        · rw [hk0, Int.cast_zero, sub_zero, abs_of_nonneg huR]
          exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_left u (Q - u)) (le_of_lt hQposR)
        · rw [hk1, Int.cast_one, abs_of_neg (by linarith)]
          have heq : -((u : ℝ) / (Q : ℝ) - 1) = ((Q - u : ℕ) : ℝ) / (Q : ℝ) := by
            rw [Nat.cast_sub (le_of_lt hu_lt)]; field_simp [hQne]; ring
          rw [heq]
          exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_right u (Q - u)) (le_of_lt hQposR)
      have hpos_dist : 0 < distInt ((u : ℝ) / (Q : ℝ)) :=
        lt_of_lt_of_le (div_pos (by exact_mod_cast hmin_pos) hQposR) hdist
      calc ‖∑ m ∈ range M, eAdd ((m : ℝ) * ((u : ℝ) / (Q : ℝ)))‖
          ≤ 1 / (2 * distInt ((u : ℝ) / (Q : ℝ))) := norm_geom_eAdd_le_inv M _ hpos_dist
        _ ≤ 1 / (2 * (((min u (Q - u) : ℕ) : ℝ) / (Q : ℝ))) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = (Q : ℝ) / (2 * ((min u (Q - u) : ℕ) : ℝ)) := by
            have hmp : ((min u (Q - u) : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hQne, hmp]
  -- Step 3: Dyadic decomposition and coset L2 bound
  set T₀ := Q / (2 * M) + 1
  set J := Nat.log 2 (Q + 1) + 1
  set v := Nat.gcd d Q
  set w := Q / v
  have hv_dvd_d : v ∣ d := Nat.gcd_dvd_left d Q
  have hv_dvd_Q : v ∣ Q := Nat.gcd_dvd_right d Q
  have hv1 : 1 ≤ v := Nat.pos_of_dvd_of_pos hv_dvd_Q hQpos
  have hv_le_d : v ≤ d := Nat.le_of_dvd (by omega) hv_dvd_d
  have hQ_eq : Q = v * w := (Nat.mul_div_cancel' hv_dvd_Q).symm
  have hw_dvd_Q : w ∣ Q := ⟨v, by linarith⟩
  have hw1 : 1 ≤ w := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hQ_eq; omega)
  set d' := d / v
  have hd_eq : d = v * d' := (Nat.mul_div_cancel' hv_dvd_d).symm
  have hcop_dw : Nat.Coprime d' w := by
    have h1 : Nat.gcd (v * d') (v * w) = v * Nat.gcd d' w := Nat.gcd_mul_left v d' w
    rw [← hd_eq, ← hQ_eq] at h1
    change v = v * Nat.gcd d' w at h1
    nlinarith
  let hsOf : ℤ → ℕ := fun s => ((Nat.gcdA d' w * (s / (v : ℤ))) % (w : ℤ)).toNat
  have hsol_w : ∀ (h : ℕ) (s : ℤ), (Q : ℤ) ∣ ((h : ℤ) * (d : ℤ) - s) →
      (v : ℤ) ∣ s ∧ h % w = hsOf s % w := by
    intro h s hdvd
    have hv_dvd_s : (v : ℤ) ∣ s := by
      have hv_Q : (v : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.mpr hv_dvd_Q
      have hv_hd : (v : ℤ) ∣ ((h : ℤ) * (d : ℤ)) :=
        dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hv_dvd_d) (h : ℤ)
      have hs_eq : s = (h : ℤ) * (d : ℤ) - ((h : ℤ) * (d : ℤ) - s) := by ring
      rw [hs_eq]
      exact dvd_sub hv_hd (dvd_trans hv_Q hdvd)
    refine ⟨hv_dvd_s, ?_⟩
    set s' : ℤ := s / (v : ℤ)
    have hs_eq : s = (v : ℤ) * s' := (Int.mul_ediv_cancel' hv_dvd_s).symm
    have hw_dvd_rs : (w : ℤ) ∣ ((d' : ℤ) * (h : ℤ) - s') := by
      rcases hdvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hvZ : (v : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdZ : (d : ℤ) = (v : ℤ) * (d' : ℤ) := by exact_mod_cast hd_eq
      have hQZ : (Q : ℤ) = (v : ℤ) * (w : ℤ) := by exact_mod_cast hQ_eq
      have h1 : (v : ℤ) * ((d' : ℤ) * (h : ℤ) - s') = (v : ℤ) * ((w : ℤ) * t) := by
        calc (v : ℤ) * ((d' : ℤ) * (h : ℤ) - s')
            = (h : ℤ) * ((v : ℤ) * (d' : ℤ)) - (v : ℤ) * s' := by ring
          _ = (h : ℤ) * (d : ℤ) - s := by rw [← hdZ, ← hs_eq]
          _ = (Q : ℤ) * t := ht
          _ = (v : ℤ) * ((w : ℤ) * t) := by rw [hQZ]; ring
      exact mul_left_cancel₀ hvZ h1
    have hbez : (d' : ℤ) * Nat.gcdA d' w + (w : ℤ) * Nat.gcdB d' w = 1 := by
      have h1 := Nat.gcd_eq_gcd_ab d' w
      rw [hcop_dw.gcd_eq_one, Nat.cast_one] at h1; linarith
    have hwZ : (0 : ℤ) < (w : ℤ) := by exact_mod_cast hw1
    have hhsZ : (hsOf s : ℤ) = (Nat.gcdA d' w * s') % (w : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hwZ))
    have hdvd_h : (w : ℤ) ∣ ((h : ℤ) - (hsOf s : ℤ)) := by
      have hm1 : (d' : ℤ) * (h : ℤ) ≡ s' [ZMOD (w : ℤ)] := (Int.modEq_iff_dvd.mpr hw_dvd_rs).symm
      have hm2 := hm1.mul_left (Nat.gcdA d' w)
      have hm3 : (h : ℤ) ≡ Nat.gcdA d' w * ((d' : ℤ) * (h : ℤ)) [ZMOD (w : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-Nat.gcdB d' w * (h : ℤ), ?_⟩
        nlinarith
      have hm4 : Nat.gcdA d' w * s' ≡ (hsOf s : ℤ) [ZMOD (w : ℤ)] := by
        rw [hhsZ]; exact (Int.mod_modEq _ _).symm
      exact Int.modEq_iff_dvd.mp ((hm3.trans hm2).trans hm4).symm
    have hmodZ : (hsOf s : ℤ) % (w : ℤ) = (h : ℤ) % (w : ℤ) := Int.modEq_iff_dvd.mpr hdvd_h
    have hmodN : ((hsOf s % w : ℕ) : ℤ) = ((h % w : ℕ) : ℤ) := by simpa only [Int.natCast_emod] using hmodZ
    exact (Nat.cast_inj.mp hmodN).symm
  -- Coset L1 bound from L2 bound via Cauchy-Schwarz
  have hcoset_l1 : ∀ h₀ : ℕ,
      ∑ h ∈ (range Q).filter (fun x => x % w = h₀ % w), ‖fHat q α lam (h : ℤ)‖ ≤
        Real.sqrt (v : ℝ) * Real.sqrt C₂ * (w : ℝ) ^ (-η₂ / 2) := by
    intro h₀
    set C := (range Q).filter (fun x => x % w = h₀ % w)
    have hcard : C.card ≤ v := by
      have hsub : C ⊆ (range v).image (fun j => j * w + h₀ % w) := by
        intro x hx
        simp only [C, Finset.mem_filter, Finset.mem_range] at hx
        refine Finset.mem_image.mpr ⟨x / w, Finset.mem_range.mpr ?_, ?_⟩
        · exact Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hQ_eq]; exact hx.1)
        · have hdm := Nat.div_add_mod x w
          rw [hx.2] at hdm; linarith
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
    have hcs := sq_sum_le_card_mul_sum_sq (s := C) (f := fun h => ‖fHat q α lam (h : ℤ)‖)
    have hsq_le : (∑ h ∈ C, ‖fHat q α lam (h : ℤ)‖) ^ 2 ≤
        (Real.sqrt (v : ℝ) * Real.sqrt C₂ * (w : ℝ) ^ (-η₂ / 2)) ^ 2 := by
      have hcardR : (C.card : ℝ) ≤ (v : ℝ) := by exact_mod_cast hcard
      have h1 : (∑ h ∈ C, ‖fHat q α lam (h : ℤ)‖) ^ 2 ≤ (v : ℝ) * (C₂ * (w : ℝ) ^ (-η₂)) := by
        have hsum_nn : 0 ≤ ∑ h ∈ C, ‖fHat q α lam (h : ℤ)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact le_trans hcs (le_trans (mul_le_mul_of_nonneg_right hcardR hsum_nn)
          (mul_le_mul_of_nonneg_left (hL2 w h₀ hw_dvd_Q hw1) (Nat.cast_nonneg v)))
      have hrhs_sq : (Real.sqrt (v : ℝ) * Real.sqrt C₂ * (w : ℝ) ^ (-η₂ / 2)) ^ 2 =
          (v : ℝ) * (C₂ * (w : ℝ) ^ (-η₂)) := by
        have hw_rpow : ((w : ℝ) ^ (-η₂ / 2)) ^ 2 = (w : ℝ) ^ (-η₂) := by
          rw [← Real.rpow_natCast ((w : ℝ) ^ (-η₂ / 2)) 2, ← Real.rpow_mul (Nat.cast_nonneg w)]
          congr 1; push_cast; ring
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg v), Real.sq_sqrt hC₂, hw_rpow]
        ring
      linarith
    have hnn1 : 0 ≤ ∑ h ∈ C, ‖fHat q α lam (h : ℤ)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hnn2 : 0 ≤ Real.sqrt (v : ℝ) * Real.sqrt C₂ * (w : ℝ) ^ (-η₂ / 2) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg w) _)
    nlinarith only [hsq_le, hnn1, hnn2]
  -- Bound each dyadic level j ∈ range (J + 1)
  have hw_ge : (Q : ℝ) / (d : ℝ) ≤ (w : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < d)]
    have hQR : (Q : ℝ) = (v : ℝ) * (w : ℝ) := by exact_mod_cast hQ_eq
    have hvdR : (v : ℝ) ≤ (d : ℝ) := by exact_mod_cast hv_le_d
    nlinarith only [hQR, hvdR, show (0 : ℝ) ≤ w by positivity]
  have hrpow_w : (w : ℝ) ^ (-η₂ / 2) ≤ ((Q : ℝ) / (d : ℝ)) ^ (-η₂ / 2) := by
    have hbase_pos : 0 < (Q : ℝ) / (d : ℝ) := by positivity
    have hneg : -η₂ / 2 = -(η₂ / 2) := by ring
    rw [hneg, Real.rpow_neg (Nat.cast_nonneg w), Real.rpow_neg (le_of_lt hbase_pos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hbase_pos (η₂ / 2))
      (Real.rpow_le_rpow (le_of_lt hbase_pos) hw_ge (by linarith))
  have hj_bound : ∀ j ∈ range (J + 1),
      ((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) *
        ∑ h ∈ range Q, (if distMod Q ((h : ℤ) * (d : ℤ)) ≤ 2 ^ j * T₀ then ‖fHat q α lam (h : ℤ)‖ else 0) ≤
      10 * Real.sqrt C₂ * (Q : ℝ) * ((Q : ℝ) / (d : ℝ)) ^ (-η₂ / 2) := by
    intro j _
    set S := 2 ^ j * T₀
    set goodS := (Finset.Icc (-(S : ℤ)) (S : ℤ)).filter (fun s : ℤ => (v : ℤ) ∣ s)
    have hby_s :
        ∑ h ∈ range Q, (if distMod Q ((h : ℤ) * (d : ℤ)) ≤ S then ‖fHat q α lam (h : ℤ)‖ else 0) ≤
        ∑ s ∈ goodS, ∑ h ∈ (range Q).filter (fun x => x % w = hsOf s % w), ‖fHat q α lam (h : ℤ)‖ := by
      have hpt : ∀ h ∈ range Q,
          (if distMod Q ((h : ℤ) * (d : ℤ)) ≤ S then ‖fHat q α lam (h : ℤ)‖ else 0) ≤
          ∑ s ∈ goodS, (if h % w = hsOf s % w then ‖fHat q α lam (h : ℤ)‖ else 0) := by
        intro h _
        split_ifs with hcond
        · rcases distMod_le_iff_exists_dvd hQpos ((h : ℤ) * (d : ℤ)) hcond with ⟨s₀, hs₀_mem, hs₀_dvd⟩
          rcases hsol_w h s₀ hs₀_dvd with ⟨hv_s₀, hhw⟩
          have hs₀_good : s₀ ∈ goodS := Finset.mem_filter.mpr ⟨hs₀_mem, hv_s₀⟩
          have hsingle := Finset.single_le_sum
            (f := fun s => if h % w = hsOf s % w then ‖fHat q α lam (h : ℤ)‖ else 0)
            (fun _ _ => by split_ifs <;> positivity) hs₀_good
          simpa only [hhw, ite_true] using hsingle
        · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      calc _ ≤ ∑ h ∈ range Q, ∑ s ∈ goodS, (if h % w = hsOf s % w then ‖fHat q α lam (h : ℤ)‖ else 0) :=
              Finset.sum_le_sum hpt
        _ = ∑ s ∈ goodS, ∑ h ∈ range Q, (if h % w = hsOf s % w then ‖fHat q α lam (h : ℤ)‖ else 0) :=
              Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun s _ => (Finset.sum_filter _ _).symm
    have hsum_s :
        ∑ s ∈ goodS, ∑ h ∈ (range Q).filter (fun x => x % w = hsOf s % w), ‖fHat q α lam (h : ℤ)‖ ≤
        (2 * (S : ℝ) / (v : ℝ) + 1) * (Real.sqrt (v : ℝ) * Real.sqrt C₂ * (w : ℝ) ^ (-η₂ / 2)) := by
      have hfac_nn : 0 ≤ Real.sqrt (v : ℝ) * Real.sqrt C₂ * (w : ℝ) ^ (-η₂ / 2) :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (Real.rpow_nonneg (Nat.cast_nonneg w) _)
      calc _ ≤ ∑ _s ∈ goodS, (Real.sqrt (v : ℝ) * Real.sqrt C₂ * (w : ℝ) ^ (-η₂ / 2)) :=
              Finset.sum_le_sum fun s _ => hcoset_l1 (hsOf s)
        _ = (goodS.card : ℝ) * (Real.sqrt (v : ℝ) * Real.sqrt C₂ * (w : ℝ) ^ (-η₂ / 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (card_Icc_dvd_le S hv1) hfac_nn
    have hcoef : ((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) * ((2 * (S : ℝ) / (v : ℝ) + 1) * Real.sqrt (v : ℝ)) ≤
        10 * (Q : ℝ) := by
      have hMT0 : (M : ℝ) * (T₀ : ℝ) ≤ 2 * (Q : ℝ) := by
        have h1 : M * (Q / (2 * M)) ≤ Q := by
          have := Nat.mul_div_le Q (2 * M); nlinarith
        have h2 : M * T₀ ≤ 2 * Q := by
          change M * (Q / (2 * M) + 1) ≤ 2 * Q; rw [mul_add, mul_one]; linarith
        exact_mod_cast h2
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hv_ge1 : (1 : ℝ) ≤ Real.sqrt (v : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hv1)
      have hpart1 : ((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) * ((2 * (S : ℝ) / (v : ℝ)) * Real.sqrt (v : ℝ)) ≤ 8 * (Q : ℝ) := by
        have hSR : (S : ℝ) = (2 : ℝ) ^ j * (T₀ : ℝ) := by simp only [S, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        set sv : ℝ := Real.sqrt (v : ℝ)
        have hv_sq : (v : ℝ) = sv * sv := (Real.mul_self_sqrt (Nat.cast_nonneg v)).symm
        have heq : ((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) * ((2 * (S : ℝ) / (v : ℝ)) * sv) =
            4 * ((M : ℝ) * (T₀ : ℝ)) / sv := by
          rw [hSR, hv_sq]
          have hsqv_ne : sv ≠ 0 := ne_of_gt (by linarith)
          field_simp [ne_of_gt h2j_pos, hsqv_ne]
          ring
        rw [heq]
        calc 4 * ((M : ℝ) * (T₀ : ℝ)) / Real.sqrt (v : ℝ)
            ≤ 4 * ((M : ℝ) * (T₀ : ℝ)) := div_le_self (by positivity) hv_ge1
          _ ≤ 4 * (2 * (Q : ℝ)) := mul_le_mul_of_nonneg_left hMT0 (by norm_num)
          _ = 8 * (Q : ℝ) := by ring
      have hpart2 : ((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) * Real.sqrt (v : ℝ) ≤ 2 * (Q : ℝ) := by
        have hM_sqd : (M : ℝ) * Real.sqrt (v : ℝ) ≤ (Q : ℝ) := by
          have hv_le_sq : Real.sqrt (v : ℝ) ≤ (d : ℝ) := by
            have h1 : Real.sqrt (v : ℝ) ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hv_le_d)
            have h2 : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
              have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
              have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by linarith)
              nlinarith only [hsq, hd1R, Real.sqrt_nonneg (d : ℝ)]
            exact le_trans h1 h2
          calc (M : ℝ) * Real.sqrt (v : ℝ) ≤ (M : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hv_le_sq (Nat.cast_nonneg M)
            _ ≤ (Q : ℝ) := by rw [mul_comm]; exact_mod_cast hdM
        calc ((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) * Real.sqrt (v : ℝ)
            = (2 * ((M : ℝ) * Real.sqrt (v : ℝ))) / ((2 : ℝ) ^ j) := by ring
          _ ≤ 2 * ((M : ℝ) * Real.sqrt (v : ℝ)) := div_le_self (by positivity) h2j_ge1
          _ ≤ 2 * (Q : ℝ) := mul_le_mul_of_nonneg_left hM_sqd (by norm_num)
      have hdist : ((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) * ((2 * (S : ℝ) / (v : ℝ) + 1) * Real.sqrt (v : ℝ)) =
          ((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) * ((2 * (S : ℝ) / (v : ℝ)) * Real.sqrt (v : ℝ)) +
          ((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) * Real.sqrt (v : ℝ) := by ring
      linarith
    have hCw_nn : 0 ≤ Real.sqrt C₂ * (w : ℝ) ^ (-η₂ / 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg w) _)
    calc ((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) *
            ∑ h ∈ range Q, (if distMod Q ((h : ℤ) * (d : ℤ)) ≤ S then ‖fHat q α lam (h : ℤ)‖ else 0)
        ≤ ((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) *
            ((2 * (S : ℝ) / (v : ℝ) + 1) * (Real.sqrt (v : ℝ) * Real.sqrt C₂ * (w : ℝ) ^ (-η₂ / 2))) :=
          mul_le_mul_of_nonneg_left (le_trans hby_s hsum_s) (by positivity)
      _ = (((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) * ((2 * (S : ℝ) / (v : ℝ) + 1) * Real.sqrt (v : ℝ))) *
            (Real.sqrt C₂ * (w : ℝ) ^ (-η₂ / 2)) := by ring
      _ ≤ (10 * (Q : ℝ)) * (Real.sqrt C₂ * (w : ℝ) ^ (-η₂ / 2)) :=
          mul_le_mul_of_nonneg_right hcoef hCw_nn
      _ ≤ (10 * (Q : ℝ)) * (Real.sqrt C₂ * ((Q : ℝ) / (d : ℝ)) ^ (-η₂ / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_w (Real.sqrt_nonneg _)) (by positivity)
      _ = 10 * Real.sqrt C₂ * (Q : ℝ) * ((Q : ℝ) / (d : ℝ)) ^ (-η₂ / 2) := by ring
  -- Step 4: Assemble
  calc ‖∑ m ∈ range M, fDigit q α (d * m)‖
      = ‖∑ h ∈ range Q, fHat q α lam (h : ℤ) *
          ∑ m ∈ range M, eAdd ((m : ℝ) * (((h * d : ℕ) : ℝ) / (Q : ℝ)))‖ := by rw [hexpand]
    _ ≤ ∑ h ∈ range Q, ‖fHat q α lam (h : ℤ)‖ *
          ‖∑ m ∈ range M, eAdd ((m : ℝ) * (((h * d : ℕ) : ℝ) / (Q : ℝ)))‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun h _ => ?_)
          rw [norm_mul]
    _ ≤ ∑ h ∈ range Q, ‖fHat q α lam (h : ℤ)‖ * mainCosetTerm Q M Q ((h : ℤ) * (d : ℤ)) :=
          Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hgeom_le h hh) (norm_nonneg _)
    _ ≤ ∑ h ∈ range Q, ‖fHat q α lam (h : ℤ)‖ *
          ∑ j ∈ range (J + 1),
            (if distMod Q ((h : ℤ) * (d : ℤ)) ≤ 2 ^ j * T₀ then (2 * (M : ℝ)) / ((2 : ℝ) ^ j) else 0) :=
          Finset.sum_le_sum fun h _ =>
            mul_le_mul_of_nonneg_left (dyadic_mainCosetTerm_bound hQ1 hM1 hQ1 dvd_rfl _) (norm_nonneg _)
    _ = ∑ j ∈ range (J + 1), ((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) *
          ∑ h ∈ range Q, (if distMod Q ((h : ℤ) * (d : ℤ)) ≤ 2 ^ j * T₀ then ‖fHat q α lam (h : ℤ)‖ else 0) := by
          have h1 : ∀ h ∈ range Q,
              ‖fHat q α lam (h : ℤ)‖ *
                ∑ j ∈ range (J + 1),
                  (if distMod Q ((h : ℤ) * (d : ℤ)) ≤ 2 ^ j * T₀ then (2 * (M : ℝ)) / ((2 : ℝ) ^ j) else 0) =
              ∑ j ∈ range (J + 1),
                (if distMod Q ((h : ℤ) * (d : ℤ)) ≤ 2 ^ j * T₀
                  then ((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) * ‖fHat q α lam (h : ℤ)‖ else 0) := by
            intro h _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
    _ ≤ ∑ _j ∈ range (J + 1), 10 * Real.sqrt C₂ * (Q : ℝ) * ((Q : ℝ) / (d : ℝ)) ^ (-η₂ / 2) :=
          Finset.sum_le_sum hj_bound
    _ = ((J + 1 : ℕ) : ℝ) * (10 * Real.sqrt C₂ * (Q : ℝ) * ((Q : ℝ) / (d : ℝ)) ^ (-η₂ / 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * Real.sqrt C₂ * (Q : ℝ) * ((Q : ℝ) / (d : ℝ)) ^ (-η₂ / 2) := by
          have hJ1 : J + 1 = Nat.log 2 (Q + 1) + 2 := by omega
          rw [hJ1]; ring

end

end MauduitRivat2010
