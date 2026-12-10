import Mathlib
import Main
import Conjectures.Goldbach.KcOmegaTwoLinearSieve
import Conjectures.Goldbach.KcOmegaWeightTail
import Conjectures.Goldbach.MoebiusShiftedPrimesSubexpShift
import Conjectures.Goldbach.KcOmegaShift2SatheLimit.Common

namespace KcOmegaShift2SatheLimit

open Real Filter Finset ArithmeticFunction
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Elementary helpers and wrapper lemmas -/

lemma ite_t {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by
  rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]

lemma ite_f {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : ¬ p) :
    (if p then a else b) = b := by
  rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]

private lemma primeFactors_neg_two_gt_two :
    (Int.natAbs (-2 : ℤ)).primeFactors.filter (fun p : ℕ => 2 < p) = ∅ := by
  ext p
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hp hgt
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Nat.dvd_of_mem_primeFactors hp)
  omega

private lemma prod_factorization_eq_of_sub {d : ℕ} {P : Finset ℕ}
    (hd0 : d ≠ 0) (hsub : d.primeFactors ⊆ P) :
    d = ∏ p ∈ P, p ^ (d.factorization p) := by
  have h1 := (Nat.prod_factorization_pow_eq_self hd0).symm
  rw [Finsupp.prod, Nat.support_factorization] at h1
  conv_lhs => rw [h1]
  exact Finset.prod_subset hsub fun p _ hnot => by
    have h0 : d.factorization p = 0 := by
      by_contra hne
      exact hnot (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
    rw [h0, pow_zero]

lemma cardFactors_eq_primeFactors_card_of_sqf {n : ℕ} (hsq : Squarefree n) :
    ArithmeticFunction.cardFactors n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have hone : ∀ q ∈ n.primeFactors, n.factorization q = 1 := fun q hq => by
    have hq_pr := Nat.prime_of_mem_primeFactors hq
    have hge1 : 1 ≤ n.factorization q :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    have hle1 : n.factorization q ≤ 1 := by
      by_contra hgt
      have h2dvd : q * q ∣ n := by
        rw [← sq]
        exact dvd_trans (pow_dvd_pow q (by omega)) (Nat.ordProj_dvd n q)
      have h1 := Nat.isUnit_iff.mp (hsq q h2dvd)
      have h2 := hq_pr.two_le
      omega
    omega
  rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]

lemma rho_mul_prime_pow_le {d q a : ℕ} (hd1 : 1 ≤ d) (hq : Nat.Prime q)
    (hq2 : 2 < q) (ha : 1 ≤ a) :
    rho (q ^ a * d) ≤ 2 * rho d := by
  have hpf_mul : (q ^ a * d).primeFactors = insert q d.primeFactors := by
    rw [Nat.primeFactors_mul (pow_ne_zero a hq.ne_zero) (by omega),
      Nat.primeFactors_pow q (by omega), hq.primeFactors, Finset.singleton_union]
  have hfilt : (q ^ a * d).primeFactors.filter (fun p : ℕ => 2 < p) =
      insert q (d.primeFactors.filter (fun p : ℕ => 2 < p)) := by
    rw [hpf_mul]
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h, hgt⟩ => by rcases h with rfl | hp; exact Or.inl rfl; exact Or.inr ⟨hp, hgt⟩,
      fun h => by rcases h with rfl | ⟨hp, hgt⟩; exact ⟨Or.inl rfl, hq2⟩; exact ⟨Or.inr hp, hgt⟩⟩
  have hnn := rho_nonneg d
  unfold rho at hnn ⊢
  rw [hfilt]
  by_cases hq_mem : q ∈ d.primeFactors.filter (fun p : ℕ => 2 < p)
  · rw [Finset.insert_eq_of_mem hq_mem]; linarith only [hnn]
  · rw [Finset.prod_insert hq_mem]
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by omega)
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith)).mpr (by linarith)) hnn

lemma rho_mul_prime_pow_eq_of_not_dvd {d q a : ℕ} (hd1 : 1 ≤ d) (hq : Nat.Prime q)
    (hq2 : 2 < q) (ha : 1 ≤ a) (hndvd : ¬ q ∣ d) :
    rho (q ^ a * d) = ((q : ℝ) - 1) / ((q : ℝ) - 2) * rho d := by
  have hpf_mul : (q ^ a * d).primeFactors = insert q d.primeFactors := by
    rw [Nat.primeFactors_mul (pow_ne_zero a hq.ne_zero) (by omega),
      Nat.primeFactors_pow q (by omega), hq.primeFactors, Finset.singleton_union]
  have hfilt : (q ^ a * d).primeFactors.filter (fun p : ℕ => 2 < p) =
      insert q (d.primeFactors.filter (fun p : ℕ => 2 < p)) := by
    rw [hpf_mul]
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h, hgt⟩ => by rcases h with rfl | hp; exact Or.inl rfl; exact Or.inr ⟨hp, hgt⟩,
      fun h => by rcases h with rfl | ⟨hp, hgt⟩; exact ⟨Or.inl rfl, hq2⟩; exact ⟨Or.inr hp, hgt⟩⟩
  have hq_nmem : q ∉ d.primeFactors.filter (fun p : ℕ => 2 < p) := fun h =>
    hndvd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
  unfold rho
  rw [hfilt, Finset.prod_insert hq_nmem]

lemma sum_inv_sq_tail_le (M N : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  have htele : ∀ n : ℕ, M ≤ n →
      ∑ k ∈ Finset.Icc (M + 1) n, ((1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ)) =
        (1 : ℝ) / (M : ℝ) - (1 : ℝ) / (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hmeq : M = m + 1
      · subst hmeq
        have hemp : Finset.Icc (m + 1 + 1) (m + 1) = ∅ := by
          ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty, sub_self]
      · have hIcc : Finset.Icc (M + 1) (m + 1) = insert (m + 1) (Finset.Icc (M + 1) m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc (M + 1) m := by simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert hnot, ih (by omega)]; push_cast; ring
  rcases le_or_gt N M with hNM | hNM
  · have hemp : Finset.Icc (M + 1) N = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]; positivity
  · calc
      ∑ k ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (k : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.Icc (M + 1) N, ((1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
            have := (Finset.mem_Icc.mp hk).1; exact_mod_cast (by omega : 2 ≤ k)
          have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
          have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
          rw [div_sub_div _ _ hk1.ne' hk0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ = (1 : ℝ) / (M : ℝ) - (1 : ℝ) / (N : ℝ) := htele N (by omega)
      _ ≤ 1 / (M : ℝ) := by linarith [show (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) by positivity]

lemma sum_inv_sq_Icc_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 := by
  simpa using sum_inv_sq_tail_le 1 N le_rfl

lemma sum_inv_mul_sub_two_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 3 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 2)) ≤ 1 := by
  have htele : ∀ n : ℕ, 2 ≤ n →
      ∑ k ∈ Finset.Icc 3 n, ((1 : ℝ) / ((k : ℝ) - 2) - (1 : ℝ) / (k : ℝ)) =
        (3 : ℝ) / 2 - (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n : ℝ) - 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm1 : m ≤ 1
      · have hm : m = 1 := by omega
        subst hm; norm_num
      · have hIcc : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 3 m := by simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert hnot, ih (by omega)]; push_cast; ring
  rcases le_or_gt N 2 with hN | hN
  · have hemp : Finset.Icc 3 N = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]; norm_num
  · have hstep :
        ∑ k ∈ Finset.Icc 3 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 2)) =
          (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 N, ((1 : ℝ) / ((k : ℝ) - 2) - (1 : ℝ) / (k : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) - 2 ≠ 0 by linarith]; ring
    rw [hstep, htele N (by omega)]
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h1 : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (1 : ℝ) / ((N : ℝ) - 1) := by
      have : (0 : ℝ) < (N : ℝ) - 1 := by linarith
      positivity
    linarith only [h1, h2]

private lemma factorial_le_exp_mul_self_pow {r : ℕ} (hr : 1 ≤ r) :
    (Nat.factorial r : ℝ) ≤ Real.exp 1 * (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ r := by
  induction r with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      simp only [zero_add, Nat.factorial_one, Nat.cast_one, pow_one, mul_one]
      rw [mul_one_div_cancel he]
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      have hratio : Real.exp 1 ≤ (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1) := by
        have hlog1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
        have hlog_inv : Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) =
            -Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) := by rw [← Real.log_inv, inv_div]
        have hsub : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hm1_pos.ne']; ring
        have hlog_ge : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
          linarith only [hlog1, hlog_inv, hsub]
        have hmul_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hlog_ge hm1_pos.le
          have h2 : ((m + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) = 1 := by field_simp [hm1_pos.ne']
          linarith only [h1, h2]
        have hexp := Real.exp_le_exp.mpr hmul_ge
        rwa [Real.exp_nat_mul, Real.exp_log (div_pos hm1_pos hm_pos)] at hexp
      have hstep :
          (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m ≤ (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
        have h1 : (m : ℝ) ^ (m + 1) * Real.exp 1 ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
          have h2 := mul_le_mul_of_nonneg_left hratio (pow_nonneg hm_pos.le (m + 1))
          rwa [div_pow, mul_div_cancel₀ _ (pow_ne_zero (m + 1) hm_pos.ne')] at h2
        rw [div_pow, div_pow, mul_div_assoc',
          div_le_div_iff₀ (pow_pos he_pos m) (pow_pos he_pos (m + 1))]
        have heq1 : (m : ℝ) * (m : ℝ) ^ m * Real.exp 1 ^ (m + 1) =
            ((m : ℝ) ^ (m + 1) * Real.exp 1) * Real.exp 1 ^ m := by
          rw [pow_succ', pow_succ]; ring
        rw [heq1]
        exact mul_le_mul_of_nonneg_right h1 (pow_nonneg he_pos.le m)
      rw [Nat.factorial_succ, Nat.cast_mul]
      calc
        ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ)
          ≤ ((m + 1 : ℕ) : ℝ) * (Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) :=
            mul_le_mul_of_nonneg_left hih hm1_pos.le
        _ = (Real.exp 1 * ((m + 1 : ℕ) : ℝ)) * ((m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) := by ring
        _ ≤ (Real.exp 1 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)

private lemma exp_div_pow_le_factorial {r : ℕ} (hr : 1 ≤ r) :
    (Real.exp 1 / (r : ℝ)) ^ r ≤ Real.exp 1 * (r : ℝ) / (Nat.factorial r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial r : ℝ))]
  have hprod : (Real.exp 1 / (r : ℝ)) ^ r * ((r : ℝ) / Real.exp 1) ^ r = 1 := by
    rw [← mul_pow, show Real.exp 1 / (r : ℝ) * ((r : ℝ) / Real.exp 1) = 1 by
      field_simp [hr_pos.ne', (Real.exp_pos 1).ne'], one_pow]
  calc
    (Real.exp 1 / (r : ℝ)) ^ r * (Nat.factorial r : ℝ)
      ≤ (Real.exp 1 / (r : ℝ)) ^ r * (Real.exp 1 * (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ r) :=
        mul_le_mul_of_nonneg_left (factorial_le_exp_mul_self_pow hr) (by positivity)
    _ = Real.exp 1 * (r : ℝ) * ((Real.exp 1 / (r : ℝ)) ^ r * ((r : ℝ) / Real.exp 1) ^ r) := by ring
    _ = Real.exp 1 * (r : ℝ) := by rw [hprod, mul_one]

private lemma one_add_exp_div_two_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    (1 + Real.exp t) / 2 ≤ Real.exp ((2 / 3 : ℝ) * t) := by
  have h1mt : 0 < 1 - t := by linarith
  have hexp_le : Real.exp t ≤ 1 / (1 - t) := by
    have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have h3 : Real.exp t * (1 - t) ≤ Real.exp t * Real.exp (-t) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
    rw [le_div_iff₀ h1mt]; linarith only [h3]
  have hlin : (1 + 1 / (1 - t)) / 2 ≤ 1 + (2 / 3 : ℝ) * t := by
    rw [show (1 + 1 / (1 - t)) / 2 = (2 - t) / (2 * (1 - t)) by field_simp [h1mt.ne']; ring,
      div_le_iff₀ (by linarith : 0 < 2 * (1 - t))]
    nlinarith
  linarith [Real.add_one_le_exp ((2 / 3 : ℝ) * t)]

lemma T_ge_one_of_le {L2 : ℝ} {r : ℕ} (hL2 : 1 ≤ L2) (hr : (r : ℝ) ≤ L2) :
    1 ≤ L2 ^ r / (Nat.factorial r : ℝ) := by
  rw [one_le_div (by positivity : (0 : ℝ) < (Nat.factorial r : ℝ))]
  induction r with
  | zero => simp
  | succ m ih =>
    have hm_le : (m : ℝ) ≤ L2 := by
      have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      linarith
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    exact mul_le_mul hr (ih hm_le) (by positivity) (by linarith)

lemma le_maxPrime_pow_cardFactors {n : ℕ} (hn : 1 ≤ n) :
    n ≤ (n.primeFactors.sup id) ^ (ArithmeticFunction.cardFactors n) := by
  have hprod : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
    have h := (Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)).symm
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hsum : ArithmeticFunction.cardFactors n = ∑ p ∈ n.primeFactors, n.factorization p := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  rw [hsum, ← Finset.prod_pow_eq_pow_sum]
  conv_lhs => rw [hprod]
  exact Finset.prod_le_prod fun p hp => Nat.pow_le_pow_left (Finset.le_sup (f := id) hp) _

lemma maxPrime_factor_props {n j : ℕ} (hj : 2 ≤ j)
    (hcf : ArithmeticFunction.cardFactors n = j) :
    let q : ℕ := n.primeFactors.sup id
    let d : ℕ := n / q
    Nat.Prime q ∧ q ∣ n ∧ d * q = n ∧ 1 ≤ d ∧
      ArithmeticFunction.cardFactors d = j - 1 ∧
      d.primeFactors.sup id ≤ q ∧ d * (d.primeFactors.sup id) ≤ n := by
  intro q d
  have hn_gt1 : 1 < n := by rw [← ArithmeticFunction.cardFactors_pos_iff_one_lt]; omega
  have hn0 : n ≠ 0 := by omega
  have hne : n.primeFactors.Nonempty := by
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn0⟩⟩
  obtain ⟨p0, hp0_mem, hp0_eq⟩ := Finset.exists_mem_eq_sup n.primeFactors hne id
  have hq_mem : q ∈ n.primeFactors := by dsimp only [q]; rw [hp0_eq]; exact hp0_mem
  have hq_pr : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
  have hdq : d * q = n := Nat.div_mul_cancel hq_dvd
  have hd_ne0 : d ≠ 0 := fun h0 => by rw [h0, zero_mul] at hdq; omega
  have hd_cf : ArithmeticFunction.cardFactors d = j - 1 := by
    have h1 := hcf
    rw [← hdq, ArithmeticFunction.cardFactors_mul hd_ne0 hq_pr.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hq_pr] at h1
    omega
  have hsup_le : d.primeFactors.sup id ≤ q :=
    Finset.sup_mono (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hq_dvd) hn0)
  exact ⟨hq_pr, hq_dvd, hdq, Nat.one_le_iff_ne_zero.mpr hd_ne0, hd_cf, hsup_le,
    le_trans (Nat.mul_le_mul_left d hsup_le) hdq.le⟩

lemma chebyshev_primesLE_card_le {Y : ℝ} (hY : 2 ≤ Y) :
    ((Nat.primesLE (Nat.floor Y)).card : ℝ) ≤ 5 * Y / Real.log Y := by
  have hY_pos : 0 < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  set P : Finset ℕ := Nat.primesLE (Nat.floor Y)
  set P_lo : Finset ℕ := P.filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt Y)
  set P_hi : Finset ℕ := P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt Y)
  have hsplit : P.card = P_lo.card + P_hi.card :=
    (Finset.card_filter_add_card_filter_not (s := P) (p := fun p : ℕ => (p : ℝ) ≤ Real.sqrt Y)).symm
  have hlo_le : (P_lo.card : ℝ) ≤ Real.sqrt Y := by
    have hsub : P_lo ⊆ Finset.Icc 1 (Nat.floor (Real.sqrt Y)) := fun p hp =>
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).one_le,
        Nat.le_floor (Finset.mem_filter.mp hp).2⟩
    have hcard : P_lo.card ≤ Nat.floor (Real.sqrt Y) := by
      have h1 := Finset.card_le_card hsub; rw [Nat.card_Icc] at h1; omega
    exact le_trans (by exact_mod_cast hcard) (Nat.floor_le (Real.sqrt_nonneg Y))
  have hsqrt_le : Real.sqrt Y ≤ 2 * Y / Real.log Y := by
    have hsq_pos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY_pos
    have hlog_sq : Real.log Y = 2 * Real.log (Real.sqrt Y) := by rw [Real.log_sqrt hY_pos.le]; ring
    have h1 : Real.log (Real.sqrt Y) ≤ Real.sqrt Y := by linarith [Real.log_le_sub_one_of_pos hsq_pos]
    rw [le_div_iff₀ hlogY, hlog_sq]
    calc Real.sqrt Y * (2 * Real.log (Real.sqrt Y)) ≤ Real.sqrt Y * (2 * Real.sqrt Y) :=
          mul_le_mul_of_nonneg_left (by linarith) hsq_pos.le
      _ = 2 * (Real.sqrt Y * Real.sqrt Y) := by ring
      _ = 2 * Y := by rw [Real.mul_self_sqrt hY_pos.le]
  have hhi_le : (P_hi.card : ℝ) ≤ 3 * Y / Real.log Y := by
    have hsum_ge : (P_hi.card : ℝ) * (Real.log Y / 2) ≤ ∑ p ∈ P, Real.log (p : ℝ) := by
      have h1 : (P_hi.card : ℝ) * (Real.log Y / 2) ≤ ∑ p ∈ P_hi, Real.log (p : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun p hp => ?_
        have h2 := Real.log_le_log (Real.sqrt_pos.mpr hY_pos)
          (not_le.mp (Finset.mem_filter.mp hp).2).le
        rwa [Real.log_sqrt hY_pos.le] at h2
      exact le_trans h1 (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
    have htheta : ∑ p ∈ P, Real.log (p : ℝ) ≤ Real.log 4 * Y := by
      rw [← Chebyshev.theta_eq_sum_primesLE_log (Nat.floor Y)]
      exact le_trans (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (Nat.floor_le hY_pos.le) (Real.log_nonneg (by norm_num)))
    have hlog4_lt : 2 * Real.log 4 ≤ 3 := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    rw [le_div_iff₀ hlogY]
    have hmul : (2 * Real.log 4) * Y ≤ 3 * Y := mul_le_mul_of_nonneg_right hlog4_lt hY_pos.le
    linarith only [hsum_ge, htheta, hmul]
  have hcast : (P.card : ℝ) = (P_lo.card : ℝ) + (P_hi.card : ℝ) := by exact_mod_cast hsplit
  rw [hcast]
  linarith only [hlo_le, hsqrt_le, hhi_le, show 2 * Y / Real.log Y + 3 * Y / Real.log Y = 5 * Y / Real.log Y by ring]

lemma nonprime_vonMangoldt_sum_le {u : ℕ} (hu : 4 ≤ u) :
    (∑ n ∈ (Finset.Ioc u (2 * u)).filter (fun n : ℕ => ¬ Nat.Prime n),
      ArithmeticFunction.vonMangoldt n) ≤
      4 * Real.sqrt (2 * (u : ℝ)) * (Real.log (2 * (u : ℝ))) ^ 2 := by
  set S : Finset ℕ := (Finset.Ioc u (2 * u)).filter (fun n : ℕ => ¬ Nat.Prime n ∧ IsPrimePow n)
  have hsum_eq :
      (∑ n ∈ (Finset.Ioc u (2 * u)).filter (fun n : ℕ => ¬ Nat.Prime n),
        ArithmeticFunction.vonMangoldt n) = ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    symm
    refine Finset.sum_subset (fun n hn => ?_) (fun n hn hnot => ?_)
    · rcases Finset.mem_filter.mp hn with ⟨hI, hnp, _⟩; exact Finset.mem_filter.mpr ⟨hI, hnp⟩
    · rcases Finset.mem_filter.mp hn with ⟨hI, hnp⟩
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr fun hpp =>
        hnot (Finset.mem_filter.mpr ⟨hI, hnp, hpp⟩)
  rw [hsum_eq]
  set M := Nat.floor (Real.sqrt (2 * (u : ℝ))) + 1
  set K := Nat.log 2 (2 * u)
  set Box := (Finset.range M) ×ˢ (Finset.Icc 2 K)
  have hsub : S ⊆ Box.image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hI, hnp, hpp⟩
    have hn_hi : n ≤ 2 * u := (Finset.mem_Ioc.mp hI).2
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, k, hp, hkpos, hpk⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt; have hk1 : k = 1 := by omega
      subst hk1; rw [pow_one] at hpk; exact hnp (hpk ▸ hp)
    have hp_sq : p * p ≤ 2 * u := le_trans (by rw [← sq]; exact Nat.pow_le_pow_right hp.pos hk2)
      (hpk.le.trans hn_hi)
    have hp_le_sqrt : (p : ℝ) ≤ Real.sqrt (2 * (u : ℝ)) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg p)]
      exact Real.sqrt_le_sqrt (by rw [sq]; exact_mod_cast hp_sq)
    have h2k : 2 ^ k ≤ 2 * u := le_trans (Nat.pow_le_pow_left hp.two_le k) (hpk.le.trans hn_hi)
    exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp_le_sqrt)),
       Finset.mem_Icc.mpr ⟨hk2, Nat.le_log_of_pow_le (by norm_num) h2k⟩⟩, hpk⟩
  have hcard_le : (S.card : ℝ) ≤ (M : ℝ) * (K : ℝ) := by
    have hbox : Box.card ≤ M * K := by
      dsimp only [Box]; rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
      exact Nat.mul_le_mul_left M (by omega)
    exact_mod_cast le_trans (le_trans (Finset.card_le_card hsub) Finset.card_image_le) hbox
  have hM_le : (M : ℝ) ≤ 2 * Real.sqrt (2 * (u : ℝ)) := by
    have hsq_ge2 : (2 : ℝ) ≤ Real.sqrt (2 * (u : ℝ)) := by
      have h4 : (2 : ℝ) ^ 2 ≤ 2 * (u : ℝ) := by
        have h4u : (4 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
        linarith
      calc (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := by norm_num
        _ ≤ Real.sqrt (2 * (u : ℝ)) := Real.sqrt_le_sqrt h4
    dsimp only [M]; push_cast; linarith [Nat.floor_le (Real.sqrt_nonneg (2 * (u : ℝ)))]
  have hK_le : (K : ℝ) ≤ 2 * Real.log (2 * (u : ℝ)) := by
    have h2K : ((2 ^ K : ℕ) : ℝ) ≤ 2 * (u : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * u ≠ 0)
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ)) h2K
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have hlog_nn : 0 ≤ Real.log (2 * (u : ℝ)) := Real.log_nonneg (by
    have h4u : (4 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    linarith)
  calc
    ∑ n ∈ S, ArithmeticFunction.vonMangoldt n
      ≤ (S.card : ℝ) * Real.log (2 * (u : ℝ)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun n hn => ?_
        have hI := (Finset.mem_filter.mp hn).1
        exact le_trans ArithmeticFunction.vonMangoldt_le_log
          (Real.log_le_log (by have := (Finset.mem_Ioc.mp hI).1; exact_mod_cast (by omega : 0 < n))
            (by exact_mod_cast (Finset.mem_Ioc.mp hI).2))
    _ ≤ ((M : ℝ) * (K : ℝ)) * Real.log (2 * (u : ℝ)) := mul_le_mul_of_nonneg_right hcard_le hlog_nn
    _ ≤ ((2 * Real.sqrt (2 * (u : ℝ))) * (2 * Real.log (2 * (u : ℝ)))) * Real.log (2 * (u : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hM_le hK_le (Nat.cast_nonneg K) (by positivity)) hlog_nn
    _ = 4 * Real.sqrt (2 * (u : ℝ)) * (Real.log (2 * (u : ℝ))) ^ 2 := by ring

lemma not_qhl_of_dvd {u k d n : ℕ} (hdvd : d ∣ n)
    (hnot : ¬ GoldbachTypeI.qhl u 2 k n) : ¬ GoldbachTypeI.qhl u 2 k d := by
  intro hqhl_d; apply hnot
  unfold GoldbachTypeI.qhl at hqhl_d ⊢
  have hsub : GoldbachTypeI.q9h u 2 d ⊆ GoldbachTypeI.q9h u 2 n := fun j hj => by
    rcases Finset.mem_filter.mp hj with ⟨hjB, hpos⟩
    refine Finset.mem_filter.mpr ⟨hjB, lt_of_lt_of_le hpos (Finset.card_le_card fun p hp => ?_)⟩
    rcases Finset.mem_filter.mp hp with ⟨hpQ, hpd⟩
    exact Finset.mem_filter.mpr ⟨hpQ, dvd_trans hpd hdvd⟩
  exact le_trans hqhl_d (Finset.card_le_card hsub)

lemma twoLinearSieve_shift2 :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ e : ℕ, 1 ≤ e → Odd e →
      (((Finset.range (Nat.floor X + 1)).filter
        (fun q : ℕ => Nat.Prime q ∧ Nat.Prime (Int.toNat ((-2 : ℤ) + (e : ℤ) * (q : ℤ))))).card : ℝ) ≤
        10 * C2 * rho e * X / (Real.log X) ^ 2 := by
  obtain ⟨X0, hS⟩ := Conjectures.Goldbach.KcOmegaTwoLinearSieve 1 zero_lt_one
  refine ⟨X0, fun X hX e he hodd => ?_⟩
  have hcop : Nat.Coprime e (Int.natAbs (-2 : ℤ)) := by
    change Nat.Coprime e 2
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    exact fun h2 => Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2)
  have hs := hS X hX e (-2 : ℤ) 1 he (by norm_num) hcop ⟨-(e : ℤ), by ring⟩ (Or.inl rfl)
  dsimp only at hs
  rw [primeFactors_neg_two_gt_two, Finset.prod_empty, mul_one] at hs
  have hfilt :
      (Finset.range (Nat.floor X + 1)).filter
        (fun q : ℕ => Nat.Prime q ∧ Nat.Prime (Int.toNat ((-2 : ℤ) + (e : ℤ) * (q : ℤ)))) =
      (Finset.range (Nat.floor X + 1)).filter
        (fun q : ℕ => Nat.Prime q ∧ Nat.Prime (Int.toNat ((-2 : ℤ) + 1 * (e : ℤ) * (q : ℤ)))) := by
    ext q; simp only [Finset.mem_filter, one_mul]
  rw [hfilt]
  calc
    _ ≤ (4 + 1) * (2 * C2) * rho e * X / (Real.log X) ^ 2 := hs
    _ = 10 * C2 * rho e * X / (Real.log X) ^ 2 := by ring

lemma weightTail_rfun2 :
    ∃ K4 : ℝ, 1 ≤ K4 ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      let L : ℝ := Real.log x
      let L2 : ℝ := Real.log L
      ∀ r : ℕ, (r : ℝ) ≤ L2 →
      ∀ X1 u0 : ℝ, x ^ (1 / 2 : ℝ) ≤ X1 → X1 ≤ 3 * x → 2 ≤ u0 → u0 ≤ L ^ (1 / 2 : ℝ) →
        ∀ S : ℕ → Prop, ∀ l : ℕ, (l = 1 ∨ l = 2) →
          (∑ d ∈ Finset.range (Nat.floor X1 + 1),
            if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = r ∧
                (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧
                1 ≤ Real.log X1 / Real.log (X1 / (d : ℝ))
              then rfun2 d * (Real.log X1 / Real.log (X1 / (d : ℝ))) ^ l / (d : ℝ) else 0) ≤
            u0 ^ l *
              (∑ d ∈ Finset.range (Nat.floor (x ^ (r : ℝ)) + 1),
                if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = r ∧
                    (∀ p ∈ d.primeFactors, (p : ℝ) ≤ x)
                  then rfun2 d / (d : ℝ) else 0) +
            K4 * u0 ^ l * Real.exp (-u0) * (L2 ^ r / (Nat.factorial r : ℝ)) := by
  obtain ⟨K4, hK4, x0, hWT⟩ := Conjectures.Goldbach.KcOmegaWeightTail 1 zero_lt_one
  refine ⟨K4, hK4, max x0 2, fun x hx r hr X1 u0 hX1lo hX1hi hu0lo hu0hi S l hl => ?_⟩
  have hsb0 : (∑ p ∈ (Int.natAbs (-2 : ℤ)).primeFactors.filter (fun p : ℕ => 2 < p),
      (1 : ℝ) / (p : ℝ)) = 0 := by rw [primeFactors_neg_two_gt_two, Finset.sum_empty]
  have hvarpi0 : (if Even (-2 : ℤ) then 0 else 1) = 0 := ite_t ⟨-1, by norm_num⟩
  have hdiv : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ 1 → (p : ℤ) ∣ (-2 : ℤ) := fun p hp hle => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hraw := ((hWT x (le_trans (le_max_left _ _) hx) (-2 : ℤ) (by norm_num)
    (by norm_num; exact le_trans (le_max_right _ _) hx) r (by rw [hsb0, sub_zero, one_mul]; exact hr)
    X1 u0 hX1lo hX1hi hu0lo hu0hi S l hl).2 hdiv).2
  dsimp only at hraw
  simp only [hsb0, sub_zero, hvarpi0, Nat.add_zero] at hraw
  have hrf : ∀ d : ℕ,
      (if Nat.Coprime d (Int.natAbs (-2 : ℤ)) ∧ Even ((-2 : ℤ) * (d : ℤ))
        then ∏ p ∈ d.primeFactors.filter (fun p : ℕ => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        else 0) = rfun2 d := fun d => (rfun2_eq_sd_rfun d).symm
  simp_rw [hrf] at hraw
  exact hraw

/-! ### 2. Block-tilting Rankin Euler product and `mx_atypical_bound` -/

private def primeWt (z : ℝ) (p a : ℕ) : ℝ :=
  if a = 0 then 1 else ((p : ℝ) - 1) / ((p : ℝ) - 2) * (z / (p : ℝ)) ^ a

private lemma primeWt_zero (z : ℝ) (p : ℕ) : primeWt z p 0 = 1 := by
  unfold primeWt; exact ite_t rfl

private lemma primeWt_nonneg {z : ℝ} (hz : 0 ≤ z) {p : ℕ} (hp : 3 ≤ p) (a : ℕ) :
    0 ≤ primeWt z p a := by
  unfold primeWt
  split_ifs
  · norm_num
  · have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have : 0 ≤ (p : ℝ) - 1 := by linarith
    have : 0 < (p : ℝ) - 2 := by linarith
    positivity

private lemma local_euler_factor_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2)
    {p : ℕ} (hp : 3 ≤ p) (r : ℕ) :
    (∑ a ∈ Finset.range (r + 1), primeWt z p a) ≤
      Real.exp (z / (p : ℝ) + 6 * z / (p : ℝ) ^ 2) := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have hsplit :
      (∑ a ∈ Finset.range (r + 1), primeWt z p a) =
        1 + ((p : ℝ) - 1) / ((p : ℝ) - 2) * ∑ j ∈ Finset.range r, (z / (p : ℝ)) ^ (j + 1) := by
    rw [Finset.sum_range_succ', primeWt_zero, Finset.mul_sum]
    have heq : (∑ j ∈ Finset.range r, primeWt z p (j + 1)) =
        ∑ j ∈ Finset.range r, ((p : ℝ) - 1) / ((p : ℝ) - 2) * (z / (p : ℝ)) ^ (j + 1) :=
      Finset.sum_congr rfl fun j _ => by unfold primeWt; exact ite_f (Nat.succ_ne_zero j)
    rw [heq]; ring
  rw [hsplit]
  set q : ℝ := z / (p : ℝ)
  have hq0 : 0 ≤ q := div_nonneg hz0 hp_pos.le
  have hq_lt1 : q < 1 := (div_lt_one hp_pos).mpr (by linarith)
  have hgeom : (∑ j ∈ Finset.range r, q ^ (j + 1)) ≤ q / (1 - q) := by
    have h1 : ∑ j ∈ Finset.range r, q ^ (j + 1) = q * ∑ j ∈ Finset.range r, q ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
    rw [h1, geom_sum_eq hq_lt1.ne]
    have h1mq : 0 < 1 - q := by linarith
    rw [show (q ^ r - 1) / (q - 1) = (1 - q ^ r) / (1 - q) by
      field_simp [show q - 1 ≠ 0 by linarith, h1mq.ne']; ring]
    have hle1 := div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 r] : 1 - q ^ r ≤ 1) h1mq.le
    calc q * ((1 - q ^ r) / (1 - q)) ≤ q * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hle1 hq0
      _ = q / (1 - q) := by ring
  have hfrac_le :
      ((p : ℝ) - 1) / ((p : ℝ) - 2) * (q / (1 - q)) ≤ z / (p : ℝ) + 6 * z / (p : ℝ) ^ 2 := by
    have hpz_pos : 0 < (p : ℝ) - z := by linarith
    rw [show q / (1 - q) = z / ((p : ℝ) - z) by dsimp only [q]; field_simp [hp_pos.ne', hpz_pos.ne'],
      show z / (p : ℝ) + 6 * z / (p : ℝ) ^ 2 = z * ((p : ℝ) + 6) / (p : ℝ) ^ 2 by field_simp [hp_pos.ne'],
      div_mul_div_comm, div_le_div_iff₀ (mul_pos hp2_pos hpz_pos) (sq_pos_of_pos hp_pos)]
    have hpoly : ((p : ℝ) - 1) * (p : ℝ) ^ 2 ≤ ((p : ℝ) + 6) * (((p : ℝ) - 2) * ((p : ℝ) - z)) := by
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith : (p : ℝ) - 1 / 2 ≤ (p : ℝ) - z)
        hp2_pos.le) (by linarith : 0 ≤ (p : ℝ) + 6)
      nlinarith [sq_nonneg ((p : ℝ) - 3)]
    linarith [mul_le_mul_of_nonneg_right hpoly hz0]
  have h1 := mul_le_mul_of_nonneg_left hgeom (div_nonneg (by linarith : 0 ≤ (p : ℝ) - 1) hp2_pos.le)
  linarith [Real.add_one_le_exp (z / (p : ℝ) + 6 * z / (p : ℝ) ^ 2)]

private lemma tilted_block_sum_eq (Q : Finset ℕ) (w : ℕ → ℕ → ℝ) (r : ℕ)
    (hw0 : ∀ p ∈ Q, w p 0 = 1) :
    (∑ e ∈ Fintype.piFinset (fun _ : Q => Finset.range (r + 1)),
      (if ∃ p : Q, e p ≠ 0 then (1 / 2 : ℝ) else 1) * ∏ p : Q, w p.1 (e p)) =
      (1 + ∏ p ∈ Q, ∑ a ∈ Finset.range (r + 1), w p a) / 2 := by
  set B := Fintype.piFinset (fun _ : Q => Finset.range (r + 1))
  have hsplit :
      (∑ e ∈ B, (if ∃ p : Q, e p ≠ 0 then (1 / 2 : ℝ) else 1) * ∏ p : Q, w p.1 (e p)) =
        (1 / 2 : ℝ) * (∑ e ∈ B, ∏ p : Q, w p.1 (e p)) +
          (1 / 2 : ℝ) * (∑ e ∈ B, if ∀ p : Q, e p = 0 then ∏ p : Q, w p.1 (e p) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hex : ∃ p : Q, e p ≠ 0
    · have hnot : ¬ ∀ p : Q, e p = 0 := fun hall => by rcases hex with ⟨p, hp⟩; exact hp (hall p)
      rw [ite_t hex, ite_f hnot]; ring
    · have hall : ∀ p : Q, e p = 0 := fun p => by by_contra hne; exact hex ⟨p, hne⟩
      rw [ite_f hex, ite_t hall]; ring
  rw [hsplit]
  have hfull : (∑ e ∈ B, ∏ p : Q, w p.1 (e p)) = ∏ p ∈ Q, ∑ a ∈ Finset.range (r + 1), w p a := by
    rw [(Finset.prod_univ_sum (t := fun _ : Q => Finset.range (r + 1))
      (f := fun p a => w p.1 a)).symm]
    exact Finset.prod_coe_sort Q (fun p => ∑ a ∈ Finset.range (r + 1), w p a)
  have hzero : (∑ e ∈ B, if ∀ p : Q, e p = 0 then ∏ p : Q, w p.1 (e p) else 0) = 1 := by
    let e0 : Q → ℕ := fun _ => 0
    have he0 : e0 ∈ B := Fintype.mem_piFinset.mpr fun _ => Finset.mem_range.mpr (Nat.succ_pos r)
    rw [Finset.sum_eq_single e0]
    · rw [ite_t (fun _ => rfl)]; exact Finset.prod_eq_one fun p _ => hw0 p.1 p.2
    · intro e _ hene; exact ite_f fun hall => hene (funext hall)
    · exact fun hnot => absurd he0 hnot
  rw [hfull, hzero]; ring

private lemma tilted_multi_block_sum_eq (I : Finset ℕ) (Q : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (r : ℕ) :
    ∀ S : Finset ℕ,
      (∀ i ∈ I, Q i ⊆ S) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Q i) (Q j)) →
      (∀ p ∈ S, w p 0 = 1) →
      (∑ e ∈ Fintype.piFinset (fun _ : S => Finset.range (r + 1)),
        (∏ i ∈ I, if ∃ p : S, p.1 ∈ Q i ∧ e p ≠ 0 then (1 / 2 : ℝ) else 1) *
          ∏ p : S, w p.1 (e p)) =
        (∏ p ∈ S \ I.biUnion Q, ∑ a ∈ Finset.range (r + 1), w p a) *
          ∏ i ∈ I, (1 + ∏ p ∈ Q i, ∑ a ∈ Finset.range (r + 1), w p a) / 2 := by
  induction I using Finset.induction_on with
  | empty =>
    intro S _ _ _
    simp only [Finset.prod_empty, one_mul, Finset.biUnion_empty, Finset.sdiff_empty, mul_one]
    rw [(Finset.prod_univ_sum (t := fun _ : S => Finset.range (r + 1))
      (f := fun p a => w p.1 a)).symm]
    exact Finset.prod_coe_sort S (fun p => ∑ a ∈ Finset.range (r + 1), w p a)
  | @insert i0 I' hi0 ih =>
    intro S hsub hdisj hw0
    have hQi0_sub : Q i0 ⊆ S := hsub i0 (Finset.mem_insert_self i0 I')
    set S' : Finset ℕ := S \ Q i0
    set B_S := Fintype.piFinset (fun _ : S => Finset.range (r + 1))
    set B_Q := Fintype.piFinset (fun _ : Q i0 => Finset.range (r + 1))
    set B_S' := Fintype.piFinset (fun _ : S' => Finset.range (r + 1))
    let splitFn : (S → ℕ) → (Q i0 → ℕ) × (S' → ℕ) :=
      fun e => (fun p => e ⟨p.1, hQi0_sub p.2⟩, fun p => e ⟨p.1, (Finset.mem_sdiff.mp p.2).1⟩)
    let joinFn : (Q i0 → ℕ) × (S' → ℕ) → (S → ℕ) := fun ef p =>
      if h : p.1 ∈ Q i0 then ef.1 ⟨p.1, h⟩ else ef.2 ⟨p.1, Finset.mem_sdiff.mpr ⟨p.2, h⟩⟩
    let f1 : (Q i0 → ℕ) → ℝ := fun e1 =>
      (if ∃ p : Q i0, e1 p ≠ 0 then (1 / 2 : ℝ) else 1) * ∏ p : Q i0, w p.1 (e1 p)
    let f2 : (S' → ℕ) → ℝ := fun e2 =>
      (∏ i ∈ I', if ∃ p : S', p.1 ∈ Q i ∧ e2 p ≠ 0 then (1 / 2 : ℝ) else 1) * ∏ p : S', w p.1 (e2 p)
    have hbij :
        (∑ e ∈ B_S,
          (∏ i ∈ insert i0 I', if ∃ p : S, p.1 ∈ Q i ∧ e p ≠ 0 then (1 / 2 : ℝ) else 1) *
            ∏ p : S, w p.1 (e p)) = ∑ ef ∈ B_Q ×ˢ B_S', f1 ef.1 * f2 ef.2 := by
      refine Finset.sum_nbij' splitFn joinFn ?_ ?_ ?_ ?_ ?_
      · intro e he
        rw [Fintype.mem_piFinset] at he
        exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun p => he ⟨p.1, hQi0_sub p.2⟩,
          Fintype.mem_piFinset.mpr fun p => he ⟨p.1, (Finset.mem_sdiff.mp p.2).1⟩⟩
      · intro ef hef
        rcases Finset.mem_product.mp hef with ⟨he1, he2⟩
        rw [Fintype.mem_piFinset] at he1 he2 ⊢
        intro p; dsimp only [joinFn]; split_ifs with hp
        · exact he1 ⟨p.1, hp⟩
        · exact he2 ⟨p.1, Finset.mem_sdiff.mpr ⟨p.2, hp⟩⟩
      · intro e _; funext p; dsimp only [splitFn, joinFn]; split_ifs <;> rfl
      · intro ef _
        ext p
        · dsimp only [splitFn, joinFn]; split_ifs with h; rfl; exact absurd p.2 h
        · dsimp only [splitFn, joinFn]; split_ifs with h
          exact absurd h (Finset.mem_sdiff.mp p.2).2; rfl
      · intro e _
        rw [Finset.prod_insert hi0]
        have hi0_iff : (∃ p : S, p.1 ∈ Q i0 ∧ e p ≠ 0) ↔ ∃ p : Q i0, (splitFn e).1 p ≠ 0 :=
          ⟨fun ⟨p, hpQ, hne⟩ => ⟨⟨p.1, hpQ⟩, hne⟩, fun ⟨p, hne⟩ => ⟨⟨p.1, hQi0_sub p.2⟩, p.2, hne⟩⟩
        have hI'_prod :
            (∏ i ∈ I', if ∃ p : S, p.1 ∈ Q i ∧ e p ≠ 0 then (1 / 2 : ℝ) else 1) =
              ∏ i ∈ I', if ∃ p : S', p.1 ∈ Q i ∧ (splitFn e).2 p ≠ 0 then (1 / 2 : ℝ) else 1 := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hdisj_i := hdisj i0 (Finset.mem_insert_self i0 I') i (Finset.mem_insert_of_mem hi)
            (fun heq => hi0 (heq ▸ hi))
          have hiff : (∃ p : S, p.1 ∈ Q i ∧ e p ≠ 0) ↔ ∃ p : S', p.1 ∈ Q i ∧ (splitFn e).2 p ≠ 0 :=
            ⟨fun ⟨p, hpQ, hne⟩ => ⟨⟨p.1, Finset.mem_sdiff.mpr ⟨p.2, Finset.disjoint_right.mp hdisj_i hpQ⟩⟩,
              hpQ, hne⟩, fun ⟨p, hpQ, hne⟩ => ⟨⟨p.1, (Finset.mem_sdiff.mp p.2).1⟩, hpQ, hne⟩⟩
          by_cases hc : ∃ p : S, p.1 ∈ Q i ∧ e p ≠ 0
          · rw [ite_t hc, ite_t (hiff.mp hc)]
          · rw [ite_f hc, ite_f (mt hiff.mpr hc)]
        have hprod_w :
            (∏ p : S, w p.1 (e p)) =
              (∏ p : Q i0, w p.1 ((splitFn e).1 p)) * (∏ p : S', w p.1 ((splitFn e).2 p)) := by
          let f : ℕ → ℝ := fun x => if hx : x ∈ S then w x (e ⟨x, hx⟩) else 1
          have h1 : (∏ p : S, w p.1 (e p)) = ∏ x ∈ S, f x := by
            rw [← Finset.prod_coe_sort S f]
            refine Finset.prod_congr rfl fun p _ => ?_
            dsimp only [f]; split_ifs with h; rfl; exact absurd p.2 h
          have h2 : (∏ p : Q i0, w p.1 ((splitFn e).1 p)) = ∏ x ∈ Q i0, f x := by
            rw [← Finset.prod_coe_sort (Q i0) f]
            refine Finset.prod_congr rfl fun p _ => ?_
            dsimp only [f, splitFn]; split_ifs with h; rfl; exact absurd (hQi0_sub p.2) h
          have h3 : (∏ p : S', w p.1 ((splitFn e).2 p)) = ∏ x ∈ S', f x := by
            rw [← Finset.prod_coe_sort S' f]
            refine Finset.prod_congr rfl fun p _ => ?_
            dsimp only [f, splitFn]; split_ifs with h; rfl
            exact absurd (Finset.mem_sdiff.mp p.2).1 h
          rw [h1, h2, h3, ← Finset.prod_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset hQi0_sub]
        have hi0_eq :
            (if ∃ p : S, p.1 ∈ Q i0 ∧ e p ≠ 0 then (1 / 2 : ℝ) else 1) =
              if ∃ p : Q i0, (splitFn e).1 p ≠ 0 then (1 / 2 : ℝ) else 1 := by
          by_cases hc : ∃ p : S, p.1 ∈ Q i0 ∧ e p ≠ 0
          · rw [ite_t hc, ite_t (hi0_iff.mp hc)]
          · rw [ite_f hc, ite_f (mt hi0_iff.mpr hc)]
        dsimp only [f1, f2]; rw [hi0_eq, hI'_prod, hprod_w]; ring
    rw [hbij, Finset.sum_product, ← Finset.sum_mul_sum]
    have hQ_eval : (∑ e1 ∈ B_Q, f1 e1) = (1 + ∏ p ∈ Q i0, ∑ a ∈ Finset.range (r + 1), w p a) / 2 :=
      tilted_block_sum_eq (Q i0) w r (fun p hp => hw0 p (hQi0_sub hp))
    have hS'_sub : ∀ i ∈ I', Q i ⊆ S' := fun i hi p hp => Finset.mem_sdiff.mpr
      ⟨hsub i (Finset.mem_insert_of_mem hi) hp,
       Finset.disjoint_right.mp (hdisj i0 (Finset.mem_insert_self i0 I') i
         (Finset.mem_insert_of_mem hi) (fun heq => hi0 (heq ▸ hi))) hp⟩
    have hS'_eval : (∑ e2 ∈ B_S', f2 e2) =
        (∏ p ∈ S' \ I'.biUnion Q, ∑ a ∈ Finset.range (r + 1), w p a) *
          ∏ i ∈ I', (1 + ∏ p ∈ Q i, ∑ a ∈ Finset.range (r + 1), w p a) / 2 :=
      ih S' hS'_sub (fun i hi j hj =>
        hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
        (fun p hp => hw0 p (Finset.mem_sdiff.mp hp).1)
    have hsdiff_eq : S' \ I'.biUnion Q = S \ (insert i0 I').biUnion Q := by
      ext p
      simp only [S', Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hpS, hni0⟩, hnI'⟩
        refine ⟨hpS, ?_⟩
        rintro ⟨a, rfl | ha, hpa⟩
        · exact hni0 hpa
        · exact hnI' ⟨a, ha, hpa⟩
      · rintro ⟨hpS, hnot⟩
        exact ⟨⟨hpS, fun h => hnot ⟨i0, Or.inl rfl, h⟩⟩, fun ⟨a, ha, hpa⟩ => hnot ⟨a, Or.inr ha, hpa⟩⟩
    rw [hQ_eval, hS'_eval, hsdiff_eq, Finset.prod_insert hi0]; ring

theorem mx_atypical_bound (k : ℕ) :
    ∃ u0 : ℕ, 16 ≤ u0 ∧ ∀ u r : ℕ, u0 ≤ u → 1 ≤ r →
      (r : ℝ) ≤ (1 / 24 : ℝ) * Real.log (Real.log (u : ℝ)) →
      (∑ d ∈ Finset.range (Nat.floor ((u : ℝ) ^ (r : ℝ)) + 1),
        if 1 ≤ d ∧ ¬ GoldbachTypeI.qhl u 2 k d ∧ ArithmeticFunction.cardFactors d = r ∧
            (∀ p ∈ d.primeFactors, (p : ℝ) ≤ (u : ℝ))
          then rfun2 d / (d : ℝ) else 0) ≤
        (2 : ℝ) ^ (3 * k) * Real.exp 2 * (r : ℝ) * Real.exp (-((r : ℝ) / 256)) *
          ((Real.log (Real.log (u : ℝ))) ^ r / (Nat.factorial r : ℝ)) := by
  obtain ⟨xRec, _, hRec⟩ :=
    GoldbachTypeI.q56 (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      GoldbachSubexp.grh_half
  let L0 : ℝ := Real.exp 60
  let u0 : ℕ := max (max xRec 16) (Nat.ceil (Real.exp L0) + 1)
  refine ⟨u0, le_trans (le_max_right xRec 16) (le_max_left _ _), fun u r hu hr1 hr_le => ?_⟩
  have hu_rec : xRec ≤ u := le_trans (le_trans (le_max_left xRec 16) (le_max_left _ _)) hu
  have hu16 : 16 ≤ u := le_trans (le_trans (le_max_right xRec 16) (le_max_left _ _)) hu
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  set L : ℝ := Real.log (u : ℝ)
  set L2 : ℝ := Real.log L
  have hL_ge : L0 ≤ L := by
    have h1 : Real.exp L0 ≤ (u : ℝ) := le_trans (Nat.le_ceil _) (by
      have := le_trans (le_max_right (max xRec 16) _) hu
      exact_mod_cast (show Nat.ceil (Real.exp L0) ≤ u by omega))
    calc L0 = Real.log (Real.exp L0) := (Real.log_exp L0).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos L0) h1
  have hL2_ge60 : 60 ≤ L2 := by
    calc (60 : ℝ) = Real.log L0 := (Real.log_exp 60).symm
      _ ≤ L2 := Real.log_le_log (Real.exp_pos 60) hL_ge
  have hL_ge100 : 100 ≤ L := by
    have h2 : (2 : ℝ) ^ 7 ≤ (Real.exp 1) ^ 7 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 7
    rw [← Real.exp_nat_mul] at h2
    have h3 : Real.exp 7 ≤ Real.exp 60 := Real.exp_le_exp.mpr (by norm_num)
    norm_num at h2; linarith
  have hL_pos : 0 < L := by linarith
  have hL2_pos : 0 < L2 := by linarith
  set z : ℝ := (r : ℝ) / L2
  have hz_pos : 0 < z := div_pos (by exact_mod_cast hr1) hL2_pos
  have hz_le : z ≤ 1 / 24 := (div_le_iff₀ hL2_pos).mpr (by linarith)
  set B : ℕ := GoldbachTypeI.q6j u
  set P_all : Finset ℕ := (Nat.primesLE u).filter (fun p : ℕ => 2 < p)
  let Q : ℕ → Finset ℕ := fun i => GoldbachTypeI.q02 u 2 i
  have hP_ge3 : ∀ p ∈ P_all, 3 ≤ p := fun p hp => by
    have h2 : 2 < p := (Finset.mem_filter.mp hp).2; omega
  have hQ_sub : ∀ i ∈ Finset.range B, Q i ⊆ P_all := by
    intro i hi p hp
    have hiB : i < B := Finset.mem_range.mp hi
    have hpr : p.Prime := GoldbachTypeI.q1z hp
    have hcop2 : Nat.Coprime p 2 := GoldbachTypeI.q5k hp
    have hp_gt2 : 2 < p := by
      have := hpr.two_le; have hne : p ≠ 2 := fun h => by subst h; norm_num at hcop2
      omega
    have hq1n_le_u : GoldbachTypeI.q1n u ≤ u := by
      unfold GoldbachTypeI.q1n
      refine Nat.floor_le_of_le ?_
      have hrpow : L ^ (3 / 10 : ℝ) ≤ L := by
        calc L ^ (3 / 10 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = L := Real.rpow_one L
      exact le_trans (Real.exp_le_exp.mpr hrpow) (Real.exp_log hu_pos).le
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨le_trans (GoldbachTypeI.q9q hu16 hiB hp) hq1n_le_u, hpr⟩, hp_gt2⟩
  have hQ_disj : ∀ i ∈ Finset.range B, ∀ j ∈ Finset.range B, i ≠ j → Disjoint (Q i) (Q j) :=
    fun _ _ _ _ hne => GoldbachTypeI.q3c (by omega) hne
  have hQ_ge48 : ∀ i ∈ Finset.range B, ∀ p ∈ Q i, (48 : ℝ) ≤ (p : ℝ) := by
    intro i _ p hp
    have hlo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hq12_ge4 : (4 : ℝ) ≤ GoldbachTypeI.q12 u i := by
      unfold GoldbachTypeI.q12
      have h410 : (4 : ℝ) ^ (10 : ℝ) ≤ L := by
        have h2 : (2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 20
        rw [← Real.exp_nat_mul] at h2
        have h3 : Real.exp 20 ≤ Real.exp 60 := Real.exp_le_exp.mpr (by norm_num)
        norm_num at h2 ⊢; linarith
      have hpow := Real.rpow_le_rpow (by positivity) h410 (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_mul (by norm_num)] at hpow; norm_num at hpow
      nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := i)]
    have hexp4 : (48 : ℝ) ≤ Real.exp (GoldbachTypeI.q12 u i) := by
      have h1 : (2.71 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
      rw [← Real.exp_nat_mul] at h1; norm_num at h1
      linarith [Real.exp_le_exp.mpr hq12_ge4]
    have hfl48 : 48 ≤ Nat.floor (Real.exp (GoldbachTypeI.q12 u i)) := Nat.le_floor hexp4
    exact_mod_cast (show 48 ≤ p by omega)
  set D_atyp : Finset ℕ := (Finset.range (Nat.floor ((u : ℝ) ^ (r : ℝ)) + 1)).filter
    (fun d : ℕ => 1 ≤ d ∧ Odd d ∧ ¬ GoldbachTypeI.qhl u 2 k d ∧
      ArithmeticFunction.cardFactors d = r ∧ ∀ p ∈ d.primeFactors, (p : ℝ) ≤ (u : ℝ))
  have hlhs_eq :
      (∑ d ∈ Finset.range (Nat.floor ((u : ℝ) ^ (r : ℝ)) + 1),
        if 1 ≤ d ∧ ¬ GoldbachTypeI.qhl u 2 k d ∧ ArithmeticFunction.cardFactors d = r ∧
            (∀ p ∈ d.primeFactors, (p : ℝ) ≤ (u : ℝ))
          then rfun2 d / (d : ℝ) else 0) = ∑ d ∈ D_atyp, rho d / (d : ℝ) := by
    rw [← Finset.sum_filter]
    have h1 :
        ∑ d ∈ (Finset.range (Nat.floor ((u : ℝ) ^ (r : ℝ)) + 1)).filter
            (fun d : ℕ => 1 ≤ d ∧ ¬ GoldbachTypeI.qhl u 2 k d ∧ ArithmeticFunction.cardFactors d = r ∧
              ∀ p ∈ d.primeFactors, (p : ℝ) ≤ (u : ℝ)), rfun2 d / (d : ℝ) =
          ∑ d ∈ D_atyp, rfun2 d / (d : ℝ) := by
      symm
      refine Finset.sum_subset (fun d hd => ?_) (fun d hd hnot => ?_)
      · rcases Finset.mem_filter.mp hd with ⟨hR, hd1, _, hnq, hcf, hpf⟩
        exact Finset.mem_filter.mpr ⟨hR, hd1, hnq, hcf, hpf⟩
      · have hne_odd : ¬ Odd d := fun hodd => by
          rcases Finset.mem_filter.mp hd with ⟨hR, hd1, hnq, hcf, hpf⟩
          exact hnot (Finset.mem_filter.mpr ⟨hR, hd1, hodd, hnq, hcf, hpf⟩)
        unfold rfun2; rw [ite_f hne_odd, zero_div]
    rw [h1]
    exact Finset.sum_congr rfl fun d hd => by unfold rfun2; rw [ite_t (Finset.mem_filter.mp hd).2.2.1]
  rw [hlhs_eq]
  set B_all := Fintype.piFinset (fun _ : P_all => Finset.range (r + 1))
  let φ : ℕ → (P_all → ℕ) := fun d p => d.factorization p.1
  have hmaps : ∀ d ∈ D_atyp, φ d ∈ B_all := fun d hd => Fintype.mem_piFinset.mpr fun p => by
    have hcf : ArithmeticFunction.cardFactors d = r := (Finset.mem_filter.mp hd).2.2.2.2.1
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    dsimp only [φ]
    by_cases hp_in : p.1 ∈ d.primeFactors
    · rw [← hcf, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
      exact Finset.single_le_sum (f := fun q => d.factorization q) (fun _ _ => Nat.zero_le _) hp_in
    · have h0 : d.factorization p.1 = 0 := by
        by_contra hne
        exact hp_in (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
      omega
  have hpf_sub : ∀ d ∈ D_atyp, d.primeFactors ⊆ P_all := fun d hd p hp => by
    rcases Finset.mem_filter.mp hd with ⟨_, _, hodd, _, _, hple⟩
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_gt2 : 2 < p := by
      have := hpr.two_le; by_contra hlt; have hp2 : p = 2 := by omega
      subst hp2; exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by exact_mod_cast hple p hp, hpr⟩, hp_gt2⟩
  have hinj : Set.InjOn φ D_atyp := fun d1 hd1 d2 hd2 heq => by
    rw [prod_factorization_eq_of_sub (by have := (Finset.mem_filter.mp hd1).2.1; omega) (hpf_sub d1 hd1),
      prod_factorization_eq_of_sub (by have := (Finset.mem_filter.mp hd2).2.1; omega) (hpf_sub d2 hd2)]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hval := congr_fun heq ⟨p, hp⟩; dsimp only [φ] at hval; rw [hval]
  have hterm_le : ∀ d ∈ D_atyp,
      rho d / (d : ℝ) ≤ (2 : ℝ) ^ (3 * k) * z⁻¹ ^ r *
        ((∏ i ∈ Finset.range B, if ∃ p : P_all, p.1 ∈ Q i ∧ φ d p ≠ 0 then (1 / 2 : ℝ) else 1) *
          ∏ p : P_all, primeWt z p.1 (φ d p)) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨_, hd1, _, hnq, hcf, _⟩
    have hd0 : d ≠ 0 := by omega
    have hsub := hpf_sub d hd
    have hcard_lt : (GoldbachTypeI.q9h u 2 d).card < 3 * k := by unfold GoldbachTypeI.qhl at hnq; omega
    have h2pow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * k) * (1 / 2 : ℝ) ^ (GoldbachTypeI.q9h u 2 d).card := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) hcard_lt.le
    have hprod_half :
        (∏ i ∈ Finset.range B, if ∃ p : P_all, p.1 ∈ Q i ∧ φ d p ≠ 0 then (1 / 2 : ℝ) else 1) =
          (1 / 2 : ℝ) ^ (GoldbachTypeI.q9h u 2 d).card := by
      have hiff : ∀ i ∈ Finset.range B,
          (∃ p : P_all, p.1 ∈ Q i ∧ φ d p ≠ 0) ↔ i ∈ GoldbachTypeI.q9h u 2 d := fun i hi => by
        constructor
        · rintro ⟨p, hpQ, hne⟩
          have hp_in : p.1 ∈ d.primeFactors := by
            rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
          refine Finset.mem_filter.mpr ⟨hi, Finset.card_pos.mpr ?_⟩
          exact ⟨p.1, Finset.mem_filter.mpr ⟨hpQ, Nat.dvd_of_mem_primeFactors hp_in⟩⟩
        · intro hmem
          rcases Finset.mem_filter.mp hmem with ⟨_, hpos⟩
          rcases Finset.card_pos.mp hpos with ⟨p, hp⟩
          rcases Finset.mem_filter.mp hp with ⟨hpQ, hpd⟩
          have hp_in : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨GoldbachTypeI.q1z hpQ, hpd, hd0⟩
          exact ⟨⟨p, hQ_sub i hi hpQ⟩, hpQ,
            Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])⟩
      have h1 :
          (∏ i ∈ Finset.range B, if ∃ p : P_all, p.1 ∈ Q i ∧ φ d p ≠ 0 then (1 / 2 : ℝ) else 1) =
            ∏ i ∈ Finset.range B, if i ∈ GoldbachTypeI.q9h u 2 d then (1 / 2 : ℝ) else 1 := by
        refine Finset.prod_congr rfl fun i hi => ?_
        by_cases hc : ∃ p : P_all, p.1 ∈ Q i ∧ φ d p ≠ 0
        · rw [ite_t hc, ite_t ((hiff i hi).mp hc)]
        · rw [ite_f hc, ite_f (mt (hiff i hi).mpr hc)]
      rw [h1, ← Finset.prod_filter]
      have hfilt_eq : (Finset.range B).filter (fun i => i ∈ GoldbachTypeI.q9h u 2 d) =
          GoldbachTypeI.q9h u 2 d := by
        ext i; simp only [Finset.mem_filter, GoldbachTypeI.q9h]; tauto
      rw [hfilt_eq, Finset.prod_const]
    have hprod_wt : (∏ p : P_all, primeWt z p.1 (φ d p)) = rho d / (d : ℝ) * z ^ r := by
      dsimp only [φ]
      rw [Finset.prod_coe_sort P_all (fun p => primeWt z p (d.factorization p))]
      have hsub_eq : (∏ p ∈ P_all, primeWt z p (d.factorization p)) =
          ∏ p ∈ d.primeFactors, primeWt z p (d.factorization p) := by
        symm; refine Finset.prod_subset hsub fun p _ hnot => ?_
        have h0 : d.factorization p = 0 := by
          by_contra hne
          exact hnot (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
        rw [h0, primeWt_zero]
      rw [hsub_eq]
      have hrho_eq : rho d = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
        unfold rho; refine Finset.prod_congr ?_ fun _ _ => rfl
        ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        exact fun hp => (Finset.mem_filter.mp (hsub hp)).2
      have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ (d.factorization p) := by
        have h := (Nat.prod_factorization_pow_eq_self hd0).symm
        rw [Finsupp.prod, Nat.support_factorization] at h
        conv_lhs => rw [h]
        push_cast; rfl
      have hz_pow : z ^ r = ∏ p ∈ d.primeFactors, z ^ (d.factorization p) := by
        rw [← hcf, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
          Nat.support_factorization, Finset.prod_pow_eq_pow_sum]
      rw [hrho_eq, hd_prod, hz_pow, div_mul_eq_mul_div, ← Finset.prod_mul_distrib,
        ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hne : d.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      unfold primeWt; rw [ite_f hne, div_pow]; ring
    rw [hprod_half, hprod_wt]
    have hz_cancel : z⁻¹ ^ r * (rho d / (d : ℝ) * z ^ r) = rho d / (d : ℝ) := by
      rw [inv_pow]; field_simp [pow_ne_zero r hz_pos.ne']
    calc
      rho d / (d : ℝ) = (rho d / (d : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (rho d / (d : ℝ)) * ((2 : ℝ) ^ (3 * k) * (1 / 2 : ℝ) ^ (GoldbachTypeI.q9h u 2 d).card) :=
          mul_le_mul_of_nonneg_left h2pow_ge (div_nonneg (rho_nonneg d) (Nat.cast_nonneg d))
      _ = (2 : ℝ) ^ (3 * k) * z⁻¹ ^ r *
            ((1 / 2 : ℝ) ^ (GoldbachTypeI.q9h u 2 d).card * (rho d / (d : ℝ) * z ^ r)) := by
          linear_combination (2 : ℝ) ^ (3 * k) * (1 / 2 : ℝ) ^ (GoldbachTypeI.q9h u 2 d).card * (-hz_cancel)
  have hsum_euler :
      (∑ d ∈ D_atyp, rho d / (d : ℝ)) ≤ (2 : ℝ) ^ (3 * k) * z⁻¹ ^ r *
        ((∏ p ∈ P_all \ (Finset.range B).biUnion Q, ∑ a ∈ Finset.range (r + 1), primeWt z p a) *
          ∏ i ∈ Finset.range B, (1 + ∏ p ∈ Q i, ∑ a ∈ Finset.range (r + 1), primeWt z p a) / 2) := by
    let G : (P_all → ℕ) → ℝ := fun e =>
      (∏ i ∈ Finset.range B, if ∃ p : P_all, p.1 ∈ Q i ∧ e p ≠ 0 then (1 / 2 : ℝ) else 1) *
        ∏ p : P_all, primeWt z p.1 (e p)
    have h1 : (∑ d ∈ D_atyp, rho d / (d : ℝ)) ≤ (2 : ℝ) ^ (3 * k) * z⁻¹ ^ r * ∑ e ∈ B_all, G e := by
      calc
        ∑ d ∈ D_atyp, rho d / (d : ℝ) ≤ ∑ d ∈ D_atyp, (2 : ℝ) ^ (3 * k) * z⁻¹ ^ r * G (φ d) :=
          Finset.sum_le_sum hterm_le
        _ = (2 : ℝ) ^ (3 * k) * z⁻¹ ^ r * ∑ e ∈ D_atyp.image φ, G e := by
            rw [← Finset.mul_sum, Finset.sum_image (f := G) (fun x hx y hy hxy => hinj hx hy hxy)]
        _ ≤ (2 : ℝ) ^ (3 * k) * z⁻¹ ^ r * ∑ e ∈ B_all, G e :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.mpr hmaps) fun e _ _ => mul_nonneg
                (Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num)
                (Finset.prod_nonneg fun p _ => primeWt_nonneg hz_pos.le (hP_ge3 p.1 p.2) _)) (by positivity)
    rwa [tilted_multi_block_sum_eq (Finset.range B) Q (primeWt z) r P_all hQ_sub hQ_disj
      (fun p _ => primeWt_zero z p)] at h1
  set P_rem : Finset ℕ := P_all \ (Finset.range B).biUnion Q
  have hrem_le :
      (∏ p ∈ P_rem, ∑ a ∈ Finset.range (r + 1), primeWt z p a) ≤
        Real.exp (z * (∑ p ∈ P_rem, (1 : ℝ) / (p : ℝ)) +
          6 * z * (∑ p ∈ P_rem, (1 : ℝ) / (p : ℝ) ^ 2)) := by
    have h1 := Finset.prod_le_prod₀ (s := P_rem)
      (fun p hp => Finset.sum_nonneg fun a _ => primeWt_nonneg hz_pos.le (hP_ge3 p (Finset.mem_sdiff.mp hp).1) a)
      (fun p hp => local_euler_factor_le hz_pos.le (by linarith) (hP_ge3 p (Finset.mem_sdiff.mp hp).1) r)
    rw [← Real.exp_sum] at h1
    have hsum_eq : (∑ p ∈ P_rem, (z / (p : ℝ) + 6 * z / (p : ℝ) ^ 2)) =
        z * (∑ p ∈ P_rem, (1 : ℝ) / (p : ℝ)) + 6 * z * (∑ p ∈ P_rem, (1 : ℝ) / (p : ℝ) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
    rwa [hsum_eq] at h1
  have hblocks_le :
      (∏ i ∈ Finset.range B, (1 + ∏ p ∈ Q i, ∑ a ∈ Finset.range (r + 1), primeWt z p a) / 2) ≤
        Real.exp ((3 / 4 : ℝ) * z * ∑ i ∈ Finset.range B, ∑ p ∈ Q i, (1 : ℝ) / (p : ℝ)) := by
    have hblk : ∀ i ∈ Finset.range B,
        (1 + ∏ p ∈ Q i, ∑ a ∈ Finset.range (r + 1), primeWt z p a) / 2 ≤
          Real.exp ((3 / 4 : ℝ) * z * ∑ p ∈ Q i, (1 : ℝ) / (p : ℝ)) := by
      intro i hi
      set Vi : ℝ := ∑ p ∈ Q i, (1 : ℝ) / (p : ℝ)
      have hVi_hi : Vi ≤ 3 :=
        (hRec u 2 hu_rec (by norm_num) (by nlinarith : 2 ≤ u ^ 2) i (Finset.mem_range.mp hi)).2
      have hVi_nn : 0 ≤ Vi := Finset.sum_nonneg fun _ _ => by positivity
      have hprod_le : (∏ p ∈ Q i, ∑ a ∈ Finset.range (r + 1), primeWt z p a) ≤
          Real.exp ((9 / 8 : ℝ) * z * Vi) := by
        have h1 := Finset.prod_le_prod₀ (s := Q i)
          (fun p hp => Finset.sum_nonneg fun a _ => primeWt_nonneg hz_pos.le (hP_ge3 p (hQ_sub i hi hp)) a)
          (fun p hp => local_euler_factor_le hz_pos.le (by linarith) (hP_ge3 p (hQ_sub i hi hp)) r)
        rw [← Real.exp_sum] at h1
        refine le_trans h1 (Real.exp_le_exp.mpr ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp48 : (48 : ℝ) ≤ (p : ℝ) := hQ_ge48 i hi p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hsq : 6 / (p : ℝ) ^ 2 ≤ (1 / 8 : ℝ) / (p : ℝ) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hp_pos) hp_pos]; nlinarith
        have hmul := mul_le_mul_of_nonneg_left hsq hz_pos.le
        have he1 : z / (p : ℝ) + 6 * z / (p : ℝ) ^ 2 = z / (p : ℝ) + z * (6 / (p : ℝ) ^ 2) := by ring
        have he2 : (9 / 8 : ℝ) * z * ((1 : ℝ) / (p : ℝ)) = z / (p : ℝ) + z * ((1 / 8 : ℝ) / (p : ℝ)) := by ring
        linarith only [hmul, he1, he2]
      have hhalf := one_add_exp_div_two_le (by positivity : 0 ≤ (9 / 8 : ℝ) * z * Vi) (by nlinarith)
      calc (1 + ∏ p ∈ Q i, ∑ a ∈ Finset.range (r + 1), primeWt z p a) / 2
          ≤ (1 + Real.exp ((9 / 8 : ℝ) * z * Vi)) / 2 := by linarith
        _ ≤ Real.exp ((2 / 3 : ℝ) * ((9 / 8 : ℝ) * z * Vi)) := hhalf
        _ = Real.exp ((3 / 4 : ℝ) * z * Vi) := by congr 1; ring
    have h1 := Finset.prod_le_prod₀ (s := Finset.range B) (fun i hi => by
      have : 0 ≤ ∏ p ∈ Q i, ∑ a ∈ Finset.range (r + 1), primeWt z p a :=
        Finset.prod_nonneg fun p hp => Finset.sum_nonneg fun a _ =>
          primeWt_nonneg hz_pos.le (hP_ge3 p (hQ_sub i hi hp)) a
      linarith) hblk
    rwa [← Real.exp_sum, ← Finset.mul_sum] at h1
  have hsum_all_eq : (∑ p ∈ P_rem, (1 : ℝ) / (p : ℝ)) +
      (∑ i ∈ Finset.range B, ∑ p ∈ Q i, (1 : ℝ) / (p : ℝ)) = ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ) := by
    rw [← Finset.sum_biUnion hQ_disj, ← Finset.sum_union Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset (Finset.biUnion_subset.mpr hQ_sub)]
  have hmertens : ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ) ≤ L2 + 4 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
      (mertens_second_upper u (by omega))
  have hsq_le : ∑ p ∈ P_rem, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
      have ha := (Finset.mem_sdiff.mp hp).1
      exact Finset.mem_Icc.mpr ⟨by have := hP_ge3 p ha; omega,
        Nat.le_of_mem_primesLE (Finset.mem_filter.mp ha).1⟩) fun _ _ _ => by positivity)
      (sum_inv_sq_Icc_le u)
  have hblocks_lo : L2 / 64 ≤ ∑ i ∈ Finset.range B, ∑ p ∈ Q i, (1 : ℝ) / (p : ℝ) := by
    have h1 : (B : ℝ) * (1 / 8 : ℝ) ≤ ∑ i ∈ Finset.range B, ∑ p ∈ Q i, (1 : ℝ) / (p : ℝ) := by
      calc (B : ℝ) * (1 / 8 : ℝ) = ∑ _i ∈ Finset.range B, (1 / 8 : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i hi =>
            (hRec u 2 hu_rec (by norm_num) (by nlinarith : 2 ≤ u ^ 2) i (Finset.mem_range.mp hi)).1
    have hB_ge : L2 / 8 ≤ (B : ℝ) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
      have hfl : (1 / 10 : ℝ) * L2 / Real.log 2 < (B : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiv : L2 / 7 ≤ (1 / 10 : ℝ) * L2 / Real.log 2 := by
        rw [div_le_div_iff₀ (by norm_num) hlog2_pos]; nlinarith
      linarith
    linarith
  have hexp_comb :
      (∏ p ∈ P_rem, ∑ a ∈ Finset.range (r + 1), primeWt z p a) *
          (∏ i ∈ Finset.range B, (1 + ∏ p ∈ Q i, ∑ a ∈ Finset.range (r + 1), primeWt z p a) / 2) ≤
        Real.exp ((r : ℝ) + 1 - (r : ℝ) / 256) := by
    have hmul := mul_le_mul hrem_le hblocks_le (Finset.prod_nonneg fun i hi => by
      have : 0 ≤ ∏ p ∈ Q i, ∑ a ∈ Finset.range (r + 1), primeWt z p a :=
        Finset.prod_nonneg fun p hp => Finset.sum_nonneg fun a _ =>
          primeWt_nonneg hz_pos.le (hP_ge3 p (hQ_sub i hi hp)) a
      linarith) (Real.exp_nonneg _)
    rw [← Real.exp_add] at hmul
    refine le_trans hmul (Real.exp_le_exp.mpr ?_)
    have hzr : z * L2 = (r : ℝ) := by dsimp only [z]; field_simp [hL2_pos.ne']
    have hcomb1 :
        z * (∑ p ∈ P_rem, (1 : ℝ) / (p : ℝ)) + 6 * z * (∑ p ∈ P_rem, (1 : ℝ) / (p : ℝ) ^ 2) +
          (3 / 4 : ℝ) * z * (∑ i ∈ Finset.range B, ∑ p ∈ Q i, (1 : ℝ) / (p : ℝ)) =
        z * ((∑ p ∈ P_rem, (1 : ℝ) / (p : ℝ)) +
          (∑ i ∈ Finset.range B, ∑ p ∈ Q i, (1 : ℝ) / (p : ℝ))) +
          6 * z * (∑ p ∈ P_rem, (1 : ℝ) / (p : ℝ) ^ 2) -
          (1 / 4 : ℝ) * z * (∑ i ∈ Finset.range B, ∑ p ∈ Q i, (1 : ℝ) / (p : ℝ)) := by ring
    rw [hcomb1, hsum_all_eq]
    have h1 := mul_le_mul_of_nonneg_left hmertens hz_pos.le
    have h2 := mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ 6 * z)
    have h3 := mul_le_mul_of_nonneg_left hblocks_lo (by positivity : 0 ≤ (1 / 4 : ℝ) * z)
    have h4 : (1 / 4 : ℝ) * z * (L2 / 64) = (r : ℝ) / 256 := by rw [← hzr]; ring
    linarith only [h1, h2, h3, h4, hzr, hz_le]
  have hfinal_prod :
      z⁻¹ ^ r * Real.exp ((r : ℝ) + 1 - (r : ℝ) / 256) ≤
        Real.exp 2 * (r : ℝ) * Real.exp (-((r : ℝ) / 256)) * (L2 ^ r / (Nat.factorial r : ℝ)) := by
    rw [show z⁻¹ ^ r = L2 ^ r / (r : ℝ) ^ r by dsimp only [z]; rw [inv_div, div_pow],
      show Real.exp ((r : ℝ) + 1 - (r : ℝ) / 256) =
        Real.exp 1 * (Real.exp 1) ^ r * Real.exp (-((r : ℝ) / 256)) by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring]
    have hst := exp_div_pow_le_factorial hr1; rw [div_pow] at hst
    calc
      L2 ^ r / (r : ℝ) ^ r * (Real.exp 1 * Real.exp 1 ^ r * Real.exp (-((r : ℝ) / 256)))
        = Real.exp 1 * Real.exp (-((r : ℝ) / 256)) * L2 ^ r * (Real.exp 1 ^ r / (r : ℝ) ^ r) := by ring
      _ ≤ Real.exp 1 * Real.exp (-((r : ℝ) / 256)) * L2 ^ r *
            (Real.exp 1 * (r : ℝ) / (Nat.factorial r : ℝ)) :=
          mul_le_mul_of_nonneg_left hst (by positivity)
      _ = (Real.exp 1 * Real.exp 1) * (r : ℝ) * Real.exp (-((r : ℝ) / 256)) *
            (L2 ^ r / (Nat.factorial r : ℝ)) := by ring
      _ = Real.exp 2 * (r : ℝ) * Real.exp (-((r : ℝ) / 256)) *
            (L2 ^ r / (Nat.factorial r : ℝ)) := by rw [← Real.exp_add]; norm_num
  calc
    ∑ d ∈ D_atyp, rho d / (d : ℝ)
      ≤ (2 : ℝ) ^ (3 * k) * z⁻¹ ^ r * Real.exp ((r : ℝ) + 1 - (r : ℝ) / 256) :=
        le_trans hsum_euler (mul_le_mul_of_nonneg_left hexp_comb (by positivity))
    _ = (2 : ℝ) ^ (3 * k) * (z⁻¹ ^ r * Real.exp ((r : ℝ) + 1 - (r : ℝ) / 256)) := by ring
    _ ≤ (2 : ℝ) ^ (3 * k) * (Real.exp 2 * (r : ℝ) * Real.exp (-((r : ℝ) / 256)) *
          (L2 ^ r / (Nat.factorial r : ℝ))) :=
        mul_le_mul_of_nonneg_left hfinal_prod (by positivity)
    _ = (2 : ℝ) ^ (3 * k) * Real.exp 2 * (r : ℝ) * Real.exp (-((r : ℝ) / 256)) *
          (L2 ^ r / (Nat.factorial r : ℝ)) := by ring


end

end KcOmegaShift2SatheLimit
