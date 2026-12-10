import Mathlib

namespace Conjectures.Goldbach.Landau1908Dirichlet

open Filter Topology Finset MeasureTheory

/-! ### Elementary Finset product/sum helpers -/

private lemma real_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
      rw [Finset.prod_cons]
      have h1 : 1 ≤ f a := hf a (Finset.mem_cons_self a t)
      have h2 : 1 ≤ ∏ i ∈ t, f i := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
      nlinarith

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have hfa := hf a (Finset.mem_cons_self a t)
      have hga := hfg a (Finset.mem_cons_self a t)
      have hft := Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi)
      have hgt := ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
        (fun i hi => hfg i (Finset.mem_cons_of_mem hi))
      exact mul_le_mul hga hgt hft (hfa.trans hga)

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a t ha ih =>
      have hfa := hf a (Finset.mem_cons_self a t)
      have hft := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
      have hadd : Continuous (fun x : ℝ => f a x + ∑ i ∈ t, f i x) := Continuous.add hfa hft
      convert hadd using 1
      ext x
      exact Finset.sum_cons ha

private lemma continuousAt_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {x₀ : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x : ℝ => ∏ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuousAt_const
  | cons a t ha ih =>
      have hfa := hf a (Finset.mem_cons_self a t)
      have hft := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
      have hmul : ContinuousAt (fun x : ℝ => f a x * ∏ i ∈ t, f i x) x₀ := hfa.mul hft
      convert hmul using 1
      ext x
      exact Finset.prod_cons ha

private lemma integral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons c t hc ih =>
      have hfc := hf c (Finset.mem_cons_self c t)
      have hf' : ∀ i ∈ t, IntervalIntegrable (f i) volume a b :=
        fun i hi => hf i (Finset.mem_cons_of_mem hi)
      have hft : IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
        clear ih hfc hf hc
        induction t using Finset.cons_induction with
        | empty => simp
        | cons d u hd ihu =>
            have h1 := hf' d (Finset.mem_cons_self d u)
            have h2 := ihu fun i hi => hf' i (Finset.mem_cons_of_mem hi)
            have := h1.add h2
            convert this using 1
            ext x; exact Finset.sum_cons (f := fun i => f i x) hd
      have hstep : ∫ x in a..b, (f c x + ∑ i ∈ t, f i x) =
          (∫ x in a..b, f c x) + ∫ x in a..b, ∑ i ∈ t, f i x :=
        intervalIntegral.integral_add hfc hft
      rw [Finset.sum_cons hc, ← ih fun i hi => hf i (Finset.mem_cons_of_mem hi), ← hstep]
      refine intervalIntegral.integral_congr fun x _ => Finset.sum_cons hc

private lemma telescope_inv_Ioc (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Ioc 1 M, ((((n - 1 : ℕ) : ℝ))⁻¹ - ((n : ℝ))⁻¹) = 1 - ((M : ℝ))⁻¹ := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k _hk ih =>
      have hsp : Finset.Ioc 1 (k + 1) = insert (k + 1) (Finset.Ioc 1 k) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnm : k + 1 ∉ Finset.Ioc 1 k := by simp
      rw [hsp, Finset.sum_insert hnm, ih]
      simp only [Nat.add_sub_cancel]
      ring

/-! ### Part 1: Constant K and convergence of the Euler product over p ≡ 3 (mod 4) -/

noncomputable def prod3 (Y : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Icc 2 Y).filter (fun p : ℕ => Nat.Prime p ∧ p % 4 = 3),
    (1 - (1 : ℝ) / ((p : ℝ) ^ 2)) ^ (-((1 : ℝ) / 2))

private lemma prod3_factor_gt_one {p : ℕ} (hp : p.Prime) :
    1 < (1 - (1 : ℝ) / ((p : ℝ) ^ 2)) ^ (-((1 : ℝ) / 2)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hsq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  have hinv_pos : 0 < (1 : ℝ) / ((p : ℝ) ^ 2) := by positivity
  have hinv_le : (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
  have hbase_pos : 0 < 1 - (1 : ℝ) / ((p : ℝ) ^ 2) := by linarith
  have hbase_lt : 1 - (1 : ℝ) / ((p : ℝ) ^ 2) < 1 := by linarith
  rw [Real.rpow_neg hbase_pos.le]
  have hlt1 : (1 - (1 : ℝ) / ((p : ℝ) ^ 2)) ^ ((1 : ℝ) / 2) < 1 :=
    Real.rpow_lt_one hbase_pos.le hbase_lt (by norm_num)
  exact one_lt_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos hbase_pos _, hlt1⟩

private lemma prod3_mono : Monotone prod3 := by
  intro Y₁ Y₂ hY
  unfold prod3
  set S₁ := (Finset.Icc 2 Y₁).filter (fun p : ℕ => Nat.Prime p ∧ p % 4 = 3)
  set S₂ := (Finset.Icc 2 Y₂).filter (fun p : ℕ => Nat.Prime p ∧ p % 4 = 3)
  have hsub : S₁ ⊆ S₂ := by
    intro p hp
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hY⟩, hp.2⟩
  rw [← Finset.prod_sdiff hsub]
  have h1 : 1 ≤ ∏ p ∈ S₂ \ S₁, (1 - (1 : ℝ) / ((p : ℝ) ^ 2)) ^ (-((1 : ℝ) / 2)) :=
    real_one_le_prod (S₂ \ S₁) _ fun p hp =>
      (prod3_factor_gt_one (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1).le
  have hS1_nn : 0 ≤ ∏ p ∈ S₁, (1 - (1 : ℝ) / ((p : ℝ) ^ 2)) ^ (-((1 : ℝ) / 2)) :=
    Finset.prod_nonneg fun p hp =>
      by linarith [prod3_factor_gt_one (Finset.mem_filter.mp hp).2.1]
  exact le_mul_of_one_le_left hS1_nn h1

private lemma prod3_ge_one (Y : ℕ) : 1 ≤ prod3 Y := by
  unfold prod3
  exact real_one_le_prod _ _ fun p hp =>
    (prod3_factor_gt_one (Finset.mem_filter.mp hp).2.1).le

private lemma telescope_inv_Icc (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 := by
  have hterm : ∀ n ∈ Finset.Icc 2 N,
      (1 : ℝ) / ((n : ℝ) ^ 2) ≤ (((n - 1 : ℕ) : ℝ))⁻¹ - ((n : ℝ))⁻¹ := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hdiff : (((n - 1 : ℕ) : ℝ))⁻¹ - ((n : ℝ))⁻¹ = 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
      field_simp [hn1_pos.ne', hn_pos.ne']
      linarith
    rw [hdiff]
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq, hcast]
    nlinarith
  have htele : ∑ n ∈ Finset.Icc 2 N, ((((n - 1 : ℕ) : ℝ))⁻¹ - ((n : ℝ))⁻¹) ≤ 1 := by
    by_cases hN : N < 2
    · have hemp : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp]; simp
    · have hIcc : Finset.Icc 2 N = Finset.Ioc 1 N := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [hIcc, telescope_inv_Ioc N (by omega)]
      have : (0 : ℝ) ≤ ((N : ℝ))⁻¹ := inv_nonneg.mpr N.cast_nonneg
      linarith
  exact (Finset.sum_le_sum hterm).trans htele

private lemma prod3_le_exp_one (Y : ℕ) : prod3 Y ≤ Real.exp 1 := by
  have hpos : 0 < prod3 Y := lt_of_lt_of_le zero_lt_one (prod3_ge_one Y)
  rw [← Real.log_le_iff_le_exp hpos]
  unfold prod3
  set S := (Finset.Icc 2 Y).filter (fun p : ℕ => Nat.Prime p ∧ p % 4 = 3)
  rw [Real.log_prod fun p hp =>
    (lt_trans zero_lt_one (prod3_factor_gt_one (Finset.mem_filter.mp hp).2.1)).ne']
  have hlog_le : ∑ p ∈ S, Real.log ((1 - (1 : ℝ) / ((p : ℝ) ^ 2)) ^ (-((1 : ℝ) / 2))) ≤
      ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) ^ 2) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hu_le : (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 2 := by
      have h4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      exact (one_div_le_one_div_of_le (by norm_num) h4).trans (by norm_num)
    have hbase_pos : 0 < 1 - (1 : ℝ) / ((p : ℝ) ^ 2) := by linarith
    rw [Real.log_rpow hbase_pos]
    have hneg_log : -Real.log (1 - (1 : ℝ) / ((p : ℝ) ^ 2)) ≤ 2 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := by
      rw [← Real.log_inv]
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hbase_pos)
      have h2 : (1 - (1 : ℝ) / ((p : ℝ) ^ 2))⁻¹ - 1 =
          ((1 : ℝ) / ((p : ℝ) ^ 2)) / (1 - (1 : ℝ) / ((p : ℝ) ^ 2)) := by
        refine (eq_div_iff hbase_pos.ne').mpr ?_
        rw [sub_mul, inv_mul_cancel₀ hbase_pos.ne', one_mul]
        ring
      rw [h2] at h1
      have h3 : ((1 : ℝ) / ((p : ℝ) ^ 2)) / (1 - (1 : ℝ) / ((p : ℝ) ^ 2)) ≤
          2 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := by
        have hu_pos : 0 < (1 : ℝ) / ((p : ℝ) ^ 2) := by positivity
        rw [div_le_iff₀ hbase_pos]
        nlinarith
      linarith
    linarith
  have hsub : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ ∑ n ∈ Finset.Icc 2 Y, (1 : ℝ) / ((n : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  exact (hlog_le.trans hsub).trans (telescope_inv_Icc Y)

noncomputable def Pinf : ℝ := ⨆ Y : ℕ, prod3 Y

lemma prod3_tendsto_Pinf : Filter.Tendsto prod3 Filter.atTop (nhds Pinf) :=
  tendsto_atTop_ciSup prod3_mono ⟨Real.exp 1, by rintro _ ⟨Y, rfl⟩; exact prod3_le_exp_one Y⟩

lemma one_le_Pinf : 1 ≤ Pinf :=
  (prod3_ge_one 0).trans (le_ciSup ⟨Real.exp 1, by rintro _ ⟨Y, rfl⟩; exact prod3_le_exp_one Y⟩ 0)

lemma prod3_le_Pinf (Y : ℕ) : prod3 Y ≤ Pinf :=
  le_ciSup ⟨Real.exp 1, by rintro _ ⟨Z, rfl⟩; exact prod3_le_exp_one Z⟩ Y

noncomputable def landauK : ℝ := (1 / Real.sqrt 2) * Pinf

lemma landauK_pos : 0 < landauK := by
  unfold landauK
  have : 0 < Pinf := lt_of_lt_of_le zero_lt_one one_le_Pinf
  positivity

lemma tendsto_landauK :
    Filter.Tendsto
      (fun Y : ℕ =>
        (1 / Real.sqrt 2) *
          Finset.prod
            ((Finset.Icc 2 Y).filter (fun p : ℕ => Nat.Prime p ∧ p % 4 = 3))
            (fun p : ℕ => (1 - (1 : ℝ) / ((p : ℝ) ^ 2)) ^ (-((1 : ℝ) / 2))))
      Filter.atTop (nhds landauK) :=
  prod3_tendsto_Pinf.const_mul (1 / Real.sqrt 2)

/-! ### Part 2: Indicator bVal, character chi4, and real Euler product identity -/

noncomputable def bVal (n : ℕ) : ℝ := by
  classical
  exact if n = 0 then 0 else if (∃ a b : ℕ, a ^ 2 + b ^ 2 = n) then 1 else 0

private def chi4 (n : ℕ) : ℝ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

lemma isSumSq_iff (n : ℕ) :
    (∃ a b : ℕ, a ^ 2 + b ^ 2 = n) ↔
      ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (n.factorization q) := by
  have hcomm : (∃ a b : ℕ, a ^ 2 + b ^ 2 = n) ↔ (∃ x y : ℕ, n = x ^ 2 + y ^ 2) := by
    constructor
    · rintro ⟨a, b, h⟩; exact ⟨a, b, h.symm⟩
    · rintro ⟨a, b, h⟩; exact ⟨a, b, h.symm⟩
  rw [hcomm, Nat.eq_sq_add_sq_iff]
  refine forall_congr' fun q => forall_congr' fun hq => ?_
  rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hq), Nat.padicValNat_def]

lemma bVal_zero : bVal 0 = 0 := by simp [bVal]

lemma bVal_one : bVal 1 = 1 := by
  classical
  simp only [bVal, one_ne_zero, ite_false]
  have h1 : ∃ a b : ℕ, a ^ 2 + b ^ 2 = 1 := ⟨1, 0, by norm_num⟩
  simp [h1]

lemma bVal_nonneg (n : ℕ) : 0 ≤ bVal n := by
  classical
  unfold bVal
  split_ifs <;> norm_num

lemma bVal_le_one (n : ℕ) : bVal n ≤ 1 := by
  classical
  unfold bVal
  split_ifs <;> norm_num

lemma bVal_abs_le_one (n : ℕ) : |bVal n| ≤ 1 := by
  rw [abs_of_nonneg (bVal_nonneg n)]; exact bVal_le_one n

lemma bVal_mul_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    bVal (m * n) = bVal m * bVal n := by
  classical
  by_cases hm : m = 0
  · subst hm; simp [bVal_zero]
  by_cases hn : n = 0
  · subst hn; simp [bVal_zero]
  have hmn : m * n ≠ 0 := Nat.mul_ne_zero hm hn
  simp only [bVal, hm, hn, hmn, ite_false]
  have hiff : (∃ a b : ℕ, a ^ 2 + b ^ 2 = m * n) ↔
      ((∃ a b : ℕ, a ^ 2 + b ^ 2 = m) ∧ (∃ a b : ℕ, a ^ 2 + b ^ 2 = n)) := by
    rw [isSumSq_iff, isSumSq_iff, isSumSq_iff, Nat.primeFactors_mul hm hn]
    constructor
    · intro h
      constructor
      · intro q hqm hq4
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
        have hq_not_n : ¬ q ∣ n := by
          intro hqn
          have hq1 : q ∣ Nat.gcd m n := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqm) hqn
          rw [hcop.gcd_eq_one] at hq1
          exact hqp.ne_one (Nat.dvd_one.mp hq1)
        have hfn : n.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hq_not_n
        have hev := h q (Finset.mem_union_left _ hqm) hq4
        rwa [Nat.factorization_mul hm hn, Finsupp.add_apply, hfn, add_zero] at hev
      · intro q hqn hq4
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqn
        have hq_not_m : ¬ q ∣ m := by
          intro hqm
          have hq1 : q ∣ Nat.gcd m n := Nat.dvd_gcd hqm (Nat.dvd_of_mem_primeFactors hqn)
          rw [hcop.gcd_eq_one] at hq1
          exact hqp.ne_one (Nat.dvd_one.mp hq1)
        have hfm : m.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hq_not_m
        have hev := h q (Finset.mem_union_right _ hqn) hq4
        rwa [Nat.factorization_mul hm hn, Finsupp.add_apply, hfm, zero_add] at hev
    · rintro ⟨hm_sq, hn_sq⟩ q hq hq4
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (by
        rw [← Nat.primeFactors_mul hm hn] at hq; exact hq)
      rw [Nat.factorization_mul hm hn, Finsupp.add_apply]
      rcases Finset.mem_union.mp hq with hqm | hqn
      · have hq_not_n : ¬ q ∣ n := by
          intro hqn
          have hq1 : q ∣ Nat.gcd m n := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqm) hqn
          rw [hcop.gcd_eq_one] at hq1
          exact hqp.ne_one (Nat.dvd_one.mp hq1)
        rw [Nat.factorization_eq_zero_of_not_dvd hq_not_n, add_zero]
        exact hm_sq q hqm hq4
      · have hq_not_m : ¬ q ∣ m := by
          intro hqm
          have hq1 : q ∣ Nat.gcd m n := Nat.dvd_gcd hqm (Nat.dvd_of_mem_primeFactors hqn)
          rw [hcop.gcd_eq_one] at hq1
          exact hqp.ne_one (Nat.dvd_one.mp hq1)
        rw [Nat.factorization_eq_zero_of_not_dvd hq_not_m, zero_add]
        exact hn_sq q hqn hq4
  by_cases h1 : ∃ a b : ℕ, a ^ 2 + b ^ 2 = m
  · by_cases h2 : ∃ a b : ℕ, a ^ 2 + b ^ 2 = n
    · have h12 : ∃ a b : ℕ, a ^ 2 + b ^ 2 = m * n := hiff.mpr ⟨h1, h2⟩
      simp [h1, h2, h12]
    · have h12 : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = m * n := fun h => h2 (hiff.mp h).2
      simp [h1, h2, h12]
  · have h12 : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = m * n := fun h => h1 (hiff.mp h).1
    simp [h1, h12]

lemma bVal_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    bVal (p ^ k) = if p % 4 = 3 then (if Even k then 1 else 0) else 1 := by
  classical
  have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  simp only [bVal, hne, ite_false]
  rw [isSumSq_iff]
  by_cases hk : k = 0
  · subst hk
    simp only [pow_zero, Nat.primeFactors_one, Finset.notMem_empty, false_implies,
      implies_true, ite_true, Even.zero, ite_self]
  · have hpf : (p ^ k).primeFactors = {p} := Nat.primeFactors_pow p hk ▸ hp.primeFactors
    rw [hpf]
    have hmp : (p ^ k).factorization p = k := by
      rw [hp.factorization_pow, Finsupp.single_eq_same]
    simp only [Finset.mem_singleton, forall_eq, hmp]
    by_cases h3 : p % 4 = 3
    · simp [h3]
    · simp [h3]

private lemma chi4_zero : chi4 0 = 0 := by simp [chi4]

private lemma chi4_one : chi4 1 = 1 := by simp [chi4]

private lemma chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  unfold chi4
  rw [Nat.mul_mod]
  have hm := Nat.mod_lt m (by decide : 0 < 4)
  have hn := Nat.mod_lt n (by decide : 0 < 4)
  interval_cases (m % 4) <;> interval_cases (n % 4) <;> norm_num

private lemma chi4_abs_le_one (n : ℕ) : |chi4 n| ≤ 1 := by
  unfold chi4
  split_ifs <;> norm_num

private lemma chi4_pow (p k : ℕ) : chi4 (p ^ k) = (chi4 p) ^ k := by
  induction k with
  | zero => simp [chi4_one]
  | succ j ih => rw [pow_succ, pow_succ, chi4_mul, ih]

private lemma summable_rpow_inv_of_one_lt {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) :=
  Real.summable_nat_rpow_inv.mpr hs

private lemma summable_norm_dir {g : ℕ → ℝ} (hg0 : g 0 = 0) (hg : ∀ n, |g n| ≤ 1)
    {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => ‖g n / (n : ℝ) ^ s‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_rpow_inv_of_one_lt hs)
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg s)]
  by_cases hn : n = 0
  · subst hn
    simp only [hg0, abs_zero, zero_div, Nat.cast_zero]
    exact inv_nonneg.mpr (Real.rpow_nonneg le_rfl s)
  · rw [div_eq_mul_inv]
    simpa [one_mul] using mul_le_mul_of_nonneg_right (hg n)
      (inv_nonneg.mpr (Real.rpow_nonneg n.cast_nonneg s))

noncomputable def Bdir (s : ℝ) : ℝ := ∑' n : ℕ, bVal n / (n : ℝ) ^ s

private noncomputable def Zdir (s : ℝ) : ℝ :=
  ∑' n : ℕ, (if n = 0 then (0 : ℝ) else 1) / (n : ℝ) ^ s

private noncomputable def L4dir (s : ℝ) : ℝ := ∑' n : ℕ, chi4 n / (n : ℝ) ^ s

private noncomputable def P3partial (s : ℝ) (Y : ℕ) : ℝ :=
  ∏ p ∈ (Nat.primesBelow Y).filter (fun p => p % 4 = 3),
    (1 - (1 : ℝ) / ((p : ℝ) ^ (2 * s)))⁻¹

private lemma P3partial_mono {s : ℝ} (hs : 1 ≤ s) : Monotone (P3partial s) := by
  intro Y₁ Y₂ hY
  unfold P3partial
  set S₁ := (Nat.primesBelow Y₁).filter (fun p => p % 4 = 3)
  set S₂ := (Nat.primesBelow Y₂).filter (fun p => p % 4 = 3)
  have hsub : S₁ ⊆ S₂ := by
    intro p hp
    simp only [S₁, S₂, Finset.mem_filter, Nat.mem_primesBelow] at hp ⊢
    exact ⟨⟨lt_of_lt_of_le hp.1.1 hY, hp.1.2⟩, hp.2⟩
  have hfac : ∀ p : ℕ, p.Prime → 1 ≤ (1 - (1 : ℝ) / ((p : ℝ) ^ (2 * s)))⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hpow : (2 : ℝ) ^ (2 : ℝ) ≤ (p : ℝ) ^ (2 * s) := by
      calc (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (2 * s) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ (p : ℝ) ^ (2 * s) := Real.rpow_le_rpow (by norm_num) hp2 (by linarith)
    have h4 : (4 : ℝ) ≤ (p : ℝ) ^ (2 * s) := by
      have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      linarith
    have hpos : 0 < 1 - (1 : ℝ) / ((p : ℝ) ^ (2 * s)) := by
      have : (1 : ℝ) / ((p : ℝ) ^ (2 * s)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      linarith
    have hlt1 : 1 - (1 : ℝ) / ((p : ℝ) ^ (2 * s)) ≤ 1 := by
      have : 0 ≤ (1 : ℝ) / ((p : ℝ) ^ (2 * s)) := by positivity
      linarith
    exact (one_le_inv₀ hpos).mpr hlt1
  rw [← Finset.prod_sdiff hsub]
  have h1 : 1 ≤ ∏ p ∈ S₂ \ S₁, (1 - (1 : ℝ) / ((p : ℝ) ^ (2 * s)))⁻¹ :=
    real_one_le_prod (S₂ \ S₁) _ fun p hp =>
      hfac p (Nat.mem_primesBelow.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).2
  have hnn : 0 ≤ ∏ p ∈ S₁, (1 - (1 : ℝ) / ((p : ℝ) ^ (2 * s)))⁻¹ :=
    Finset.prod_nonneg fun p hp =>
      zero_le_one.trans (hfac p (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2)
  exact le_mul_of_one_le_left hnn h1

private lemma prod3_sq_eq (Y : ℕ) :
    (prod3 Y) ^ 2 =
      ∏ p ∈ (Finset.Icc 2 Y).filter (fun p : ℕ => Nat.Prime p ∧ p % 4 = 3),
        (1 - (1 : ℝ) / ((p : ℝ) ^ 2))⁻¹ := by
  unfold prod3
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2.1
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
  have h4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  have hbase : 0 < 1 - (1 : ℝ) / ((p : ℝ) ^ 2) := by
    have : (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
  norm_num [Real.rpow_neg_one]

private lemma P3partial_le_prod3_sq {s : ℝ} (hs : 1 ≤ s) (Y : ℕ) :
    P3partial s Y ≤ (prod3 Y) ^ 2 := by
  rw [prod3_sq_eq]
  unfold P3partial
  set S₁ := (Nat.primesBelow Y).filter (fun p => p % 4 = 3)
  set S₂ := (Finset.Icc 2 Y).filter (fun p : ℕ => Nat.Prime p ∧ p % 4 = 3)
  have hsub : S₁ ⊆ S₂ := by
    intro p hp
    simp only [S₁, S₂, Finset.mem_filter, Nat.mem_primesBelow, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.2.two_le, hp.1.1.le⟩, hp.1.2, hp.2⟩
  have hfac_le : ∀ p ∈ S₁,
      (1 - (1 : ℝ) / ((p : ℝ) ^ (2 * s)))⁻¹ ≤ (1 - (1 : ℝ) / ((p : ℝ) ^ 2))⁻¹ := by
    intro p hp
    have hpr : p.Prime := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_le
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hpow : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (2 * s) := by
      have : (p : ℝ) ^ (2 : ℝ) ≤ (p : ℝ) ^ (2 * s) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      simpa using this
    have hinv : (1 : ℝ) / ((p : ℝ) ^ (2 * s)) ≤ (1 : ℝ) / ((p : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hpow
    have hbase2 : 0 < 1 - (1 : ℝ) / ((p : ℝ) ^ 2) := by
      have : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      have : (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    exact inv_anti₀ hbase2 (by linarith)
  have hnn : ∀ p ∈ S₁, 0 ≤ (1 - (1 : ℝ) / ((p : ℝ) ^ (2 * s)))⁻¹ := by
    intro p hp
    have hpr : p.Prime := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hpow : (4 : ℝ) ≤ (p : ℝ) ^ (2 * s) := by
      have h1 : (2 : ℝ) ^ (2 : ℝ) ≤ (p : ℝ) ^ (2 * s) :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans
          (Real.rpow_le_rpow (by norm_num) hp2 (by linarith))
      have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      linarith
    have h14 : (1 : ℝ) / ((p : ℝ) ^ (2 * s)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hpow
    exact inv_nonneg.mpr (by linarith)
  have hS1_le : ∏ p ∈ S₁, (1 - (1 : ℝ) / ((p : ℝ) ^ (2 * s)))⁻¹ ≤
      ∏ p ∈ S₁, (1 - (1 : ℝ) / ((p : ℝ) ^ 2))⁻¹ :=
    real_prod_le_prod S₁ _ _ hnn hfac_le
  rw [← Finset.prod_sdiff hsub]
  have hrest : 1 ≤ ∏ p ∈ S₂ \ S₁, (1 - (1 : ℝ) / ((p : ℝ) ^ 2))⁻¹ :=
    real_one_le_prod (S₂ \ S₁) _ fun p hp => by
      have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have h4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      have h14 : (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      have hnn_p : 0 ≤ (1 : ℝ) / ((p : ℝ) ^ 2) := by positivity
      exact (one_le_inv₀ (by linarith)).mpr (by linarith)
  have hnn2 : 0 ≤ ∏ p ∈ S₁, (1 - (1 : ℝ) / ((p : ℝ) ^ 2))⁻¹ :=
    Finset.prod_nonneg fun p hp => by
      have hpr : p.Prime := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have h4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      have h14 : (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      exact inv_nonneg.mpr (by linarith)
  exact hS1_le.trans (le_mul_of_one_le_left hnn2 hrest)

private noncomputable def P3dir (s : ℝ) : ℝ := ⨆ Y : ℕ, P3partial s Y

private lemma P3partial_bddAbove {s : ℝ} (hs : 1 ≤ s) : BddAbove (Set.range (P3partial s)) := by
  refine ⟨Pinf ^ 2, ?_⟩
  rintro _ ⟨Y, rfl⟩
  have h1 := P3partial_le_prod3_sq hs Y
  have h2 : (prod3 Y) ^ 2 ≤ Pinf ^ 2 :=
    pow_le_pow_left₀ (by linarith [prod3_ge_one Y]) (prod3_le_Pinf Y) 2
  exact h1.trans h2

private lemma P3partial_tendsto_P3dir {s : ℝ} (hs : 1 ≤ s) :
    Filter.Tendsto (P3partial s) Filter.atTop (nhds (P3dir s)) :=
  tendsto_atTop_ciSup (P3partial_mono hs) (P3partial_bddAbove hs)

private lemma local_factor_one {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 < s) :
    (∑' e : ℕ, (if p ^ e = 0 then (0 : ℝ) else 1) / ((p ^ e : ℕ) : ℝ) ^ s) =
      (1 - (1 : ℝ) / ((p : ℝ) ^ s))⁻¹ := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hgt : (1 : ℝ) < (p : ℝ) ^ s := Real.one_lt_rpow hp1 (by linarith)
  have hlt : (1 : ℝ) / ((p : ℝ) ^ s) < 1 := by
    rw [one_div]; exact inv_lt_one_of_one_lt₀ hgt
  have hterm : ∀ e : ℕ,
      (if p ^ e = 0 then (0 : ℝ) else 1) / ((p ^ e : ℕ) : ℝ) ^ s =
        ((1 : ℝ) / ((p : ℝ) ^ s)) ^ e := by
    intro e
    have hne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
    simp only [hne, ite_false, Nat.cast_pow]
    rw [one_div_pow, ← Real.rpow_natCast ((p : ℝ) ^ s) e, ← Real.rpow_mul p.cast_nonneg,
      ← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul p.cast_nonneg, mul_comm s (e : ℝ), one_div]
  simp_rw [hterm]
  exact tsum_geometric_of_lt_one (by positivity) hlt

private lemma local_factor_chi4 {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 < s) :
    (∑' e : ℕ, chi4 (p ^ e) / ((p ^ e : ℕ) : ℝ) ^ s) =
      (1 - chi4 p / ((p : ℝ) ^ s))⁻¹ := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hgt : (1 : ℝ) < (p : ℝ) ^ s := Real.one_lt_rpow hp1 (by linarith)
  have hlt : |chi4 p / ((p : ℝ) ^ s)| < 1 := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (p : ℝ) ^ s)]
    exact (div_le_div_of_nonneg_right (chi4_abs_le_one p) (by linarith)).trans_lt
      (by rw [div_lt_one (by linarith)]; exact hgt)
  have hterm : ∀ e : ℕ,
      chi4 (p ^ e) / ((p ^ e : ℕ) : ℝ) ^ s = (chi4 p / ((p : ℝ) ^ s)) ^ e := by
    intro e
    rw [chi4_pow, div_pow, Nat.cast_pow, ← Real.rpow_natCast ((p : ℝ) ^ s) e,
      ← Real.rpow_mul p.cast_nonneg, ← Real.rpow_natCast (p : ℝ) e,
      ← Real.rpow_mul p.cast_nonneg, mul_comm s (e : ℝ)]
  simp_rw [hterm]
  exact tsum_geometric_of_abs_lt_one hlt

private lemma local_factor_bVal {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 < s) :
    (∑' e : ℕ, bVal (p ^ e) / ((p ^ e : ℕ) : ℝ) ^ s) =
      if p % 4 = 3 then (1 - (1 : ℝ) / ((p : ℝ) ^ (2 * s)))⁻¹
      else (1 - (1 : ℝ) / ((p : ℝ) ^ s))⁻¹ := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hgt : (1 : ℝ) < (p : ℝ) ^ s := Real.one_lt_rpow hp1 (by linarith)
  by_cases h3 : p % 4 = 3
  · simp only [h3, ite_true]
    have hgt2 : (1 : ℝ) < (p : ℝ) ^ (2 * s) := Real.one_lt_rpow hp1 (by linarith)
    have hlt2 : (1 : ℝ) / ((p : ℝ) ^ (2 * s)) < 1 := by
      rw [one_div]; exact inv_lt_one_of_one_lt₀ hgt2
    have hhs : HasSum (fun j : ℕ => ((1 : ℝ) / ((p : ℝ) ^ (2 * s))) ^ j)
        (1 - (1 : ℝ) / ((p : ℝ) ^ (2 * s)))⁻¹ :=
      hasSum_geometric_of_lt_one (by positivity) hlt2
    have hinj : Function.Injective (fun j : ℕ => 2 * j) := by
      intro a b h; dsimp only at h; omega
    have hsupp : ∀ e : ℕ, e ∉ Set.range (fun j : ℕ => 2 * j) →
        bVal (p ^ e) / ((p ^ e : ℕ) : ℝ) ^ s = 0 := by
      intro e he
      rw [bVal_prime_pow hp e]
      simp only [h3, ite_true]
      have hne : ¬ Even e := by
        rintro ⟨j, rfl⟩
        apply he
        exact ⟨j, by dsimp only; omega⟩
      simp [hne]
    have hcomp_eq : ((fun e : ℕ => bVal (p ^ e) / ((p ^ e : ℕ) : ℝ) ^ s) ∘ fun j : ℕ => 2 * j) =
        fun j : ℕ => ((1 : ℝ) / ((p : ℝ) ^ (2 * s))) ^ j := by
      ext j
      simp only [Function.comp_apply]
      rw [bVal_prime_pow hp (2 * j)]
      simp only [h3, ite_true, even_two, Even.mul_right, Nat.cast_pow, one_div_pow]
      rw [← Real.rpow_natCast (p : ℝ) (2 * j), ← Real.rpow_mul p.cast_nonneg,
        ← Real.rpow_natCast ((p : ℝ) ^ (2 * s)) j, ← Real.rpow_mul p.cast_nonneg, one_div]
      have hexp : ((2 * j : ℕ) : ℝ) * s = (2 * s) * (j : ℝ) := by push_cast; ring
      rw [hexp, one_div]
    have hcomp : HasSum (fun e : ℕ => bVal (p ^ e) / ((p ^ e : ℕ) : ℝ) ^ s)
        (1 - (1 : ℝ) / ((p : ℝ) ^ (2 * s)))⁻¹ :=
      (Function.Injective.hasSum_iff hinj hsupp).mp (hcomp_eq.symm ▸ hhs)
    exact hcomp.tsum_eq
  · simp only [h3, ite_false]
    have hlt : (1 : ℝ) / ((p : ℝ) ^ s) < 1 := by
      rw [one_div]; exact inv_lt_one_of_one_lt₀ hgt
    have hterm : ∀ e : ℕ, bVal (p ^ e) / ((p ^ e : ℕ) : ℝ) ^ s = ((1 : ℝ) / ((p : ℝ) ^ s)) ^ e := by
      intro e
      rw [bVal_prime_pow hp e]
      simp only [h3, ite_false, Nat.cast_pow, one_div_pow]
      rw [← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul p.cast_nonneg,
        ← Real.rpow_natCast ((p : ℝ) ^ s) e, ← Real.rpow_mul p.cast_nonneg, mul_comm s (e : ℝ),
        one_div]
    simp_rw [hterm]
    exact tsum_geometric_of_lt_one (by positivity) hlt

private lemma Bdir_sq_eq {s : ℝ} (hs : 1 < s) :
    (Bdir s) ^ 2 = Zdir s * L4dir s * (1 - (1 : ℝ) / ((2 : ℝ) ^ s))⁻¹ * P3dir s := by
  have hb_mul : ∀ {m n : ℕ}, Nat.Coprime m n →
      bVal (m * n) / ((m * n : ℕ) : ℝ) ^ s =
        (bVal m / (m : ℝ) ^ s) * (bVal n / (n : ℝ) ^ s) := by
    intro m n hcop
    rw [bVal_mul_coprime hcop, Nat.cast_mul, Real.mul_rpow m.cast_nonneg n.cast_nonneg]
    ring
  have hz_mul : ∀ {m n : ℕ}, Nat.Coprime m n →
      (if m * n = 0 then (0 : ℝ) else 1) / ((m * n : ℕ) : ℝ) ^ s =
        ((if m = 0 then (0 : ℝ) else 1) / (m : ℝ) ^ s) *
          ((if n = 0 then (0 : ℝ) else 1) / (n : ℝ) ^ s) := by
    intro m n _
    by_cases hm : m = 0
    · subst hm; simp
    by_cases hn : n = 0
    · subst hn; simp
    have hmn : m * n ≠ 0 := Nat.mul_ne_zero hm hn
    simp only [hm, hn, hmn, ite_false, Nat.cast_mul, Real.mul_rpow m.cast_nonneg n.cast_nonneg]
    ring
  have hc_mul : ∀ {m n : ℕ}, Nat.Coprime m n →
      chi4 (m * n) / ((m * n : ℕ) : ℝ) ^ s =
        (chi4 m / (m : ℝ) ^ s) * (chi4 n / (n : ℝ) ^ s) := by
    intro m n _
    rw [chi4_mul, Nat.cast_mul, Real.mul_rpow m.cast_nonneg n.cast_nonneg]
    ring
  have hB_ep := EulerProduct.eulerProduct
    (f := fun n : ℕ => bVal n / (n : ℝ) ^ s)
    (by simp [bVal_one]) hb_mul (summable_norm_dir bVal_zero bVal_abs_le_one hs)
    (by simp [bVal_zero])
  have hZ_ep := EulerProduct.eulerProduct
    (f := fun n : ℕ => (if n = 0 then (0 : ℝ) else 1) / (n : ℝ) ^ s)
    (by simp) hz_mul
    (summable_norm_dir (by simp) (fun n => by split_ifs <;> norm_num) hs)
    (by simp)
  have hL_ep := EulerProduct.eulerProduct
    (f := fun n : ℕ => chi4 n / (n : ℝ) ^ s)
    (by simp [chi4_one]) hc_mul (summable_norm_dir chi4_zero chi4_abs_le_one hs)
    (by simp [chi4_zero])
  have hP3_ep := P3partial_tendsto_P3dir hs.le
  have hlhs : Filter.Tendsto
      (fun Y : ℕ => (∏ p ∈ Nat.primesBelow Y, ∑' e : ℕ, bVal (p ^ e) / ((p ^ e : ℕ) : ℝ) ^ s) ^ 2)
      Filter.atTop (nhds ((Bdir s) ^ 2)) :=
    hB_ep.pow 2
  have hrhs : Filter.Tendsto
      (fun Y : ℕ =>
        (∏ p ∈ Nat.primesBelow Y,
          ∑' e : ℕ, (if p ^ e = 0 then (0 : ℝ) else 1) / ((p ^ e : ℕ) : ℝ) ^ s) *
        (∏ p ∈ Nat.primesBelow Y, ∑' e : ℕ, chi4 (p ^ e) / ((p ^ e : ℕ) : ℝ) ^ s) *
        (1 - (1 : ℝ) / ((2 : ℝ) ^ s))⁻¹ * P3partial s Y)
      Filter.atTop (nhds (Zdir s * L4dir s * (1 - (1 : ℝ) / ((2 : ℝ) ^ s))⁻¹ * P3dir s)) :=
    ((hZ_ep.mul hL_ep).mul tendsto_const_nhds).mul hP3_ep
  have heq_ev : ∀ᶠ Y : ℕ in Filter.atTop,
      (∏ p ∈ Nat.primesBelow Y, ∑' e : ℕ, bVal (p ^ e) / ((p ^ e : ℕ) : ℝ) ^ s) ^ 2 =
      (∏ p ∈ Nat.primesBelow Y,
        ∑' e : ℕ, (if p ^ e = 0 then (0 : ℝ) else 1) / ((p ^ e : ℕ) : ℝ) ^ s) *
      (∏ p ∈ Nat.primesBelow Y, ∑' e : ℕ, chi4 (p ^ e) / ((p ^ e : ℕ) : ℝ) ^ s) *
      (1 - (1 : ℝ) / ((2 : ℝ) ^ s))⁻¹ * P3partial s Y := by
    filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with Y hY
    have h2mem : 2 ∈ Nat.primesBelow Y := Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
    have hP3_rewrite : P3partial s Y =
        ∏ p ∈ Nat.primesBelow Y,
          if p % 4 = 3 then (1 - (1 : ℝ) / ((p : ℝ) ^ (2 * s)))⁻¹ else 1 := by
      unfold P3partial
      rw [Finset.prod_filter]
    have h2_rewrite : (1 - (1 : ℝ) / ((2 : ℝ) ^ s))⁻¹ =
        ∏ p ∈ Nat.primesBelow Y, if p = 2 then (1 - (1 : ℝ) / ((p : ℝ) ^ s))⁻¹ else 1 := by
      rw [Finset.prod_ite_eq']
      simp [h2mem]
    rw [hP3_rewrite, h2_rewrite, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpr : p.Prime := (Nat.mem_primesBelow.mp hp).2
    rw [local_factor_bVal hpr hs, local_factor_one hpr hs, local_factor_chi4 hpr hs]
    rcases eq_or_ne p 2 with rfl | hne2
    · simp only [ite_true, show (2 : ℕ) % 4 ≠ 3 by decide, ite_false, chi4,
        show (2 : ℕ) % 4 ≠ 1 by decide, zero_div, sub_zero, inv_one, mul_one, sq]
    · have hodd : p % 2 = 1 := by
        rcases hpr.eq_two_or_odd with h2 | ho
        · exact absurd h2 hne2
        · exact ho
      have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmod4 with h1 | h3
      · simp only [hne2, ite_false, h1, show (1 : ℕ) ≠ 3 by decide, mul_one, chi4, ite_true]
        ring
      · simp only [hne2, ite_false, h3, ite_true, show (3 : ℕ) ≠ 1 by decide, chi4, mul_one]
        set u : ℝ := (1 : ℝ) / ((p : ℝ) ^ s)
        have hu2 : (1 : ℝ) / ((p : ℝ) ^ (2 * s)) = u ^ 2 := by
          dsimp [u]
          rw [one_div_pow, ← Real.rpow_natCast ((p : ℝ) ^ s) 2, ← Real.rpow_mul p.cast_nonneg]
          congr 2
          push_cast
          ring
        have hneg : (-1 : ℝ) / ((p : ℝ) ^ s) = -u := by dsimp [u]; ring
        rw [hu2, hneg, sub_neg_eq_add, ← mul_inv, show (1 - u) * (1 + u) = 1 - u ^ 2 by ring, sq]
  exact tendsto_nhds_unique hlhs (hrhs.congr' (heq_ev.mono fun _ h => h.symm))

lemma Bdir_nonneg {s : ℝ} (_hs : 1 < s) : 0 ≤ Bdir s :=
  tsum_nonneg fun n => div_nonneg (bVal_nonneg n) (Real.rpow_nonneg n.cast_nonneg s)

/-! ### Part 3: Asymptotic √(s - 1) * Bdir(s) → √π * K as s → 1⁺ -/

private lemma Zdir_bounds {s : ℝ} (hs : 1 < s) :
    1 / (s - 1) ≤ Zdir s ∧ Zdir s ≤ 1 + 1 / (s - 1) := by
  have hsum := summable_norm_dir (g := fun n => if n = 0 then (0 : ℝ) else 1)
    (by simp) (fun n => by split_ifs <;> norm_num) hs
  have hZ_sum : Summable (fun n : ℕ => (if n = 0 then (0 : ℝ) else 1) / (n : ℝ) ^ s) :=
    Summable.of_norm hsum
  have hpart : Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ s)
      Filter.atTop (nhds (Zdir s)) := by
    have ht := hZ_sum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    refine ht.congr fun N => ?_
    simp only [Function.comp_apply]
    rw [Finset.sum_range_succ']
    simp only [ite_true, zero_div, add_zero]
    refine Finset.sum_nbij' (fun k => k + 1) (fun n => n - 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; have := Finset.mem_range.mp hk; simp only [Finset.mem_Icc]; omega
    · intro n hn; simp only [Finset.mem_Icc] at hn; exact Finset.mem_range.mpr (by omega)
    · intro k _; omega
    · intro n hn; simp only [Finset.mem_Icc] at hn; omega
    · intro k _; simp
  have hint_eval : ∀ M : ℕ, 1 ≤ M →
      ∫ t in (1 : ℝ)..(M : ℝ), t ^ (-s) = (1 - (M : ℝ) ^ (1 - s)) / (s - 1) := by
    intro M hM
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hne : (-s) ≠ -1 := by linarith
    have hnot0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (M : ℝ) := by
      intro h0
      rw [Set.uIcc_of_le hM1] at h0
      linarith [h0.1]
    rw [integral_rpow (Or.inr ⟨hne, hnot0⟩), Real.one_rpow]
    have hsub : -s + 1 = 1 - s := by ring
    rw [hsub]
    have hs1 : s - 1 ≠ 0 := by linarith
    have h1s : 1 - s ≠ 0 := by linarith
    rw [div_eq_div_iff h1s hs1]
    ring
  have hII : ∀ a b : ℝ, 0 < a → a ≤ b →
      IntervalIntegrable (fun t : ℝ => t ^ (-s)) volume a b := by
    intro a b ha hab
    refine (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ?_).intervalIntegrable
    rw [Set.uIcc_of_le hab] at ht
    dsimp only [id]
    linarith [ht.1]
  have hlow_N : ∀ N : ℕ, 1 ≤ N →
      (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) ≤
        ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ s := by
    intro N hN
    rw [← hint_eval (N + 1) (by omega)]
    have hstep : ∀ n : ℕ, 1 ≤ n →
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-s) ≤ (1 : ℝ) / (n : ℝ) ^ s := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      have hbd : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-s) ≤
          ∫ _t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (1 : ℝ) / (n : ℝ) ^ s := by
        refine intervalIntegral.integral_mono_on hn_le (hII _ _ hn_pos hn_le)
          (continuous_const.intervalIntegrable _ _) fun t ht => ?_
        rw [Real.rpow_neg (by linarith [ht.1]), one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos s)
          (Real.rpow_le_rpow hn_pos.le ht.1 (by linarith))
      simpa [Nat.cast_add, Nat.cast_one] using hbd
    induction N, hN using Nat.le_induction with
    | base => simpa using hstep 1 le_rfl
    | succ k hk ih =>
        have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hsp, Finset.sum_insert hnm]
        have hI1 := hII (1 : ℝ) ((k + 1 : ℕ) : ℝ) zero_lt_one (by exact_mod_cast (by omega : 1 ≤ k + 1))
        have hI2 := hII ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) (by positivity)
          (by exact_mod_cast Nat.le_succ (k + 1))
        rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
        linarith [hstep (k + 1) (by omega)]
  have hup_N : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ s ≤ 1 + (1 - (N : ℝ) ^ (1 - s)) / (s - 1) := by
    intro N hN
    rw [← hint_eval N hN]
    have hstep : ∀ n : ℕ, 2 ≤ n →
        (1 : ℝ) / (n : ℝ) ^ s ≤ ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), t ^ (-s) := by
      intro n hn
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hbd : ∫ _t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (1 : ℝ) / (n : ℝ) ^ s ≤
          ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), t ^ (-s) := by
        refine intervalIntegral.integral_mono_on hle (continuous_const.intervalIntegrable _ _)
          (hII _ _ hn1_pos hle) fun t ht => ?_
        have ht_pos : 0 < t := lt_of_lt_of_le hn1_pos ht.1
        rw [Real.rpow_neg ht_pos.le, one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos s)
          (Real.rpow_le_rpow ht_pos.le ht.2 (by linarith))
      have hsub1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
      simpa [intervalIntegral.integral_const, smul_eq_mul, hsub1] using hbd
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
        have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hsp, Finset.sum_insert hnm]
        have hI1 := hII (1 : ℝ) (k : ℝ) zero_lt_one (by exact_mod_cast hk)
        have hI2 := hII (k : ℝ) ((k + 1 : ℕ) : ℝ) (by exact_mod_cast (by omega : 0 < k))
          (by exact_mod_cast Nat.le_succ k)
        rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
        have hs' := hstep (k + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hs'
        linarith
  have hrpow0 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - s)) Filter.atTop (nhds 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < s - 1)).comp tendsto_natCast_atTop_atTop).congr
      fun N => by simp [show -(s - 1) = 1 - s by ring]
  have hlow_lim : Filter.Tendsto (fun N : ℕ => (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1))
      Filter.atTop (nhds (1 / (s - 1))) := by
    have h1 : Filter.Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (1 - s)) Filter.atTop (nhds 0) :=
      hrpow0.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).div_const (s - 1)
    rwa [sub_zero] at h2
  have hup_lim : Filter.Tendsto (fun N : ℕ => 1 + (1 - (N : ℝ) ^ (1 - s)) / (s - 1))
      Filter.atTop (nhds (1 + 1 / (s - 1))) := by
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hrpow0).div_const (s - 1)
    rw [sub_zero] at h2
    exact (tendsto_const_nhds (x := (1 : ℝ))).add h2
  exact ⟨le_of_tendsto_of_tendsto hlow_lim hpart
      (by filter_upwards [Filter.eventually_ge_atTop 1] with N hN; exact hlow_N N hN),
    le_of_tendsto_of_tendsto hpart hup_lim
      (by filter_upwards [Filter.eventually_ge_atTop 1] with N hN; exact hup_N N hN)⟩

private lemma tendsto_sub_one_mul_Zdir :
    Filter.Tendsto (fun s : ℝ => (s - 1) * Zdir s) (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (1 : ℝ)))
    (tendsto_id.mono_left nhdsWithin_le_nhds) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : 0 < s - 1 := sub_pos.mpr hs
    have h1 := (Zdir_bounds hs).1
    have := mul_le_mul_of_nonneg_left h1 hs1.le
    rwa [mul_one_div_cancel hs1.ne'] at this
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : 0 < s - 1 := sub_pos.mpr hs
    have h2 := (Zdir_bounds hs).2
    have := mul_le_mul_of_nonneg_left h2 hs1.le
    rw [mul_add, mul_one, mul_one_div_cancel hs1.ne'] at this
    dsimp only [id]
    linarith

private lemma leibniz_pi_div_four :
    Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k) / ((2 * k + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (Real.pi / 4)) := by
  have hint_atan : ∫ t in (0 : ℝ)..1, (1 + t ^ 2)⁻¹ = Real.pi / 4 := by
    have h := integral_inv_one_add_sq (a := (0 : ℝ)) (b := 1)
    simp only [Real.arctan_one, Real.arctan_zero, sub_zero] at h
    exact h
  have hgeom : ∀ (N : ℕ) (t : ℝ),
      (1 + t ^ 2)⁻¹ - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k) =
        (-1 : ℝ) ^ N * t ^ (2 * N) * (1 + t ^ 2)⁻¹ := by
    intro N t
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    have hsum := geom_sum_mul (-t ^ 2) N
    have hrew : ∑ k ∈ Finset.range N, (-t ^ 2) ^ k =
        ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    rw [hrew] at hsum
    have hpow : (-t ^ 2) ^ N = (-1 : ℝ) ^ N * t ^ (2 * N) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    rw [hpow] at hsum
    field_simp [hden]
    linarith
  have hterm_int : ∀ k : ℕ,
      ∫ t in (0 : ℝ)..1, (-1 : ℝ) ^ k * t ^ (2 * k) = (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) := by
    intro k
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    ring
  have hcont_inv : Continuous (fun t : ℝ => (1 + t ^ 2)⁻¹) :=
    (continuous_const.add (continuous_pow 2)).inv₀ fun t => (show (0 : ℝ) < 1 + t ^ 2 by positivity).ne'
  have hdiff_le : ∀ N : ℕ,
      |Real.pi / 4 - ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k) / ((2 * k + 1 : ℕ) : ℝ)| ≤
        1 / ((2 * N + 1 : ℕ) : ℝ) := by
    intro N
    rw [← hint_atan]
    have hsum_int : ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k) / ((2 * k + 1 : ℕ) : ℝ) =
        ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k) := by
      rw [integral_sum_finset (Finset.range N) (fun k t => (-1 : ℝ) ^ k * t ^ (2 * k)) 0 1
        fun k _ => (continuous_const.mul (continuous_pow (2 * k))).intervalIntegrable 0 1]
      exact Finset.sum_congr rfl fun k _ => (hterm_int k).symm
    have hcont_poly : Continuous (fun t : ℝ => ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k)) :=
      continuous_sum_finset (Finset.range N) (fun k t => (-1 : ℝ) ^ k * t ^ (2 * k)) fun k _ =>
        continuous_const.mul (continuous_pow (2 * k))
    rw [hsum_int, ← intervalIntegral.integral_sub
      (f := fun t : ℝ => (1 + t ^ 2)⁻¹)
      (g := fun t : ℝ => ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k))
      (hcont_inv.intervalIntegrable 0 1) (hcont_poly.intervalIntegrable 0 1)]
    have heq : (fun t : ℝ => (1 + t ^ 2)⁻¹ - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k)) =
        fun t : ℝ => (-1 : ℝ) ^ N * t ^ (2 * N) * (1 + t ^ 2)⁻¹ := by
      ext t; exact hgeom N t
    rw [heq]
    have hbd : |∫ t in (0 : ℝ)..1, (-1 : ℝ) ^ N * t ^ (2 * N) * (1 + t ^ 2)⁻¹| ≤
        ∫ t in (0 : ℝ)..1, t ^ (2 * N) := by
      calc |∫ t in (0 : ℝ)..1, (-1 : ℝ) ^ N * t ^ (2 * N) * (1 + t ^ 2)⁻¹|
          ≤ ∫ t in (0 : ℝ)..1, |(-1 : ℝ) ^ N * t ^ (2 * N) * (1 + t ^ 2)⁻¹| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ t in (0 : ℝ)..1, t ^ (2 * N) := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (((continuous_const.mul (continuous_pow (2 * N))).mul hcont_inv).abs.intervalIntegrable 0 1)
              ((continuous_pow (2 * N)).intervalIntegrable 0 1) fun t ht => ?_
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (pow_nonneg ht.1 _),
              abs_of_pos (inv_pos.mpr (by positivity : 0 < 1 + t ^ 2))]
            exact mul_le_of_le_one_right (pow_nonneg ht.1 _)
              (inv_le_one_of_one_le₀ (by nlinarith))
    have hint_pow : ∫ t in (0 : ℝ)..1, t ^ (2 * N) = 1 / ((2 * N + 1 : ℕ) : ℝ) := by
      rw [integral_pow]
      simp [one_div]
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hinv : Filter.Tendsto (fun N : ℕ => 1 / ((2 * N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => (((2 * N + 1 : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩))
    simpa [one_div] using h1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hinv.eventually (gt_mem_nhds hε))
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  exact (hdiff_le N).trans_lt (hN₀ N hN)

private lemma chi4_partial_sum_bound (N : ℕ) :
    |∑ n ∈ Finset.Icc 1 N, chi4 n| ≤ 1 := by
  have hval : ∑ n ∈ Finset.Icc 1 N, chi4 n =
      if N % 4 = 1 ∨ N % 4 = 2 then 1 else 0 := by
    induction N with
    | zero => simp
    | succ k ih =>
        have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hsp, Finset.sum_insert hnm, ih]
        unfold chi4
        have hk := Nat.mod_lt k (by decide : 0 < 4)
        have hsucc : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
        rw [hsucc]
        interval_cases (k % 4) <;> norm_num
  rw [hval]
  split_ifs <;> norm_num

private lemma chi4_series_tendsto_pi_div_four :
    Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, chi4 n / (n : ℝ))
      Filter.atTop (nhds (Real.pi / 4)) := by
  have heven : ∀ M : ℕ,
      ∑ n ∈ Finset.Icc 1 (2 * M), chi4 n / (n : ℝ) =
        ∑ k ∈ Finset.range M, ((-1 : ℝ) ^ k) / ((2 * k + 1 : ℕ) : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
        have hsp1 : Finset.Icc 1 (2 * (m + 1)) =
            insert (2 * m + 2) (insert (2 * m + 1) (Finset.Icc 1 (2 * m))) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm1 : 2 * m + 2 ∉ insert (2 * m + 1) (Finset.Icc 1 (2 * m)) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hnm2 : 2 * m + 1 ∉ Finset.Icc 1 (2 * m) := by
          simp only [Finset.mem_Icc]; omega
        rw [hsp1, Finset.sum_insert hnm1, Finset.sum_insert hnm2, ih, Finset.sum_range_succ]
        have he2 : chi4 (2 * m + 2) = 0 := by
          unfold chi4
          have : (2 * m + 2) % 4 = 2 ∨ (2 * m + 2) % 4 = 0 := by omega
          rcases this with h | h <;> simp [h]
        have ho1 : chi4 (2 * m + 1) = (-1 : ℝ) ^ m := by
          unfold chi4
          rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
          · subst hr
            have hm4 : (2 * (r + r) + 1) % 4 = 1 := by omega
            have hev : Even (r + r) := ⟨r, rfl⟩
            simp [hm4, hev.neg_one_pow]
          · subst hr
            have hm4 : (2 * (2 * r + 1) + 1) % 4 = 3 := by omega
            have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
            simp [hm4, hodd.neg_one_pow]
        rw [he2, zero_div, zero_add, ho1, add_comm]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp leibniz_pi_div_four (ε / 2) (by linarith)
  refine ⟨max (2 * M₀) (⌈2 / ε⌉₊ + 2), fun N hN => ?_⟩
  have hNM : M₀ ≤ N / 2 := by have := (le_max_left _ _).trans hN; omega
  have hNeps : ⌈2 / ε⌉₊ + 2 ≤ N := (le_max_right _ _).trans hN
  have hbase := hM₀ (N / 2) hNM
  rw [← heven (N / 2)] at hbase
  rcases Nat.even_or_odd N with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h2 : 2 * (N / 2) = N := by omega
    rw [h2] at hbase
    exact hbase.trans (by linarith)
  · have h2 : 2 * (N / 2) + 1 = N := by omega
    have hsp : Finset.Icc 1 N = insert N (Finset.Icc 1 (2 * (N / 2))) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : N ∉ Finset.Icc 1 (2 * (N / 2)) := by simp only [Finset.mem_Icc]; omega
    rw [hsp, Finset.sum_insert hnm, Real.dist_eq]
    rw [Real.dist_eq] at hbase
    have hterm : |chi4 N / (N : ℝ)| < ε / 2 := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      rw [abs_div, abs_of_pos hNpos]
      have h1 : |chi4 N| / (N : ℝ) ≤ 1 / (N : ℝ) :=
        div_le_div_of_nonneg_right (chi4_abs_le_one N) hNpos.le
      have h2' : 2 / ε < (N : ℝ) := by
        have := Nat.le_ceil (2 / ε)
        have : (⌈2 / ε⌉₊ : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hNeps
        linarith
      have h3 : 1 / (N : ℝ) < ε / 2 := by
        rw [div_lt_iff₀ hNpos]
        calc (1 : ℝ) = (ε / 2) * (2 / ε) := by field_simp [hε.ne']
          _ < (ε / 2) * (N : ℝ) := mul_lt_mul_of_pos_left h2' (by linarith)
      exact h1.trans_lt h3
    have htri := abs_add_le (chi4 N / (N : ℝ))
      ((∑ n ∈ Finset.Icc 1 (2 * (N / 2)), chi4 n / (n : ℝ)) - Real.pi / 4)
    have hrew : chi4 N / (N : ℝ) + ∑ n ∈ Finset.Icc 1 (2 * (N / 2)), chi4 n / (n : ℝ) - Real.pi / 4 =
        chi4 N / (N : ℝ) + ((∑ n ∈ Finset.Icc 1 (2 * (N / 2)), chi4 n / (n : ℝ)) - Real.pi / 4) := by
      ring
    rw [hrew]
    linarith

private lemma abel_sum_Ioc (A b : ℕ → ℝ) (M N : ℕ) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ioc M N, (A n - A (n - 1)) * b n =
      A N * b (N + 1) - A M * b (M + 1) +
        ∑ n ∈ Finset.Ioc M N, A n * (b n - b (n + 1)) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ k _hMk ih =>
      have hsp : Finset.Ioc M (k + 1) = insert (k + 1) (Finset.Ioc M k) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnm : k + 1 ∉ Finset.Ioc M k := by simp
      rw [hsp, Finset.sum_insert hnm, Finset.sum_insert hnm, ih]
      simp only [Nat.add_sub_cancel]
      ring

private lemma telescope_Ioc (b : ℕ → ℝ) (M N : ℕ) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ioc M N, (b n - b (n + 1)) = b (M + 1) - b (N + 1) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ k _hMk ih =>
      have hsp : Finset.Ioc M (k + 1) = insert (k + 1) (Finset.Ioc M k) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnm : k + 1 ∉ Finset.Ioc M k := by simp
      rw [hsp, Finset.sum_insert hnm, ih]
      ring

private lemma chi4_tail_bound {s : ℝ} (hs : 1 ≤ s) (M N : ℕ) (hMN : M ≤ N) :
    |∑ n ∈ Finset.Ioc M N, chi4 n / (n : ℝ) ^ s| ≤ 2 / ((M + 1 : ℕ) : ℝ) := by
  let A : ℕ → ℝ := fun k => ∑ n ∈ Finset.Icc 1 k, chi4 n
  let b : ℕ → ℝ := fun n => ((n : ℝ) ^ s)⁻¹
  have hdiff : ∀ n ∈ Finset.Ioc M N, chi4 n / (n : ℝ) ^ s = (A n - A (n - 1)) * b n := by
    intro n hn
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hsp : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : n ∉ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; omega
    have hAn : A n - A (n - 1) = chi4 n := by
      dsimp only [A]; rw [hsp, Finset.sum_insert hnm]; ring
    rw [hAn, div_eq_mul_inv]
  rw [Finset.sum_congr rfl hdiff, abel_sum_Ioc A b M N hMN]
  have hb_nn : ∀ n : ℕ, 0 ≤ b n := fun n => inv_nonneg.mpr (Real.rpow_nonneg n.cast_nonneg s)
  have hb_anti : ∀ n : ℕ, 1 ≤ n → b (n + 1) ≤ b n := by
    intro n hn
    dsimp only [b]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) s)
      (Real.rpow_le_rpow n.cast_nonneg (by exact_mod_cast Nat.le_succ n) (by linarith))
  have h1 : |A N * b (N + 1) - A M * b (M + 1) +
      ∑ n ∈ Finset.Ioc M N, A n * (b n - b (n + 1))| ≤
      |A N * b (N + 1)| + |A M * b (M + 1)| +
        ∑ n ∈ Finset.Ioc M N, |A n * (b n - b (n + 1))| := by
    have ha := abs_add_le (A N * b (N + 1) - A M * b (M + 1))
      (∑ n ∈ Finset.Ioc M N, A n * (b n - b (n + 1)))
    have hb := abs_sub (A N * b (N + 1)) (A M * b (M + 1))
    have hc := Finset.abs_sum_le_sum_abs (fun n => A n * (b n - b (n + 1))) (Finset.Ioc M N)
    linarith
  have h2 : |A N * b (N + 1)| ≤ b (N + 1) := by
    rw [abs_mul, abs_of_nonneg (hb_nn _)]
    simpa [one_mul] using mul_le_mul_of_nonneg_right (chi4_partial_sum_bound N) (hb_nn _)
  have h3 : |A M * b (M + 1)| ≤ b (M + 1) := by
    rw [abs_mul, abs_of_nonneg (hb_nn _)]
    simpa [one_mul] using mul_le_mul_of_nonneg_right (chi4_partial_sum_bound M) (hb_nn _)
  have h4 : ∑ n ∈ Finset.Ioc M N, |A n * (b n - b (n + 1))| ≤ b (M + 1) - b (N + 1) := by
    calc ∑ n ∈ Finset.Ioc M N, |A n * (b n - b (n + 1))|
        ≤ ∑ n ∈ Finset.Ioc M N, (b n - b (n + 1)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
          have hsub : 0 ≤ b n - b (n + 1) := sub_nonneg.mpr (hb_anti n hn1)
          rw [abs_mul, abs_of_nonneg hsub]
          simpa [one_mul] using mul_le_mul_of_nonneg_right (chi4_partial_sum_bound n) hsub
      _ = b (M + 1) - b (N + 1) := telescope_Ioc b M N hMN
  have h6 : b (M + 1) ≤ (((M + 1 : ℕ) : ℝ))⁻¹ := by
    dsimp only [b]
    have hM1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M + 1)
    have hM0 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by linarith
    have hr : ((M + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ s := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM1 hs
    exact inv_anti₀ hM0 hr
  have h7 : 2 * b (M + 1) ≤ 2 / ((M + 1 : ℕ) : ℝ) := by
    rw [div_eq_mul_inv]; linarith
  linarith

private lemma tendsto_L4dir_one :
    Filter.Tendsto L4dir (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (Real.pi / 4)) := by
  have htail_L4 : ∀ M : ℕ, ∀ s : ℝ, 1 < s →
      |L4dir s - ∑ n ∈ Finset.Icc 1 M, chi4 n / (n : ℝ) ^ s| ≤ 2 / ((M + 1 : ℕ) : ℝ) := by
    intro M s hs
    have hsum := Summable.of_norm (summable_norm_dir chi4_zero chi4_abs_le_one hs)
    have hpart : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, chi4 n / (n : ℝ) ^ s)
        Filter.atTop (nhds (L4dir s)) := by
      have ht := hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
      refine ht.congr fun N => ?_
      simp only [Function.comp_apply]
      rw [Finset.sum_range_succ']
      simp only [chi4_zero, zero_div, add_zero]
      refine Finset.sum_nbij' (fun k => k + 1) (fun n => n - 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; have := Finset.mem_range.mp hk; simp only [Finset.mem_Icc]; omega
      · intro n hn; simp only [Finset.mem_Icc] at hn; exact Finset.mem_range.mpr (by omega)
      · intro k _; omega
      · intro n hn; simp only [Finset.mem_Icc] at hn; omega
      · intro k _; rfl
    have hlim : Filter.Tendsto
        (fun N : ℕ => |(∑ n ∈ Finset.Icc 1 N, chi4 n / (n : ℝ) ^ s) -
          ∑ n ∈ Finset.Icc 1 M, chi4 n / (n : ℝ) ^ s|)
        Filter.atTop (nhds |L4dir s - ∑ n ∈ Finset.Icc 1 M, chi4 n / (n : ℝ) ^ s|) :=
      (hpart.sub (tendsto_const_nhds (x := ∑ n ∈ Finset.Icc 1 M, chi4 n / (n : ℝ) ^ s))).abs
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop M] with N hMN
    have hsp : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Ioc M N := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M N) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hsp, Finset.sum_union hdisj, add_sub_cancel_left]
    exact chi4_tail_bound hs.le M N hMN
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp chi4_series_tendsto_pi_div_four (ε / 3) (by linarith)
  set M : ℕ := max M₁ (⌈6 / ε⌉₊ + 1)
  have hM_close : |∑ n ∈ Finset.Icc 1 M, chi4 n / (n : ℝ) - Real.pi / 4| < ε / 3 := by
    simpa [Real.dist_eq] using hM₁ M (le_max_left _ _)
  have hM_tail : 2 / ((M + 1 : ℕ) : ℝ) < ε / 3 := by
    have h1 : 6 / ε ≤ (⌈6 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈6 / ε⌉₊ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast le_max_right M₁ _
    have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have hgt : 6 / ε < ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [div_lt_iff₀ hMpos]
    calc (2 : ℝ) = (ε / 3) * (6 / ε) := by field_simp [hε.ne']; ring
      _ < (ε / 3) * ((M + 1 : ℕ) : ℝ) := mul_lt_mul_of_pos_left hgt (by linarith)
  have hcont_fin : Continuous (fun s : ℝ => ∑ n ∈ Finset.Icc 1 M, chi4 n / (n : ℝ) ^ s) := by
    refine continuous_sum_finset (Finset.Icc 1 M) (fun n s => chi4 n / (n : ℝ) ^ s) fun n hn => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    refine continuous_const.div (continuous_const.rpow continuous_id (fun _ => Or.inl hn_pos.ne'))
      fun s => (Real.rpow_pos_of_pos hn_pos s).ne'
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hcont_fin.continuousAt (x := (1 : ℝ))) (ε / 3) (by linarith)
  refine ⟨δ, hδ_pos, fun s hs_Ioi hs_dist => ?_⟩
  have hfin_close : |∑ n ∈ Finset.Icc 1 M, chi4 n / (n : ℝ) ^ s -
      ∑ n ∈ Finset.Icc 1 M, chi4 n / (n : ℝ)| < ε / 3 := by
    simpa [Real.dist_eq, Real.rpow_one] using hδ hs_dist
  have ht_s := htail_L4 M s hs_Ioi
  rw [Real.dist_eq]
  have hsplit : L4dir s - Real.pi / 4 =
      (L4dir s - ∑ n ∈ Finset.Icc 1 M, chi4 n / (n : ℝ) ^ s) +
      (∑ n ∈ Finset.Icc 1 M, chi4 n / (n : ℝ) ^ s - ∑ n ∈ Finset.Icc 1 M, chi4 n / (n : ℝ)) +
      (∑ n ∈ Finset.Icc 1 M, chi4 n / (n : ℝ) - Real.pi / 4) := by ring
  rw [hsplit]
  have ht1 := abs_add_le
    ((L4dir s - ∑ n ∈ Finset.Icc 1 M, chi4 n / (n : ℝ) ^ s) +
      (∑ n ∈ Finset.Icc 1 M, chi4 n / (n : ℝ) ^ s - ∑ n ∈ Finset.Icc 1 M, chi4 n / (n : ℝ)))
    (∑ n ∈ Finset.Icc 1 M, chi4 n / (n : ℝ) - Real.pi / 4)
  have ht2 := abs_add_le
    (L4dir s - ∑ n ∈ Finset.Icc 1 M, chi4 n / (n : ℝ) ^ s)
    (∑ n ∈ Finset.Icc 1 M, chi4 n / (n : ℝ) ^ s - ∑ n ∈ Finset.Icc 1 M, chi4 n / (n : ℝ))
  linarith

private lemma tendsto_P3dir_one :
    Filter.Tendsto P3dir (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (Pinf ^ 2)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hsq_lim : Filter.Tendsto (fun Y : ℕ => (prod3 Y) ^ 2) Filter.atTop (nhds (Pinf ^ 2)) :=
    prod3_tendsto_Pinf.pow 2
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp
    (hsq_lim.eventually (lt_mem_nhds (by linarith : Pinf ^ 2 - ε / 2 < Pinf ^ 2)))
  have hY_eq : P3partial 1 (Y₀ + 1) = (prod3 Y₀) ^ 2 := by
    rw [prod3_sq_eq]
    unfold P3partial
    refine Finset.prod_congr ?_ fun p _ => by norm_num
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesBelow, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hlt, hpr⟩, h3⟩; exact ⟨⟨hpr.two_le, by omega⟩, hpr, h3⟩
    · rintro ⟨⟨_, hle⟩, hpr, h3⟩; exact ⟨⟨by omega, hpr⟩, h3⟩
  have hcont_Y : ContinuousAt (fun s : ℝ => P3partial s (Y₀ + 1)) 1 := by
    unfold P3partial
    refine continuousAt_prod_finset ((Nat.primesBelow (Y₀ + 1)).filter (fun p => p % 4 = 3))
      (fun (p : ℕ) (s : ℝ) => (1 - (1 : ℝ) / ((p : ℝ) ^ (2 * s)))⁻¹) fun p hp => ?_
    have hpr : p.Prime := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hcont_pow : ContinuousAt (fun s : ℝ => (p : ℝ) ^ (2 * s)) 1 :=
      (continuous_const.rpow (continuous_const.mul continuous_id)
        (fun _ => Or.inl hp_pos.ne')).continuousAt
    have hcont_sub : ContinuousAt (fun s : ℝ => 1 - (1 : ℝ) / ((p : ℝ) ^ (2 * s))) 1 :=
      continuousAt_const.sub (continuousAt_const.div hcont_pow (Real.rpow_pos_of_pos hp_pos _).ne')
    refine hcont_sub.inv₀ ?_
    have h4 : (4 : ℝ) ≤ (p : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith
    have : (1 : ℝ) / ((p : ℝ) ^ (2 * (1 : ℝ))) ≤ 1 / 4 := by
      rw [mul_one]; exact one_div_le_one_div_of_le (by norm_num) h4
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_Y (ε / 2) (by linarith)
  refine ⟨δ, hδ_pos, fun s hs_Ioi hs_dist => ?_⟩
  have hs1 : 1 ≤ s := hs_Ioi.le
  have hclose : |P3partial s (Y₀ + 1) - (prod3 Y₀) ^ 2| < ε / 2 := by
    rw [← hY_eq]
    simpa [Real.dist_eq] using hδ hs_dist
  have hle_P3 : P3partial s (Y₀ + 1) ≤ P3dir s :=
    le_ciSup (P3partial_bddAbove hs1) (Y₀ + 1)
  have hP3_le : P3dir s ≤ Pinf ^ 2 := by
    refine ciSup_le fun Y => ?_
    exact (P3partial_le_prod3_sq hs1 Y).trans
      (pow_le_pow_left₀ (by linarith [prod3_ge_one Y]) (prod3_le_Pinf Y) 2)
  have hY0_gt : Pinf ^ 2 - ε / 2 < (prod3 Y₀) ^ 2 := hY₀ Y₀ le_rfl
  rw [Real.dist_eq, abs_lt]
  have hlow := (abs_lt.mp hclose).1
  constructor <;> linarith

lemma tendsto_sqrt_sub_one_mul_Bdir :
    Filter.Tendsto (fun s : ℝ => Real.sqrt (s - 1) * Bdir s)
      (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (Real.sqrt Real.pi * landauK)) := by
  have h2_lim : Filter.Tendsto (fun s : ℝ => (1 - (1 : ℝ) / ((2 : ℝ) ^ s))⁻¹)
      (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (2 : ℝ)) := by
    have hcont : ContinuousAt (fun s : ℝ => (1 - (1 : ℝ) / ((2 : ℝ) ^ s))⁻¹) 1 := by
      have hp : ContinuousAt (fun s : ℝ => (2 : ℝ) ^ s) 1 :=
        (continuous_const.rpow continuous_id (fun _ => Or.inl (by norm_num))).continuousAt
      have hsub : ContinuousAt (fun s : ℝ => 1 - (1 : ℝ) / ((2 : ℝ) ^ s)) 1 :=
        continuousAt_const.sub (continuousAt_const.div hp (by norm_num))
      exact hsub.inv₀ (by norm_num)
    have hval : (1 - (1 : ℝ) / ((2 : ℝ) ^ (1 : ℝ)))⁻¹ = 2 := by norm_num
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    rwa [hval] at ht
  have hprod_lim : Filter.Tendsto
      (fun s : ℝ => ((s - 1) * Zdir s) * L4dir s * (1 - (1 : ℝ) / ((2 : ℝ) ^ s))⁻¹ * P3dir s)
      (nhdsWithin (1 : ℝ) (Set.Ioi 1))
      (nhds (1 * (Real.pi / 4) * 2 * Pinf ^ 2)) :=
    ((tendsto_sub_one_mul_Zdir.mul tendsto_L4dir_one).mul h2_lim).mul tendsto_P3dir_one
  have hsqrt_lim := (Real.continuous_sqrt.tendsto _).comp hprod_lim
  have htarget : Real.sqrt (1 * (Real.pi / 4) * 2 * Pinf ^ 2) = Real.sqrt Real.pi * landauK := by
    have hK_nn : 0 ≤ landauK := landauK_pos.le
    have hsq : (Real.sqrt Real.pi * landauK) ^ 2 = 1 * (Real.pi / 4) * 2 * Pinf ^ 2 := by
      unfold landauK
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le, mul_pow, one_div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [← hsq, Real.sqrt_sq (by positivity)]
  rw [htarget] at hsqrt_lim
  refine hsqrt_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp_apply]
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  have hB_nn : 0 ≤ Bdir s := Bdir_nonneg hs
  have hsq_eq : (Real.sqrt (s - 1) * Bdir s) ^ 2 =
      ((s - 1) * Zdir s) * L4dir s * (1 - (1 : ℝ) / ((2 : ℝ) ^ s))⁻¹ * P3dir s := by
    rw [mul_pow, Real.sq_sqrt hs1.le, Bdir_sq_eq hs]
    ring
  rw [← hsq_eq, Real.sqrt_sq (by positivity)]

end Conjectures.Goldbach.Landau1908Dirichlet
