import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog
import Conjectures.Goldbach.Estermann1931Mirsky1949SquarefreeQuadraticAndShiftedPrimes.Estermann1931

open scoped BigOperators
open Filter Topology
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

namespace Conjectures.Goldbach.Estermann1931Mirsky1949Aux
noncomputable section

/-! ### Section 4: Totient square bounds, Abel summation, and Mirsky (1949) -/

private lemma totient_sq_eq (d : ℕ) : (d ^ 2).totient = d * d.totient := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hd0 rfl).elim
  | one => simp
  | prime_pow p k hp hk =>
    rw [← pow_mul, Nat.totient_prime_pow hp (by omega : 0 < k * 2),
      Nat.totient_prime_pow hp hk]
    have hexp : k * 2 - 1 = k + (k - 1) := by omega
    rw [hexp, pow_add, mul_assoc]
  | coprime a b ha hb hcop iha ihb =>
    have hcop2 : (a ^ 2).Coprime (b ^ 2) := hcop.pow 2 2
    rw [mul_pow, Nat.totient_mul hcop2, Nat.totient_mul hcop,
      iha (by omega), ihb (by omega)]
    ring

private lemma sqrt_div_sqrt_two_le_totient (d : ℕ) (hd : 1 ≤ d) :
    Real.sqrt (d : ℝ) / Real.sqrt 2 ≤ (d.totient : ℝ) := by
  have hsq : (d : ℝ) ≤ 2 * ((d.totient : ℝ) ^ 2) := by
    have hnat : d ≤ 2 * d.totient ^ 2 := by
      induction d using Nat.recOnPosPrimePosCoprime with
      | zero => omega
      | one => simp
      | prime_pow p k hp hk =>
        rw [Nat.totient_prime_pow hp hk]
        by_cases hp2 : p = 2
        · subst hp2
          have hpow : 2 * (2 ^ (k - 1) * (2 - 1)) ^ 2 = 2 ^ (2 * k - 1) := by
            simp only [Nat.reduceSub, mul_one, ← pow_mul]
            rw [← pow_succ']
            congr 1; omega
          rw [hpow]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        · have hp3 : 3 ≤ p := by have := hp.two_le; omega
          have h1 : p ^ k = p ^ (k - 1) * p := by
            rw [← pow_succ]; congr 1; omega
          have h2 : p ≤ (p - 1) ^ 2 := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hp3
            have hsub : 3 + m - 1 = m + 2 := by omega
            rw [hsub]; nlinarith
          have h3 : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := Nat.le_self_pow (by omega) _
          have h4 : p ^ (k - 1) * p ≤ (p ^ (k - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul h3 h2
          rw [h1, mul_pow]
          omega
      | coprime a b ha hb hcop iha ihb =>
        rw [Nat.totient_mul hcop, mul_pow]
        have h_one_odd : a ≤ a.totient ^ 2 ∨ b ≤ b.totient ^ 2 := by
          have hne_both_even : ¬ (2 ∣ a ∧ 2 ∣ b) := by
            rintro ⟨h2a, h2b⟩
            have h2g : 2 ∣ Nat.gcd a b := Nat.dvd_gcd h2a h2b
            rw [hcop.gcd_eq_one] at h2g
            omega
          have hodd_bound : ∀ n : ℕ, 1 ≤ n → ¬ 2 ∣ n → n ≤ n.totient ^ 2 := by
            intro n hn hodd
            induction n using Nat.recOnPosPrimePosCoprime with
            | zero => omega
            | one => simp
            | prime_pow p k hp hk =>
              rw [Nat.totient_prime_pow hp hk]
              have hp3 : 3 ≤ p := by
                have := hp.two_le
                have hp2 : p ≠ 2 := fun heq => hodd (heq ▸ dvd_pow_self p (by omega))
                omega
              have h1 : p ^ k = p ^ (k - 1) * p := by rw [← pow_succ]; congr 1; omega
              have h2 : p ≤ (p - 1) ^ 2 := by
                obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hp3
                have hsub : 3 + m - 1 = m + 2 := by omega
                rw [hsub]; nlinarith
              have h3 : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := Nat.le_self_pow (by omega) _
              rw [h1, mul_pow]
              exact Nat.mul_le_mul h3 h2
            | coprime u v hu hv huv iu iv =>
              rw [Nat.totient_mul huv, mul_pow]
              have hu_odd : ¬ 2 ∣ u := fun h => hodd (dvd_mul_of_dvd_left h v)
              have hv_odd : ¬ 2 ∣ v := fun h => hodd (dvd_mul_of_dvd_right h u)
              exact Nat.mul_le_mul (iu (by omega) hu_odd) (iv (by omega) hv_odd)
          by_cases h2a : 2 ∣ a
          · right; exact hodd_bound b (by omega) (fun h2b => hne_both_even ⟨h2a, h2b⟩)
          · left; exact hodd_bound a (by omega) h2a
        rcases h_one_odd with ha_tight | hb_tight
        · have := Nat.mul_le_mul ha_tight (ihb (by omega))
          calc a * b ≤ a.totient ^ 2 * (2 * b.totient ^ 2) := this
            _ = 2 * (a.totient ^ 2 * b.totient ^ 2) := by ring
        · have := Nat.mul_le_mul (iha (by omega)) hb_tight
          calc a * b ≤ 2 * a.totient ^ 2 * b.totient ^ 2 := this
            _ = 2 * (a.totient ^ 2 * b.totient ^ 2) := by ring
    exact_mod_cast hnat
  have hdiv : (d : ℝ) / 2 ≤ (d.totient : ℝ) ^ 2 := by linarith
  have hrt := Real.sqrt_le_sqrt hdiv
  rwa [Real.sqrt_div (Nat.cast_nonneg d), Real.sqrt_sq (Nat.cast_nonneg _)] at hrt

private lemma sum_by_parts_Ioc (a b : ℕ) (A : ℕ → ℝ) (g : ℕ → ℝ) :
    ∑ n ∈ Finset.Ioc a b, (A n - A (n - 1)) * g n =
      if a < b then
        A b * g b - A a * g (a + 1) + ∑ n ∈ Finset.Ico (a + 1) b, A n * (g n - g (n + 1))
      else 0 := by
  induction b with
  | zero => simp
  | succ k ih =>
    by_cases hak : a < k
    · have hak' : a < k + 1 := by omega
      have hsplit : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Ioc a k := by simp
      have hsplit2 : Finset.Ico (a + 1) (k + 1) = insert k (Finset.Ico (a + 1) k) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot2 : k ∉ Finset.Ico (a + 1) k := by simp
      rw [hsplit, Finset.sum_insert hnot, ih]
      simp only [hak, hak', ite_true]
      rw [hsplit2, Finset.sum_insert hnot2, Nat.add_sub_cancel]
      ring
    · by_cases heq : a = k
      · subst heq
        have hlt : a < a + 1 := by omega
        have h1 : Finset.Ioc a (a + 1) = {a + 1} := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
        rw [h1, Finset.sum_singleton]
        simp only [hlt, ite_true, Finset.Ico_self, Finset.sum_empty, Nat.add_sub_cancel]
        ring
      · have hnot : ¬ a < k + 1 := by omega
        have hemp : Finset.Ioc a (k + 1) = ∅ := Finset.Ioc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        simp only [hnot, ite_false]

private def piAP (N q b : ℕ) : ℝ :=
  (((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ p % q = b % q)).card : ℝ)

private def piAll (N : ℕ) : ℝ :=
  (((Finset.Icc 2 N).filter Nat.Prime).card : ℝ)

private lemma piAP_sub_main_bound (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N q b : ℕ), N₀ ≤ N → 1 ≤ q → (q : ℝ) ≤ (Real.log (N : ℝ)) ^ B →
        b < q → b.Coprime q →
        |piAP N q b - piAll N / (q.totient : ℝ)| ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
  obtain ⟨M_sw, hM_sw, x_sw, hx_sw, hSW⟩ :=
    GoldbachMajorArc.prime_progression_error (A + 1) (B + 1) (by linarith) (by linarith)
  have hlog_inf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt_o : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (A + 3) / (N : ℝ)) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (A + 3) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    refine (h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    simp only [Function.comp_def]
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN0.le
    rw [div_eq_div_iff (Real.sqrt_pos.mpr hN0).ne' hN0.ne']
    calc (Real.log (N : ℝ)) ^ (A + 3) * (N : ℝ)
        = (Real.log (N : ℝ)) ^ (A + 3) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by rw [hsq]
      _ = Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (A + 3) * Real.sqrt (N : ℝ) := by ring
  have hEv : ∀ᶠ N : ℕ in atTop,
      100 ≤ N ∧ (x_sw + 2) ^ 2 ≤ (N : ℝ) ∧
      max 4 ((2 : ℝ) ^ (B + 1)) ≤ Real.log (N : ℝ) ∧
      Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (A + 3) / (N : ℝ) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (100 : ℕ),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((x_sw + 2) ^ 2),
      hlog_inf.eventually_ge_atTop (max 4 ((2 : ℝ) ^ (B + 1))),
      hsqrt_o.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with N h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hEv
  let C_sw : ℝ := 2 * M_sw * (2 : ℝ) ^ (A + 1) + 2 * B + 4
  let C : ℝ := 4 * C_sw + 16
  refine ⟨C, by dsimp [C, C_sw]; positivity, max N₁ 100, by omega, ?_⟩
  intro N q b hN hq1 hq_le hbq hcop
  obtain ⟨hN100, hN_sw, hLogMax, hsq_small⟩ := hN₁ N ((le_max_left _ _).trans hN)
  have hlog4 : 4 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hLogMax
  have hlogPow : (2 : ℝ) ^ (B + 1) ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hLogMax
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog0 : 0 < Real.log (N : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
  have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
  have hφ_ge1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
  let E : ℕ → ℝ := fun n =>
    GoldbachMajorArc.classMass (n + 1) q b - GoldbachMajorArc.classMass (n + 1) 1 0 / (q.totient : ℝ)
  have hE1 : E 1 = 0 := by
    have hcm1 : ∀ q' b', GoldbachMajorArc.classMass 2 q' b' = 0 := by
      intro q' b'
      unfold GoldbachMajorArc.classMass
      have hrange : Finset.range 2 = {0, 1} := by decide
      rw [hrange]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk01 : k = 0 ∨ k = 1 := by
        have := Finset.mem_filter.mp hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.1
      rcases hk01 with rfl | rfl <;> simp [GoldbachMajorArc.primeWeight]
    dsimp [E]; rw [hcm1 q b, hcm1 1 0]; ring
  have hstep_E (n : ℕ) (hn : 2 ≤ n) :
      (E n - E (n - 1)) / Real.log (n : ℝ) =
        (if n.Prime ∧ n % q = b % q then (1 : ℝ) else 0) -
        (if n.Prime then (1 : ℝ) else 0) / (q.totient : ℝ) := by
    have hcm_step (q' b' : ℕ) :
        GoldbachMajorArc.classMass (n + 1) q' b' - GoldbachMajorArc.classMass n q' b' =
        if n % q' = b' then GoldbachMajorArc.primeWeight n else 0 := by
      unfold GoldbachMajorArc.classMass
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ, add_sub_cancel_left]
    have hE_diff : E n - E (n - 1) =
        (if n % q = b then GoldbachMajorArc.primeWeight n else 0) -
        (if n % 1 = 0 then GoldbachMajorArc.primeWeight n else 0) / (q.totient : ℝ) := by
      dsimp [E]
      have h1 : n - 1 + 1 = n := by omega
      rw [h1]
      calc (GoldbachMajorArc.classMass (n + 1) q b - GoldbachMajorArc.classMass (n + 1) 1 0 / (q.totient : ℝ)) -
            (GoldbachMajorArc.classMass n q b - GoldbachMajorArc.classMass n 1 0 / (q.totient : ℝ))
          = (GoldbachMajorArc.classMass (n + 1) q b - GoldbachMajorArc.classMass n q b) -
            (GoldbachMajorArc.classMass (n + 1) 1 0 - GoldbachMajorArc.classMass n 1 0) / (q.totient : ℝ) := by ring
        _ = (if n % q = b then GoldbachMajorArc.primeWeight n else 0) -
            (if n % 1 = 0 then GoldbachMajorArc.primeWeight n else 0) / (q.totient : ℝ) := by
            rw [hcm_step q b, hcm_step 1 0]
    rw [hE_diff]
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogn_ne : Real.log (n : ℝ) ≠ 0 := hlogn_pos.ne'
    have hbmod : b % q = b := Nat.mod_eq_of_lt hbq
    rw [hbmod]
    simp only [Nat.mod_one, ite_true]
    unfold GoldbachMajorArc.primeWeight
    by_cases hp : n.Prime
    · by_cases hm : n % q = b
      · simp only [hp, hm, and_self, ite_true]; field_simp
      · simp only [hp, hm, and_false, ite_true, ite_false]; field_simp; ring
    · simp only [hp, false_and, ite_false, ite_self]; ring
  have hpi_sum : piAP N q b - piAll N / (q.totient : ℝ) =
      ∑ n ∈ Finset.Ioc 1 N, (E n - E (n - 1)) * (1 / Real.log (n : ℝ)) := by
    have hset : Finset.Ioc 1 N = Finset.Icc 2 N := by ext x; simp; omega
    rw [hset]
    unfold piAP piAll
    rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
      Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [mul_one_div, hstep_E n (Finset.mem_Icc.mp hn).1]
    split_ifs <;> simp
  rw [hpi_sum, sum_by_parts_Ioc 1 N E (fun n => 1 / Real.log (n : ℝ))]
  simp only [show 1 < N by omega, ite_true, hE1, zero_mul, sub_zero]
  let M : ℕ := Nat.sqrt N + 1
  have hM_ge2 : 2 ≤ M := by
    have : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    dsimp [M]; omega
  have hM_lt : M < N := by
    have h1 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have h2 : 10 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    dsimp [M]; nlinarith
  have hM_gt_sqrt : Real.sqrt (N : ℝ) < (M : ℝ) := by
    have h : N < M * M := Nat.lt_succ_sqrt N
    have hR : (N : ℝ) < (M : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h
    have hrt := Real.sqrt_lt_sqrt hN0.le hR
    rwa [Real.sqrt_sq (Nat.cast_nonneg M)] at hrt
  have hM_le_two_sqrt : (M : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    have hs : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hN0.le, sq]
      exact_mod_cast Nat.sqrt_le N
    have h1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hN0.le]; norm_num; exact_mod_cast (by omega : 1 ≤ N)
    dsimp [M]; push_cast; linarith
  have hsplit_ico : Finset.Ico 2 N = Finset.Ico 2 M ∪ Finset.Ico M N := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj_ico : Disjoint (Finset.Ico 2 M) (Finset.Ico M N) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := (Finset.mem_Ico.mp h1).2; have := (Finset.mem_Ico.mp h2).1; omega
  have hE_triv (n : ℕ) : |E n| ≤ 4 * (n : ℝ) := by
    have hcm_le (q' b' : ℕ) : GoldbachMajorArc.classMass (n + 1) q' b' ≤ 2 * (n : ℝ) := by
      unfold GoldbachMajorArc.classMass
      have hsub : (Finset.range (n + 1)).filter (fun k => k % q' = b') ⊆ Finset.range (n + 1) :=
        Finset.filter_subset _ _
      have h1 : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q' = b'),
            GoldbachMajorArc.primeWeight k ≤
          ∑ k ∈ Finset.range (n + 1), GoldbachMajorArc.primeWeight k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by
          unfold GoldbachMajorArc.primeWeight; split_ifs with hp
          · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
          · exact le_rfl
      have h2 : ∑ k ∈ Finset.range (n + 1), GoldbachMajorArc.primeWeight k = Chebyshev.theta (n : ℝ) := by
        rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range, Finset.sum_filter]; rfl
      have h4 : Real.log (4 : ℝ) ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
      exact h1.trans (h2.symm ▸ (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)).trans
        (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg n)))
    have hcm_nn (q' b' : ℕ) : 0 ≤ GoldbachMajorArc.classMass (n + 1) q' b' := by
      unfold GoldbachMajorArc.classMass
      exact Finset.sum_nonneg fun k _ => by
        unfold GoldbachMajorArc.primeWeight; split_ifs with hp
        · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
        · exact le_rfl
    dsimp [E]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (hcm_nn q b), abs_of_nonneg (div_nonneg (hcm_nn 1 0) hφ_pos.le)]
    have hdiv : GoldbachMajorArc.classMass (n + 1) 1 0 / (q.totient : ℝ) ≤ 2 * (n : ℝ) :=
      (div_le_self (hcm_nn 1 0) hφ_ge1).trans (hcm_le 1 0)
    linarith only [hcm_le q b, hdiv]
  have hsq_N : Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (A + 3) ≤ (N : ℝ) := by
    have := (div_le_iff₀ hN0).mp hsq_small; linarith
  have hE_sw (n : ℕ) (hn_lo : M ≤ n) (hn_hi : n ≤ N) :
      |E n| ≤ C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1) := by
    have hsqrt_le_n : Real.sqrt (N : ℝ) ≤ (n : ℝ) :=
      hM_gt_sqrt.le.trans (by exact_mod_cast hn_lo)
    have hnx : x_sw ≤ (n : ℝ) := by
      have hx_pos : (0 : ℝ) < x_sw + 2 := by linarith
      have hrt : x_sw + 2 ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt hx_pos.le hN0.le]; exact hN_sw
      linarith only [hrt, hsqrt_le_n]
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith [hx_sw, hnx]
    have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn_hi
    have hlogn_ge : Real.log (N : ℝ) / 2 ≤ Real.log (n : ℝ) := by
      have hN_le_n2 : (N : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le_n 2
        rwa [Real.sq_sqrt hN0.le] at h
      have hlog := Real.log_le_log hN0 hN_le_n2
      rw [Real.log_pow] at hlog; push_cast at hlog; linarith
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
    have hlogn_le : Real.log (n : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hn0 hnN
    have hq_n : (q : ℝ) ≤ (Real.log (n : ℝ)) ^ (B + 1) := by
      have h1 : (Real.log (N : ℝ)) ^ B ≤ (Real.log (N : ℝ) / 2) ^ (B + 1) := by
        rw [Real.div_rpow hlog0.le (by norm_num : (0 : ℝ) ≤ 2), le_div_iff₀ (by positivity)]
        rw [Real.rpow_add hlog0, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left hlogPow (by positivity)
      exact hq_le.trans (h1.trans (Real.rpow_le_rpow (by positivity) hlogn_ge (by linarith)))
    have h1_n : ((1 : ℕ) : ℝ) ≤ (Real.log (n : ℝ)) ^ (B + 1) := by
      rw [Nat.cast_one]
      exact Real.one_le_rpow (by linarith only [hlog4, hlogn_ge]) (by linarith)
    have hsw1 := hSW n q b hnx hq1 hq_n hbq hcop
    have hsw2 := hSW n 1 0 hnx (by omega) h1_n (by omega) (by simp)
    rw [Nat.totient_one, Nat.cast_one, div_one, Real.log_one, mul_zero, add_zero] at hsw2
    have hE_split : E n = (GoldbachMajorArc.classMass (n + 1) q b - (n : ℝ) / (q.totient : ℝ)) -
        (GoldbachMajorArc.classMass (n + 1) 1 0 - (n : ℝ)) / (q.totient : ℝ) := by
      dsimp [E]; ring
    have htri : |E n| ≤ |GoldbachMajorArc.classMass (n + 1) q b - (n : ℝ) / (q.totient : ℝ)| +
        |GoldbachMajorArc.classMass (n + 1) 1 0 - (n : ℝ)| := by
      rw [hE_split]
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_of_nonneg hφ_pos.le]
      have := div_le_self (abs_nonneg (GoldbachMajorArc.classMass (n + 1) 1 0 - (n : ℝ))) hφ_ge1
      linarith
    have ht1 : 2 * M_sw * (n : ℝ) * (Real.log (n : ℝ)) ^ (-(A + 1)) ≤
        (2 * M_sw * (2 : ℝ) ^ (A + 1)) * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1) := by
      rw [Real.rpow_neg hlogn_pos.le, ← div_eq_mul_inv]
      have hpow_ge : (Real.log (N : ℝ)) ^ (A + 1) / (2 : ℝ) ^ (A + 1) ≤ (Real.log (n : ℝ)) ^ (A + 1) := by
        rw [← Real.div_rpow hlog0.le (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.rpow_le_rpow (by positivity) hlogn_ge (by linarith)
      calc 2 * M_sw * (n : ℝ) / (Real.log (n : ℝ)) ^ (A + 1)
          ≤ 2 * M_sw * (N : ℝ) / ((Real.log (N : ℝ)) ^ (A + 1) / (2 : ℝ) ^ (A + 1)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hnN (by positivity)) (by positivity) hpow_ge
        _ = (2 * M_sw * (2 : ℝ) ^ (A + 1)) * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1) := by field_simp
    have ht2 : (Nat.log 2 n : ℝ) * Real.log (q : ℝ) ≤
        (2 * B) * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1) := by
      have hL2 : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (N : ℝ) := by
        have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
        have hlog := Real.log_le_log (by positivity)
          (by exact_mod_cast hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ))
        rw [Nat.cast_pow, Real.log_pow] at hlog
        push_cast at hlog
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        nlinarith only [hlog, hlog2, hlogn_le, Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
      have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
      have hlogq : Real.log (q : ℝ) ≤ B * Real.log (N : ℝ) := by
        have h1 : Real.log (q : ℝ) ≤ Real.log ((Real.log (N : ℝ)) ^ B) :=
          Real.log_le_log (by exact_mod_cast hq1) hq_le
        rw [Real.log_rpow hlog0] at h1
        have h2 : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos hlog0]
        nlinarith only [h1, h2, hB]
      have hprod : (Nat.log 2 n : ℝ) * Real.log (q : ℝ) ≤ 2 * B * (Real.log (N : ℝ)) ^ 2 := by
        have hmul := mul_le_mul hL2 hlogq hlogq_nn (by positivity)
        linarith only [hmul, show 2 * Real.log (N : ℝ) * (B * Real.log (N : ℝ)) =
          2 * B * (Real.log (N : ℝ)) ^ 2 by ring]
      have h2B : 2 * B * (Real.log (N : ℝ)) ^ 2 ≤ 2 * B * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1) := by
        rw [le_div_iff₀ (by positivity)]
        have hrt1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hN0.le]; norm_num; exact_mod_cast (by omega : 1 ≤ N)
        have hpow_eq : (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ (A + 1) =
            (Real.log (N : ℝ)) ^ (A + 3) := by
          rw [← Real.rpow_two, ← Real.rpow_add hlog0]; congr 1; ring
        have h3 : (Real.log (N : ℝ)) ^ (A + 3) ≤ (N : ℝ) := by
          nlinarith only [hsq_N, hrt1, Real.rpow_pos_of_pos hlog0 (A + 3)]
        calc 2 * B * (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ (A + 1)
            = 2 * B * ((Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ (A + 1)) := by ring
          _ = 2 * B * (Real.log (N : ℝ)) ^ (A + 3) := by rw [hpow_eq]
          _ ≤ 2 * B * (N : ℝ) := mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith only [hprod, h2B]
    have ht3 : 4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
        4 * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1) := by
      have h1 : Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) :=
        mul_le_mul (Real.sqrt_le_sqrt hnN) hlogn_le hlogn_pos.le (Real.sqrt_nonneg _)
      have h2 : Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1) := by
        rw [le_div_iff₀ (by positivity)]
        have hpow_le : Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (A + 1) ≤ (Real.log (N : ℝ)) ^ (A + 3) := by
          have hl : Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (A + 1) = (Real.log (N : ℝ)) ^ (A + 2) := by
            symm
            rw [show A + 2 = 1 + (A + 1) by ring, Real.rpow_add hlog0, Real.rpow_one]
          rw [hl]
          exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)
        calc Real.sqrt (N : ℝ) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (A + 1)
            = Real.sqrt (N : ℝ) * (Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (A + 1)) := by ring
          _ ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (A + 3) :=
              mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg _)
          _ ≤ (N : ℝ) := hsq_N
      have h4 : 4 * ((N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1)) =
          4 * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1) := by ring
      linarith only [h1, h2, h4]
    have hsum_eq : (2 * M_sw * (2 : ℝ) ^ (A + 1)) * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1) +
        (2 * B) * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1) +
        4 * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1) =
        C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1) := by
      dsimp [C_sw]; ring
    linarith only [htri, hsw1, hsw2, ht1, ht2, ht3, hsum_eq]
  have hstep_nn (n : ℕ) (hn : 2 ≤ n) :
      0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
    have h1 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have h2 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast Nat.le_succ n)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
  have htele_log (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
      ∑ n ∈ Finset.Ico a b, (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
        1 / Real.log (a : ℝ) - 1 / Real.log (b : ℝ) := by
    induction b with
    | zero => omega
    | succ k ih =>
      by_cases hak : k < a
      · have heq : k + 1 = a := by omega
        rw [heq, Finset.Ico_self, Finset.sum_empty, sub_self]
      · have hsplit : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot : k ∉ Finset.Ico a k := by simp
        rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
        ring
  rw [hsplit_ico, Finset.sum_union hdisj_ico]
  have hPart1 : |E N * (1 / Real.log (N : ℝ))| ≤ C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.log (N : ℝ))]
    have h1 := hE_sw N hM_lt.le le_rfl
    have h2 : 1 / Real.log (N : ℝ) ≤ 1 := by rw [div_le_one hlog0]; exact hlog_ge1
    have hpow : (Real.log (N : ℝ)) ^ A ≤ (Real.log (N : ℝ)) ^ (A + 1) :=
      Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)
    have h3 : C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1) ≤ C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ A :=
      div_le_div_of_nonneg_left (by dsimp [C_sw]; positivity) (by positivity) hpow
    have h4 : |E N| * (1 / Real.log (N : ℝ)) ≤ |E N| * 1 :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    linarith only [h1, h3, h4]
  have hPart2 : |∑ n ∈ Finset.Ico 2 M, E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| ≤
      16 * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Finset.Ico 2 M, |E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))|
        ≤ ∑ n ∈ Finset.Ico 2 M, (8 * Real.sqrt (N : ℝ)) *
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
          have hnM : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).2.le
          rw [abs_mul, abs_of_nonneg (hstep_nn n hn2)]
          have hEn : |E n| ≤ 8 * Real.sqrt (N : ℝ) := by
            linarith only [hE_triv n, hnM, hM_le_two_sqrt]
          exact mul_le_mul_of_nonneg_right hEn (hstep_nn n hn2)
      _ = (8 * Real.sqrt (N : ℝ)) *
            ∑ n ∈ Finset.Ico 2 M, (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) :=
          (Finset.mul_sum ..).symm
      _ = (8 * Real.sqrt (N : ℝ)) * (1 / Real.log (2 : ℝ) - 1 / Real.log (M : ℝ)) := by
          rw [htele_log 2 M le_rfl hM_ge2]; norm_num
      _ ≤ (8 * Real.sqrt (N : ℝ)) * 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          have hinv2 : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
          have hlogM_nn : 0 ≤ 1 / Real.log (M : ℝ) := by
            have := Real.log_pos (by exact_mod_cast (by omega : 1 < M) : (1 : ℝ) < (M : ℝ))
            positivity
          linarith only [hinv2, hlogM_nn]
      _ = 16 * Real.sqrt (N : ℝ) := by ring
      _ ≤ 16 * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
          rw [le_div_iff₀ (by positivity)]
          have hpow : (Real.log (N : ℝ)) ^ A ≤ (Real.log (N : ℝ)) ^ (A + 3) :=
            Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)
          have h1 := mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg (N : ℝ))
          linarith only [h1, hsq_N]
  have hPart3 : |∑ n ∈ Finset.Ico M N, E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| ≤
      2 * C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Finset.Ico M N, |E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))|
        ≤ ∑ n ∈ Finset.Ico M N, (C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1)) *
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnM : M ≤ n := (Finset.mem_Ico.mp hn).1
          have hnN : n ≤ N := (Finset.mem_Ico.mp hn).2.le
          have hn2 : 2 ≤ n := hM_ge2.trans hnM
          rw [abs_mul, abs_of_nonneg (hstep_nn n hn2)]
          exact mul_le_mul_of_nonneg_right (hE_sw n hnM hnN) (hstep_nn n hn2)
      _ = (C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1)) *
            ∑ n ∈ Finset.Ico M N, (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) :=
          (Finset.mul_sum ..).symm
      _ = (C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1)) * (1 / Real.log (M : ℝ) - 1 / Real.log (N : ℝ)) := by
          rw [htele_log M N hM_ge2 hM_lt.le]
      _ ≤ (C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1)) * 2 := by
          apply mul_le_mul_of_nonneg_left _ (by dsimp [C_sw]; positivity)
          have hlogM : (1 / 2 : ℝ) ≤ Real.log (M : ℝ) := by
            have h1 : Real.log 2 ≤ Real.log (M : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hM_ge2)
            linarith [Real.log_two_gt_d9]
          have hinvM : 1 / Real.log (M : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
          have hinvN_nn : 0 ≤ 1 / Real.log (N : ℝ) := by positivity
          linarith only [hinvM, hinvN_nn]
      _ ≤ 2 * C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
          have hpow : (Real.log (N : ℝ)) ^ A ≤ (Real.log (N : ℝ)) ^ (A + 1) :=
            Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)
          have h1 : 2 * C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1) ≤
              2 * C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ A :=
            div_le_div_of_nonneg_left (by dsimp [C_sw]; positivity) (by positivity) hpow
          linarith only [h1, show C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1) * 2 =
            2 * C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1) by ring]
  have ht1 := abs_add_le (E N * (1 / Real.log (N : ℝ)))
    ((∑ n ∈ Finset.Ico 2 M, E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) +
     (∑ n ∈ Finset.Ico M N, E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))))
  have ht2 := abs_add_le
    (∑ n ∈ Finset.Ico 2 M, E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)))
    (∑ n ∈ Finset.Ico M N, E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)))
  have hC_sum : C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ A + 16 * (N : ℝ) / (Real.log (N : ℝ)) ^ A +
      2 * C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ A ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
    have hnn : 0 ≤ C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by dsimp [C_sw]; positivity
    have heq : C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ A + 16 * (N : ℝ) / (Real.log (N : ℝ)) ^ A +
        2 * C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ A + C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ A =
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by dsimp [C]; ring
    linarith only [hnn, heq]
  linarith only [ht1, ht2, hPart1, hPart2, hPart3, hC_sum]

open Classical in
private lemma mirsky_1949 :
    ∃ cArtin : ℝ, 0 < cArtin ∧
      Tendsto
        (fun Y : ℕ =>
          Finset.prod
            ((Finset.Icc 2 Y).filter Nat.Prime)
            (fun p : ℕ => (1 : ℝ) - 1 / ((p : ℝ) * ((p : ℝ) - 1))))
        atTop (𝓝 cArtin) ∧
      ∀ A : ℝ, 0 < A →
        ∃ C2 : ℝ, 0 < C2 ∧
          ∀ N : ℕ, 2 ≤ N →
            |((((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Squarefree (p - 1))).card : ℝ) -
              cArtin * ((((Finset.Icc 2 N).filter Nat.Prime).card : ℝ)))| ≤
              C2 * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
  let fA : ℕ → ℝ := fun d => if d = 0 then 0 else 1 / ((d ^ 2).totient : ℝ)
  have hfA1 : fA 1 = 1 := by simp [fA]
  have hfA_nn : ∀ d : ℕ, 0 ≤ fA d := fun d => by dsimp [fA]; split_ifs <;> positivity
  have hfA_mul : ∀ a b : ℕ, a.Coprime b → fA (a * b) = fA a * fA b := by
    intro a b hcop
    by_cases ha : a = 0
    · subst ha; simp [fA]
    by_cases hb : b = 0
    · subst hb; simp [fA]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [fA, ha, hb, hab, ite_false]
    rw [mul_pow, Nat.totient_mul (hcop.pow 2 2), Nat.cast_mul]; ring
  have hfA_prime : ∀ p : ℕ, p.Prime → fA p = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    simp only [fA, hp.ne_zero, ite_false]
    rw [Nat.totient_prime_pow hp (by omega : 0 < 2), show (2 : ℕ) - 1 = 1 by rfl, pow_one,
      Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hfA_le1 : ∀ p : ℕ, p.Prime → fA p ≤ 1 := by
    intro p hp
    rw [hfA_prime p hp]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    rw [div_le_one (by nlinarith)]; nlinarith
  have hprod_eq (Y : ℕ) :
      ∏ p ∈ (Finset.Icc 2 Y).filter Nat.Prime, (1 - fA p) =
      ∏ p ∈ (Finset.Icc 2 Y).filter Nat.Prime, ((1 : ℝ) - 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
    Finset.prod_congr rfl fun p hp => by rw [hfA_prime p (Finset.mem_filter.mp hp).2]
  have hlb : ∀ Y : ℕ, (5 / 16 : ℝ) ≤ ∏ p ∈ (Finset.Icc 2 Y).filter Nat.Prime, (1 - fA p) := by
    intro Y
    rw [hprod_eq Y]
    let P := (Finset.Icc 2 Y).filter Nat.Prime
    let Psmall := P.filter (fun p => p ≤ 3)
    let Pbig := P.filter (fun p => 4 ≤ p)
    have hdisj : Disjoint Psmall Pbig := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : Psmall ∪ Pbig = P := by
      ext p
      simp only [Psmall, Pbig, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h3 : p ≤ 3
        · exact Or.inl ⟨h, h3⟩
        · exact Or.inr ⟨h, by omega⟩
    change (5 / 16 : ℝ) ≤ ∏ p ∈ P, ((1 : ℝ) - 1 / ((p : ℝ) * ((p : ℝ) - 1)))
    rw [← hunion, Finset.prod_union hdisj]
    have hbig_ge : (3 / 4 : ℝ) ≤ ∏ p ∈ Pbig, ((1 : ℝ) - 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      have h1 := prod_one_sub_ge_one_sub_sum Pbig
        (fun p => 1 / ((p : ℝ) * ((p : ℝ) - 1)))
        (fun p hp => by
          have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
          have : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
          positivity)
        (fun p hp => by
          have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
          rw [div_le_one (by nlinarith)]; nlinarith)
      have hsum : ∑ p ∈ Pbig, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / 4 := by
        have hsub : Pbig ⊆ Finset.Ioc 4 Y := by
          intro p hp
          obtain ⟨hP, hp4⟩ := Finset.mem_filter.mp hp
          obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hP
          have hp5 : 5 ≤ p := by
            have hne4 : p ≠ 4 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 4) hpr
            omega
          exact Finset.mem_Ioc.mpr ⟨by omega, (Finset.mem_Icc.mp hIcc).2⟩
        have htele : ∀ n : ℕ, 4 ≤ n →
            ∑ k ∈ Finset.Ioc 4 n, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) = 1 / 4 - 1 / (n : ℝ) := by
          intro n hn
          induction n with
          | zero => omega
          | succ k ih =>
            by_cases hk : k < 4
            · have hk4 : k + 1 = 4 := by omega
              rw [hk4, Finset.Ioc_self, Finset.sum_empty]; norm_num
            · have hsplit : Finset.Ioc 4 (k + 1) = insert (k + 1) (Finset.Ioc 4 k) := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              have hnot : k + 1 ∉ Finset.Ioc 4 k := by simp
              rw [hsplit, Finset.sum_insert hnot, ih (by omega), Nat.add_sub_cancel]; ring
        by_cases hY4 : Y ≤ 4
        · have hemp : Pbig = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro p hp
            have := Finset.mem_Ioc.mp (hsub hp); omega
          rw [hemp, Finset.sum_empty]; norm_num
        · push Not at hY4
          calc ∑ p ∈ Pbig, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
              ≤ ∑ k ∈ Finset.Ioc 4 Y, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => by
                  have hk4 : (4 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hk).1
                  have : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
                  positivity
            _ = ∑ k ∈ Finset.Ioc 4 Y, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
                refine Finset.sum_congr rfl fun k hk => ?_
                have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
                have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
                  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
                have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
                have hk10 : (0 : ℝ) < (k : ℝ) - 1 := by
                  have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
                  linarith
                rw [hcast]; field_simp; ring
            _ = 1 / 4 - 1 / (Y : ℝ) := htele Y hY4.le
            _ ≤ 1 / 4 := by
                have : (0 : ℝ) ≤ 1 / (Y : ℝ) := by positivity
                linarith
      linarith only [h1, hsum]
    have hsmall_ge : (5 / 12 : ℝ) ≤ ∏ p ∈ Psmall, ((1 : ℝ) - 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      have hsub : Psmall ⊆ ({2, 3} : Finset ℕ) := by
        intro p hp
        obtain ⟨hP, hp3⟩ := Finset.mem_filter.mp hp
        have hp2 := (Finset.mem_filter.mp hP).2.two_le
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hprod23 : ∏ p ∈ ({2, 3} : Finset ℕ), ((1 : ℝ) - 1 / ((p : ℝ) * ((p : ℝ) - 1))) = 5 / 12 := by
        norm_num
      rw [← hprod23, ← Finset.prod_sdiff hsub]
      have h1 : ∏ p ∈ ({2, 3} : Finset ℕ) \ Psmall, ((1 : ℝ) - 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1 :=
        prod_le_one_of_nonneg _ _
          (fun p hp => by
            have hp23 : p = 2 ∨ p = 3 := by
              have := (Finset.mem_sdiff.mp hp).1
              simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
            rcases hp23 with rfl | rfl <;> norm_num)
          (fun p hp => by
            have hp23 : p = 2 ∨ p = 3 := by
              have := (Finset.mem_sdiff.mp hp).1
              simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
            rcases hp23 with rfl | rfl <;> norm_num)
      have hP_nn : 0 ≤ ∏ p ∈ Psmall, ((1 : ℝ) - 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
        Finset.prod_nonneg fun p hp => by
          have hp23 : p = 2 ∨ p = 3 := by
            have := hsub hp; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
          rcases hp23 with rfl | rfl <;> norm_num
      nlinarith only [h1, hP_nn]
    nlinarith only [hsmall_ge, hbig_ge]
  have htail : ∀ D M : ℕ, 1 ≤ D →
      ∑ d ∈ (Finset.Ioc D M).filter Squarefree, fA d ≤ 4 / Real.sqrt (D : ℝ) := by
    intro D M hD
    calc ∑ d ∈ (Finset.Ioc D M).filter Squarefree, fA d
        ≤ ∑ d ∈ (Finset.Ioc D M).filter Squarefree, 2 * ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1; omega
          have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
          dsimp only [fA]
          split_ifs with hz
          · omega
          · rw [totient_sq_eq d, Nat.cast_mul]
            have hφ := sqrt_div_sqrt_two_le_totient d hd1
            have hmul : (d : ℝ) * (Real.sqrt (d : ℝ) / Real.sqrt 2) ≤ (d : ℝ) * (d.totient : ℝ) :=
              mul_le_mul_of_nonneg_left hφ hd0.le
            have hrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
            calc (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ))
                ≤ 1 / ((d : ℝ) * (Real.sqrt (d : ℝ) / Real.sqrt 2)) :=
                  one_div_le_one_div_of_le (by positivity) hmul
              _ = Real.sqrt 2 * (1 / ((d : ℝ) * Real.sqrt (d : ℝ))) := by field_simp
              _ ≤ 2 * (1 / ((d : ℝ) * Real.sqrt (d : ℝ))) :=
                  mul_le_mul_of_nonneg_right hrt2 (by positivity)
      _ ≤ ∑ d ∈ Finset.Ioc D M, 2 * ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = 2 * ∑ d ∈ Finset.Ioc D M, (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) := (Finset.mul_sum ..).symm
      _ ≤ 2 * (2 / Real.sqrt (D : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_tail D M hD) (by norm_num)
      _ = 4 / Real.sqrt (D : ℝ) := by ring
  obtain ⟨cArtin, hcA_pos, htend_raw, happrox_cA⟩ :=
    euler_prod_tendsto_and_approx fA (fun D => 4 / Real.sqrt (D : ℝ)) (5 / 16)
      hfA1 hfA_mul hfA_nn hfA_le1 (by norm_num) hlb htail
  have hcA_le1 : cArtin ≤ 1 := by
    have hP_le1 : ∀ Y : ℕ, ∏ p ∈ (Finset.Icc 2 Y).filter Nat.Prime, (1 - fA p) ≤ 1 :=
      fun Y => prod_le_one_of_nonneg _ _
        (fun p hp => by linarith [hfA_le1 p (Finset.mem_filter.mp hp).2])
        (fun p _ => by linarith [hfA_nn p])
    exact le_of_tendsto htend_raw (Filter.Eventually.of_forall hP_le1)
  have htend : Tendsto
      (fun Y : ℕ =>
        Finset.prod
          ((Finset.Icc 2 Y).filter Nat.Prime)
          (fun p : ℕ => (1 : ℝ) - 1 / ((p : ℝ) * ((p : ℝ) - 1))))
      atTop (𝓝 cArtin) := by
    simpa only [← hprod_eq] using htend_raw
  refine ⟨cArtin, hcA_pos, htend, ?_⟩
  intro A hA
  let A₁ : ℝ := max 1 A
  have hA₁_ge1 : 1 ≤ A₁ := le_max_left _ _
  have hA_le_A₁ : A ≤ A₁ := le_max_right _ _
  obtain ⟨C_sw, hC_sw, N_sw, _, hSW⟩ :=
    piAP_sub_main_bound (3 * A₁ + 2) (4 * A₁) (by linarith) (by linarith)
  have hlog_inf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow_o : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (2 * A₁) / (N : ℝ)) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (2 * A₁) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    refine (h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N _
    simp only [Function.comp_def, Real.rpow_one]
  have hEv : ∀ᶠ N : ℕ in atTop,
      max N_sw 16 ≤ N ∧ 4 ≤ Real.log (N : ℝ) ∧ (Real.log (N : ℝ)) ^ (2 * A₁) / (N : ℝ) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (max N_sw 16),
      hlog_inf.eventually_ge_atTop 4,
      hpow_o.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with N h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hEv
  let C_large : ℝ := C_sw + 10
  let C_small : ℝ := 2 * (Real.log ((max N₀ 2 : ℕ) : ℝ)) ^ A + 1
  let C2 : ℝ := max C_large C_small
  have hC_large_pos : 0 < C_large := by dsimp [C_large]; positivity
  refine ⟨C2, lt_of_lt_of_le hC_large_pos (le_max_left _ _), ?_⟩
  intro N hN2
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  by_cases hbig : N₀ ≤ N
  · obtain ⟨hN_ge, hlog4, hpow1⟩ := hN₀ N hbig
    have hN_sw_le : N_sw ≤ N := (le_max_left _ _).trans hN_ge
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
    let D : ℕ := ⌊(Real.log (N : ℝ)) ^ (2 * A₁)⌋₊
    have hU_ge2 : (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * A₁) := by
      have h1 : (4 : ℝ) ^ (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * A₁) :=
        (Real.rpow_le_rpow (by norm_num) hlog4 (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith))
      rw [Real.rpow_one] at h1; linarith
    have hD_pos : 1 ≤ D := Nat.le_floor (by push_cast; linarith only [hU_ge2])
    have hD_le : (D : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * A₁) := Nat.floor_le (by positivity)
    have hD_gt : (Real.log (N : ℝ)) ^ (2 * A₁) < (D : ℝ) + 1 := Nat.lt_floor_add_one _
    have hD_ge_half : (Real.log (N : ℝ)) ^ (2 * A₁) / 2 ≤ (D : ℝ) := by
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
      linarith only [hD_gt, hD1]
    have hD_le_N : D ≤ N := by
      have h1 : (Real.log (N : ℝ)) ^ (2 * A₁) ≤ (N : ℝ) := by
        have := (div_le_iff₀ hN0).mp hpow1; linarith
      exact_mod_cast (hD_le.trans h1)
    have hcard_eq : ((((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Squarefree (p - 1))).card : ℝ)) =
        ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) *
          ((((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ d ^ 2 ∣ p - 1)).card : ℝ)) := by
      have h1 : ((((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Squarefree (p - 1))).card : ℝ)) =
          ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
            ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d ^ 2 ∣ p - 1),
              (ArithmeticFunction.moebius d : ℝ) := by
        have hflt : (Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Squarefree (p - 1)) =
            ((Finset.Icc 2 N).filter Nat.Prime).filter (fun p => Squarefree (p - 1)) := by
          ext p; simp [and_assoc]
        rw [hflt, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        have hcast : ((if Squarefree (p - 1) then (1 : ℕ) else 0 : ℕ) : ℝ) =
            if Squarefree (p - 1) then (1 : ℝ) else 0 := by split_ifs <;> simp
        rw [hcast, sqfree_indicator (p - 1) (by omega)]
        have hsub : (Finset.Icc 1 (p - 1)).filter (fun d => d ^ 2 ∣ p - 1) ⊆
            (Finset.Icc 1 N).filter (fun d => d ^ 2 ∣ p - 1) := by
          intro d hd
          obtain ⟨hIcc, hdvd⟩ := Finset.mem_filter.mp hd
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1,
            by have := (Finset.mem_Icc.mp hIcc).2; omega⟩, hdvd⟩
        refine Finset.sum_subset hsub fun d hd hnot => ?_
        obtain ⟨hIcc, hdvd⟩ := Finset.mem_filter.mp hd
        have hd_le : d ≤ p - 1 :=
          (Nat.le_self_pow (by omega : 2 ≠ 0) d).trans (Nat.le_of_dvd (by omega) hdvd)
        exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1, hd_le⟩, hdvd⟩)).elim
      rw [h1]
      calc _ = ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, ∑ d ∈ Finset.Icc 1 N,
                if d ^ 2 ∣ p - 1 then (ArithmeticFunction.moebius d : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_filter _ _
        _ = ∑ d ∈ Finset.Icc 1 N, ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
                if d ^ 2 ∣ p - 1 then (ArithmeticFunction.moebius d : ℝ) else 0 := Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
              congr 3
              ext p; simp [and_assoc]
    have hsplit_D : Finset.Icc 1 D ∪ Finset.Ioc D N = Finset.Icc 1 N := by
      ext d; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj_D : Disjoint (Finset.Icc 1 D) (Finset.Ioc D N) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    let S_small : ℝ := ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) *
      ((((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ d ^ 2 ∣ p - 1)).card : ℝ))
    let S_large : ℝ := ∑ d ∈ Finset.Ioc D N, (ArithmeticFunction.moebius d : ℝ) *
      ((((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ d ^ 2 ∣ p - 1)).card : ℝ))
    have htotal : ((((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Squarefree (p - 1))).card : ℝ)) =
        S_small + S_large := by
      rw [hcard_eq, ← hsplit_D, Finset.sum_union hdisj_D]
    let M_D : ℝ := ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * fA d
    have hpowA_mono : (N : ℝ) / (Real.log (N : ℝ)) ^ A₁ ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ A :=
      div_le_div_of_nonneg_left hN0.le (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hlog_ge1 hA_le_A₁)
    have hTerm1 : |S_small - M_D * piAll N| ≤ C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
      have hdiff : S_small - M_D * piAll N = ∑ d ∈ Finset.Icc 1 D,
          (ArithmeticFunction.moebius d : ℝ) *
            (((((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ d ^ 2 ∣ p - 1)).card : ℝ)) -
              fA d * piAll N) := by
        dsimp [S_small, M_D]
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ => by ring
      rw [hdiff]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (d : ℕ) (hd : d ∈ Finset.Icc 1 D) :
          |(ArithmeticFunction.moebius d : ℝ) *
            (((((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ d ^ 2 ∣ p - 1)).card : ℝ)) -
              fA d * piAll N)| ≤ C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ (3 * A₁ + 2) := by
        obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
        have hmu_le : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          by_cases hsq : Squarefree d
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
            rw [abs_pow, abs_neg, abs_one, one_pow]
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
        rw [abs_mul]
        have hdrop_mu : |(ArithmeticFunction.moebius d : ℝ)| *
            |((((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ d ^ 2 ∣ p - 1)).card : ℝ)) -
              fA d * piAll N| ≤
            |((((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ d ^ 2 ∣ p - 1)).card : ℝ)) -
              fA d * piAll N| := by
          nlinarith only [hmu_le, abs_nonneg (((((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ d ^ 2 ∣ p - 1)).card : ℝ)) - fA d * piAll N)]
        refine hdrop_mu.trans ?_
        by_cases hd_eq1 : d = 1
        · subst hd_eq1
          have hcard1 : ((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ 1 ^ 2 ∣ p - 1)).card =
              ((Finset.Icc 2 N).filter Nat.Prime).card := by
            congr 1; ext p; simp
          rw [hcard1, hfA1, one_mul]
          unfold piAll; rw [sub_self, abs_zero]; positivity
        · have hd2 : 2 ≤ d := by omega
          have hd2_gt1 : 1 < d ^ 2 := by nlinarith
          have hcard_ap : (((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ d ^ 2 ∣ p - 1)).card : ℝ) =
              piAP N (d ^ 2) 1 := by
            unfold piAP
            congr 2
            ext p
            simp only [Finset.mem_filter, Finset.mem_Icc]
            rw [Nat.mod_eq_of_lt hd2_gt1]
            constructor
            · rintro ⟨⟨hp2, hpN⟩, hpr, hdvd⟩
              refine ⟨⟨hp2, hpN⟩, hpr, ?_⟩
              obtain ⟨k, hk⟩ := hdvd
              have hp_eq : p = 1 + d ^ 2 * k := by omega
              rw [hp_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd2_gt1]
            · rintro ⟨⟨hp2, hpN⟩, hpr, hmod⟩
              refine ⟨⟨hp2, hpN⟩, hpr, ?_⟩
              have hdiv := Nat.div_add_mod p (d ^ 2)
              rw [hmod] at hdiv
              refine ⟨p / d ^ 2, ?_⟩; omega
          have hfA_eq : fA d * piAll N = piAll N / ((d ^ 2).totient : ℝ) := by
            dsimp only [fA]
            split_ifs with hz
            · omega
            · ring
          have hd2_le : ((d ^ 2 : ℕ) : ℝ) ≤ (Real.log (N : ℝ)) ^ (4 * A₁) := by
            have hd_r : (d : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * A₁) :=
              (by exact_mod_cast hdD : (d : ℝ) ≤ (D : ℝ)).trans hD_le
            have hsq := pow_le_pow_left₀ (Nat.cast_nonneg d) hd_r 2
            have hr : ((Real.log (N : ℝ)) ^ (2 * A₁)) ^ 2 = (Real.log (N : ℝ)) ^ (4 * A₁) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; congr 1; ring
            rw [Nat.cast_pow]; linarith only [hsq, hr]
          rw [hcard_ap, hfA_eq]
          exact hSW N (d ^ 2) 1 hN_sw_le (Nat.one_le_pow 2 d hd1) hd2_le hd2_gt1 (Nat.coprime_one_left _)
      calc ∑ d ∈ Finset.Icc 1 D, _
          ≤ ∑ _d ∈ Finset.Icc 1 D, (C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ (3 * A₁ + 2)) :=
            Finset.sum_le_sum hterm
        _ = (D : ℝ) * (C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ (3 * A₁ + 2)) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ (Real.log (N : ℝ)) ^ (2 * A₁) * (C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ (3 * A₁ + 2)) :=
            mul_le_mul_of_nonneg_right hD_le (by positivity)
        _ = C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) := by
            have hpow : (Real.log (N : ℝ)) ^ (3 * A₁ + 2) =
                (Real.log (N : ℝ)) ^ (2 * A₁) * (Real.log (N : ℝ)) ^ (A₁ + 2) := by
              rw [← Real.rpow_add hlog_pos]; congr 1; ring
            rw [hpow]; field_simp
        _ ≤ C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ A₁ :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith))
        _ ≤ C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
            have := mul_le_mul_of_nonneg_left hpowA_mono hC_sw.le
            linarith only [this, show C_sw * ((N : ℝ) / (Real.log (N : ℝ)) ^ A₁) = C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ A₁ by ring,
              show C_sw * ((N : ℝ) / (Real.log (N : ℝ)) ^ A) = C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ A by ring]
    have hTerm2 : |(M_D - cArtin) * piAll N| ≤ 6 * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
      rw [abs_mul, abs_sub_comm]
      have hpi_nn : 0 ≤ piAll N := Nat.cast_nonneg _
      have hpi_le : piAll N ≤ (N : ℝ) := by
        unfold piAll
        have h1 : ((Finset.Icc 2 N).filter Nat.Prime).card ≤ (Finset.Icc 2 N).card :=
          Finset.card_filter_le _ _
        have h2 : (Finset.Icc 2 N).card ≤ N := by rw [Nat.card_Icc]; omega
        exact_mod_cast (h1.trans h2)
      rw [abs_of_nonneg hpi_nn]
      have hc := happrox_cA D hD_pos
      have hsqrtD : (Real.log (N : ℝ)) ^ A₁ / Real.sqrt 2 ≤ Real.sqrt (D : ℝ) := by
        have h := Real.sqrt_le_sqrt hD_ge_half
        rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hlog_pos.le] at h
        have hexp : 2 * A₁ * ((1 : ℝ) / 2) = A₁ := by ring
        rwa [hexp] at h
      have h4D : 4 / Real.sqrt (D : ℝ) ≤ 6 / (Real.log (N : ℝ)) ^ A₁ := by
        calc 4 / Real.sqrt (D : ℝ)
            ≤ 4 / ((Real.log (N : ℝ)) ^ A₁ / Real.sqrt 2) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrtD
          _ = (4 * Real.sqrt 2) / (Real.log (N : ℝ)) ^ A₁ := by field_simp
          _ ≤ 6 / (Real.log (N : ℝ)) ^ A₁ := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
              linarith
      calc |cArtin - M_D| * piAll N
          ≤ (4 / Real.sqrt (D : ℝ)) * (N : ℝ) := mul_le_mul hc hpi_le hpi_nn (by positivity)
        _ ≤ (6 / (Real.log (N : ℝ)) ^ A₁) * (N : ℝ) := mul_le_mul_of_nonneg_right h4D hN0.le
        _ = 6 * ((N : ℝ) / (Real.log (N : ℝ)) ^ A₁) := by ring
        _ ≤ 6 * ((N : ℝ) / (Real.log (N : ℝ)) ^ A) := mul_le_mul_of_nonneg_left hpowA_mono (by norm_num)
        _ = 6 * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by ring
    have hTerm3 : |S_large| ≤ 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
      dsimp [S_large]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (d : ℕ) (hd : d ∈ Finset.Ioc D N) :
          |(ArithmeticFunction.moebius d : ℝ) *
            ((((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ d ^ 2 ∣ p - 1)).card : ℝ))| ≤
          (N : ℝ) * ((1 : ℝ) / ((d : ℝ) ^ 2)) := by
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have hc_nn : (0 : ℝ) ≤ (((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ d ^ 2 ∣ p - 1)).card : ℝ) :=
          Nat.cast_nonneg _
        rw [abs_mul, abs_of_nonneg hc_nn]
        have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          by_cases hsq : Squarefree d
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
            rw [abs_pow, abs_neg, abs_one, one_pow]
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
        have hcard_le : ((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ d ^ 2 ∣ p - 1)).card ≤
            N / d ^ 2 := by
          have himg : ((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ d ^ 2 ∣ p - 1)).image
              (fun p => (p - 1) / d ^ 2) ⊆ Finset.Icc 1 (N / d ^ 2) := by
            intro k hk
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
            obtain ⟨hIcc, _, hdvd⟩ := Finset.mem_filter.mp hp
            obtain ⟨hp2, hpN⟩ := Finset.mem_Icc.mp hIcc
            have hk1 : 1 ≤ (p - 1) / d ^ 2 :=
              Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by positivity)
            have hkN : (p - 1) / d ^ 2 ≤ N / d ^ 2 := Nat.div_le_div_right (by omega)
            exact Finset.mem_Icc.mpr ⟨hk1, hkN⟩
          have hinj : Set.InjOn (fun p => (p - 1) / d ^ 2)
              (↑((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ d ^ 2 ∣ p - 1))) := by
            intro p₁ hp₁ p₂ hp₂ heq
            dsimp only at heq
            obtain ⟨hIcc₁, _, hdvd₁⟩ := Finset.mem_filter.mp hp₁
            obtain ⟨hIcc₂, _, hdvd₂⟩ := Finset.mem_filter.mp hp₂
            have h1 := Nat.mul_div_cancel' hdvd₁
            have h2 := Nat.mul_div_cancel' hdvd₂
            rw [heq] at h1
            have := (Finset.mem_Icc.mp hIcc₁).1
            have := (Finset.mem_Icc.mp hIcc₂).1
            omega
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card himg).trans (by simp)
        have hcard_r : ((((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ d ^ 2 ∣ p - 1)).card : ℝ)) ≤
            (N : ℝ) * ((1 : ℝ) / ((d : ℝ) ^ 2)) := by
          rw [mul_one_div]
          calc _ ≤ ((N / d ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcard_le
            _ ≤ (N : ℝ) / ((d ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
            _ = (N : ℝ) / ((d : ℝ) ^ 2) := by rw [Nat.cast_pow]
        nlinarith only [hmu, hcard_r, hc_nn]
      calc ∑ d ∈ Finset.Ioc D N, _
          ≤ ∑ d ∈ Finset.Ioc D N, (N : ℝ) * ((1 : ℝ) / ((d : ℝ) ^ 2)) := Finset.sum_le_sum hterm
        _ = (N : ℝ) * ∑ d ∈ Finset.Ioc D N, (1 : ℝ) / ((d : ℝ) ^ 2) := (Finset.mul_sum ..).symm
        _ ≤ (N : ℝ) * (1 / (D : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_tail D N hD_pos) hN0.le
        _ ≤ (N : ℝ) * (2 / (Real.log (N : ℝ)) ^ (2 * A₁)) := by
            apply mul_le_mul_of_nonneg_left _ hN0.le
            have h1 : 1 / (D : ℝ) ≤ 1 / ((Real.log (N : ℝ)) ^ (2 * A₁) / 2) :=
              one_div_le_one_div_of_le (by positivity) hD_ge_half
            linarith only [h1, show 1 / ((Real.log (N : ℝ)) ^ (2 * A₁) / 2) =
              2 / (Real.log (N : ℝ)) ^ (2 * A₁) by ring]
        _ ≤ 2 * ((N : ℝ) / (Real.log (N : ℝ)) ^ A₁) := by
            have hpow : (Real.log (N : ℝ)) ^ A₁ ≤ (Real.log (N : ℝ)) ^ (2 * A₁) :=
              Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)
            have h1 : 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ (2 * A₁) ≤ 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ A₁ :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
            linarith only [h1, show (N : ℝ) * (2 / (Real.log (N : ℝ)) ^ (2 * A₁)) =
              2 * (N : ℝ) / (Real.log (N : ℝ)) ^ (2 * A₁) by ring,
              show 2 * ((N : ℝ) / (Real.log (N : ℝ)) ^ A₁) = 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ A₁ by ring]
        _ ≤ 2 * ((N : ℝ) / (Real.log (N : ℝ)) ^ A) := mul_le_mul_of_nonneg_left hpowA_mono (by norm_num)
        _ = 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by ring
    rw [htotal]
    change |S_small + S_large - cArtin * piAll N| ≤ _
    have hid : S_small + S_large - cArtin * piAll N =
        (S_small - M_D * piAll N) + (M_D - cArtin) * piAll N + S_large := by ring
    rw [hid]
    have ht1 := abs_add_le ((S_small - M_D * piAll N) + (M_D - cArtin) * piAll N) S_large
    have ht2 := abs_add_le (S_small - M_D * piAll N) ((M_D - cArtin) * piAll N)
    have hC_ge : C_sw + 8 ≤ C2 := by
      have : C_large ≤ C2 := le_max_left _ _
      dsimp [C_large] at this; linarith
    have hRHS : (C_sw + 8) * (N : ℝ) / (Real.log (N : ℝ)) ^ A ≤ C2 * (N : ℝ) / (Real.log (N : ℝ)) ^ A :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hN0.le) (by positivity)
    have hsum_eq : C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ A + 6 * (N : ℝ) / (Real.log (N : ℝ)) ^ A +
        2 * (N : ℝ) / (Real.log (N : ℝ)) ^ A = (C_sw + 8) * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by ring
    linarith only [ht1, ht2, hTerm1, hTerm2, hTerm3, hsum_eq, hRHS]
  · push Not at hbig
    have hN_le_M : (N : ℝ) ≤ ((max N₀ 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ max N₀ 2)
    have hlog_le : Real.log (N : ℝ) ≤ Real.log ((max N₀ 2 : ℕ) : ℝ) :=
      Real.log_le_log hN0 hN_le_M
    have hpow_le : (Real.log (N : ℝ)) ^ A ≤ (Real.log ((max N₀ 2 : ℕ) : ℝ)) ^ A :=
      Real.rpow_le_rpow hlog_pos.le hlog_le hA.le
    have h1 : ((((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Squarefree (p - 1))).card : ℝ)) ≤ (N : ℝ) := by
      have hc : ((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Squarefree (p - 1))).card ≤ (Finset.Icc 2 N).card :=
        Finset.card_filter_le _ _
      have h2 : (Finset.Icc 2 N).card ≤ N := by rw [Nat.card_Icc]; omega
      exact_mod_cast (hc.trans h2)
    have h2 : cArtin * ((((Finset.Icc 2 N).filter Nat.Prime).card : ℝ)) ≤ (N : ℝ) := by
      have hpi : ((((Finset.Icc 2 N).filter Nat.Prime).card : ℝ)) ≤ (N : ℝ) := by
        have hc : ((Finset.Icc 2 N).filter Nat.Prime).card ≤ (Finset.Icc 2 N).card :=
          Finset.card_filter_le _ _
        have hI : (Finset.Icc 2 N).card ≤ N := by rw [Nat.card_Icc]; omega
        exact_mod_cast (hc.trans hI)
      nlinarith only [hcA_pos, hcA_le1, hpi, Nat.cast_nonneg (α := ℝ) ((Finset.Icc 2 N).filter Nat.Prime).card]
    have habs : |((((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Squarefree (p - 1))).card : ℝ)) -
        cArtin * ((((Finset.Icc 2 N).filter Nat.Prime).card : ℝ))| ≤ 2 * (N : ℝ) := by
      have ha_nn : (0 : ℝ) ≤ (((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Squarefree (p - 1))).card : ℝ) :=
        Nat.cast_nonneg _
      have hb_nn : (0 : ℝ) ≤ cArtin * ((((Finset.Icc 2 N).filter Nat.Prime).card : ℝ)) :=
        mul_nonneg hcA_pos.le (Nat.cast_nonneg _)
      rw [abs_le]; constructor <;> linarith only [ha_nn, hb_nn, h1, h2]
    refine habs.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have hC2_ge : 2 * (Real.log ((max N₀ 2 : ℕ) : ℝ)) ^ A ≤ C2 := by
      have : C_small ≤ C2 := le_max_right _ _
      dsimp [C_small] at this; linarith
    calc 2 * (N : ℝ) * (Real.log (N : ℝ)) ^ A
        = (N : ℝ) * (2 * (Real.log (N : ℝ)) ^ A) := by ring
      _ ≤ (N : ℝ) * (2 * (Real.log ((max N₀ 2 : ℕ) : ℝ)) ^ A) :=
          mul_le_mul_of_nonneg_left (by linarith) hN0.le
      _ ≤ (N : ℝ) * C2 := mul_le_mul_of_nonneg_left hC2_ge hN0.le
      _ = C2 * (N : ℝ) := by ring

end
end Conjectures.Goldbach.Estermann1931Mirsky1949Aux

open Conjectures.Goldbach.Estermann1931Mirsky1949Aux

theorem Conjectures.Goldbach.Estermann1931Mirsky1949SquarefreeQuadraticAndShiftedPrimes : (letI := Classical.propDecidable;
    (∃ cQ C1 : ℝ, 0 < cQ ∧ 0 < C1 ∧
      Filter.Tendsto
        (fun Y : ℕ =>
          Finset.prod
            ((Finset.Icc 2 Y).filter (fun p : ℕ => Nat.Prime p ∧ p % 4 = 1))
            (fun p : ℕ => (1 : ℝ) - 2 / ((p : ℝ) ^ 2)))
        Filter.atTop (nhds cQ) ∧
      ∀ N : ℕ, 2 ≤ N →
        |((((Finset.Icc 1 N).filter (fun n : ℕ => Squarefree (n ^ 2 + 1))).card : ℝ) -
          cQ * (N : ℝ))| ≤ C1 * (N : ℝ) ^ ((2 : ℝ) / 3) * Real.log (N : ℝ)) ∧
    (∃ cArtin : ℝ, 0 < cArtin ∧
      Filter.Tendsto
        (fun Y : ℕ =>
          Finset.prod
            ((Finset.Icc 2 Y).filter Nat.Prime)
            (fun p : ℕ => (1 : ℝ) - 1 / ((p : ℝ) * ((p : ℝ) - 1))))
        Filter.atTop (nhds cArtin) ∧
      ∀ A : ℝ, 0 < A →
        ∃ C2 : ℝ, 0 < C2 ∧
          ∀ N : ℕ, 2 ≤ N →
            |((((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Squarefree (p - 1))).card : ℝ) -
              cArtin * ((((Finset.Icc 2 N).filter Nat.Prime).card : ℝ)))| ≤
              C2 * (N : ℝ) / (Real.log (N : ℝ)) ^ A)) := by
  constructor
  · obtain ⟨cQ, C1, hcQ, hC1, htend, hbound⟩ := estermann_1931
    refine ⟨cQ, C1, hcQ, hC1, ?_, ?_⟩
    · convert htend using 1
      ext Y
      refine Finset.prod_congr (by ext p; simp) fun _ _ => rfl
    · intro N hN
      convert hbound N hN using 2
      congr 1
      congr 2
      ext n; simp
  · obtain ⟨cArtin, hcA, htend, hbound⟩ := mirsky_1949
    refine ⟨cArtin, hcA, ?_, ?_⟩
    · convert htend using 1
      ext Y
      refine Finset.prod_congr (by ext p; simp) fun _ _ => rfl
    · intro A hA
      obtain ⟨C2, hC2, hNbound⟩ := hbound A hA
      refine ⟨C2, hC2, fun N hN => ?_⟩
      convert hNbound N hN using 2
      congr 1
      · congr 2; ext p; simp
      · congr 1; congr 2; ext p; simp
