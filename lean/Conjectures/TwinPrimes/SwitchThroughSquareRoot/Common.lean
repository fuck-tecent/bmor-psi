import Mathlib

open Finset BigOperators

namespace SwitchSqrt

/-- The target prime-pair set from the frozen theorem statement. -/
noncomputable def Bset (X : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc 2 X).product (Finset.Icc 2 X)).filter (fun v =>
    v.1.Prime ∧ v.2.Prime ∧ v.1 < v.2 ∧ X < 2 * (v.1 * v.2) ∧ v.1 * v.2 ≤ X ∧
    X ^ 47 ≤ v.1 ^ 100 ∧ v.1 ^ 100 ≤ X ^ 49)

/-- Discrepancy of a finite set of pairs in the congruence class 2 modulo d. -/
noncomputable def disc (S : Finset (ℕ × ℕ)) (d : ℕ) : ℝ := by
  classical
  exact (((S.filter (fun v => (v.1 * v.2) % d = 2 % d)).card : ℝ) -
    (((S.filter (fun v => Nat.Coprime (v.1 * v.2) d)).card : ℝ) / (Nat.totient d : ℝ)))

/-- Prime rectangle I_primes x J_primes. -/
noncomputable def primeRect (I J : Finset ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (I.filter Nat.Prime).product (J.filter Nat.Prime)

/-- Standard additive character e(x) = exp(2 pi i x). -/
noncomputable def eC (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  simpa using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

lemma eC_zero : eC 0 = 1 := by
  unfold eC
  simp

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eC_neg (x : ℝ) : eC (-x) = (eC x)⁻¹ := by
  unfold eC
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma eC_sub (x y : ℝ) : eC (x - y) = eC x * eC (-y) := by
  rw [sub_eq_add_neg, eC_add]

lemma star_eC (x : ℝ) : starRingEnd ℂ (eC x) = eC (-x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma eC_int (n : ℤ) : eC (n : ℝ) = 1 := by
  unfold eC
  have h : (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma eC_nat (n : ℕ) : eC (n : ℝ) = 1 := by
  simpa using eC_int (n : ℤ)

lemma eC_eq_of_int_sub {x y : ℝ} {k : ℤ} (h : x - y = k) : eC x = eC y := by
  have hx : x = y + k := by linarith
  rw [hx, eC_add, eC_int, mul_one]

lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hft : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hgt : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t)) hgt hft
      (hfa.trans (hfg a (Finset.mem_insert_self a t)))

lemma prod_rpow_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma prod_telescoping_real (k : ℕ) :
    ∏ i : Fin k, ((i.1 + 2 : ℕ) : ℝ) / ((i.1 + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Telescoping upper bound d / totient(d) <= log_2(d) + 1 for every positive integer d. -/
lemma div_totient_le_log2_add_one (d : ℕ) (hd : 1 ≤ d) :
    (d : ℝ) / (Nat.totient d : ℝ) ≤ (Nat.log 2 d : ℝ) + 1 := by
  have hd0 : d ≠ 0 := by omega
  have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hprod : (Nat.totient d : ℝ) =
      (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
    simpa [Nat.totient_eq_mul_prod_factors] using
      (by
        have h := Nat.totient_eq_mul_prod_factors d
        have hq : ((Nat.totient d : ℚ) : ℝ) =
            (((d : ℚ) * ∏ p ∈ d.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
          exact_mod_cast h
        simpa [one_div] using hq)
  have hfac_pos : ∀ p ∈ d.primeFactors, (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hinv_eq : (d : ℝ) / (Nat.totient d : ℝ) =
      ∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    rw [hprod]
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
    have hpe : ∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) =
        (∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [hpe, div_mul_eq_div_div, div_self hdR, one_div, inv_inv]
  rw [hinv_eq]
  set S := d.primeFactors
  set k := S.card
  let e := S.orderEmbOfFin rfl
  have hprod_fin : ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) =
      ∏ i : Fin k, ((e i : ℕ) : ℝ) / (((e i : ℕ) : ℝ) - 1) := by
    rw [← Finset.prod_coe_sort S (fun p => (p : ℝ) / ((p : ℝ) - 1))]
    exact Fintype.prod_equiv (S.orderIsoOfFin rfl).toEquiv.symm _ _ (fun x => by
      have hx : ((S.orderEmbOfFin rfl) ((S.orderIsoOfFin rfl).symm x) : ℕ) = (x : ℕ) := by
        change (((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm x) : S) : ℕ) = (x : ℕ)
        rw [OrderIso.apply_symm_apply]
      dsimp only [e]
      congr 1 <;> [exact congrArg Nat.cast hx.symm; exact congrArg (fun t : ℕ => (t : ℝ) - 1) hx.symm])
  have he_ge : ∀ i : Fin k, i.1 + 2 ≤ e i := by
    intro ⟨i, hi⟩
    induction i with
    | zero =>
      have hm : (e ⟨0, hi⟩ : ℕ) ∈ S := (S.orderIsoOfFin rfl ⟨0, hi⟩).2
      exact (Nat.prime_of_mem_primeFactors hm).two_le
    | succ j ih =>
      have hj : j < k := by omega
      have hlt : e ⟨j, hj⟩ < e ⟨j + 1, hi⟩ := e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      have hprev : j + 2 ≤ e ⟨j, hj⟩ := ih hj
      change j + 1 + 2 ≤ e ⟨j + 1, hi⟩
      omega
  have hprod_le : ∏ i : Fin k, ((e i : ℕ) : ℝ) / (((e i : ℕ) : ℝ) - 1) ≤
      ∏ i : Fin k, ((i.1 + 2 : ℕ) : ℝ) / ((i.1 + 1 : ℕ) : ℝ) := by
    apply prod_le_prod_real
    · intro i _
      have h2 : (2 : ℝ) ≤ (e i : ℝ) := by exact_mod_cast (show 2 ≤ e i by have := he_ge i; omega)
      exact div_nonneg (by linarith) (by linarith)
    · intro i _
      have hge : (i.1 + 2 : ℝ) ≤ (e i : ℝ) := by exact_mod_cast he_ge i
      have hpos1 : (0 : ℝ) < (e i : ℝ) - 1 := by linarith
      have hpos2 : (0 : ℝ) < (i.1 + 1 : ℝ) := by positivity
      have hcast1 : ((i.1 + 2 : ℕ) : ℝ) = (i.1 : ℝ) + 2 := by push_cast; ring
      have hcast2 : ((i.1 + 1 : ℕ) : ℝ) = (i.1 : ℝ) + 1 := by push_cast; ring
      rw [hcast1, hcast2, div_le_div_iff₀ hpos1 hpos2]
      nlinarith
  have hteles : ∏ i : Fin k, ((i.1 + 2 : ℕ) : ℝ) / ((i.1 + 1 : ℕ) : ℝ) = (k : ℝ) + 1 :=
    prod_telescoping_real k
  have hk_le : k ≤ Nat.log 2 d := by
    have h2k : 2 ^ k ≤ d := by
      calc 2 ^ k = ∏ _p ∈ S, 2 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod
            (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
        _ ≤ d := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd d)
    exact (Nat.le_log_iff_pow_le (by norm_num) hd0).mpr h2k
  rw [hprod_fin]
  exact hprod_le.trans (hteles.le.trans (by
    have : (k : ℝ) ≤ (Nat.log 2 d : ℝ) := by exact_mod_cast hk_le
    linarith))

lemma log2_le_two_log (d : ℕ) (hd : 1 ≤ d) :
    (Nat.log 2 d : ℝ) ≤ 2 * Real.log (d : ℝ) := by
  have hd0 : d ≠ 0 := by omega
  have hpow : (2 : ℝ) ^ (Nat.log 2 d) ≤ (d : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hd0
  have hlog : (Nat.log 2 d : ℝ) * Real.log 2 ≤ Real.log (d : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ (Nat.log 2 d)) ≤ Real.log (d : ℝ) :=
      Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h1
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hn0 : (0 : ℝ) ≤ (Nat.log 2 d : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma div_totient_le_two_log_add_one (d : ℕ) (hd : 1 ≤ d) :
    (d : ℝ) / (Nat.totient d : ℝ) ≤ 2 * Real.log (d : ℝ) + 1 :=
  (div_totient_le_log2_add_one d hd).trans (by linarith [log2_le_two_log d hd])

/-- Elementary harmonic sum bound: sum_{1 <= n <= N} 1/n <= log N + 1. -/
lemma sum_inv_Icc_le_log_add_one (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp
    · have hm1 : 1 ≤ m := by omega
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hih := ih hm1
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
          Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm1pos hmpos)
        rw [Real.log_div hm1pos.ne' hmpos.ne'] at h1
        have hrew : 1 - (((m : ℝ) + 1) / (m : ℝ))⁻¹ = 1 / ((m : ℝ) + 1) := by
          field_simp
          ring
        rw [hrew] at h1
        simpa [Nat.cast_add, Nat.cast_one] using h1
      linarith

/-- Divisor function growth bound: for every eps > 0 there exists C > 0 with tau(n) <= C n^eps. -/
lemma tau_le_const_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  -- For a prime power p^a, (a + 1) / p^(a * eps) <= 1 whenever p >= 2^(1/eps),
  -- and for each smaller prime p < 2^(1/eps), (a + 1) / p^(a * eps) <= 1 / (eps * log 2) + 1.
  let P0 : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊ + 1
  let B : ℝ := 1 / (ε * Real.log 2) + 1
  have hB_pos : 0 < B := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hB_ge1 : 1 ≤ B := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 ≤ 1 / (ε * Real.log 2) := by positivity
    linarith
  have hpp_all : ∀ (p a : ℕ), p.Prime →
      ((a + 1 : ℕ) : ℝ) / ((p : ℝ) ^ a) ^ ε ≤ B := by
    intro p a hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hppos : (0 : ℝ) < (p : ℝ) := by linarith
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlogp : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
    have hpow : ((p : ℝ) ^ a) ^ ε = Real.exp ((a : ℝ) * ε * Real.log (p : ℝ)) := by
      rw [Real.rpow_def_of_pos (pow_pos hppos a), Real.log_pow]
      congr 1
      ring
    have hexp_ge : 1 + (a : ℝ) * (ε * Real.log 2) ≤ ((p : ℝ) ^ a) ^ ε := by
      rw [hpow]
      have h1 := Real.add_one_le_exp ((a : ℝ) * ε * Real.log (p : ℝ))
      have h2 : (a : ℝ) * (ε * Real.log 2) ≤ (a : ℝ) * ε * Real.log (p : ℝ) := by
        have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
        have hm := mul_le_mul_of_nonneg_left hlogp (mul_nonneg ha0 hε.le)
        linarith
      linarith
    have hden_pos : 0 < ((p : ℝ) ^ a) ^ ε := Real.rpow_pos_of_pos (pow_pos hppos a) ε
    rw [div_le_iff₀ hden_pos]
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hcast : ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hBmul : B * (1 + (a : ℝ) * (ε * Real.log 2)) ≥ (a : ℝ) + 1 := by
      have h1 : B * ((a : ℝ) * (ε * Real.log 2)) ≥ (a : ℝ) := by
        have hstep : B * (ε * Real.log 2) = 1 + ε * Real.log 2 := by
          dsimp [B]
          field_simp [hε.ne', hlog2.ne']
        have hstep2 : (1 : ℝ) ≤ B * (ε * Real.log 2) := by
          rw [hstep]
          have : 0 ≤ ε * Real.log 2 := by positivity
          linarith
        calc (a : ℝ) = (a : ℝ) * 1 := (mul_one _).symm
          _ ≤ (a : ℝ) * (B * (ε * Real.log 2)) := mul_le_mul_of_nonneg_left hstep2 ha0
          _ = B * ((a : ℝ) * (ε * Real.log 2)) := by ring
      nlinarith
    nlinarith
  have hpp_large : ∀ (p a : ℕ), p.Prime → P0 ≤ p →
      ((a + 1 : ℕ) : ℝ) / ((p : ℝ) ^ a) ^ ε ≤ 1 := by
    intro p a hp hP0
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have h2le : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
      have h1 : (2 : ℝ) ^ (1 / ε) ≤ (⌈(2 : ℝ) ^ (1 / ε)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(2 : ℝ) ^ (1 / ε)⌉₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show ⌈(2 : ℝ) ^ (1 / ε)⌉₊ ≤ p by omega)
      exact h1.trans h2
    have hpe : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      have h1 := Real.rpow_le_rpow (by positivity) h2le hε.le
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at h1
      exact h1
    have hden_pos : 0 < ((p : ℝ) ^ a) ^ ε := Real.rpow_pos_of_pos (pow_pos hppos a) ε
    rw [div_le_one hden_pos]
    have hpow_eq : ((p : ℝ) ^ a) ^ ε = ((p : ℝ) ^ ε) ^ a := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ ε) a, ← Real.rpow_mul hppos.le,
        ← Real.rpow_natCast (p : ℝ) a, ← Real.rpow_mul hppos.le, mul_comm]
    rw [hpow_eq]
    have h2a_nat : a + 1 ≤ 2 ^ a := Nat.succ_le_of_lt Nat.lt_two_pow_self
    have h2a : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast h2a_nat
    exact h2a.trans (pow_le_pow_left₀ (by norm_num) hpe a)
  refine ⟨B ^ P0, pow_pos hB_pos P0, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hcard : ((Nat.divisors n).card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.card_divisors hn0
  have hn_eq : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) := by
    have h1 : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hn0]
    have h2 : (n : ℝ) = ((∏ p ∈ n.primeFactors, p ^ (n.factorization p) : ℕ) : ℝ) := by
      exact_mod_cast h1.symm
    rw [h2, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p _
    push_cast
    rfl
  have hrpow_prod : (n : ℝ) ^ ε =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ ε := by
    rw [hn_eq]
    exact prod_rpow_real n.primeFactors _ (fun p _ => by positivity) ε
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ ε := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) ε
  rw [← div_le_iff₀ hden_pos, hcard, hrpow_prod, ← Finset.prod_div_distrib]
  have hsplit : ∏ p ∈ n.primeFactors,
        ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (n.factorization p)) ^ ε ≤
      ∏ p ∈ n.primeFactors, (if p < P0 then B else 1) := by
    apply prod_le_prod_real
    · intro p hp
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      positivity
    · intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      split_ifs with hlt
      · exact hpp_all p (n.factorization p) hp_prime
      · exact hpp_large p (n.factorization p) hp_prime (by omega)
  calc ∏ p ∈ n.primeFactors,
          ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (n.factorization p)) ^ ε
      ≤ ∏ p ∈ n.primeFactors, (if p < P0 then B else 1) := hsplit
    _ = ∏ p ∈ n.primeFactors.filter (fun p => p < P0), B := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    _ = B ^ (n.primeFactors.filter (fun p => p < P0)).card := Finset.prod_const B
    _ ≤ B ^ P0 := by
        apply pow_le_pow_right₀ hB_ge1
        have hsub : n.primeFactors.filter (fun p => p < P0) ⊆ Finset.range P0 := by
          intro p hp
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
        exact (Finset.card_le_card hsub).trans (by simp)

/-- Elementary Dirichlet hyperbola bound for the sum of tau(n) over an interval [a, b]. -/
lemma sum_tau_Icc_le (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, ((Nat.divisors n).card : ℝ) ≤
      2 * ((b - a + 1 : ℕ) : ℝ) * (Real.log (b : ℝ) + 1) + 2 * Real.sqrt (b : ℝ) := by
  let S := Nat.sqrt b
  have hper_n : ∀ n ∈ Finset.Icc a b,
      ((Nat.divisors n).card : ℝ) ≤
        2 * (((Finset.Icc 1 S).filter (fun d => d ∣ n)).card : ℝ) := by
    intro n hn
    have hna : a ≤ n := (Finset.mem_Icc.mp hn).1
    have hnb : n ≤ b := (Finset.mem_Icc.mp hn).2
    have hn0 : n ≠ 0 := by omega
    let lo := n.divisors.filter (fun d => d ≤ S)
    let hi := n.divisors.filter (fun d => S < d)
    have hpart : n.divisors.card = lo.card + hi.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := n.divisors) (p := fun d => d ≤ S)
      simpa only [lo, hi, not_le] using h1.symm
    have hhi_le : hi.card ≤ lo.card := by
      refine Finset.card_le_card_of_injOn (fun d => n / d) ?_ ?_
      · intro d hd
        have hd_mem := (Finset.mem_filter.mp hd).1
        have hd_gt := (Finset.mem_filter.mp hd).2
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd_mem).1
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, hn0⟩, ?_⟩
        by_contra hgt
        have hgt' : S < n / d := lt_of_not_ge hgt
        have h1 : S + 1 ≤ d := by omega
        have h2 : S + 1 ≤ n / d := by omega
        have hmul : (S + 1) * (S + 1) ≤ d * (n / d) := Nat.mul_le_mul h1 h2
        rw [Nat.mul_div_cancel' hd_dvd] at hmul
        have hlt : b < (S + 1) * (S + 1) := Nat.lt_succ_sqrt b
        omega
      · intro d₁ hd₁ d₂ hd₂ heq
        dsimp only at heq
        have h1 : d₁ ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1
        have h2 : d₂ ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂).1).1
        have hq : n / d₁ ≠ 0 := by
          intro hz
          have := Nat.mul_div_cancel' h1
          rw [hz, mul_zero] at this
          omega
        have hmul : d₁ * (n / d₁) = d₂ * (n / d₂) := by
          rw [Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2]
        rw [heq] at hmul
        have hq2 : n / d₂ ≠ 0 := heq ▸ hq
        exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq2) hmul
    have hlo_sub : lo ⊆ (Finset.Icc 1 S).filter (fun d => d ∣ n) := by
      intro d hd
      have hdm := (Finset.mem_filter.mp hd).1
      have hds := (Finset.mem_filter.mp hd).2
      have hdvd := (Nat.mem_divisors.mp hdm).1
      have hpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hds⟩, hdvd⟩
    have hnat : n.divisors.card ≤ 2 * ((Finset.Icc 1 S).filter (fun d => d ∣ n)).card := by
      have h1 := Finset.card_le_card hlo_sub
      omega
    exact_mod_cast hnat
  have hswap : ∑ n ∈ Finset.Icc a b, (((Finset.Icc 1 S).filter (fun d => d ∣ n)).card : ℝ) =
      ∑ d ∈ Finset.Icc 1 S, (((Finset.Icc a b).filter (fun n => d ∣ n)).card : ℝ) := by
    simp_rw [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
  have hmult_cnt : ∀ d ∈ Finset.Icc 1 S,
      (((Finset.Icc a b).filter (fun n => d ∣ n)).card : ℝ) ≤
        ((b - a + 1 : ℕ) : ℝ) / (d : ℝ) + 1 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hcard_le : ((Finset.Icc a b).filter (fun n => d ∣ n)).card ≤ b / d - (a - 1) / d := by
      have hsub : (Finset.Icc a b).filter (fun n => d ∣ n) ⊆
          (Finset.Ioc ((a - 1) / d) (b / d)).image (fun k => d * k) := by
        intro n hn
        have hnm := (Finset.mem_filter.mp hn).1
        have hdvd := (Finset.mem_filter.mp hn).2
        obtain ⟨k, rfl⟩ := hdvd
        refine Finset.mem_image.mpr ⟨k, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩
        · have hna : a ≤ d * k := (Finset.mem_Icc.mp hnm).1
          rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm]
          omega
        · have hnb : d * k ≤ b := (Finset.mem_Icc.mp hnm).2
          rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
          exact hnb
      calc ((Finset.Icc a b).filter (fun n => d ∣ n)).card
          ≤ ((Finset.Ioc ((a - 1) / d) (b / d)).image (fun k => d * k)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.Ioc ((a - 1) / d) (b / d)).card := Finset.card_image_le
        _ = b / d - (a - 1) / d := by rw [Nat.card_Ioc]
    have hnat_div : (b / d - (a - 1) / d : ℕ) ≤ (b - a + 1) / d + 1 := by
      have h1 : a - 1 < ((a - 1) / d) * d + d := by
        have hdm := Nat.div_add_mod (a - 1) d
        have hlt := Nat.mod_lt (a - 1) (by omega : 0 < d)
        rw [mul_comm] at hdm
        omega
      have h2 : (b / d) * d ≤ b := Nat.div_mul_le_self b d
      have h3 : (b / d - (a - 1) / d) * d ≤ b - a + 1 + d := by
        by_cases hle : (a - 1) / d ≤ b / d
        · rw [Nat.sub_mul]
          have hmul_le : ((a - 1) / d) * d ≤ (b / d) * d := Nat.mul_le_mul_right d hle
          omega
        · rw [Nat.sub_eq_zero_of_le (by omega)]
          omega
      have h4 : b / d - (a - 1) / d ≤ (b - a + 1 + d) / d :=
        (Nat.le_div_iff_mul_le (by omega)).mpr h3
      rw [Nat.add_div_right _ (by omega)] at h4
      exact h4
    have hcast : (((Finset.Icc a b).filter (fun n => d ∣ n)).card : ℝ) ≤
        (((b - a + 1) / d : ℕ) : ℝ) + 1 := by
      exact_mod_cast hcard_le.trans hnat_div
    have hdiv_le : (((b - a + 1) / d : ℕ) : ℝ) ≤ ((b - a + 1 : ℕ) : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdpos]
      exact_mod_cast Nat.div_mul_le_self (b - a + 1) d
    linarith
  have hS_pos : 1 ≤ S := by
    have : 1 ≤ b := by omega
    exact Nat.sqrt_pos.mpr this
  have hS_le_b : S ≤ b := Nat.sqrt_le_self b
  have hS_real : (S : ℝ) ≤ Real.sqrt (b : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg S) (Nat.cast_nonneg b), sq]
    exact_mod_cast Nat.sqrt_le b
  calc ∑ n ∈ Finset.Icc a b, ((Nat.divisors n).card : ℝ)
      ≤ ∑ n ∈ Finset.Icc a b, 2 * (((Finset.Icc 1 S).filter (fun d => d ∣ n)).card : ℝ) :=
        Finset.sum_le_sum hper_n
    _ = 2 * ∑ d ∈ Finset.Icc 1 S, (((Finset.Icc a b).filter (fun n => d ∣ n)).card : ℝ) := by
        rw [← Finset.mul_sum, hswap]
    _ ≤ 2 * ∑ d ∈ Finset.Icc 1 S, (((b - a + 1 : ℕ) : ℝ) / (d : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum hmult_cnt) (by norm_num)
    _ = 2 * (((b - a + 1 : ℕ) : ℝ) * ∑ d ∈ Finset.Icc 1 S, (1 : ℝ) / (d : ℝ) + (S : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
        simp only [Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        congr 1
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        ring
    _ ≤ 2 * (((b - a + 1 : ℕ) : ℝ) * (Real.log (S : ℝ) + 1) + (S : ℝ)) := by
        have hhm := sum_inv_Icc_le_log_add_one S hS_pos
        have hlen : (0 : ℝ) ≤ ((b - a + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
    _ ≤ 2 * ((b - a + 1 : ℕ) : ℝ) * (Real.log (b : ℝ) + 1) + 2 * Real.sqrt (b : ℝ) := by
        have hlog_le : Real.log (S : ℝ) ≤ Real.log (b : ℝ) :=
          Real.log_le_log (by exact_mod_cast hS_pos) (by exact_mod_cast hS_le_b)
        have hlen : (0 : ℝ) ≤ ((b - a + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith

/-- Sum of gcd(n, M) over n in [1, N] is at most N * tau(M). -/
lemma sum_gcd_Icc_le (N M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 N, (Nat.gcd n M : ℝ) ≤ (N : ℝ) * ((Nat.divisors M).card : ℝ) := by
  have hM0 : M ≠ 0 := by omega
  have hle : ∀ n ∈ Finset.Icc 1 N, (Nat.gcd n M : ℝ) ≤
      ∑ e ∈ M.divisors, if e ∣ n then (e : ℝ) else 0 := by
    intro n _
    have hmem : Nat.gcd n M ∈ M.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n M, hM0⟩
    have hdvd : Nat.gcd n M ∣ n := Nat.gcd_dvd_left n M
    have h1 := Finset.single_le_sum (f := fun e => if e ∣ n then (e : ℝ) else 0)
      (fun e _ => by split_ifs <;> positivity) hmem
    simpa [hdvd] using h1
  calc ∑ n ∈ Finset.Icc 1 N, (Nat.gcd n M : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 N, ∑ e ∈ M.divisors, (if e ∣ n then (e : ℝ) else 0) :=
        Finset.sum_le_sum hle
    _ = ∑ e ∈ M.divisors, ∑ n ∈ Finset.Icc 1 N, (if e ∣ n then (e : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ e ∈ M.divisors, (((Finset.Icc 1 N).filter (fun n => e ∣ n)).card : ℝ) * (e : ℝ) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ M.divisors, (N : ℝ) := by
        apply Finset.sum_le_sum
        intro e he
        have hepos : 1 ≤ e := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 (by omega)
        have hcnt : ((Finset.Icc 1 N).filter (fun n => e ∣ n)).card ≤ N / e := by
          have hsub : (Finset.Icc 1 N).filter (fun n => e ∣ n) ⊆
              (Finset.Icc 1 (N / e)).image (fun k => e * k) := by
            intro n hn
            have hnm := (Finset.mem_filter.mp hn).1
            obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hn).2
            refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
            · have : 1 ≤ e * k := (Finset.mem_Icc.mp hnm).1
              by_contra hk0
              have : k = 0 := by omega
              subst this; simp at this
            · have : e * k ≤ N := (Finset.mem_Icc.mp hnm).2
              exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
          calc ((Finset.Icc 1 N).filter (fun n => e ∣ n)).card
              ≤ ((Finset.Icc 1 (N / e)).image (fun k => e * k)).card := Finset.card_le_card hsub
            _ ≤ (Finset.Icc 1 (N / e)).card := Finset.card_image_le
            _ = N / e := by simp [Nat.card_Icc]
        have hmul : (((Finset.Icc 1 N).filter (fun n => e ∣ n)).card : ℝ) * (e : ℝ) ≤
            ((N / e : ℕ) : ℝ) * (e : ℝ) := by gcongr
        exact hmul.trans (by exact_mod_cast Nat.div_mul_le_self N e)
    _ = (N : ℝ) * ((Nat.divisors M).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Sum of gcd(k*t + b, M)^alpha (alpha = 1 or 1/2) along an arithmetic progression with (k, M) = 1. -/
lemma count_ap_dvd (L k b e : ℕ) (he : 1 ≤ e) (hke : Nat.Coprime k e) :
    ((Finset.range L).filter (fun t => e ∣ k * t + b)).card ≤ L / e + 1 := by
  have he0 : e ≠ 0 := by omega
  let : NeZero e := ⟨he0⟩
  -- In every block of length e, there is at most one t with e | k*t + b.
  have hblock : ∀ q : ℕ,
      (((Finset.Ico (q * e) ((q + 1) * e)).filter (fun t => e ∣ k * t + b)).card) ≤ 1 := by
    intro q
    rw [Finset.card_le_one]
    intro t₁ ht₁ t₂ ht₂
    have hm1 := (Finset.mem_filter.mp ht₁).1
    have hd1 := (Finset.mem_filter.mp ht₁).2
    have hm2 := (Finset.mem_filter.mp ht₂).1
    have hd2 := (Finset.mem_filter.mp ht₂).2
    have hmod : (k * t₁ : ZMod e) = (k * t₂ : ZMod e) := by
      have h1 : ((k * t₁ + b : ℕ) : ZMod e) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd1
      have h2 : ((k * t₂ + b : ℕ) : ZMod e) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd2
      push_cast at h1 h2
      linear_combination h1 - h2
    have hunit : IsUnit (k : ZMod e) := (ZMod.isUnit_iff_coprime k e).mpr hke
    have htmod : (t₁ : ZMod e) = (t₂ : ZMod e) := hunit.mul_left_cancel hmod
    have hlt1 : t₁ - q * e < e := by
      have h1a : q * e ≤ t₁ := (Finset.mem_Ico.mp hm1).1
      have h1b : t₁ < q * e + e := by
        have := (Finset.mem_Ico.mp hm1).2
        linarith
      omega
    have hlt2 : t₂ - q * e < e := by
      have h2a : q * e ≤ t₂ := (Finset.mem_Ico.mp hm2).1
      have h2b : t₂ < q * e + e := by
        have := (Finset.mem_Ico.mp hm2).2
        linarith
      omega
    have hge1 : q * e ≤ t₁ := (Finset.mem_Ico.mp hm1).1
    have hge2 : q * e ≤ t₂ := (Finset.mem_Ico.mp hm2).1
    have hsub_eq : ((t₁ - q * e : ℕ) : ZMod e) = ((t₂ - q * e : ℕ) : ZMod e) := by
      rw [Nat.cast_sub hge1, Nat.cast_sub hge2, htmod]
    have hval1 : ((t₁ - q * e : ℕ) : ZMod e).val = t₁ - q * e := ZMod.val_natCast_of_lt hlt1
    have hval2 : ((t₂ - q * e : ℕ) : ZMod e).val = t₂ - q * e := ZMod.val_natCast_of_lt hlt2
    have hdif : t₁ - q * e = t₂ - q * e := by
      rw [← hval1, ← hval2, hsub_eq]
    omega
  have hcover : (Finset.range L).filter (fun t => e ∣ k * t + b) ⊆
      (Finset.range (L / e + 1)).biUnion
        (fun q => (Finset.Ico (q * e) ((q + 1) * e)).filter (fun t => e ∣ k * t + b)) := by
    intro t ht
    have htL : t < L := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    have hdvd : e ∣ k * t + b := (Finset.mem_filter.mp ht).2
    refine Finset.mem_biUnion.mpr ⟨t / e, Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hdvd⟩⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right htL.le)
    · exact Nat.div_mul_le_self t e
    · have := Nat.div_add_mod t e
      have := Nat.mod_lt t (by omega : 0 < e)
      nlinarith
  calc ((Finset.range L).filter (fun t => e ∣ k * t + b)).card
      ≤ ((Finset.range (L / e + 1)).biUnion
          (fun q => (Finset.Ico (q * e) ((q + 1) * e)).filter (fun t => e ∣ k * t + b))).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ q ∈ Finset.range (L / e + 1),
          ((Finset.Ico (q * e) ((q + 1) * e)).filter (fun t => e ∣ k * t + b)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Finset.range (L / e + 1), 1 := Finset.sum_le_sum (fun q _ => hblock q)
    _ = L / e + 1 := by simp

lemma sum_gcd_ap_le (L k b M : ℕ) (hM : 1 ≤ M) (hke : Nat.Coprime k M) :
    ∑ t ∈ Finset.range L, (Nat.gcd (k * t + b) M : ℝ) ≤
      ((Nat.divisors M).card : ℝ) * ((L : ℝ) + (M : ℝ)) := by
  have hM0 : M ≠ 0 := by omega
  have hle : ∀ t ∈ Finset.range L, (Nat.gcd (k * t + b) M : ℝ) ≤
      ∑ e ∈ M.divisors, if e ∣ k * t + b then (e : ℝ) else 0 := by
    intro t _
    have hmem : Nat.gcd (k * t + b) M ∈ M.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hM0⟩
    have hdvd : Nat.gcd (k * t + b) M ∣ k * t + b := Nat.gcd_dvd_left _ _
    have h1 := Finset.single_le_sum (f := fun e => if e ∣ k * t + b then (e : ℝ) else 0)
      (fun e _ => by split_ifs <;> positivity) hmem
    simpa [hdvd] using h1
  calc ∑ t ∈ Finset.range L, (Nat.gcd (k * t + b) M : ℝ)
      ≤ ∑ t ∈ Finset.range L, ∑ e ∈ M.divisors, (if e ∣ k * t + b then (e : ℝ) else 0) :=
        Finset.sum_le_sum hle
    _ = ∑ e ∈ M.divisors, ∑ t ∈ Finset.range L, (if e ∣ k * t + b then (e : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ e ∈ M.divisors,
          (((Finset.range L).filter (fun t => e ∣ k * t + b)).card : ℝ) * (e : ℝ) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ M.divisors, ((L : ℝ) + (M : ℝ)) := by
        apply Finset.sum_le_sum
        intro e he
        have hedvd : e ∣ M := (Nat.mem_divisors.mp he).1
        have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos hedvd (by omega)
        have hcop : Nat.Coprime k e := hke.coprime_dvd_right hedvd
        have hcnt := count_ap_dvd L k b e he1 hcop
        have hcast : (((Finset.range L).filter (fun t => e ∣ k * t + b)).card : ℝ) * (e : ℝ) ≤
            (((L / e : ℕ) : ℝ) + 1) * (e : ℝ) := by
          gcongr
          exact_mod_cast hcnt
        have hdiv : ((L / e : ℕ) : ℝ) * (e : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self L e
        have heM : (e : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hedvd
        nlinarith
    _ = ((Nat.divisors M).card : ℝ) * ((L : ℝ) + (M : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

lemma sum_sqrt_gcd_ap_le (L k b M : ℕ) (hM : 1 ≤ M) (hke : Nat.Coprime k M) :
    ∑ t ∈ Finset.range L, Real.sqrt (Nat.gcd (k * t + b) M : ℝ) ≤
      ((Nat.divisors M).card : ℝ) * ((L : ℝ) + Real.sqrt (M : ℝ)) := by
  have hM0 : M ≠ 0 := by omega
  have hle : ∀ t ∈ Finset.range L, Real.sqrt (Nat.gcd (k * t + b) M : ℝ) ≤
      ∑ e ∈ M.divisors, if e ∣ k * t + b then Real.sqrt (e : ℝ) else 0 := by
    intro t _
    have hmem : Nat.gcd (k * t + b) M ∈ M.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hM0⟩
    have hdvd : Nat.gcd (k * t + b) M ∣ k * t + b := Nat.gcd_dvd_left _ _
    have h1 := Finset.single_le_sum (f := fun e => if e ∣ k * t + b then Real.sqrt (e : ℝ) else 0)
      (fun e _ => by split_ifs <;> positivity) hmem
    simpa [hdvd] using h1
  calc ∑ t ∈ Finset.range L, Real.sqrt (Nat.gcd (k * t + b) M : ℝ)
      ≤ ∑ t ∈ Finset.range L, ∑ e ∈ M.divisors, (if e ∣ k * t + b then Real.sqrt (e : ℝ) else 0) :=
        Finset.sum_le_sum hle
    _ = ∑ e ∈ M.divisors, ∑ t ∈ Finset.range L, (if e ∣ k * t + b then Real.sqrt (e : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ e ∈ M.divisors,
          (((Finset.range L).filter (fun t => e ∣ k * t + b)).card : ℝ) * Real.sqrt (e : ℝ) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ M.divisors, ((L : ℝ) + Real.sqrt (M : ℝ)) := by
        apply Finset.sum_le_sum
        intro e he
        have hedvd : e ∣ M := (Nat.mem_divisors.mp he).1
        have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos hedvd (by omega)
        have hcop : Nat.Coprime k e := hke.coprime_dvd_right hedvd
        have hcnt := count_ap_dvd L k b e he1 hcop
        have hcast : (((Finset.range L).filter (fun t => e ∣ k * t + b)).card : ℝ) * Real.sqrt (e : ℝ) ≤
            (((L / e : ℕ) : ℝ) + 1) * Real.sqrt (e : ℝ) := by
          gcongr
          exact_mod_cast hcnt
        have hsq1 : Real.sqrt (e : ℝ) ≤ (e : ℝ) := by
          have heR : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
          rw [Real.sqrt_le_iff]
          exact ⟨by linarith, by nlinarith⟩
        have hdiv : ((L / e : ℕ) : ℝ) * Real.sqrt (e : ℝ) ≤ (L : ℝ) := by
          calc ((L / e : ℕ) : ℝ) * Real.sqrt (e : ℝ)
              ≤ ((L / e : ℕ) : ℝ) * (e : ℝ) := by gcongr
            _ ≤ (L : ℝ) := by exact_mod_cast Nat.div_mul_le_self L e
        have heM : Real.sqrt (e : ℝ) ≤ Real.sqrt (M : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_of_dvd (by omega) hedvd)
        nlinarith
    _ = ((Nat.divisors M).card : ℝ) * ((L : ℝ) + Real.sqrt (M : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Discrepancy is additive on disjoint unions. -/
lemma disc_union_disjoint {S₁ S₂ : Finset (ℕ × ℕ)} (hdisj : Disjoint S₁ S₂) (d : ℕ) :
    disc (S₁ ∪ S₂) d = disc S₁ d + disc S₂ d := by
  classical
  unfold disc
  have h1 : Disjoint (S₁.filter (fun v => (v.1 * v.2) % d = 2 % d))
      (S₂.filter (fun v => (v.1 * v.2) % d = 2 % d)) :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h2 : Disjoint (S₁.filter (fun v => Nat.Coprime (v.1 * v.2) d))
      (S₂.filter (fun v => Nat.Coprime (v.1 * v.2) d)) :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.filter_union, Finset.filter_union,
    Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint h2]
  push_cast
  ring

lemma disc_biUnion_disjoint {ι : Type*} (s : Finset ι) (f : ι → Finset (ℕ × ℕ))
    (hdisj : (s : Set ι).PairwiseDisjoint f) (d : ℕ) :
    disc (s.biUnion f) d = ∑ i ∈ s, disc (f i) d := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [disc]
  | insert a t ha ih =>
    have hpair : (t : Set ι).PairwiseDisjoint f :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t))
    have hda : Disjoint (f a) (t.biUnion f) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h => ha (h ▸ hb))
    rw [Finset.biUnion_insert, disc_union_disjoint hda, ih hpair, Finset.sum_insert ha]

/-- Injectivity of multiplication on ordered prime pairs v.1 < v.2. -/
lemma prime_pair_mul_inj :
    ∀ {v w : ℕ × ℕ}, v.1.Prime → v.2.Prime → v.1 < v.2 →
      w.1.Prime → w.2.Prime → w.1 < w.2 → v.1 * v.2 = w.1 * w.2 → v = w := by
  intro v w hv1 hv2 hvl hw1 hw2 hwl heq
  have hdvd : v.1 ∣ w.1 * w.2 := ⟨v.2, heq.symm⟩
  rcases hv1.dvd_mul.mp hdvd with h1 | h2
  · have h1eq : v.1 = w.1 := (Nat.prime_dvd_prime_iff_eq hv1 hw1).mp h1
    have h2eq : v.2 = w.2 := Nat.eq_of_mul_eq_mul_left hv1.pos (h1eq ▸ heq)
    exact Prod.ext h1eq h2eq
  · have h1eq : v.1 = w.2 := (Nat.prime_dvd_prime_iff_eq hv1 hw2).mp h2
    have h2eq : v.2 = w.1 := Nat.eq_of_mul_eq_mul_left hv1.pos (by
      rw [heq, h1eq, mul_comm])
    omega

/-- Total discrepancy over all odd d <= sqrt(X) of any subset E of Bset X whose products
lie in an interval [a, b] (with 4 <= a <= b <= X). -/
lemma strip_disc_sum_le (X a b : ℕ) (hX : 4 ≤ X) (ha : 4 ≤ a) (hab : a ≤ b) (hbX : b ≤ X)
    (E : Finset (ℕ × ℕ)) (hE_sub : E ⊆ Bset X)
    (hE_prod : ∀ v ∈ E, v.1 * v.2 ∈ Finset.Icc a b) :
    ∑ d ∈ (Finset.Icc 1 X).filter (fun d => Odd d ∧ Squarefree d ∧ d ^ 2 ≤ X), |disc E d| ≤
      2 * ((b - a + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) + 2 * Real.sqrt (X : ℝ) +
        ((b - a + 1 : ℕ) : ℝ) * (2 * Real.log (X : ℝ) + 1) * (Real.log (X : ℝ) + 1) := by
  classical
  let Dset := (Finset.Icc 1 X).filter (fun d => Odd d ∧ Squarefree d ∧ d ^ 2 ≤ X)
  have hE_inj : Set.InjOn (fun v : ℕ × ℕ => v.1 * v.2) (E : Set (ℕ × ℕ)) := by
    intro v hv w hw heq
    have hvB := Finset.mem_filter.mp (hE_sub hv)
    have hwB := Finset.mem_filter.mp (hE_sub hw)
    exact prime_pair_mul_inj hvB.2.1 hvB.2.2.1 hvB.2.2.2.1
      hwB.2.1 hwB.2.2.1 hwB.2.2.2.1 heq
  have hE_card : E.card ≤ b - a + 1 := by
    have himg : E.image (fun v => v.1 * v.2) ⊆ Finset.Icc a b := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨v, hv, rfl⟩
      exact hE_prod v hv
    calc E.card = (E.image (fun v => v.1 * v.2)).card := (Finset.card_image_of_injOn hE_inj).symm
      _ ≤ (Finset.Icc a b).card := Finset.card_le_card himg
      _ = b - a + 1 := by rw [Nat.card_Icc]; omega
  have htri : ∀ d ∈ Dset, |disc E d| ≤
      ((E.filter (fun v => (v.1 * v.2) % d = 2 % d)).card : ℝ) +
        (E.card : ℝ) / (Nat.totient d : ℝ) := by
    intro d _
    unfold disc
    have h1 := abs_sub ((E.filter (fun v => (v.1 * v.2) % d = 2 % d)).card : ℝ)
      (((E.filter (fun v => Nat.Coprime (v.1 * v.2) d)).card : ℝ) / (Nat.totient d : ℝ))
    have h2 : |((E.filter (fun v => (v.1 * v.2) % d = 2 % d)).card : ℝ)| =
        ((E.filter (fun v => (v.1 * v.2) % d = 2 % d)).card : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    have h3 : |((E.filter (fun v => Nat.Coprime (v.1 * v.2) d)).card : ℝ) / (Nat.totient d : ℝ)| ≤
        (E.card : ℝ) / (Nat.totient d : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      gcongr
      exact Finset.filter_subset _ E
    linarith
  have hpart1 : ∑ d ∈ Dset, ((E.filter (fun v => (v.1 * v.2) % d = 2 % d)).card : ℝ) ≤
      2 * ((b - a + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) + 2 * Real.sqrt (X : ℝ) := by
    have hswap : ∑ d ∈ Dset, ((E.filter (fun v => (v.1 * v.2) % d = 2 % d)).card : ℝ) =
        ∑ v ∈ E, ((Dset.filter (fun d => (v.1 * v.2) % d = 2 % d)).card : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_comm]
    rw [hswap]
    have hper : ∀ v ∈ E, ((Dset.filter (fun d => (v.1 * v.2) % d = 2 % d)).card : ℝ) ≤
        ((Nat.divisors (v.1 * v.2 - 2)).card : ℝ) := by
      intro v hv
      have hge4 : 4 ≤ v.1 * v.2 := (Finset.mem_Icc.mp (hE_prod v hv)).1.trans' ha
      have hsub : Dset.filter (fun d => (v.1 * v.2) % d = 2 % d) ⊆
          Nat.divisors (v.1 * v.2 - 2) := by
        intro d hd
        have hmod : (v.1 * v.2) % d = 2 % d := (Finset.mem_filter.mp hd).2
        have hdvd : d ∣ v.1 * v.2 - 2 := by
          have h1 : d ∣ (v.1 * v.2 - 2) :=
            (Nat.modEq_iff_dvd' (by omega : 2 ≤ v.1 * v.2)).mp hmod.symm
          exact h1
        exact Nat.mem_divisors.mpr ⟨hdvd, by omega⟩
      exact_mod_cast Finset.card_le_card hsub
    calc ∑ v ∈ E, ((Dset.filter (fun d => (v.1 * v.2) % d = 2 % d)).card : ℝ)
        ≤ ∑ v ∈ E, ((Nat.divisors (v.1 * v.2 - 2)).card : ℝ) := Finset.sum_le_sum hper
      _ = ∑ n ∈ E.image (fun v => v.1 * v.2), ((Nat.divisors (n - 2)).card : ℝ) := by
          rw [Finset.sum_image (fun v hv w hw heq => hE_inj hv hw heq)]
      _ ≤ ∑ n ∈ Finset.Icc a b, ((Nat.divisors (n - 2)).card : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            rcases Finset.mem_image.mp hn with ⟨v, hv, rfl⟩
            exact hE_prod v hv
          · intro _ _ _; positivity
      _ = ∑ m ∈ Finset.Icc (a - 2) (b - 2), ((Nat.divisors m).card : ℝ) := by
          refine Finset.sum_bij (fun n _ => n - 2) ?_ ?_ ?_ ?_
          · intro n hn
            have h1 := (Finset.mem_Icc.mp hn).1
            have h2 := (Finset.mem_Icc.mp hn).2
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro n₁ hn₁ n₂ hn₂ heq
            have h1 := (Finset.mem_Icc.mp hn₁).1
            have h2 := (Finset.mem_Icc.mp hn₂).1
            omega
          · intro m hm
            have h1 := (Finset.mem_Icc.mp hm).1
            have h2 := (Finset.mem_Icc.mp hm).2
            exact ⟨m + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
      _ ≤ 2 * (((b - 2) - (a - 2) + 1 : ℕ) : ℝ) * (Real.log ((b - 2 : ℕ) : ℝ) + 1) +
            2 * Real.sqrt ((b - 2 : ℕ) : ℝ) :=
          sum_tau_Icc_le (a - 2) (b - 2) (by omega) (by omega)
      _ ≤ 2 * ((b - a + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) + 2 * Real.sqrt (X : ℝ) := by
          have hlen : (b - 2) - (a - 2) + 1 = b - a + 1 := by omega
          rw [hlen]
          have hlog : Real.log ((b - 2 : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < b - 2)) (by exact_mod_cast (by omega : b - 2 ≤ X))
          have hsq : Real.sqrt ((b - 2 : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast (by omega : b - 2 ≤ X))
          have h0 : (0 : ℝ) ≤ ((b - a + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith
  have hpart2 : ∑ d ∈ Dset, (E.card : ℝ) / (Nat.totient d : ℝ) ≤
      ((b - a + 1 : ℕ) : ℝ) * (2 * Real.log (X : ℝ) + 1) * (Real.log (X : ℝ) + 1) := by
    have hDsub : Dset ⊆ Finset.Icc 1 X := Finset.filter_subset _ _
    have hinv_sum : ∑ d ∈ Dset, (1 : ℝ) / (Nat.totient d : ℝ) ≤
        (2 * Real.log (X : ℝ) + 1) * (Real.log (X : ℝ) + 1) := by
      calc ∑ d ∈ Dset, (1 : ℝ) / (Nat.totient d : ℝ)
          ≤ ∑ d ∈ Finset.Icc 1 X, (1 : ℝ) / (Nat.totient d : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hDsub (fun _ _ _ => by positivity)
        _ ≤ ∑ d ∈ Finset.Icc 1 X, (2 * Real.log (X : ℝ) + 1) * ((1 : ℝ) / (d : ℝ)) := by
            apply Finset.sum_le_sum
            intro d hd
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            have hdX : d ≤ X := (Finset.mem_Icc.mp hd).2
            have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
            have htot := div_totient_le_two_log_add_one d hd1
            have hlogd : Real.log (d : ℝ) ≤ Real.log (X : ℝ) :=
              Real.log_le_log hdpos (by exact_mod_cast hdX)
            have h1 : (d : ℝ) / (Nat.totient d : ℝ) ≤ 2 * Real.log (X : ℝ) + 1 := by linarith
            calc (1 : ℝ) / (Nat.totient d : ℝ)
                = ((d : ℝ) / (Nat.totient d : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by field_simp [hdpos.ne']
              _ ≤ (2 * Real.log (X : ℝ) + 1) * ((1 : ℝ) / (d : ℝ)) := by gcongr
        _ = (2 * Real.log (X : ℝ) + 1) * ∑ d ∈ Finset.Icc 1 X, (1 : ℝ) / (d : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (2 * Real.log (X : ℝ) + 1) * (Real.log (X : ℝ) + 1) := by
            have hpos : 0 ≤ 2 * Real.log (X : ℝ) + 1 := by
              have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
              linarith
            exact mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log_add_one X (by omega)) hpos
    calc ∑ d ∈ Dset, (E.card : ℝ) / (Nat.totient d : ℝ)
        = (E.card : ℝ) * ∑ d ∈ Dset, (1 : ℝ) / (Nat.totient d : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _; ring
      _ ≤ ((b - a + 1 : ℕ) : ℝ) * ((2 * Real.log (X : ℝ) + 1) * (Real.log (X : ℝ) + 1)) := by
          apply mul_le_mul (by exact_mod_cast hE_card) hinv_sum (Finset.sum_nonneg (fun _ _ => by positivity)) (Nat.cast_nonneg _)
      _ = _ := by ring
  calc ∑ d ∈ Dset, |disc E d|
      ≤ ∑ d ∈ Dset, (((E.filter (fun v => (v.1 * v.2) % d = 2 % d)).card : ℝ) +
          (E.card : ℝ) / (Nat.totient d : ℝ)) := Finset.sum_le_sum htri
    _ = (∑ d ∈ Dset, ((E.filter (fun v => (v.1 * v.2) % d = 2 % d)).card : ℝ)) +
        ∑ d ∈ Dset, (E.card : ℝ) / (Nat.totient d : ℝ) := Finset.sum_add_distrib
    _ ≤ _ := add_le_add hpart1 hpart2

end SwitchSqrt
