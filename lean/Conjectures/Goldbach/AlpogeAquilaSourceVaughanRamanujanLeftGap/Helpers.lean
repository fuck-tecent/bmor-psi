import Mathlib

namespace AlpogeAquilaLeftGap

/-! ### Part 1: Elementary divisor, Euler-product, log, and harmonic bounds -/

lemma card_divisors_eq_prod_factorization {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
  Nat.card_divisors hn

lemma two_pow_ge_succ (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => simp
  | succ k ih =>
    calc k + 1 + 1 ≤ 2 * (k + 1) := by omega
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

lemma finset_prod_rpow {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (δ : ℝ) :
    (∏ x ∈ s, f x) ^ δ = ∏ x ∈ s, (f x) ^ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg (fun x hx => hf x (Finset.mem_insert_of_mem hx))),
        ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

lemma prod_le_prod_of_nonneg {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
          (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
      (Finset.prod_nonneg (fun x hx => hf x (Finset.mem_insert_of_mem hx)))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

lemma rpow_prod_primeFactors {n : ℕ} (hn : n ≠ 0) (δ : ℝ) :
    ((n : ℝ) ^ δ) = ∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℝ) ^ δ) := by
  have hfac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    simpa [Finsupp.prod] using (Nat.prod_factorization_pow_eq_self hn).symm
  conv_lhs => rw [hfac]
  rw [Nat.cast_prod, finset_prod_rpow]
  intro p _
  positivity

lemma prod_le_pow_of_le_one_outside {α : Type*} [DecidableEq α]
    (s t : Finset α) (f : α → ℝ) (B : ℝ) (hB : 1 ≤ B)
    (hf0 : ∀ x ∈ s, 0 ≤ f x)
    (hfin : ∀ x ∈ s, x ∈ t → f x ≤ B)
    (hfout : ∀ x ∈ s, x ∉ t → f x ≤ 1) :
    ∏ x ∈ s, f x ≤ B ^ t.card := by
  have hsplit : ∏ x ∈ s, f x =
      (∏ x ∈ s.filter (· ∈ t), f x) * (∏ x ∈ s.filter (· ∉ t), f x) :=
    (Finset.prod_filter_mul_prod_filter_not s (· ∈ t) f).symm
  rw [hsplit]
  have h1 : ∏ x ∈ s.filter (· ∈ t), f x ≤ B ^ (s.filter (· ∈ t)).card := by
    calc ∏ x ∈ s.filter (· ∈ t), f x
        ≤ ∏ _x ∈ s.filter (· ∈ t), B :=
          prod_le_prod_of_nonneg _ _ _
            (fun x hx => hf0 x (Finset.mem_of_mem_filter x hx))
            (fun x hx => hfin x (Finset.mem_of_mem_filter x hx) (Finset.mem_filter.mp hx).2)
      _ = B ^ (s.filter (· ∈ t)).card := by simp
  have h2 : ∏ x ∈ s.filter (· ∉ t), f x ≤ 1 := by
    calc ∏ x ∈ s.filter (· ∉ t), f x
        ≤ ∏ _x ∈ s.filter (· ∉ t), (1 : ℝ) :=
          prod_le_prod_of_nonneg _ _ _
            (fun x hx => hf0 x (Finset.mem_of_mem_filter x hx))
            (fun x hx => hfout x (Finset.mem_of_mem_filter x hx) (Finset.mem_filter.mp hx).2)
      _ = 1 := by simp
  have h1nn : 0 ≤ ∏ x ∈ s.filter (· ∈ t), f x :=
    Finset.prod_nonneg (fun x hx => hf0 x (Finset.mem_of_mem_filter x hx))
  have hcard : (s.filter (· ∈ t)).card ≤ t.card :=
    Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
  calc (∏ x ∈ s.filter (· ∈ t), f x) * (∏ x ∈ s.filter (· ∉ t), f x)
      ≤ (∏ x ∈ s.filter (· ∈ t), f x) * 1 := mul_le_mul_of_nonneg_left h2 h1nn
    _ = ∏ x ∈ s.filter (· ∈ t), f x := mul_one _
    _ ≤ B ^ (s.filter (· ∈ t)).card := h1
    _ ≤ B ^ t.card := pow_le_pow_right₀ hB hcard

lemma card_divisors_le_const_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  set T : ℕ := max 2 (⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 1)
  set r : ℝ := (2 : ℝ) ^ δ - 1
  have hr : 0 < r := by
    have h2 : (1 : ℝ) < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
    linarith
  set B : ℝ := 1 + 1 / r
  have hB1 : 1 ≤ B := by
    have : 0 < 1 / r := div_pos one_pos hr
    linarith
  refine ⟨B ^ T, by positivity, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hpos : (0 : ℝ) < (n : ℝ) ^ δ := Real.rpow_pos_of_pos (by exact_mod_cast hn) δ
  rw [← div_le_iff₀ hpos]
  rw [card_divisors_eq_prod_factorization hn0, Nat.cast_prod, rpow_prod_primeFactors hn0 δ,
      ← Finset.prod_div_distrib]
  have hbound : ∏ p ∈ n.primeFactors,
      (((n.factorization p + 1 : ℕ) : ℝ) / (((p ^ n.factorization p : ℕ) : ℝ) ^ δ)) ≤
      B ^ (Finset.range T).card := by
    refine prod_le_pow_of_le_one_outside n.primeFactors (Finset.range T) _ B hB1 ?_ ?_ ?_
    · intro p _; positivity
    · intro p hp _
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      set e := n.factorization p
      have hpow_ge : (1 + r) ^ e ≤ ((p ^ e : ℕ) : ℝ) ^ δ := by
        have hbase : 1 + r ≤ (p : ℝ) ^ δ := by
          have : 1 + r = (2 : ℝ) ^ δ := by simp [r]
          rw [this]
          exact Real.rpow_le_rpow (by norm_num) hp2 (le_of_lt hδ)
        calc (1 + r) ^ e ≤ ((p : ℝ) ^ δ) ^ e := pow_le_pow_left₀ (by linarith) hbase e
          _ = ((p : ℝ) ^ e) ^ δ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
                  Real.rpow_mul (by positivity), Real.rpow_natCast]
          _ = ((p ^ e : ℕ) : ℝ) ^ δ := by norm_cast
      have hbern : (1 : ℝ) + (e : ℝ) * r ≤ (1 + r) ^ e := by
        have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ r by linarith) e
        linarith
      have hden_pos : (0 : ℝ) < ((p ^ e : ℕ) : ℝ) ^ δ :=
        Real.rpow_pos_of_pos (by exact_mod_cast pow_pos hp_prime.pos e) δ
      rw [div_le_iff₀ hden_pos]
      have h1 : ((e + 1 : ℕ) : ℝ) ≤ B * (1 + (e : ℝ) * r) := by
        push_cast
        have hmul : B * (1 + (e : ℝ) * r) = 1 + 1 / r + (e : ℝ) * r + (e : ℝ) := by
          simp only [B]; field_simp [ne_of_gt hr]; ring
        rw [hmul]
        have : 0 ≤ 1 / r + (e : ℝ) * r := by positivity
        linarith
      calc ((e + 1 : ℕ) : ℝ) ≤ B * (1 + (e : ℝ) * r) := h1
        _ ≤ B * (1 + r) ^ e := mul_le_mul_of_nonneg_left hbern (by linarith)
        _ ≤ B * ((p ^ e : ℕ) : ℝ) ^ δ := mul_le_mul_of_nonneg_left hpow_ge (by linarith)
    · intro p hp hpT
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpge : T ≤ p := by simpa [Finset.mem_range, not_lt] using hpT
      have hTge : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
        have h1 : ⌈(2 : ℝ) ^ (1 / δ)⌉₊ ≤ T := by
          have : ⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 1 ≤ T := le_max_right _ _
          omega
        calc (2 : ℝ) ^ (1 / δ) ≤ (⌈(2 : ℝ) ^ (1 / δ)⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (T : ℝ) := by exact_mod_cast h1
          _ ≤ (p : ℝ) := by exact_mod_cast hpge
      have hpδ : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hδ), Real.rpow_one]
          _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hTge (le_of_lt hδ)
      set e := n.factorization p
      have hden_pos : (0 : ℝ) < ((p ^ e : ℕ) : ℝ) ^ δ :=
        Real.rpow_pos_of_pos (by exact_mod_cast pow_pos hp_prime.pos e) δ
      rw [div_le_one hden_pos]
      calc ((e + 1 : ℕ) : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast two_pow_ge_succ e
        _ = (2 : ℝ) ^ e := by norm_cast
        _ ≤ ((p : ℝ) ^ δ) ^ e := pow_le_pow_left₀ (by norm_num) hpδ e
        _ = ((p ^ e : ℕ) : ℝ) ^ δ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
                Real.rpow_mul (by positivity), Real.rpow_natCast]
            norm_cast
  simpa [Finset.card_range] using hbound

lemma euler_prod_le_const_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 1 ≤ P →
      (∏ p ∈ P.primeFactors, (1 - (p : ℝ) ^ (-(53/100 : ℝ)))⁻¹) ≤ C * (P : ℝ) ^ δ := by
  set T : ℕ := max 4 (⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 1)
  have h2lt : (2 : ℝ) ^ (-(53/100 : ℝ)) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  set B : ℝ := max 1 (1 - (2 : ℝ) ^ (-(53/100 : ℝ)))⁻¹
  have hB1 : 1 ≤ B := le_max_left _ _
  refine ⟨B ^ T, by positivity, ?_⟩
  intro P hP
  have hP0 : P ≠ 0 := by omega
  have hpos : (0 : ℝ) < (P : ℝ) ^ δ := Real.rpow_pos_of_pos (by exact_mod_cast hP) δ
  rw [← div_le_iff₀ hpos, rpow_prod_primeFactors hP0 δ, ← Finset.prod_div_distrib]
  have hbound : ∏ p ∈ P.primeFactors,
      ((1 - (p : ℝ) ^ (-(53/100 : ℝ)))⁻¹ / (((p ^ P.factorization p : ℕ) : ℝ) ^ δ)) ≤
      B ^ (Finset.range T).card := by
    refine prod_le_pow_of_le_one_outside P.primeFactors (Finset.range T) _ B hB1 ?_ ?_ ?_
    · intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have hle : (p : ℝ) ^ (-(53/100 : ℝ)) ≤ (2 : ℝ) ^ (-(53/100 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 (by norm_num))
      have h1 : 0 < 1 - (p : ℝ) ^ (-(53/100 : ℝ)) := by linarith
      positivity
    · intro p hp _
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have hle : (p : ℝ) ^ (-(53/100 : ℝ)) ≤ (2 : ℝ) ^ (-(53/100 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 (by norm_num))
      have hnum : (1 - (p : ℝ) ^ (-(53/100 : ℝ)))⁻¹ ≤ B :=
        le_trans (inv_anti₀ (by linarith) (by linarith)) (le_max_right _ _)
      have hden1 : (1 : ℝ) ≤ ((p ^ P.factorization p : ℕ) : ℝ) ^ δ :=
        Real.one_le_rpow (by exact_mod_cast Nat.one_le_pow _ _ hp_prime.pos) (le_of_lt hδ)
      exact div_le_of_le_mul₀ (by linarith) (by linarith)
        (le_trans hnum (le_mul_of_one_le_right (by linarith) hden1))
    · intro p hp hpT
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpge : T ≤ p := by simpa [Finset.mem_range, not_lt] using hpT
      have hp4 : (4 : ℝ) ≤ (p : ℝ) := by
        have : 4 ≤ T := le_max_left _ _
        exact_mod_cast le_trans this hpge
      have hle_half : (p : ℝ) ^ (-(53/100 : ℝ)) ≤ 1 / 2 := by
        have h4 : (4 : ℝ) ^ (-(53/100 : ℝ)) ≤ (4 : ℝ) ^ (-(1/2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have h4half : (4 : ℝ) ^ (-(1/2 : ℝ)) = 1 / 2 := by
          rw [Real.rpow_neg (by norm_num)]
          have : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by rw [← Real.sqrt_eq_rpow]; norm_num
          rw [this]; norm_num
        have hple : (p : ℝ) ^ (-(53/100 : ℝ)) ≤ (4 : ℝ) ^ (-(53/100 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp4 (by norm_num))
        linarith
      have hnum : (1 - (p : ℝ) ^ (-(53/100 : ℝ)))⁻¹ ≤ 2 := by
        have h1 : (1 / 2 : ℝ) ≤ 1 - (p : ℝ) ^ (-(53/100 : ℝ)) := by linarith
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
        norm_num at this
        exact this
      have hTge : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
        have h1 : ⌈(2 : ℝ) ^ (1 / δ)⌉₊ ≤ T := by
          have : ⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 1 ≤ T := le_max_right _ _
          omega
        calc (2 : ℝ) ^ (1 / δ) ≤ (⌈(2 : ℝ) ^ (1 / δ)⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (T : ℝ) := by exact_mod_cast h1
          _ ≤ (p : ℝ) := by exact_mod_cast hpge
      have hpδ : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hδ), Real.rpow_one]
          _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hTge (le_of_lt hδ)
      have he1 : 1 ≤ P.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp_prime hP0 (Nat.dvd_of_mem_primeFactors hp)
      have hden_ge : (2 : ℝ) ≤ ((p ^ P.factorization p : ℕ) : ℝ) ^ δ :=
        le_trans hpδ (Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast Nat.le_self_pow (by omega) p) (le_of_lt hδ))
      exact (div_le_one (by linarith)).2 (le_trans hnum hden_ge)
  simpa [Finset.card_range] using hbound

lemma log_le_inv_mul_rpow (δ : ℝ) (hδ : 0 < δ) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (1 / δ) * x ^ δ := by
  have h1 : Real.log (x ^ δ) ≤ x ^ δ := by
    have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) δ)
    linarith
  rw [Real.log_rpow (by linarith)] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (one_div_pos.mpr hδ))
  have hcancel : (1 / δ) * (δ * Real.log x) = Real.log x := by
    field_simp [ne_of_gt hδ]
  linarith

lemma harmonic_sum_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have hm1 : 1 ≤ m' + 1 := by omega
      have hsplit : Finset.Icc 1 (m' + 2) = insert (m' + 2) (Finset.Icc 1 (m' + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((m' + 2 : ℕ) : ℝ) ≤
          Real.log ((m' + 2 : ℕ) : ℝ) - Real.log ((m' + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((m' + 2 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos2)] at hlog
        have hsub : ((m' + 1 : ℕ) : ℝ) / ((m' + 2 : ℕ) : ℝ) - 1 =
            -((1 : ℝ) / ((m' + 2 : ℕ) : ℝ)) := by
          have hne : ((m' + 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hpos2
          have hdiff : ((m' + 1 : ℕ) : ℝ) - ((m' + 2 : ℕ) : ℝ) = -1 := by push_cast; ring
          field_simp [hne]; linarith
        linarith
      have hih := ih hm1
      linarith

/-! ### Part 2: Coprime Moebius sum estimate and Abel summation -/

lemma sum_moebius_divisors_eq_ite (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = if n = 1 then 1 else 0 := by
  have hcoe : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ)) =
      if n = 1 then 1 else 0 := by
    have h := congr_arg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
    exact h
  exact_mod_cast hcoe

lemma sum_moebius_div_divisors_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius (m / d) : ℝ)) = 0 := by
  have hm0 : m ≠ 0 := by omega
  have hbij : ∑ d ∈ m.divisors, (ArithmeticFunction.moebius (m / d) : ℝ) =
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) := by
    refine Finset.sum_bij (fun d _ => m / d) ?_ ?_ ?_ ?_
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm0⟩
    · intro d₁ hd₁ d₂ hd₂ h
      have h1' : d₁ * (m / d₁) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
      have h2' : d₂ * (m / d₂) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
      have hpos : 0 < m / d₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0)
        (Nat.dvd_of_mem_divisors hd₁)) (Nat.pos_of_mem_divisors hd₁)
      rw [h] at h1'
      exact Nat.eq_of_mul_eq_mul_right (by rw [← h]; exact hpos) (h1'.trans h2'.symm)
    · intro d hd
      exact ⟨m / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm0⟩,
        Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm0⟩
    · intro _ _; rfl
  rw [hbij, sum_moebius_divisors_eq_ite, ite_eq_right (by omega)]

lemma moebius_coprime_indicator (n P : ℕ) (hn : 1 ≤ n) (hP : 1 ≤ P) :
    (∑ d ∈ n.divisors.filter (fun d => d.primeFactors ⊆ P.primeFactors),
      (ArithmeticFunction.moebius (n / d) : ℝ)) =
      if n.Coprime P then (ArithmeticFunction.moebius n : ℝ) else 0 := by
  have hn0 : n ≠ 0 := by omega
  have hP0 : P ≠ 0 := by omega
  set n₁ : ℕ := ∏ p ∈ n.primeFactors.filter (· ∈ P.primeFactors), p ^ n.factorization p
  set n₂ : ℕ := ∏ p ∈ n.primeFactors.filter (· ∉ P.primeFactors), p ^ n.factorization p
  have hmul : n₁ * n₂ = n := by
    have h := Finset.prod_filter_mul_prod_filter_not n.primeFactors (· ∈ P.primeFactors)
      (fun p => p ^ n.factorization p)
    have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn0
    rw [hself] at h; exact h
  have hn10 : n₁ ≠ 0 := fun h0 => hn0 (by rw [← hmul, h0, zero_mul])
  have hcop12 : n₁.Coprime n₂ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨q1, hq1, hpq1⟩ := hp.prime.exists_mem_finset_dvd (dvd_trans hpdvd (Nat.gcd_dvd_left n₁ n₂))
    obtain ⟨q2, hq2, hpq2⟩ := hp.prime.exists_mem_finset_dvd (dvd_trans hpdvd (Nat.gcd_dvd_right n₁ n₂))
    have h1 : p = q1 := (Nat.prime_dvd_prime_iff_eq hp
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq1).1)).mp (hp.dvd_of_dvd_pow hpq1)
    have h2 : p = q2 := (Nat.prime_dvd_prime_iff_eq hp
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq2).1)).mp (hp.dvd_of_dvd_pow hpq2)
    exact (h2 ▸ (Finset.mem_filter.mp hq2).2) (h1 ▸ (Finset.mem_filter.mp hq1).2)
  have hcop2P : n₂.Coprime P := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd (dvd_trans hpdvd (Nat.gcd_dvd_left n₂ P))
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mp (hp.dvd_of_dvd_pow hpq)
    exact (heq ▸ (Finset.mem_filter.mp hq).2)
      (Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpdvd (Nat.gcd_dvd_right n₂ P), hP0⟩)
  have hfilt_eq : n.divisors.filter (fun d => d.primeFactors ⊆ P.primeFactors) = n₁.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdn, _⟩, hdsub⟩
      refine ⟨?_, hn10⟩
      have hd0 : d ≠ 0 := fun h0 => hn0 (zero_dvd_iff.mp (h0 ▸ hdn))
      have hcopd2 : d.Coprime n₂ := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
        have hpP : p ∣ P := Nat.dvd_of_mem_primeFactors
          (hdsub (Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpdvd (Nat.gcd_dvd_left d n₂), hd0⟩))
        have : p ∣ n₂.gcd P := Nat.dvd_gcd (dvd_trans hpdvd (Nat.gcd_dvd_right d n₂)) hpP
        rw [hcop2P.gcd_eq_one] at this
        exact hp.not_dvd_one this
      rw [← hmul] at hdn
      exact Nat.Coprime.dvd_of_dvd_mul_right hcopd2 hdn
    · rintro ⟨hd1, _⟩
      refine ⟨⟨dvd_trans hd1 (by rw [← hmul]; exact dvd_mul_right n₁ n₂), hn0⟩, ?_⟩
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      obtain ⟨q, hq, hpq⟩ := hp_prime.prime.exists_mem_finset_dvd
        (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd1)
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mp (hp_prime.dvd_of_dvd_pow hpq)
      rw [heq]; exact (Finset.mem_filter.mp hq).2
  rw [hfilt_eq]
  have hsum_eq : ∑ d ∈ n₁.divisors, (ArithmeticFunction.moebius (n / d) : ℝ) =
      (ArithmeticFunction.moebius n₂ : ℝ) *
        ∑ d ∈ n₁.divisors, (ArithmeticFunction.moebius d : ℝ) := by
    have h1 : ∑ d ∈ n₁.divisors, (ArithmeticFunction.moebius (n / d) : ℝ) =
        ∑ d ∈ n₁.divisors,
          (ArithmeticFunction.moebius n₂ : ℝ) * (ArithmeticFunction.moebius (n₁ / d) : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro d hd
      have hd1 : d ∣ n₁ := Nat.dvd_of_mem_divisors hd
      have hdiv : n / d = (n₁ / d) * n₂ := by rw [← hmul, Nat.div_mul_right_comm hd1 n₂]
      have hcop_q : (n₁ / d).Coprime n₂ :=
        Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hd1) hcop12
      rw [hdiv, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_q]
      push_cast; ring
    rw [h1, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun d _ => n₁ / d) ?_ ?_ ?_ ?_
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn10⟩
    · intro d₁ hd₁ d₂ hd₂ h
      have h1' : d₁ * (n₁ / d₁) = n₁ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
      have h2' : d₂ * (n₁ / d₂) = n₁ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
      have hpos : 0 < n₁ / d₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn10)
        (Nat.dvd_of_mem_divisors hd₁)) (Nat.pos_of_mem_divisors hd₁)
      rw [h] at h1'
      exact Nat.eq_of_mul_eq_mul_right (by rw [← h]; exact hpos) (h1'.trans h2'.symm)
    · intro d hd
      exact ⟨n₁ / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn10⟩,
        Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn10⟩
    · intro _ _; rfl
  rw [hsum_eq, sum_moebius_divisors_eq_ite]
  by_cases hn1 : n₁ = 1
  · have hn_eq : n = n₂ := by rw [← hmul, hn1, one_mul]
    have hcop : n.Coprime P := by rw [hn_eq]; exact hcop2P
    rw [ite_eq_left hn1, ite_eq_left hcop, hn_eq, mul_one]
  · have hnotcop : ¬ n.Coprime P := by
      obtain ⟨p, hp, hpd1⟩ := Nat.exists_prime_and_dvd hn1
      obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hpd1
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mp (hp.dvd_of_dvd_pow hpq)
      have hpP : p ∣ P := Nat.dvd_of_mem_primeFactors (heq ▸ (Finset.mem_filter.mp hq).2)
      have hpn : p ∣ n := dvd_trans hpd1 (by rw [← hmul]; exact dvd_mul_right n₁ n₂)
      intro hcop
      have : p ∣ n.gcd P := Nat.dvd_gcd hpn hpP
      rw [hcop.gcd_eq_one] at this
      exact hp.not_dvd_one this
    rw [ite_eq_right hn1, ite_eq_right hnotcop, mul_zero]

lemma sum_moebius_coprime_eq (X P : ℕ) (hP : 1 ≤ P) :
    (∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.Coprime P),
      (ArithmeticFunction.moebius n : ℝ)) =
      ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.primeFactors ⊆ P.primeFactors),
        ∑ m ∈ Finset.Icc 1 (X / d), (ArithmeticFunction.moebius m : ℝ) := by
  rw [Finset.sum_filter]
  have h2 : ∑ n ∈ Finset.Icc 1 X,
        (if n.Coprime P then (ArithmeticFunction.moebius n : ℝ) else 0) =
      ∑ n ∈ Finset.Icc 1 X,
        ∑ d ∈ n.divisors.filter (fun d => d.primeFactors ⊆ P.primeFactors),
          (ArithmeticFunction.moebius (n / d) : ℝ) :=
    Finset.sum_congr rfl (fun n hn => (moebius_coprime_indicator n P (Finset.mem_Icc.mp hn).1 hP).symm)
  rw [h2, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨n, d⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hx ⊢
    rcases hx with ⟨⟨hn1, hnX⟩, ⟨⟨hdn, _⟩, hdsub⟩⟩
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
    exact ⟨⟨⟨hd1, le_trans (Nat.le_of_dvd (by omega) hdn) hnX⟩, hdsub⟩,
      Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd1, Nat.div_le_div_right hnX⟩
  · intro ⟨n₁, d₁⟩ hx₁ ⟨n₂, d₂⟩ hx₂ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hd, hq⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hx₁ hx₂
    have h1' : d₁ * (n₁ / d₁) = n₁ := Nat.mul_div_cancel' hx₁.2.1.1
    have h2' : d₂ * (n₂ / d₂) = n₂ := Nat.mul_div_cancel' hx₂.2.1.1
    have hn : n₁ = n₂ := by rw [← h1', hq, hd, h2']
    subst hn; subst hd; rfl
  · intro ⟨d, m⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hy
    rcases hy with ⟨⟨⟨hd1, hdX⟩, hdsub⟩, hm1, hmX⟩
    have hdmX : d * m ≤ X := le_trans (Nat.mul_le_mul_left d hmX) (Nat.mul_div_le X d)
    have hdm1 : 1 ≤ d * m := Nat.mul_pos hd1 hm1
    refine ⟨⟨d * m, d⟩, ?_, Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left m hd1))⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hdm1, hdmX⟩, ⟨⟨dvd_mul_right d m, by omega⟩, hdsub⟩⟩
  · intro _ _; rfl

lemma sum_smooth_rpow_le_euler_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (X : ℕ) (α : ℝ) (hα : 0 < α) :
    (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.primeFactors ⊆ S), (d : ℝ) ^ (-α)) ≤
      ∏ p ∈ S, (1 - (p : ℝ) ^ (-α))⁻¹ := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : (Finset.Icc 1 X).filter (fun d => d.primeFactors ⊆ ∅) ⊆ {1} := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.subset_empty,
        Finset.mem_singleton] at hd ⊢
      by_contra h1
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
      have hmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
      rw [hd.2] at hmem
      exact Finset.notMem_empty p hmem
    calc (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.primeFactors ⊆ ∅), (d : ℝ) ^ (-α))
        ≤ ∑ d ∈ ({1} : Finset ℕ), (d : ℝ) ^ (-α) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps]
    set A := (Finset.Icc 1 X).filter (fun d => d.primeFactors ⊆ insert p s)
    set B := (Finset.Icc 1 X).filter (fun d => d.primeFactors ⊆ s)
    have hinj : ∀ d ∈ A,
        (d.factorization p, d / p ^ d.factorization p) ∈ Finset.range (X + 1) ×ˢ B := by
      intro d hd
      simp only [A, B, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product,
        Finset.mem_range] at hd ⊢
      rcases hd with ⟨⟨hd1, hdX⟩, hdsub⟩
      set e := d.factorization p
      have hpe_dvd : p ^ e ∣ d := Nat.ordProj_dvd d p
      have hpe_le : p ^ e ≤ d := Nat.le_of_dvd hd1 hpe_dvd
      have heX : e < X + 1 := by
        have h1 : e < 2 ^ e := Nat.lt_two_pow_self
        have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
        omega
      refine ⟨heX, ⟨Nat.div_pos hpe_le (pow_pos hp.pos e), le_trans (Nat.div_le_self d _) hdX⟩, ?_⟩
      intro q hq
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd_q : q ∣ d / p ^ e := Nat.dvd_of_mem_primeFactors hq
      have hq_in : q ∈ insert p s :=
        hdsub (Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_trans hq_dvd_q (Nat.div_dvd_of_dvd hpe_dvd), by omega⟩)
      rcases Finset.mem_insert.mp hq_in with rfl | hqs
      · exfalso
        have hcop := Nat.coprime_ordCompl hp (by omega : d ≠ 0)
        have : q ∣ q.gcd (d / q ^ d.factorization q) := Nat.dvd_gcd dvd_rfl hq_dvd_q
        rw [hcop.gcd_eq_one] at this
        exact hq_prime.not_dvd_one this
      · exact hqs
    have hsum_le : ∑ d ∈ A, (d : ℝ) ^ (-α) ≤
        ∑ pair ∈ Finset.range (X + 1) ×ˢ B,
          (((p : ℝ) ^ (-α)) ^ pair.1) * ((pair.2 : ℝ) ^ (-α)) := by
      let φ : ℕ → ℕ × ℕ := fun d => (d.factorization p, d / p ^ d.factorization p)
      have hφ_inj : Set.InjOn φ A := by
        intro d₁ _ d₂ _ heq
        simp only [φ, Prod.mk.injEq] at heq
        have h1 : p ^ d₁.factorization p * (d₁ / p ^ d₁.factorization p) = d₁ :=
          Nat.mul_div_cancel' (Nat.ordProj_dvd d₁ p)
        have h2 : p ^ d₂.factorization p * (d₂ / p ^ d₂.factorization p) = d₂ :=
          Nat.mul_div_cancel' (Nat.ordProj_dvd d₂ p)
        rw [← h1, heq.2, heq.1, h2]
      have hφ_sub : A.image φ ⊆ Finset.range (X + 1) ×ˢ B := by
        intro y hy
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
        exact hinj d hd
      have hsum_eq : ∑ d ∈ A, (d : ℝ) ^ (-α) =
          ∑ pair ∈ A.image φ, (((p : ℝ) ^ (-α)) ^ pair.1) * ((pair.2 : ℝ) ^ (-α)) := by
        rw [Finset.sum_image (fun d₁ hd₁ d₂ hd₂ h => hφ_inj hd₁ hd₂ h)]
        refine Finset.sum_congr rfl ?_
        intro d _
        have hd_eq : (d : ℝ) = ((p ^ d.factorization p : ℕ) : ℝ) *
            ((d / p ^ d.factorization p : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.ordProj_dvd d p)).symm
        rw [hd_eq, Real.mul_rpow (by positivity) (by positivity)]
        have hp_pow : (((p ^ d.factorization p : ℕ) : ℝ) ^ (-α)) =
            ((p : ℝ) ^ (-α)) ^ d.factorization p := by
          rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
        rw [hp_pow]
      rw [hsum_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hφ_sub (fun _ _ _ => by positivity)
    rw [Finset.sum_product] at hsum_le
    simp only at hsum_le
    rw [← Finset.sum_mul_sum] at hsum_le
    have hr_lt1 : (p : ℝ) ^ (-α) < 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast hp.one_lt) hα)
    have hgeom : ∑ e ∈ Finset.range (X + 1), ((p : ℝ) ^ (-α)) ^ e ≤ (1 - (p : ℝ) ^ (-α))⁻¹ := by
      rw [geom_sum_eq (ne_of_lt hr_lt1)]
      have h1 : (1 - ((p : ℝ) ^ (-α)) ^ (X + 1)) / (1 - (p : ℝ) ^ (-α)) =
          (((p : ℝ) ^ (-α)) ^ (X + 1) - 1) / ((p : ℝ) ^ (-α) - 1) := by
        rw [div_eq_div_iff (sub_ne_zero.mpr (ne_of_gt hr_lt1))
            (sub_ne_zero.mpr (ne_of_lt hr_lt1))]; ring
      rw [← h1, div_eq_mul_inv]
      have hnum : 1 - ((p : ℝ) ^ (-α)) ^ (X + 1) ≤ 1 := by
        have : 0 ≤ ((p : ℝ) ^ (-α)) ^ (X + 1) := by positivity
        linarith
      calc (1 - ((p : ℝ) ^ (-α)) ^ (X + 1)) * (1 - (p : ℝ) ^ (-α))⁻¹
          ≤ 1 * (1 - (p : ℝ) ^ (-α))⁻¹ :=
            mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr (by linarith))
        _ = (1 - (p : ℝ) ^ (-α))⁻¹ := one_mul _
    calc ∑ d ∈ A, (d : ℝ) ^ (-α)
        ≤ (∑ e ∈ Finset.range (X + 1), ((p : ℝ) ^ (-α)) ^ e) *
            (∑ d ∈ B, (d : ℝ) ^ (-α)) := hsum_le
      _ ≤ (1 - (p : ℝ) ^ (-α))⁻¹ * ∏ q ∈ s, (1 - (q : ℝ) ^ (-α))⁻¹ :=
          mul_le_mul hgeom (ih hs) (Finset.sum_nonneg (fun _ _ => by positivity))
            (inv_nonneg.mpr (by linarith))

lemma abs_sum_moebius_coprime_le {K_M : ℝ} (hKM : 0 < K_M)
    (hM : ∀ X : ℕ, |∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      K_M * (X : ℝ) ^ (53/100 : ℝ))
    (X P : ℕ) (hP : 1 ≤ P) :
    |∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.Coprime P), (ArithmeticFunction.moebius n : ℝ)| ≤
      K_M * (∏ p ∈ P.primeFactors, (1 - (p : ℝ) ^ (-(53/100 : ℝ)))⁻¹) *
        (X : ℝ) ^ (53/100 : ℝ) := by
  rw [sum_moebius_coprime_eq X P hP]
  calc |∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.primeFactors ⊆ P.primeFactors),
          ∑ m ∈ Finset.Icc 1 (X / d), (ArithmeticFunction.moebius m : ℝ)|
      ≤ ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.primeFactors ⊆ P.primeFactors),
          |∑ m ∈ Finset.Icc 1 (X / d), (ArithmeticFunction.moebius m : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.primeFactors ⊆ P.primeFactors),
          K_M * ((X / d : ℕ) : ℝ) ^ (53/100 : ℝ) :=
        Finset.sum_le_sum (fun d _ => hM (X / d))
    _ ≤ ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.primeFactors ⊆ P.primeFactors),
          K_M * ((X : ℝ) ^ (53/100 : ℝ) * (d : ℝ) ^ (-(53/100 : ℝ))) := by
        refine Finset.sum_le_sum ?_
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hdiv_le : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ))]
          exact_mod_cast Nat.div_mul_le_self X d
        have hrpow : ((X / d : ℕ) : ℝ) ^ (53/100 : ℝ) ≤
            (X : ℝ) ^ (53/100 : ℝ) * (d : ℝ) ^ (-(53/100 : ℝ)) := by
          calc ((X / d : ℕ) : ℝ) ^ (53/100 : ℝ)
              ≤ ((X : ℝ) / (d : ℝ)) ^ (53/100 : ℝ) :=
                Real.rpow_le_rpow (by positivity) hdiv_le (by norm_num)
            _ = (X : ℝ) ^ (53/100 : ℝ) / (d : ℝ) ^ (53/100 : ℝ) :=
                Real.div_rpow (by positivity) (by positivity) _
            _ = (X : ℝ) ^ (53/100 : ℝ) * (d : ℝ) ^ (-(53/100 : ℝ)) := by
                rw [Real.rpow_neg (by positivity), div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hrpow (le_of_lt hKM)
    _ = K_M * (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.primeFactors ⊆ P.primeFactors),
          (d : ℝ) ^ (-(53/100 : ℝ))) * (X : ℝ) ^ (53/100 : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ K_M * (∏ p ∈ P.primeFactors, (1 - (p : ℝ) ^ (-(53/100 : ℝ)))⁻¹) *
          (X : ℝ) ^ (53/100 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (sum_smooth_rpow_le_euler_prod P.primeFactors
              (fun p hp => Nat.prime_of_mem_primeFactors hp) X (53/100 : ℝ) (by norm_num))
            (le_of_lt hKM)) (by positivity)

lemma rpow_diff_ge_step {n : ℕ} (hn : 1 ≤ n) :
    (47/100 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(147/100 : ℝ)) ≤
      (n : ℝ) ^ (-(47/100 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ)) := by
  have ha : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hab : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
  have hcont : ContinuousOn (fun t : ℝ => t ^ (-(47/100 : ℝ)))
      (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
    ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le ha ht.1)))
  have hdiff : DifferentiableOn ℝ (fun t : ℝ => t ^ (-(47/100 : ℝ)))
      (Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ)) := fun t ht =>
    (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_trans ha ht.1)))).differentiableAt.differentiableWithinAt
  obtain ⟨c, ⟨hnc, hcn1⟩, hc⟩ := exists_deriv_eq_slope (fun t : ℝ => t ^ (-(47/100 : ℝ)))
    hab hcont hdiff
  have hcpos : (0 : ℝ) < c := lt_trans ha hnc
  have hderiv : deriv (fun t : ℝ => t ^ (-(47/100 : ℝ))) c =
      (-(47/100 : ℝ)) * c ^ (-(147/100 : ℝ)) := by
    rw [(Real.hasDerivAt_rpow_const (x := c) (p := -(47/100 : ℝ)) (Or.inl (ne_of_gt hcpos))).deriv]
    norm_num
  rw [hderiv] at hc
  have hden : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
  rw [hden, div_one] at hc
  have hcle : ((n + 1 : ℕ) : ℝ) ^ (-(147/100 : ℝ)) ≤ c ^ (-(147/100 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (by positivity)
      (Real.rpow_le_rpow (le_of_lt hcpos) (le_of_lt hcn1) (by norm_num))
  linarith

lemma abel_sum_Ioc_le (f : ℕ → ℝ) (M₀ : ℝ) (hM₀ : 0 ≤ M₀)
    (hS : ∀ k : ℕ, |∑ n ∈ Finset.Icc 1 k, f n| ≤ M₀ * (k : ℝ) ^ (53/100 : ℝ))
    (A B : ℕ) (hA : 1 ≤ A) :
    |∑ n ∈ Finset.Ioc A B, f n / (n : ℝ)| ≤ 7 * M₀ * (A : ℝ) ^ (-(47/100 : ℝ)) := by
  by_cases hAB : B ≤ A
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, abs_zero]; positivity
  have hAB' : A < B := by omega
  set S : ℕ → ℝ := fun k => ∑ n ∈ Finset.Icc 1 k, f n
  have hdiff : ∀ n ∈ Finset.Ioc A B, f n = S n - S (n - 1) := by
    intro n hn
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    simp only [S]
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
  have hidentity : ∑ n ∈ Finset.Ioc A B, f n / (n : ℝ) =
      S B / (B : ℝ) - S A / ((A + 1 : ℕ) : ℝ) +
        ∑ n ∈ Finset.Ioc A (B - 1), S n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
    have hrew : ∑ n ∈ Finset.Ioc A B, f n / (n : ℝ) =
        ∑ n ∈ Finset.Ioc A B, S n / (n : ℝ) -
          ∑ n ∈ Finset.Ioc A B, S (n - 1) / (n : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun n hn => by rw [hdiff n hn, sub_div])
    rw [hrew]
    have hsum1 : ∑ n ∈ Finset.Ioc A B, S n / (n : ℝ) =
        S B / (B : ℝ) + ∑ n ∈ Finset.Ioc A (B - 1), S n / (n : ℝ) := by
      have hsp : Finset.Ioc A B = insert B (Finset.Ioc A (B - 1)) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega)]
    have hsum2 : ∑ n ∈ Finset.Ioc A B, S (n - 1) / (n : ℝ) =
        S A / ((A + 1 : ℕ) : ℝ) +
          ∑ n ∈ Finset.Ioc A (B - 1), S n / ((n + 1 : ℕ) : ℝ) := by
      have hshift : ∑ n ∈ Finset.Ioc A B, S (n - 1) / (n : ℝ) =
          ∑ m ∈ Finset.Ico A B, S m / ((m + 1 : ℕ) : ℝ) := by
        refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Ioc, Finset.mem_Ico] at hn ⊢; omega
        · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Ioc] at hn₁ hn₂; omega
        · intro m hm
          exact ⟨m + 1, by simp only [Finset.mem_Ico, Finset.mem_Ioc] at hm ⊢; omega, by omega⟩
        · intro n hn
          have : n - 1 + 1 = n := by have := (Finset.mem_Ioc.mp hn).1; omega
          rw [this]
      rw [hshift]
      have hsp : Finset.Ico A B = insert A (Finset.Ioc A (B - 1)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega)]
    rw [hsum1, hsum2]
    have hcomb : (∑ n ∈ Finset.Ioc A (B - 1), S n / (n : ℝ)) -
        (∑ n ∈ Finset.Ioc A (B - 1), S n / ((n + 1 : ℕ) : ℝ)) =
        ∑ n ∈ Finset.Ioc A (B - 1), S n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    linarith
  rw [hidentity]
  have hB1 : 1 ≤ B := by omega
  have hterm1 : |S B / (B : ℝ)| ≤ M₀ * (A : ℝ) ^ (-(47/100 : ℝ)) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (B : ℝ))]
    calc |S B| / (B : ℝ) ≤ (M₀ * (B : ℝ) ^ (53/100 : ℝ)) / (B : ℝ) :=
          div_le_div_of_nonneg_right (hS B) (by positivity)
      _ = M₀ * (B : ℝ) ^ (-(47/100 : ℝ)) := by
          rw [mul_div_assoc]; congr 1
          conv_lhs => rhs; rw [← Real.rpow_one (B : ℝ)]
          rw [← Real.rpow_sub (by positivity)]; norm_num
      _ ≤ M₀ * (A : ℝ) ^ (-(47/100 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hM₀
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity)
            (Real.rpow_le_rpow (by positivity) (by exact_mod_cast le_of_lt hAB') (by norm_num))
  have hterm2 : |S A / ((A + 1 : ℕ) : ℝ)| ≤ M₀ * (A : ℝ) ^ (-(47/100 : ℝ)) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((A + 1 : ℕ) : ℝ))]
    calc |S A| / ((A + 1 : ℕ) : ℝ)
        ≤ (M₀ * (A : ℝ) ^ (53/100 : ℝ)) / (A : ℝ) :=
          le_trans (div_le_div_of_nonneg_right (hS A) (by positivity))
            (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (by exact_mod_cast Nat.le_succ A))
      _ = M₀ * (A : ℝ) ^ (-(47/100 : ℝ)) := by
          rw [mul_div_assoc]; congr 1
          conv_lhs => rhs; rw [← Real.rpow_one (A : ℝ)]
          rw [← Real.rpow_sub (by positivity)]; norm_num
  have hterm3 : |∑ n ∈ Finset.Ioc A (B - 1),
        S n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))| ≤
      5 * M₀ * (A : ℝ) ^ (-(47/100 : ℝ)) := by
    calc |∑ n ∈ Finset.Ioc A (B - 1), S n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))|
        ≤ ∑ n ∈ Finset.Ioc A (B - 1),
            |S n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ioc A (B - 1),
            5 * M₀ * ((n : ℝ) ^ (-(47/100 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ))) := by
          refine Finset.sum_le_sum ?_
          intro n hn
          have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
          have hsub_pos : (0 : ℝ) ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
            have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ))
              (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
            linarith
          rw [abs_mul, abs_of_nonneg hsub_pos]
          have hsub_eq : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
              1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
            have hnp : (n : ℝ) ≠ 0 := by positivity
            have hnp1 : (n : ℝ) + 1 ≠ 0 := by positivity
            push_cast; field_simp [hnp, hnp1]; ring
          rw [hsub_eq]
          have h1 : |S n| * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) ≤
              M₀ * ((n : ℝ) ^ (-(47/100 : ℝ)) / ((n + 1 : ℕ) : ℝ)) := by
            calc |S n| * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)))
                ≤ (M₀ * (n : ℝ) ^ (53/100 : ℝ)) * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_right (hS n) (by positivity)
              _ = M₀ * (((n : ℝ) ^ (53/100 : ℝ) / (n : ℝ)) / ((n + 1 : ℕ) : ℝ)) := by ring
              _ = M₀ * ((n : ℝ) ^ (-(47/100 : ℝ)) / ((n + 1 : ℕ) : ℝ)) := by
                  congr 2; conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
                  rw [← Real.rpow_sub (by positivity)]; norm_num
          have h2 : (n : ℝ) ^ (-(47/100 : ℝ)) / ((n + 1 : ℕ) : ℝ) ≤
              2 * ((n + 1 : ℕ) : ℝ) ^ (-(147/100 : ℝ)) := by
            have hn2 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
            have hrp : (n : ℝ) ^ (-(47/100 : ℝ)) ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ)) := by
              have hstep1 : ((n + 1 : ℕ) : ℝ) ^ (47/100 : ℝ) ≤
                  (2 : ℝ) ^ (47/100 : ℝ) * (n : ℝ) ^ (47/100 : ℝ) := by
                rw [← Real.mul_rpow (by norm_num) (by positivity)]
                exact Real.rpow_le_rpow (by positivity) hn2 (by norm_num)
              have h2pow : (2 : ℝ) ^ (47/100 : ℝ) ≤ 2 := by
                calc (2 : ℝ) ^ (47/100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := Real.rpow_one 2
              have hstep2 : ((n + 1 : ℕ) : ℝ) ^ (47/100 : ℝ) ≤ 2 * (n : ℝ) ^ (47/100 : ℝ) :=
                le_trans hstep1 (mul_le_mul_of_nonneg_right h2pow (by positivity))
              rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
              have hp1 : (0 : ℝ) < (n : ℝ) ^ (47/100 : ℝ) := by positivity
              have hp2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (47/100 : ℝ) := by positivity
              rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hp1 hp2]; linarith
            calc (n : ℝ) ^ (-(47/100 : ℝ)) / ((n + 1 : ℕ) : ℝ)
                ≤ (2 * ((n + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ))) / ((n + 1 : ℕ) : ℝ) :=
                  div_le_div_of_nonneg_right hrp (by positivity)
              _ = 2 * (((n + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ)) / ((n + 1 : ℕ) : ℝ)) := by ring
              _ = 2 * ((n + 1 : ℕ) : ℝ) ^ (-(147/100 : ℝ)) := by
                  congr 1; conv_lhs => rhs; rw [← Real.rpow_one ((n + 1 : ℕ) : ℝ)]
                  rw [← Real.rpow_sub (by positivity)]; norm_num
          have h3 := rpow_diff_ge_step hn1
          have h4 : 2 * ((n + 1 : ℕ) : ℝ) ^ (-(147/100 : ℝ)) ≤
              5 * ((n : ℝ) ^ (-(47/100 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ))) := by
            have : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (-(147/100 : ℝ)) := by positivity
            linarith
          calc |S n| * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)))
              ≤ M₀ * ((n : ℝ) ^ (-(47/100 : ℝ)) / ((n + 1 : ℕ) : ℝ)) := h1
            _ ≤ M₀ * (2 * ((n + 1 : ℕ) : ℝ) ^ (-(147/100 : ℝ))) := mul_le_mul_of_nonneg_left h2 hM₀
            _ ≤ M₀ * (5 * ((n : ℝ) ^ (-(47/100 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ)))) :=
                mul_le_mul_of_nonneg_left h4 hM₀
            _ = 5 * M₀ * ((n : ℝ) ^ (-(47/100 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ))) := by ring
      _ = 5 * M₀ * ∑ n ∈ Finset.Ioc A (B - 1),
            ((n : ℝ) ^ (-(47/100 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ))) := by rw [← Finset.mul_sum]
      _ ≤ 5 * M₀ * (A : ℝ) ^ (-(47/100 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          by_cases hB1' : B - 1 ≤ A
          · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
          have htel : ∑ n ∈ Finset.Ioc A (B - 1),
                ((n : ℝ) ^ (-(47/100 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ))) =
              ((A + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ)) - (B : ℝ) ^ (-(47/100 : ℝ)) := by
            have hIoc_eq : Finset.Ioc A (B - 1) = Finset.Ico (A + 1) B := by
              ext k; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
            rw [hIoc_eq]
            have hsub := Finset.sum_Ico_sub (f := fun k : ℕ => (k : ℝ) ^ (-(47/100 : ℝ))) (by omega : A + 1 ≤ B)
            have hneg : ∑ k ∈ Finset.Ico (A + 1) B,
                  ((k : ℝ) ^ (-(47/100 : ℝ)) - ((k + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ))) =
                -(∑ k ∈ Finset.Ico (A + 1) B,
                  (((k + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ)) - (k : ℝ) ^ (-(47/100 : ℝ)))) := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl (fun _ _ => by ring)
            rw [hneg, hsub]; ring
          rw [htel]
          have hA1 : ((A + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ)) ≤ (A : ℝ) ^ (-(47/100 : ℝ)) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
            exact inv_anti₀ (by positivity)
              (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ A) (by norm_num))
          have hBpos : 0 ≤ (B : ℝ) ^ (-(47/100 : ℝ)) := by positivity
          linarith
  have htri1 := abs_add_le (S B / (B : ℝ) - S A / ((A + 1 : ℕ) : ℝ))
    (∑ n ∈ Finset.Ioc A (B - 1), S n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)))
  have htri2 := abs_sub (S B / (B : ℝ)) (S A / ((A + 1 : ℕ) : ℝ))
  linarith

/-! ### Part 3: Prime-power split, CRT uniqueness, and divisor-based discrepancy bound -/

def splitM2 (m l : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => m.factorization p ≤ l.factorization p),
    p ^ m.factorization p

def splitM1 (m l : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => ¬ m.factorization p ≤ l.factorization p),
    p ^ m.factorization p

lemma splitM1_eq_prod_not_dvd {m l : ℕ} (hl : l ≠ 0) :
    splitM1 m l =
      ∏ p ∈ m.primeFactors.filter (fun p => ¬ p ^ m.factorization p ∣ l),
        p ^ m.factorization p := by
  unfold splitM1
  congr 1
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hp, hnot⟩
    refine ⟨hp, fun hdvd => hnot ?_⟩
    exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hl).mp hdvd
  · rintro ⟨hp, hnot⟩
    refine ⟨hp, fun hle => hnot ?_⟩
    exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hl).mpr hle

lemma splitM1_mul_splitM2 {m : ℕ} (hm : m ≠ 0) (l : ℕ) :
    splitM1 m l * splitM2 m l = m := by
  unfold splitM1 splitM2
  rw [mul_comm]
  have h := Finset.prod_filter_mul_prod_filter_not m.primeFactors
    (fun p => m.factorization p ≤ l.factorization p) (fun p => p ^ m.factorization p)
  have hself : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hm
  rw [hself] at h; exact h

lemma splitM1_coprime_splitM2 (m l : ℕ) :
    (splitM1 m l).Coprime (splitM2 m l) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨q1, hq1, hpq1⟩ := hp.prime.exists_mem_finset_dvd (dvd_trans hpdvd (Nat.gcd_dvd_left _ _))
  obtain ⟨q2, hq2, hpq2⟩ := hp.prime.exists_mem_finset_dvd (dvd_trans hpdvd (Nat.gcd_dvd_right _ _))
  have h1 : p = q1 := (Nat.prime_dvd_prime_iff_eq hp
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq1).1)).mp (hp.dvd_of_dvd_pow hpq1)
  have h2 : p = q2 := (Nat.prime_dvd_prime_iff_eq hp
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq2).1)).mp (hp.dvd_of_dvd_pow hpq2)
  exact (h1 ▸ (Finset.mem_filter.mp hq1).2) (h2 ▸ (Finset.mem_filter.mp hq2).2)

lemma factorization_prod_prime_pow (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (e : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ S, p ^ e p).factorization q = if q ∈ S then e q else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ r ∈ s, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hprod_ne : (∏ r ∈ s, r ^ e r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun r hr => pow_ne_zero _ (hs r hr).ne_zero)
    rw [Finset.prod_insert hps,
        Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hprod_ne,
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
        hp.factorization, Finsupp.single_apply, ih hs]
    by_cases hqp : q = p
    · subst hqp; simp [hps]
    · have hne : p ≠ q := Ne.symm hqp; simp [hne, hqp]

lemma splitM2_dvd {m l : ℕ} (hm : m ≠ 0) (hl : l ≠ 0) :
    splitM2 m l ∣ l := by
  have hm2_ne : splitM2 m l ≠ 0 := fun h0 => hm (by rw [← splitM1_mul_splitM2 hm l, h0, mul_zero])
  rw [← Nat.factorization_le_iff_dvd hm2_ne hl]
  intro q
  unfold splitM2
  rw [factorization_prod_prime_pow _ (fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)]
  split_ifs with hq
  · exact (Finset.mem_filter.mp hq).2
  · exact Nat.zero_le _

lemma dvd_lcm_iff_splitM1_dvd {m k l : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0) :
    m ∣ k.lcm l ↔ splitM1 m l ∣ k := by
  have hm1_ne : splitM1 m l ≠ 0 := fun h0 => hm (by rw [← splitM1_mul_splitM2 hm l, h0, zero_mul])
  have hlcm_ne : k.lcm l ≠ 0 := Nat.lcm_ne_zero hk hl
  rw [← Nat.factorization_le_iff_dvd hm hlcm_ne, ← Nat.factorization_le_iff_dvd hm1_ne hk]
  constructor
  · intro h p
    unfold splitM1
    rw [factorization_prod_prime_pow _ (fun r hr =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)]
    split_ifs with hp
    · have hp_not : ¬ m.factorization p ≤ l.factorization p := (Finset.mem_filter.mp hp).2
      have hmax : m.factorization p ≤ (k.lcm l).factorization p := h p
      rw [Nat.factorization_lcm hk hl, Finsupp.sup_apply] at hmax
      exact le_of_not_gt (fun hlt => not_le_of_gt (max_lt hlt (lt_of_not_ge hp_not)) hmax)
    · exact Nat.zero_le _
  · intro h p
    rw [Nat.factorization_lcm hk hl, Finsupp.sup_apply]
    by_cases hle : m.factorization p ≤ l.factorization p
    · exact le_max_of_le_right hle
    · have hp_in : p ∈ m.primeFactors.filter (fun r => ¬ m.factorization r ≤ l.factorization r) := by
        refine Finset.mem_filter.mpr ⟨?_, hle⟩
        have hsupp : p ∈ m.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
        simpa [Nat.support_factorization] using hsupp
      have h1 := h p
      unfold splitM1 at h1
      rw [factorization_prod_prime_pow _ (fun r hr =>
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)] at h1
      simp only [hp_in, ↓reduceIte] at h1
      exact le_max_of_le_left h1

lemma linear_congr_exists (c N k : ℕ) (hk : 1 ≤ k) (hcop : k.Coprime c) :
    ∃ b : ℕ, (c * b) % k = N % k := by
  let inv := Nat.gcdA c k
  set b : ℕ := ((inv * (N : ℤ)) % (k : ℤ)).toNat
  refine ⟨b, ?_⟩
  have hbez : (c : ℤ) * inv + (k : ℤ) * Nat.gcdB c k = 1 := by
    have h := Nat.gcd_eq_gcd_ab c k
    rw [hcop.symm.gcd_eq_one] at h; exact_mod_cast h.symm
  have hkpos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hb_cast : (b : ℤ) = (inv * (N : ℤ)) % (k : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hkpos))
  have hmodZ : ((c * b : ℕ) : ℤ) % (k : ℤ) = (N : ℤ) % (k : ℤ) := by
    push_cast
    rw [hb_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have hmul : (c : ℤ) * (inv * (N : ℤ)) = (N : ℤ) - (k : ℤ) * (Nat.gcdB c k * (N : ℤ)) := by
      have : (c : ℤ) * inv = 1 - (k : ℤ) * Nat.gcdB c k := by linarith
      calc (c : ℤ) * (inv * (N : ℤ)) = ((c : ℤ) * inv) * (N : ℤ) := by ring
        _ = (1 - (k : ℤ) * Nat.gcdB c k) * (N : ℤ) := by rw [this]
        _ = (N : ℤ) - (k : ℤ) * (Nat.gcdB c k * (N : ℤ)) := by ring
    rw [hmul, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod]
  exact_mod_cast hmodZ

lemma crt_system_unique_and_exists (N a q t k l : ℕ)
    (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hcopk : k.Coprime (a * q)) (hcopl : l.Coprime (a * t))
    (hdvd : k.gcd l ∣ max q t - min q t) :
    ∃! b : ℕ, b ∈ (Finset.range (k.lcm l)).filter (fun b : ℕ =>
      (a * q * b) % k = N % k ∧ (a * t * b) % l = N % l) := by
  obtain ⟨b₁, hb₁⟩ := linear_congr_exists (a * q) N k hk hcopk
  obtain ⟨b₂, hb₂⟩ := linear_congr_exists (a * t) N l hl hcopl
  set g := k.gcd l
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left l hk
  have hgk : g ∣ k := Nat.gcd_dvd_left k l
  have hgl : g ∣ l := Nat.gcd_dvd_right k l
  have hqt_mod : q ≡ t [MOD g] := by
    have hmax : min q t + (max q t - min q t) = max q t := Nat.add_sub_of_le min_le_max
    have h0 : max q t - min q t ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.mpr hdvd
    have h1 : max q t ≡ min q t [MOD g] := by
      rw [← hmax]; simpa using (Nat.ModEq.add_left (min q t) h0)
    rcases le_total q t with hle | hle
    · rw [max_eq_right hle, min_eq_left hle] at h1; exact h1.symm
    · rw [max_eq_left hle, min_eq_right hle] at h1; exact h1
  have hb12_mod : b₁ ≡ b₂ [MOD g] := by
    have h1 : a * q * b₁ ≡ N [MOD g] := Nat.ModEq.of_dvd hgk hb₁
    have h2 : a * t * b₂ ≡ N [MOD g] := Nat.ModEq.of_dvd hgl hb₂
    have h3 : a * q * b₂ ≡ a * t * b₂ [MOD g] := by
      simpa [mul_assoc] using (hqt_mod.mul_left a).mul_right b₂
    exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.coprime_dvd_left hgk hcopk)
      (h1.trans (h2.symm.trans h3.symm))
  set k' := k / g
  set l' := l / g
  have hk_eq : k = g * k' := (Nat.mul_div_cancel' hgk).symm
  have hl_eq : l = g * l' := (Nat.mul_div_cancel' hgl).symm
  have hcop' : k'.Coprime l' := Nat.coprime_div_gcd_div_gcd hg1
  have hs_pos : 0 < k.lcm l := Nat.lcm_pos hk hl
  have hbez : (k' : ℤ) * Nat.gcdA k' l' + (l' : ℤ) * Nat.gcdB k' l' = 1 := by
    have h := Nat.gcd_eq_gcd_ab k' l'
    rw [hcop'.gcd_eq_one] at h; exact_mod_cast h.symm
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp (show (b₁ : ℤ) ≡ (b₂ : ℤ) [ZMOD (g : ℤ)] by exact_mod_cast hb12_mod)
  set b_int : ℤ := (b₁ : ℤ) + (k : ℤ) * (Nat.gcdA k' l' * c)
  set b₀ : ℕ := (b_int % (k.lcm l : ℤ)).toNat
  have hb₀_cast : (b₀ : ℤ) = b_int % (k.lcm l : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  have hb₀_lt : b₀ < k.lcm l := by
    have hlt : b_int % (k.lcm l : ℤ) < (k.lcm l : ℤ) := Int.emod_lt_of_pos _ (by positivity)
    omega
  have hb₀_mod_k : b₀ ≡ b₁ [MOD k] := by
    rw [← Int.natCast_modEq_iff, hb₀_cast]
    have h1 : b_int % (k.lcm l : ℤ) ≡ b_int [ZMOD (k : ℤ)] :=
      Int.ModEq.of_dvd (by exact_mod_cast Nat.dvd_lcm_left k l) (Int.mod_modEq b_int (k.lcm l : ℤ))
    have h2 : b_int ≡ (b₁ : ℤ) [ZMOD (k : ℤ)] := by
      simp only [b_int, Int.ModEq, Int.add_emod, Int.mul_emod_right, add_zero, Int.emod_emod]
    exact h1.trans h2
  have hb₀_mod_l : b₀ ≡ b₂ [MOD l] := by
    rw [← Int.natCast_modEq_iff, hb₀_cast]
    have h1 : b_int % (k.lcm l : ℤ) ≡ b_int [ZMOD (l : ℤ)] :=
      Int.ModEq.of_dvd (by exact_mod_cast Nat.dvd_lcm_right k l) (Int.mod_modEq b_int (k.lcm l : ℤ))
    have h2 : b_int = (b₂ : ℤ) - (l : ℤ) * (Nat.gcdB k' l' * c) := by
      have hkZ : (k : ℤ) = (g : ℤ) * (k' : ℤ) := by exact_mod_cast hk_eq
      have hlZ : (l : ℤ) = (g : ℤ) * (l' : ℤ) := by exact_mod_cast hl_eq
      have hku : (k' : ℤ) * Nat.gcdA k' l' = 1 - (l' : ℤ) * Nat.gcdB k' l' := by linarith
      calc b_int = (b₁ : ℤ) + (g : ℤ) * ((k' : ℤ) * Nat.gcdA k' l') * c := by
              simp only [b_int, hkZ]; ring
        _ = (b₁ : ℤ) + (g : ℤ) * (1 - (l' : ℤ) * Nat.gcdB k' l') * c := by rw [hku]
        _ = (b₁ : ℤ) + (g : ℤ) * c - ((g : ℤ) * (l' : ℤ)) * (Nat.gcdB k' l' * c) := by ring
        _ = (b₂ : ℤ) - (l : ℤ) * (Nat.gcdB k' l' * c) := by rw [← hc, ← hlZ]; ring
    have h3 : b_int ≡ (b₂ : ℤ) [ZMOD (l : ℤ)] := by
      rw [h2]; simp only [Int.ModEq, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod]
    exact h1.trans h3
  refine ⟨b₀, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hb₀_lt, (hb₀_mod_k.mul_left (a * q)).trans hb₁, (hb₀_mod_l.mul_left (a * t)).trans hb₂⟩
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    have hk_eq' : b ≡ b₀ [MOD k] :=
      Nat.ModEq.cancel_left_of_coprime hcopk (hb.2.1.trans ((hb₀_mod_k.mul_left (a * q)).trans hb₁).symm)
    have hl_eq' : b ≡ b₀ [MOD l] :=
      Nat.ModEq.cancel_left_of_coprime hcopl (hb.2.2.trans ((hb₀_mod_l.mul_left (a * t)).trans hb₂).symm)
    have hs_eq' : b ≡ b₀ [MOD k.lcm l] := by
      rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
      have hd1 : (k : ℤ) ∣ (b₀ : ℤ) - (b : ℤ) :=
        Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hk_eq')
      have hd2 : (l : ℤ) ∣ (b₀ : ℤ) - (b : ℤ) :=
        Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hl_eq')
      exact Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp hd1) (Int.natCast_dvd.mp hd2))
    have hs_mod : b % k.lcm l = b₀ % k.lcm l := hs_eq'
    exact (Nat.mod_eq_of_lt hb.1).symm.trans (hs_mod.trans (Nat.mod_eq_of_lt hb₀_lt))

noncomputable def canonResidue (N a q t m₁ m₂ : ℕ) : ℕ :=
  if h : ∃ b < m₁ * m₂, (a * q * b) % m₁ = N % m₁ ∧ (a * t * b) % m₂ = N % m₂
  then Classical.choose h else 0

lemma canonResidue_spec {N a q t m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hcop12 : m₁.Coprime m₂)
    (hcop1 : m₁.Coprime (a * q)) (hcop2 : m₂.Coprime (a * t)) :
    (a * q * canonResidue N a q t m₁ m₂) % m₁ = N % m₁ ∧
      (a * t * canonResidue N a q t m₁ m₂) % m₂ = N % m₂ := by
  have hdvd : m₁.gcd m₂ ∣ max q t - min q t := by rw [hcop12.gcd_eq_one]; exact one_dvd _
  obtain ⟨b, hb, _⟩ := crt_system_unique_and_exists N a q t m₁ m₂ hm₁ hm₂ hcop1 hcop2 hdvd
  simp only [Finset.mem_filter, Finset.mem_range, hcop12.lcm_eq_mul] at hb
  have hex : ∃ r < m₁ * m₂, (a * q * r) % m₁ = N % m₁ ∧ (a * t * r) % m₂ = N % m₂ :=
    ⟨b, hb.1, hb.2.1, hb.2.2⟩
  unfold canonResidue
  rw [dite_eq_left hex]
  exact (Classical.choose_spec hex).2

lemma mod_eq_canonResidue {N a q t k l m b : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hcopk : k.Coprime (a * q)) (hcopl : l.Coprime (a * t))
    (hm_dvd : m ∣ k.lcm l)
    (hb1 : (a * q * b) % k = N % k) (hb2 : (a * t * b) % l = N % l) :
    b % m = canonResidue N a q t (splitM1 m l) (splitM2 m l) := by
  set m₁ := splitM1 m l
  set m₂ := splitM2 m l
  have hmul : m₁ * m₂ = m := splitM1_mul_splitM2 (by omega) l
  have hm1_dvd : m₁ ∣ k := (dvd_lcm_iff_splitM1_dvd (by omega) (by omega) (by omega)).mp hm_dvd
  have hm2_dvd : m₂ ∣ l := splitM2_dvd (by omega) (by omega)
  have hcop12 : m₁.Coprime m₂ := splitM1_coprime_splitM2 m l
  have hcop_m1 : m₁.Coprime (a * q) := Nat.Coprime.coprime_dvd_left hm1_dvd hcopk
  have hcop_m2 : m₂.Coprime (a * t) := Nat.Coprime.coprime_dvd_left hm2_dvd hcopl
  have hb_m1 : (a * q * (b % m)) % m₁ = N % m₁ := by
    have hbm : b % m ≡ b [MOD m₁] :=
      Nat.ModEq.of_dvd (by rw [← hmul]; exact dvd_mul_right m₁ m₂) (Nat.mod_modEq b m)
    exact (hbm.mul_left (a * q)).trans (Nat.ModEq.of_dvd hm1_dvd hb1)
  have hb_m2 : (a * t * (b % m)) % m₂ = N % m₂ := by
    have hbm : b % m ≡ b [MOD m₂] :=
      Nat.ModEq.of_dvd (by rw [← hmul]; exact dvd_mul_left m₂ m₁) (Nat.mod_modEq b m)
    exact (hbm.mul_left (a * t)).trans (Nat.ModEq.of_dvd hm2_dvd hb2)
  have hex : ∃ r < m₁ * m₂, (a * q * r) % m₁ = N % m₁ ∧ (a * t * r) % m₂ = N % m₂ :=
    ⟨b % m, by rw [hmul]; exact Nat.mod_lt b hm, hb_m1, hb_m2⟩
  unfold canonResidue
  rw [dite_eq_left hex]
  set r := Classical.choose hex
  have hr := Classical.choose_spec hex
  have h1 : b % m ≡ r [MOD m₁] :=
    Nat.ModEq.cancel_left_of_coprime hcop_m1 (hb_m1.trans hr.2.1.symm)
  have h2 : b % m ≡ r [MOD m₂] :=
    Nat.ModEq.cancel_left_of_coprime hcop_m2 (hb_m2.trans hr.2.2.symm)
  have h3 : b % m ≡ r [MOD m₁ * m₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop12).mp ⟨h1, h2⟩
  have h3' : b % m ≡ r [MOD m] := hmul ▸ h3
  have h3'' : (b % m) % m = r % m := h3'
  exact (Nat.mod_eq_of_lt (Nat.mod_lt b hm)).symm.trans (h3''.trans (Nat.mod_eq_of_lt (hmul ▸ hr.1)))

noncomputable def discE (N a q t D m₁ m₂ : ℕ) (I : Finset ℕ) : ℝ :=
  let m := m₁ * m₂
  let b := canonResidue N a q t m₁ m₂
  ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
    (((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) -
      ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ)))

lemma abs_discE_le_sum_r_divisors (N a q t D m₁ m₂ : ℕ) (I : Finset ℕ)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hm2 : 2 ≤ m₁ * m₂)
    (hcop12 : m₁.Coprime m₂) (hcop1 : m₁.Coprime (a * q)) (hcop2 : m₂.Coprime (a * t))
    (hI_lt : ∀ r ∈ I, a * r * t < N) :
    |discE N a q t D m₁ m₂ I| ≤
      (m₁ : ℝ) * (m₁.divisors.card : ℝ) *
        ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ) := by
  unfold discE
  set m := m₁ * m₂
  set b := canonResidue N a q t m₁ m₂
  have hmain_zero : ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
      (((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ))) = 0 := by
    have h1 : ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
          (((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ))) =
        (((I.card : ℝ) * (D.totient : ℝ)) / (D : ℝ)) *
          ∑ d ∈ m.divisors, (ArithmeticFunction.moebius (m / d) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro d hd
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (Nat.pos_of_mem_divisors hd)
      by_cases hD0 : (D : ℝ) = 0
      · simp [hD0]
      · field_simp [hd0, hD0]
    rw [h1, sum_moebius_div_divisors_eq_zero hm2, mul_zero]
  have hcancel : ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
        (((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) -
          ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ))) =
      ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
        ((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) := by
    have hsub : ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
          (((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) -
            ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ))) =
        (∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
          ((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ)) -
        (∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
          (((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ)))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hsub, hmain_zero, sub_zero]
  rw [hcancel]
  have hswap_r : ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
        ((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) =
      ∑ r ∈ I, ∑ d ∈ m.divisors,
        if r.Coprime D ∧ r % d = b % d then (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) else 0 := by
    have h1 : ∀ d : ℕ, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
          ((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) =
        ∑ r ∈ I, if r.Coprime D ∧ r % d = b % d then (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) else 0 := by
      intro d
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    calc ∑ d ∈ m.divisors, _ = ∑ d ∈ m.divisors, ∑ r ∈ I,
            if r.Coprime D ∧ r % d = b % d then (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) else 0 :=
          Finset.sum_congr rfl (fun d _ => h1 d)
      _ = _ := Finset.sum_comm
  rw [hswap_r]
  have hspec := (canonResidue_spec (N := N) hm₁ hm₂ hcop12 hcop1 hcop2).2
  have hper_r : ∀ r ∈ I,
      |∑ d ∈ m.divisors,
        if r.Coprime D ∧ r % d = b % d then (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) else 0| ≤
      (m₁ : ℝ) * (m₁.divisors.card : ℝ) *
        ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ) := by
    intro r hr
    have hlt := hI_lt r hr
    have h1 : |∑ d ∈ m.divisors,
          if r.Coprime D ∧ r % d = b % d then (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) else 0| ≤
        ∑ d ∈ m.divisors.filter (fun d => r % d = b % d), (d : ℝ) := by
      calc |∑ d ∈ m.divisors, _|
          ≤ ∑ d ∈ m.divisors,
              |if r.Coprime D ∧ r % d = b % d then (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ m.divisors, if r % d = b % d then (d : ℝ) else 0 := by
            refine Finset.sum_le_sum ?_
            intro d _
            by_cases hc : r.Coprime D ∧ r % d = b % d
            · rw [ite_eq_left hc, ite_eq_left hc.2, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
              have hμ : |(ArithmeticFunction.moebius (m / d) : ℝ)| ≤ 1 := by
                exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m / d)
              calc (d : ℝ) * |(ArithmeticFunction.moebius (m / d) : ℝ)| ≤ (d : ℝ) * 1 :=
                    mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg d)
                _ = (d : ℝ) := mul_one _
            · rw [ite_eq_right hc, abs_zero]
              split_ifs <;> positivity
        _ = ∑ d ∈ m.divisors.filter (fun d => r % d = b % d), (d : ℝ) := (Finset.sum_filter _ _).symm
    let φ : ℕ → ℕ × ℕ := fun d => (d.gcd m₁, d.gcd m₂)
    have hφ_mul : ∀ d ∈ m.divisors, d.gcd m₁ * d.gcd m₂ = d := by
      intro d hd
      have hdm : d ∣ m₁ * m₂ := Nat.dvd_of_mem_divisors hd
      have hcop_g : (d.gcd m₁).Coprime (d.gcd m₂) :=
        Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right d m₁)
          (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right d m₂) hcop12)
      have hdvd1 : d.gcd m₁ * d.gcd m₂ ∣ d :=
        hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d m₁) (Nat.gcd_dvd_left d m₂)
      have hdvd2 : d ∣ d.gcd m₁ * d.gcd m₂ := by
        have hmul_eq : d.gcd (m₁ * m₂) = d.gcd m₁ * d.gcd m₂ := hcop12.gcd_mul d
        rw [← hmul_eq, Nat.gcd_eq_left hdm]
      exact Nat.dvd_antisymm hdvd1 hdvd2
    have hφ_inj : Set.InjOn φ (m.divisors.filter (fun d => r % d = b % d)) := by
      intro d₁ hd₁ d₂ hd₂ heq
      simp only [φ, Prod.mk.injEq] at heq
      have h1' := hφ_mul d₁ (Finset.mem_filter.mp hd₁).1
      have h2' := hφ_mul d₂ (Finset.mem_filter.mp hd₂).1
      rw [← h1', ← h2', heq.1, heq.2]
    have hφ_sub : (m.divisors.filter (fun d => r % d = b % d)).image φ ⊆
        m₁.divisors ×ˢ (m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t)) := by
      intro pair hpair
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hpair
      simp only [Finset.mem_filter] at hd
      simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors]
      have hd2_dvd_m2 : d.gcd m₂ ∣ m₂ := Nat.gcd_dvd_right d m₂
      have hd2_dvd_d : d.gcd m₂ ∣ d := Nat.gcd_dvd_left d m₂
      have hrb : r ≡ b [MOD d.gcd m₂] := Nat.ModEq.of_dvd hd2_dvd_d hd.2
      have hmod_at : a * r * t ≡ N [MOD d.gcd m₂] := by
        have h1' : a * t * r ≡ a * t * b [MOD d.gcd m₂] := hrb.mul_left (a * t)
        have h2' : a * t * b ≡ N [MOD d.gcd m₂] := Nat.ModEq.of_dvd hd2_dvd_m2 hspec
        have hcomm : a * r * t = a * t * r := by ring
        rw [hcomm]; exact h1'.trans h2'
      have hd2_dvd_sub : d.gcd m₂ ∣ N - a * r * t := by
        have hsub_eq : a * r * t + (N - a * r * t) = N := Nat.add_sub_of_le (le_of_lt hlt)
        have h1' : a * r * t + (N - a * r * t) ≡ a * r * t + 0 [MOD d.gcd m₂] := by
          rw [hsub_eq, add_zero]; exact hmod_at.symm
        exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (a * r * t) h1')
      exact ⟨⟨Nat.gcd_dvd_right d m₁, by omega⟩, ⟨⟨hd2_dvd_m2, by omega⟩, hd2_dvd_sub⟩⟩
    have h2 : ∑ d ∈ m.divisors.filter (fun d => r % d = b % d), (d : ℝ) ≤
        (∑ d₁ ∈ m₁.divisors, (d₁ : ℝ)) *
          ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ) := by
      have himg : ∑ d ∈ m.divisors.filter (fun d => r % d = b % d), (d : ℝ) =
          ∑ pair ∈ (m.divisors.filter (fun d => r % d = b % d)).image φ,
            ((pair.1 : ℝ) * (pair.2 : ℝ)) := by
        rw [Finset.sum_image (fun a ha b hb h => hφ_inj ha hb h)]
        refine Finset.sum_congr rfl ?_
        intro d hd
        exact_mod_cast (hφ_mul d (Finset.mem_filter.mp hd).1).symm
      rw [himg, Finset.sum_mul_sum, ← Finset.sum_product']
      exact Finset.sum_le_sum_of_subset_of_nonneg hφ_sub (fun _ _ _ => by positivity)
    have h3 : ∑ d₁ ∈ m₁.divisors, (d₁ : ℝ) ≤ (m₁ : ℝ) * (m₁.divisors.card : ℝ) := by
      calc ∑ d₁ ∈ m₁.divisors, (d₁ : ℝ)
          ≤ ∑ _d₁ ∈ m₁.divisors, (m₁ : ℝ) :=
            Finset.sum_le_sum (fun d₁ hd₁ => by exact_mod_cast Nat.le_of_dvd hm₁ (Nat.dvd_of_mem_divisors hd₁))
        _ = (m₁ : ℝ) * (m₁.divisors.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg (fun _ _ => by positivity))))
  calc |∑ r ∈ I, _|
      ≤ ∑ r ∈ I, |∑ d ∈ m.divisors,
          if r.Coprime D ∧ r % d = b % d then (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ I, (m₁ : ℝ) * (m₁.divisors.card : ℝ) *
          ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ) :=
        Finset.sum_le_sum hper_r
    _ = (m₁ : ℝ) * (m₁.divisors.card : ℝ) *
          ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ) := by
        rw [Finset.mul_sum]

lemma sum_m2_div_le_log (d₂ N : ℕ) (hd₂ : 1 ≤ d₂) (hN : 3 ≤ N) :
    (∑ m₂ ∈ (Finset.Icc 1 N).filter (fun m₂ => d₂ ∣ m₂), (d₂ : ℝ) / (m₂ : ℝ)) ≤
      2 * Real.log (N : ℝ) := by
  have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hbij : ∑ m₂ ∈ (Finset.Icc 1 N).filter (fun m₂ => d₂ ∣ m₂), (d₂ : ℝ) / (m₂ : ℝ) =
      ∑ k ∈ Finset.Icc 1 (N / d₂), (1 : ℝ) / (k : ℝ) := by
    refine Finset.sum_bij (fun m₂ _ => m₂ / d₂) ?_ ?_ ?_ ?_
    · intro m₂ hm₂
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm₂ ⊢
      exact ⟨Nat.div_pos (Nat.le_of_dvd hm₂.1.1 hm₂.2) hd₂, Nat.div_le_div_right hm₂.1.2⟩
    · intro a ha b hb h
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2, h]
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨d₂ * k, ?_, Nat.mul_div_cancel_left k hd₂⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.mul_pos hd₂ hk.1, le_trans (Nat.mul_le_mul_left d₂ hk.2) (Nat.mul_div_le N d₂)⟩,
        dvd_mul_right d₂ k⟩
    · intro m₂ hm₂
      have hmul : ((d₂ : ℝ) * ((m₂ / d₂ : ℕ) : ℝ)) = (m₂ : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Finset.mem_filter.mp hm₂).2
      have hd₂0 : (d₂ : ℝ) ≠ 0 := by positivity
      have hk0 : ((m₂ / d₂ : ℕ) : ℝ) ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1).1
          (Finset.mem_filter.mp hm₂).2) hd₂
        positivity
      rw [← hmul]
      field_simp [hd₂0, hk0]
  rw [hbij]
  have hsub : Finset.Icc 1 (N / d₂) ⊆ Finset.Icc 1 N :=
    Finset.Icc_subset_Icc_right (Nat.div_le_self N d₂)
  calc ∑ k ∈ Finset.Icc 1 (N / d₂), (1 : ℝ) / (k : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 + Real.log (N : ℝ) := harmonic_sum_le N (by omega)
    _ ≤ 2 * Real.log (N : ℝ) := by linarith

end AlpogeAquilaLeftGap
