import Mathlib

namespace AlpogeAquilaCutoffGap

/-! ### Part 1: Elementary divisor, Euler-product, log, and harmonic bounds -/

lemma card_divisors_eq_prod_factorization {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  exact Nat.card_divisors hn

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
        ≤ ∏ _x ∈ s.filter (· ∈ t), B := by
          refine prod_le_prod_of_nonneg _ _ _
            (fun x hx => hf0 x (Finset.mem_of_mem_filter x hx)) ?_
          intro x hx
          exact hfin x (Finset.mem_of_mem_filter x hx) (Finset.mem_filter.mp hx).2
      _ = B ^ (s.filter (· ∈ t)).card := by simp
  have h2 : ∏ x ∈ s.filter (· ∉ t), f x ≤ 1 := by
    calc ∏ x ∈ s.filter (· ∉ t), f x
        ≤ ∏ _x ∈ s.filter (· ∉ t), (1 : ℝ) := by
          refine prod_le_prod_of_nonneg _ _ _
            (fun x hx => hf0 x (Finset.mem_of_mem_filter x hx)) ?_
          intro x hx
          exact hfout x (Finset.mem_of_mem_filter x hx) (Finset.mem_filter.mp hx).2
      _ = 1 := by simp
  have h1nn : 0 ≤ ∏ x ∈ s.filter (· ∈ t), f x :=
    Finset.prod_nonneg (fun x hx => hf0 x (Finset.mem_of_mem_filter x hx))
  have hcard : (s.filter (· ∈ t)).card ≤ t.card := by
    refine Finset.card_le_card ?_
    intro x hx
    exact (Finset.mem_filter.mp hx).2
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
    · intro p _
      positivity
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
      have hden_pos : (0 : ℝ) < ((p ^ e : ℕ) : ℝ) ^ δ := by
        have : (0 : ℝ) < (p ^ e : ℕ) := by exact_mod_cast pow_pos hp_prime.pos e
        exact Real.rpow_pos_of_pos this δ
      rw [div_le_iff₀ hden_pos]
      have h1 : ((e + 1 : ℕ) : ℝ) ≤ B * (1 + (e : ℝ) * r) := by
        push_cast
        have hmul : B * (1 + (e : ℝ) * r) = 1 + 1 / r + (e : ℝ) * r + (e : ℝ) := by
          simp only [B]
          field_simp [ne_of_gt hr]
          ring
        rw [hmul]
        have : 0 ≤ 1 / r + (e : ℝ) * r := by positivity
        linarith
      calc ((e + 1 : ℕ) : ℝ) ≤ B * (1 + (e : ℝ) * r) := h1
        _ ≤ B * (1 + r) ^ e := mul_le_mul_of_nonneg_left hbern (by linarith)
        _ ≤ B * ((p ^ e : ℕ) : ℝ) ^ δ := mul_le_mul_of_nonneg_left hpow_ge (by linarith)
    · intro p hp hpT
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpge : T ≤ p := by
        simpa [Finset.mem_range, not_lt] using hpT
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
      have hden_pos : (0 : ℝ) < ((p ^ e : ℕ) : ℝ) ^ δ := by
        have : (0 : ℝ) < (p ^ e : ℕ) := by exact_mod_cast pow_pos hp_prime.pos e
        exact Real.rpow_pos_of_pos this δ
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
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (53/100 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
    exact inv_lt_one_of_one_lt₀ hgt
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
      have hnum : (1 - (p : ℝ) ^ (-(53/100 : ℝ)))⁻¹ ≤ B := by
        calc (1 - (p : ℝ) ^ (-(53/100 : ℝ)))⁻¹
            ≤ (1 - (2 : ℝ) ^ (-(53/100 : ℝ)))⁻¹ :=
              inv_anti₀ (by linarith) (by linarith)
          _ ≤ B := le_max_right _ _
      have hden1 : (1 : ℝ) ≤ ((p ^ P.factorization p : ℕ) : ℝ) ^ δ := by
        have hpe1 : (1 : ℝ) ≤ ((p ^ P.factorization p : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_pow _ _ hp_prime.pos
        exact Real.one_le_rpow hpe1 (le_of_lt hδ)
      exact div_le_of_le_mul₀ (by linarith) (by linarith)
        (le_trans hnum (le_mul_of_one_le_right (by linarith) hden1))
    · intro p hp hpT
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpge : T ≤ p := by
        simpa [Finset.mem_range, not_lt] using hpT
      have hp4 : (4 : ℝ) ≤ (p : ℝ) := by
        have : 4 ≤ T := le_max_left _ _
        exact_mod_cast le_trans this hpge
      have hle_half : (p : ℝ) ^ (-(53/100 : ℝ)) ≤ 1 / 2 := by
        have h4 : (4 : ℝ) ^ (-(53/100 : ℝ)) ≤ (4 : ℝ) ^ (-(1/2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have h4half : (4 : ℝ) ^ (-(1/2 : ℝ)) = 1 / 2 := by
          rw [Real.rpow_neg (by norm_num)]
          have : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
            rw [← Real.sqrt_eq_rpow]
            norm_num
          rw [this]
          norm_num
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
      have he1 : 1 ≤ P.factorization p := by
        have hdvd : p ∣ P := Nat.dvd_of_mem_primeFactors hp
        exact Nat.Prime.factorization_pos_of_dvd hp_prime hP0 hdvd
      have hden_ge : (2 : ℝ) ≤ ((p ^ P.factorization p : ℕ) : ℝ) ^ δ := by
        have hp_le_pe : (p : ℝ) ≤ ((p ^ P.factorization p : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_self_pow (by omega) p
        exact le_trans hpδ (Real.rpow_le_rpow (by positivity) hp_le_pe (le_of_lt hδ))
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
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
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
          field_simp [hne]
          linarith
        linarith
      have hih := ih hm1
      linarith

/-! ### Part 2: Coprime Moebius sum estimate and Abel summation -/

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
    rw [hself] at h
    exact h
  have hn10 : n₁ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact hn0 hmul.symm
  have hn20 : n₂ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hn0 hmul.symm
  have hcop12 : n₁.Coprime n₂ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hp1 : p ∣ n₁ := dvd_trans hpdvd (Nat.gcd_dvd_left n₁ n₂)
    have hp2 : p ∣ n₂ := dvd_trans hpdvd (Nat.gcd_dvd_right n₁ n₂)
    obtain ⟨q1, hq1, hpq1⟩ := hp.prime.exists_mem_finset_dvd hp1
    obtain ⟨q2, hq2, hpq2⟩ := hp.prime.exists_mem_finset_dvd hp2
    have hq1p : q1.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq1).1
    have hq2p : q2.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq2).1
    have h1 : p = q1 := (Nat.prime_dvd_prime_iff_eq hp hq1p).mp (hp.dvd_of_dvd_pow hpq1)
    have h2 : p = q2 := (Nat.prime_dvd_prime_iff_eq hp hq2p).mp (hp.dvd_of_dvd_pow hpq2)
    have hin : p ∈ P.primeFactors := by
      rw [h1]; exact (Finset.mem_filter.mp hq1).2
    have hout : p ∉ P.primeFactors := by
      rw [h2]; exact (Finset.mem_filter.mp hq2).2
    exact hout hin
  have hcop2P : n₂.Coprime P := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hp2 : p ∣ n₂ := dvd_trans hpdvd (Nat.gcd_dvd_left n₂ P)
    have hpP : p ∣ P := dvd_trans hpdvd (Nat.gcd_dvd_right n₂ P)
    obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hp2
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpq)
    have hout : p ∉ P.primeFactors := by
      rw [heq]; exact (Finset.mem_filter.mp hq).2
    exact hout (Nat.mem_primeFactors.mpr ⟨hp, hpP, hP0⟩)
  have hfilt_eq : n.divisors.filter (fun d => d.primeFactors ⊆ P.primeFactors) = n₁.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdn, _⟩, hdsub⟩
      refine ⟨?_, hn10⟩
      have hd0 : d ≠ 0 := by
        intro h0; rw [h0] at hdn; exact hn0 (zero_dvd_iff.mp hdn)
      have hcopd2 : d.Coprime n₂ := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
        have hpd : p ∣ d := dvd_trans hpdvd (Nat.gcd_dvd_left d n₂)
        have hp2 : p ∣ n₂ := dvd_trans hpdvd (Nat.gcd_dvd_right d n₂)
        have hpP : p ∈ P.primeFactors := hdsub (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩)
        have hpdvdP : p ∣ P := Nat.dvd_of_mem_primeFactors hpP
        have : p ∣ n₂.gcd P := Nat.dvd_gcd hp2 hpdvdP
        rw [hcop2P.gcd_eq_one] at this
        exact hp.not_dvd_one this
      rw [← hmul] at hdn
      exact (Nat.Coprime.dvd_of_dvd_mul_right hcopd2 hdn)
    · rintro ⟨hd1, _⟩
      refine ⟨⟨dvd_trans hd1 (by rw [← hmul]; exact dvd_mul_right n₁ n₂), hn0⟩, ?_⟩
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd1 : p ∣ n₁ := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd1
      obtain ⟨q, hq, hpq⟩ := hp_prime.prime.exists_mem_finset_dvd hpd1
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hqp).mp (hp_prime.dvd_of_dvd_pow hpq)
      rw [heq]
      exact (Finset.mem_filter.mp hq).2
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
      have hdiv : n / d = (n₁ / d) * n₂ := by
        rw [← hmul, Nat.div_mul_right_comm hd1 n₂]
      have hcop_q : (n₁ / d).Coprime n₂ :=
        Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hd1) hcop12
      rw [hdiv, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_q]
      push_cast
      ring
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
      refine ⟨n₁ / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn10⟩, ?_⟩
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn10
    · intro d _; rfl
  rw [hsum_eq]
  have hmoeb : (∑ d ∈ n₁.divisors, (ArithmeticFunction.moebius d : ℝ)) =
      if n₁ = 1 then 1 else 0 := by
    have hcoe : (∑ d ∈ n₁.divisors, (ArithmeticFunction.moebius d : ℤ)) =
        if n₁ = 1 then 1 else 0 := by
      have h := ArithmeticFunction.moebius_mul_coe_zeta
      have happly := congr_arg (fun f => f n₁) h
      simp only [ArithmeticFunction.coe_mul, ArithmeticFunction.mul_apply,
        ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
        ArithmeticFunction.one_apply] at happly
      have hsum : ∑ x ∈ n₁.divisorsAntidiagonal,
          ArithmeticFunction.moebius x.1 * (if x.2 = 0 then (0 : ℤ) else 1) =
          ∑ d ∈ n₁.divisors, ArithmeticFunction.moebius d := by
        rw [Nat.sum_divisorsAntidiagonal (f := fun a b =>
          ArithmeticFunction.moebius a * (if b = 0 then (0 : ℤ) else 1))]
        refine Finset.sum_congr rfl ?_
        intro d hd
        have hpos : n₁ / d ≠ 0 := by
          have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn10)
            (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
          omega
        simp [hpos]
      rw [← hsum]
      simpa using happly
    exact_mod_cast hcoe
  rw [hmoeb]
  by_cases hn1 : n₁ = 1
  · have hn_eq : n = n₂ := by rw [← hmul, hn1, one_mul]
    have hcop : n.Coprime P := by rw [hn_eq]; exact hcop2P
    rw [if_pos hn1, if_pos hcop, hn_eq, mul_one]
  · have hnotcop : ¬ n.Coprime P := by
      obtain ⟨p, hp, hpd1⟩ := Nat.exists_prime_and_dvd hn1
      obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hpd1
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpq)
      have hpP : p ∣ P := Nat.dvd_of_mem_primeFactors (by rw [heq]; exact (Finset.mem_filter.mp hq).2)
      have hpn : p ∣ n := dvd_trans hpd1 (by rw [← hmul]; exact dvd_mul_right n₁ n₂)
      intro hcop
      have : p ∣ n.gcd P := Nat.dvd_gcd hpn hpP
      rw [hcop.gcd_eq_one] at this
      exact hp.not_dvd_one this
    simp [hn1, hnotcop]

lemma sum_moebius_coprime_eq (X P : ℕ) (hP : 1 ≤ P) :
    (∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.Coprime P),
      (ArithmeticFunction.moebius n : ℝ)) =
      ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.primeFactors ⊆ P.primeFactors),
        ∑ m ∈ Finset.Icc 1 (X / d), (ArithmeticFunction.moebius m : ℝ) := by
  have h1 : (∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.Coprime P),
      (ArithmeticFunction.moebius n : ℝ)) =
      ∑ n ∈ Finset.Icc 1 X,
        if n.Coprime P then (ArithmeticFunction.moebius n : ℝ) else 0 := by
    rw [Finset.sum_filter]
  rw [h1]
  have h2 : ∑ n ∈ Finset.Icc 1 X,
        (if n.Coprime P then (ArithmeticFunction.moebius n : ℝ) else 0) =
      ∑ n ∈ Finset.Icc 1 X,
        ∑ d ∈ n.divisors.filter (fun d => d.primeFactors ⊆ P.primeFactors),
          (ArithmeticFunction.moebius (n / d) : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro n hn
    exact (moebius_coprime_indicator n P (Finset.mem_Icc.mp hn).1 hP).symm
  rw [h2, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨n, d⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hx ⊢
    rcases hx with ⟨⟨hn1, hnX⟩, ⟨⟨hdn, _⟩, hdsub⟩⟩
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hdX : d ≤ X := le_trans (Nat.le_of_dvd (by omega) hdn) hnX
    have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd1
    have hqX : n / d ≤ X / d := Nat.div_le_div_right hnX
    exact ⟨⟨⟨hd1, hdX⟩, hdsub⟩, hq1, hqX⟩
  · intro ⟨n₁, d₁⟩ hx₁ ⟨n₂, d₂⟩ hx₂ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hd, hq⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hx₁ hx₂
    have h1' : d₁ * (n₁ / d₁) = n₁ := Nat.mul_div_cancel' hx₁.2.1.1
    have h2' : d₂ * (n₂ / d₂) = n₂ := Nat.mul_div_cancel' hx₂.2.1.1
    have hn : n₁ = n₂ := by rw [← h1', hq, hd, h2']
    subst hn; subst hd; rfl
  · intro ⟨d, m⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hy
    rcases hy with ⟨⟨⟨hd1, hdX⟩, hdsub⟩, hm1, hmX⟩
    have hdmX : d * m ≤ X := by
      calc d * m ≤ d * (X / d) := Nat.mul_le_mul_left d hmX
        _ ≤ X := Nat.mul_div_le X d
    have hdm1 : 1 ≤ d * m := Nat.mul_pos hd1 hm1
    refine ⟨⟨d * m, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hdm1, hdmX⟩, ⟨⟨dvd_mul_right d m, by omega⟩, hdsub⟩⟩
    · exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left m hd1))
  · intro ⟨n, d⟩ _; rfl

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
      refine ⟨heX, ⟨?_, ?_⟩, ?_⟩
      · exact Nat.div_pos hpe_le (pow_pos hp.pos e)
      · exact le_trans (Nat.div_le_self d _) hdX
      · intro q hq
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hq_dvd_q : q ∣ d / p ^ e := Nat.dvd_of_mem_primeFactors hq
        have hq_dvd_d : q ∣ d := dvd_trans hq_dvd_q (Nat.div_dvd_of_dvd hpe_dvd)
        have hq_in : q ∈ insert p s := hdsub (Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_d, by omega⟩)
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
        intro d₁ hd₁ d₂ hd₂ heq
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
        have hmul : p ^ d.factorization p * (d / p ^ d.factorization p) = d :=
          Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
        have hd_eq : (d : ℝ) = ((p ^ d.factorization p : ℕ) : ℝ) *
            ((d / p ^ d.factorization p : ℕ) : ℝ) := by
          exact_mod_cast hmul.symm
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
    have hr_pos : 0 < (p : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) (-α)
    have hr_lt1 : (p : ℝ) ^ (-α) < 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast hp.one_lt) hα)
    have hgeom : ∑ e ∈ Finset.range (X + 1), ((p : ℝ) ^ (-α)) ^ e ≤
        (1 - (p : ℝ) ^ (-α))⁻¹ := by
      rw [geom_sum_eq (ne_of_lt hr_lt1)]
      have h1 : (1 - ((p : ℝ) ^ (-α)) ^ (X + 1)) / (1 - (p : ℝ) ^ (-α)) =
          (((p : ℝ) ^ (-α)) ^ (X + 1) - 1) / ((p : ℝ) ^ (-α) - 1) := by
        rw [div_eq_div_iff (sub_ne_zero.mpr (ne_of_gt hr_lt1))
            (sub_ne_zero.mpr (ne_of_lt hr_lt1))]
        ring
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
          K_M * ((X / d : ℕ) : ℝ) ^ (53/100 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro d _
        exact hM (X / d)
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
        refine Finset.sum_congr rfl ?_
        intro d _; ring
    _ ≤ K_M * (∏ p ∈ P.primeFactors, (1 - (p : ℝ) ^ (-(53/100 : ℝ)))⁻¹) *
          (X : ℝ) ^ (53/100 : ℝ) := by
        have hprod := sum_smooth_rpow_le_euler_prod P.primeFactors
          (fun p hp => Nat.prime_of_mem_primeFactors hp) X (53/100 : ℝ) (by norm_num)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod (le_of_lt hKM)) (by positivity)

lemma rpow_diff_ge_step {n : ℕ} (hn : 1 ≤ n) :
    (47/100 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(147/100 : ℝ)) ≤
      (n : ℝ) ^ (-(47/100 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ)) := by
  have ha : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hab : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
  have hcont : ContinuousOn (fun t : ℝ => t ^ (-(47/100 : ℝ)))
      (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    refine ContinuousOn.rpow_const continuousOn_id ?_
    intro t ht
    left
    have : (0 : ℝ) < t := lt_of_lt_of_le ha ht.1
    exact ne_of_gt this
  have hdiff : DifferentiableOn ℝ (fun t : ℝ => t ^ (-(47/100 : ℝ)))
      (Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans ha ht.1)
    exact (Real.hasDerivAt_rpow_const (Or.inl ht0)).differentiableAt.differentiableWithinAt
  obtain ⟨c, ⟨hnc, hcn1⟩, hc⟩ := exists_deriv_eq_slope (fun t : ℝ => t ^ (-(47/100 : ℝ)))
    hab hcont hdiff
  have hcpos : (0 : ℝ) < c := lt_trans ha hnc
  have hderiv : deriv (fun t : ℝ => t ^ (-(47/100 : ℝ))) c =
      (-(47/100 : ℝ)) * c ^ (-(147/100 : ℝ)) := by
    have hd := Real.hasDerivAt_rpow_const (x := c) (p := -(47/100 : ℝ)) (Or.inl (ne_of_gt hcpos))
    rw [hd.deriv]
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
  · have hemp : Finset.Ioc A B = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, abs_zero]
    positivity
  push_neg at hAB
  set S : ℕ → ℝ := fun k => ∑ n ∈ Finset.Icc 1 k, f n
  have hdiff : ∀ n ∈ Finset.Ioc A B, f n = S n - S (n - 1) := by
    intro n hn
    have hn1 : 1 ≤ n := by
      have := (Finset.mem_Ioc.mp hn).1; omega
    have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    simp only [S]
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  have hidentity : ∑ n ∈ Finset.Ioc A B, f n / (n : ℝ) =
      S B / (B : ℝ) - S A / ((A + 1 : ℕ) : ℝ) +
        ∑ n ∈ Finset.Ioc A (B - 1), S n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
    have hrew : ∑ n ∈ Finset.Ioc A B, f n / (n : ℝ) =
        ∑ n ∈ Finset.Ioc A B, S n / (n : ℝ) -
          ∑ n ∈ Finset.Ioc A B, S (n - 1) / (n : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro n hn
      rw [hdiff n hn, sub_div]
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
        · intro n₁ hn₁ n₂ hn₂ h
          simp only [Finset.mem_Ioc] at hn₁ hn₂; omega
        · intro m hm
          refine ⟨m + 1, ?_, by omega⟩
          simp only [Finset.mem_Ico, Finset.mem_Ioc] at hm ⊢; omega
        · intro n hn
          have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
          have : n - 1 + 1 = n := by omega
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
      refine Finset.sum_congr rfl ?_
      intro n _; ring
    linarith
  rw [hidentity]
  have hB1 : 1 ≤ B := by omega
  have hterm1 : |S B / (B : ℝ)| ≤ M₀ * (A : ℝ) ^ (-(47/100 : ℝ)) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (B : ℝ))]
    calc |S B| / (B : ℝ) ≤ (M₀ * (B : ℝ) ^ (53/100 : ℝ)) / (B : ℝ) :=
          div_le_div_of_nonneg_right (hS B) (by positivity)
      _ = M₀ * (B : ℝ) ^ (-(47/100 : ℝ)) := by
          rw [mul_div_assoc]
          congr 1
          conv_lhs => rhs; rw [← Real.rpow_one (B : ℝ)]
          rw [← Real.rpow_sub (by positivity)]
          norm_num
      _ ≤ M₀ * (A : ℝ) ^ (-(47/100 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hM₀
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity)
            (Real.rpow_le_rpow (by positivity) (by exact_mod_cast le_of_lt hAB) (by norm_num))
  have hterm2 : |S A / ((A + 1 : ℕ) : ℝ)| ≤ M₀ * (A : ℝ) ^ (-(47/100 : ℝ)) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((A + 1 : ℕ) : ℝ))]
    calc |S A| / ((A + 1 : ℕ) : ℝ)
        ≤ (M₀ * (A : ℝ) ^ (53/100 : ℝ)) / (A : ℝ) := by
          calc |S A| / ((A + 1 : ℕ) : ℝ)
              ≤ (M₀ * (A : ℝ) ^ (53/100 : ℝ)) / ((A + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right (hS A) (by positivity)
            _ ≤ (M₀ * (A : ℝ) ^ (53/100 : ℝ)) / (A : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (by exact_mod_cast Nat.le_succ A)
      _ = M₀ * (A : ℝ) ^ (-(47/100 : ℝ)) := by
          rw [mul_div_assoc]
          congr 1
          conv_lhs => rhs; rw [← Real.rpow_one (A : ℝ)]
          rw [← Real.rpow_sub (by positivity)]
          norm_num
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
            have : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 / (n : ℝ) :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ n)
            linarith
          rw [abs_mul, abs_of_nonneg hsub_pos]
          have hsub_eq : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
              1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
            have hnp : (n : ℝ) ≠ 0 := by positivity
            have hnp1 : (n : ℝ) + 1 ≠ 0 := by positivity
            push_cast
            field_simp [hnp, hnp1]
            ring
          rw [hsub_eq]
          have hSn := hS n
          have h1 : |S n| * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) ≤
              M₀ * ((n : ℝ) ^ (-(47/100 : ℝ)) / ((n + 1 : ℕ) : ℝ)) := by
            calc |S n| * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)))
                ≤ (M₀ * (n : ℝ) ^ (53/100 : ℝ)) * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_right hSn (by positivity)
              _ = M₀ * (((n : ℝ) ^ (53/100 : ℝ) / (n : ℝ)) / ((n + 1 : ℕ) : ℝ)) := by ring
              _ = M₀ * ((n : ℝ) ^ (-(47/100 : ℝ)) / ((n + 1 : ℕ) : ℝ)) := by
                  congr 2
                  conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
                  rw [← Real.rpow_sub (by positivity)]
                  norm_num
          have h2 : (n : ℝ) ^ (-(47/100 : ℝ)) / ((n + 1 : ℕ) : ℝ) ≤
              2 * ((n + 1 : ℕ) : ℝ) ^ (-(147/100 : ℝ)) := by
            have hn2 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
              exact_mod_cast (by omega : n + 1 ≤ 2 * n)
            have hrp : (n : ℝ) ^ (-(47/100 : ℝ)) ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ)) := by
              have hstep1 : ((n + 1 : ℕ) : ℝ) ^ (47/100 : ℝ) ≤
                  (2 : ℝ) ^ (47/100 : ℝ) * (n : ℝ) ^ (47/100 : ℝ) := by
                rw [← Real.mul_rpow (by norm_num) (by positivity)]
                exact Real.rpow_le_rpow (by positivity) hn2 (by norm_num)
              have h2pow : (2 : ℝ) ^ (47/100 : ℝ) ≤ 2 := by
                calc (2 : ℝ) ^ (47/100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := Real.rpow_one 2
              have hstep2 : ((n + 1 : ℕ) : ℝ) ^ (47/100 : ℝ) ≤
                  2 * (n : ℝ) ^ (47/100 : ℝ) :=
                le_trans hstep1 (mul_le_mul_of_nonneg_right h2pow (by positivity))
              rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
              have hp1 : (0 : ℝ) < (n : ℝ) ^ (47/100 : ℝ) := by positivity
              have hp2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (47/100 : ℝ) := by positivity
              rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hp1 hp2]
              linarith
            calc (n : ℝ) ^ (-(47/100 : ℝ)) / ((n + 1 : ℕ) : ℝ)
                ≤ (2 * ((n + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ))) / ((n + 1 : ℕ) : ℝ) :=
                  div_le_div_of_nonneg_right hrp (by positivity)
              _ = 2 * (((n + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ)) / ((n + 1 : ℕ) : ℝ)) := by ring
              _ = 2 * ((n + 1 : ℕ) : ℝ) ^ (-(147/100 : ℝ)) := by
                  congr 1
                  conv_lhs => rhs; rw [← Real.rpow_one ((n + 1 : ℕ) : ℝ)]
                  rw [← Real.rpow_sub (by positivity)]
                  norm_num
          have h3 := rpow_diff_ge_step hn1
          have h4 : 2 * ((n + 1 : ℕ) : ℝ) ^ (-(147/100 : ℝ)) ≤
              5 * ((n : ℝ) ^ (-(47/100 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ))) := by
            have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (-(147/100 : ℝ)) := by positivity
            linarith
          calc |S n| * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)))
              ≤ M₀ * ((n : ℝ) ^ (-(47/100 : ℝ)) / ((n + 1 : ℕ) : ℝ)) := h1
            _ ≤ M₀ * (2 * ((n + 1 : ℕ) : ℝ) ^ (-(147/100 : ℝ))) :=
                mul_le_mul_of_nonneg_left h2 hM₀
            _ ≤ M₀ * (5 * ((n : ℝ) ^ (-(47/100 : ℝ)) -
                  ((n + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ)))) :=
                mul_le_mul_of_nonneg_left h4 hM₀
            _ = 5 * M₀ * ((n : ℝ) ^ (-(47/100 : ℝ)) -
                  ((n + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ))) := by ring
      _ = 5 * M₀ * ∑ n ∈ Finset.Ioc A (B - 1),
            ((n : ℝ) ^ (-(47/100 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ 5 * M₀ * (A : ℝ) ^ (-(47/100 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          by_cases hB1' : B - 1 ≤ A
          · have hemp : Finset.Ioc A (B - 1) = ∅ := Finset.Ioc_eq_empty (by omega)
            rw [hemp, Finset.sum_empty]
            positivity
          push_neg at hB1'
          have htel : ∑ n ∈ Finset.Ioc A (B - 1),
                ((n : ℝ) ^ (-(47/100 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ))) =
              ((A + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ)) - (B : ℝ) ^ (-(47/100 : ℝ)) := by
            have hIoc_eq : Finset.Ioc A (B - 1) = Finset.Ico (A + 1) B := by
              ext k; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
            rw [hIoc_eq]
            have hsub := Finset.sum_Ico_sub (f := fun k : ℕ => (k : ℝ) ^ (-(47/100 : ℝ)))
              (by omega : A + 1 ≤ B)
            have hneg : ∑ k ∈ Finset.Ico (A + 1) B,
                  ((k : ℝ) ^ (-(47/100 : ℝ)) - ((k + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ))) =
                -(∑ k ∈ Finset.Ico (A + 1) B,
                  (((k + 1 : ℕ) : ℝ) ^ (-(47/100 : ℝ)) - (k : ℝ) ^ (-(47/100 : ℝ)))) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl (fun k _ => by ring)
            rw [hneg, hsub]
            ring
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

/-! ### Part 3: Interval structure, discrepancy bound, CRT uniqueness, and prime-power split -/

lemma card_Ico_mod_block (a q c : ℕ) (hq : 0 < q) (hc : c < q) :
    ((Finset.Ico a (a + q)).filter (fun r => r % q = c)).card = 1 := by
  set r₀ := a + (c + q - a % q) % q
  have hr₀_mem : r₀ ∈ (Finset.Ico a (a + q)).filter (fun r => r % q = c) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have := Nat.mod_lt (c + q - a % q) hq
      omega
    · have h1 : a % q < q := Nat.mod_lt a hq
      have h2 : (a + (c + q - a % q) % q) % q = (a % q + (c + q - a % q)) % q := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mod_add_mod]
      rw [h2]
      have h3 : a % q + (c + q - a % q) = c + q := by omega
      rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  have huniq : ∀ r ∈ (Finset.Ico a (a + q)).filter (fun r => r % q = c), r = r₀ := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_Ico] at hr
    have hr₀_in := Finset.mem_filter.mp hr₀_mem
    have hr₀_Ico := Finset.mem_Ico.mp hr₀_in.1
    have hmod_eq : r % q = r₀ % q := hr.2.trans hr₀_in.2.symm
    have h1 := Nat.div_add_mod r q
    have h2 := Nat.div_add_mod r₀ q
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiv_lt : r / q < r₀ / q := by
        by_contra hge
        push_neg at hge
        have : q * (r₀ / q) ≤ q * (r / q) := Nat.mul_le_mul_left q hge
        omega
      have : q * (r / q + 1) ≤ q * (r₀ / q) := Nat.mul_le_mul_left q hdiv_lt
      have : q * (r / q) + q ≤ q * (r₀ / q) := by linarith
      omega
    · have hdiv_lt : r₀ / q < r / q := by
        by_contra hge
        push_neg at hge
        have : q * (r / q) ≤ q * (r₀ / q) := Nat.mul_le_mul_left q hge
        omega
      have : q * (r₀ / q + 1) ≤ q * (r / q) := Nat.mul_le_mul_left q hdiv_lt
      have : q * (r₀ / q) + q ≤ q * (r / q) := by linarith
      omega
  have heq : (Finset.Ico a (a + q)).filter (fun r => r % q = c) = {r₀} := by
    ext r
    simp only [Finset.mem_singleton]
    exact ⟨huniq r, fun h => h ▸ hr₀_mem⟩
  rw [heq, Finset.card_singleton]

lemma card_Ico_mod_multiples (a q c m : ℕ) (hq : 0 < q) (hc : c < q) :
    ((Finset.Ico a (a + m * q)).filter (fun r => r % q = c)).card = m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Ico a (a + (k + 1) * q) =
        Finset.Ico a (a + k * q) ∪ Finset.Ico (a + k * q) (a + k * q + q) := by
      ext r
      simp only [Finset.mem_Ico, Finset.mem_union]
      have : a + (k + 1) * q = a + k * q + q := by ring
      omega
    have hdisj : Disjoint (Finset.Ico a (a + k * q))
        (Finset.Ico (a + k * q) (a + k * q + q)) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_Ico] at hr1 hr2
      omega
    rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
        ih, card_Ico_mod_block (a + k * q) q c hq hc]

lemma abs_card_Ico_mod_sub_le (L U q c : ℕ) (hq : 0 < q) (hc : c < q) :
    |(((Finset.Ico L U).filter (fun r => r % q = c)).card : ℝ) -
      (((Finset.Ico L U).card : ℝ) / (q : ℝ))| ≤ 1 := by
  by_cases hLU : U ≤ L
  · have hemp : Finset.Ico L U = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp]
    simp
  push_neg at hLU
  set len := U - L
  set m := len / q
  set rem := len % q
  have hlen : U = L + m * q + rem := by
    have h := Nat.div_add_mod len q
    have h' : m * q + rem = len := by rw [mul_comm]; exact h
    omega
  have hrem : rem < q := Nat.mod_lt len hq
  have hsplit : Finset.Ico L U =
      Finset.Ico L (L + m * q) ∪ Finset.Ico (L + m * q) (L + m * q + rem) := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Ico L (L + m * q))
      (Finset.Ico (L + m * q) (L + m * q + rem)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_Ico] at hr1 hr2
    omega
  have hcard_eq : ((Finset.Ico L U).filter (fun r => r % q = c)).card =
      m + ((Finset.Ico (L + m * q) (L + m * q + rem)).filter (fun r => r % q = c)).card := by
    rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
        card_Ico_mod_multiples L q c m hq hc]
  have hrem_le : ((Finset.Ico (L + m * q) (L + m * q + rem)).filter (fun r => r % q = c)).card ≤ 1 := by
    have hsub : (Finset.Ico (L + m * q) (L + m * q + rem)).filter (fun r => r % q = c) ⊆
        (Finset.Ico (L + m * q) (L + m * q + q)).filter (fun r => r % q = c) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_Ico] at hr ⊢
      exact ⟨⟨hr.1.1, by omega⟩, hr.2⟩
    calc ((Finset.Ico (L + m * q) (L + m * q + rem)).filter (fun r => r % q = c)).card
        ≤ ((Finset.Ico (L + m * q) (L + m * q + q)).filter (fun r => r % q = c)).card :=
          Finset.card_le_card hsub
      _ = 1 := card_Ico_mod_block (L + m * q) q c hq hc
  have hIcard : ((Finset.Ico L U).card : ℝ) / (q : ℝ) = (m : ℝ) + (rem : ℝ) / (q : ℝ) := by
    rw [Nat.card_Ico]
    have hlen' : (U - L : ℕ) = m * q + rem := by omega
    rw [hlen']
    push_cast
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    field_simp [hq0]
  rw [hcard_eq, hIcard]
  have hrem_div_ge : (0 : ℝ) ≤ (rem : ℝ) / (q : ℝ) := by positivity
  have hrem_div_le : (rem : ℝ) / (q : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < (q : ℝ))]
    exact_mod_cast le_of_lt hrem
  have hr0 : (0 : ℝ) ≤
      (((Finset.Ico (L + m * q) (L + m * q + rem)).filter (fun r => r % q = c)).card : ℝ) :=
    Nat.cast_nonneg _
  have hr1 : (((Finset.Ico (L + m * q) (L + m * q + rem)).filter (fun r => r % q = c)).card : ℝ) ≤ 1 := by
    exact_mod_cast hrem_le
  push_cast
  rw [abs_le]
  constructor <;> linarith

lemma coprime_indicator_sum_moebius (r D : ℕ) (hD : 1 ≤ D) :
    (if r.Coprime D then (1 : ℝ) else 0) =
      ∑ e ∈ D.divisors, if e ∣ r then (ArithmeticFunction.moebius e : ℝ) else 0 := by
  have hD0 : D ≠ 0 := by omega
  have hg0 : r.gcd D ≠ 0 := by
    intro h0
    have : D = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
    exact hD0 this
  have hfilt : D.divisors.filter (fun e => e ∣ r) = (r.gcd D).divisors := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨heD, _⟩, her⟩
      exact ⟨Nat.dvd_gcd her heD, hg0⟩
    · rintro ⟨heg, _⟩
      exact ⟨⟨dvd_trans heg (Nat.gcd_dvd_right r D), hD0⟩,
        dvd_trans heg (Nat.gcd_dvd_left r D)⟩
  rw [← Finset.sum_filter, hfilt]
  have hcoe : (∑ e ∈ (r.gcd D).divisors, (ArithmeticFunction.moebius e : ℤ)) =
      if r.gcd D = 1 then 1 else 0 := by
    have h := ArithmeticFunction.moebius_mul_coe_zeta
    have happly := congr_arg (fun f => f (r.gcd D)) h
    simp only [ArithmeticFunction.coe_mul, ArithmeticFunction.mul_apply,
      ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
      ArithmeticFunction.one_apply] at happly
    have hsum : ∑ x ∈ (r.gcd D).divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * (if x.2 = 0 then (0 : ℤ) else 1) =
        ∑ e ∈ (r.gcd D).divisors, ArithmeticFunction.moebius e := by
      rw [Nat.sum_divisorsAntidiagonal (f := fun a b =>
        ArithmeticFunction.moebius a * (if b = 0 then (0 : ℤ) else 1))]
      refine Finset.sum_congr rfl ?_
      intro e he
      have hpos : r.gcd D / e ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hg0)
          (Nat.dvd_of_mem_divisors he)) (Nat.pos_of_mem_divisors he)
        omega
      simp [hpos]
    rw [← hsum]
    simpa using happly
  have hreal : (∑ e ∈ (r.gcd D).divisors, (ArithmeticFunction.moebius e : ℝ)) =
      if r.gcd D = 1 then 1 else 0 := by
    exact_mod_cast hcoe
  exact hreal.symm

lemma totient_div_eq_sum_moebius_div (D : ℕ) (hD : 1 ≤ D) :
    (D.totient : ℝ) / (D : ℝ) =
      ∑ e ∈ D.divisors, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) := by
  have htot : (D.totient : ℝ) =
      ∑ r ∈ Finset.range D, if r.Coprime D then (1 : ℝ) else 0 := by
    have hdef : D.totient = ((Finset.range D).filter (fun r => r.Coprime D)).card := by
      rw [Nat.totient]
      congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Nat.coprime_comm]
    rw [hdef, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hreal : (D.totient : ℝ) =
      ∑ e ∈ D.divisors, (ArithmeticFunction.moebius e : ℝ) * ((D / e : ℕ) : ℝ) := by
    rw [htot]
    have h1 : ∑ r ∈ Finset.range D, (if r.Coprime D then (1 : ℝ) else 0) =
        ∑ r ∈ Finset.range D,
          ∑ e ∈ D.divisors, if e ∣ r then (ArithmeticFunction.moebius e : ℝ) else 0 := by
      refine Finset.sum_congr rfl (fun r _ => coprime_indicator_sum_moebius r D hD)
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro e he
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hed : e ∣ D := Nat.dvd_of_mem_divisors he
    have hepos : 0 < e := Nat.pos_of_mem_divisors he
    have hcard : ((Finset.range D).filter (fun r => e ∣ r)).card = D / e := by
      have hrng : Finset.range D = Finset.Ico 0 (0 + (D / e) * e) := by
        have hmul : (D / e) * e = D := Nat.div_mul_cancel hed
        rw [zero_add, hmul]
        exact Finset.range_eq_Ico D
      rw [hrng]
      have hf : (Finset.Ico 0 (0 + (D / e) * e)).filter (fun r => e ∣ r) =
          (Finset.Ico 0 (0 + (D / e) * e)).filter (fun r => r % e = 0) := by
        ext r; simp only [Finset.mem_filter, Nat.dvd_iff_mod_eq_zero]
      rw [hf]
      exact card_Ico_mod_multiples 0 e 0 (D / e) hepos hepos
    exact_mod_cast hcard
  rw [hreal, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro e he
  have hed : e ∣ D := Nat.dvd_of_mem_divisors he
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors he
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hmul : ((e : ℝ) * ((D / e : ℕ) : ℝ)) = (D : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hed
  have hne_e : (e : ℝ) ≠ 0 := ne_of_gt hepos
  have hne_D : (D : ℝ) ≠ 0 := ne_of_gt hDpos
  rw [div_eq_div_iff hne_D hne_e]
  calc (ArithmeticFunction.moebius e : ℝ) * ((D / e : ℕ) : ℝ) * (e : ℝ)
      = (ArithmeticFunction.moebius e : ℝ) * ((e : ℝ) * ((D / e : ℕ) : ℝ)) := by ring
    _ = (ArithmeticFunction.moebius e : ℝ) * (D : ℝ) := by rw [hmul]

lemma abs_coprime_mod_discrepancy_Ico_le (L U D d b : ℕ)
    (hD : 1 ≤ D) (hd : 1 ≤ d) (hcop : d.Coprime D) :
    |((((Finset.Ico L U).filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) -
      (((Finset.Ico L U).card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ)))| ≤
      (D.divisors.card : ℝ) := by
  set I := Finset.Ico L U
  have hcard : ((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) =
      ∑ e ∈ D.divisors, (ArithmeticFunction.moebius e : ℝ) *
        ((I.filter (fun r => e ∣ r ∧ r % d = b % d)).card : ℝ) := by
    have h1 : ((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) =
        ∑ r ∈ I.filter (fun r => r % d = b % d), if r.Coprime D then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.filter_filter]
      have : I.filter (fun r => r % d = b % d ∧ r.Coprime D) =
          I.filter (fun r => r.Coprime D ∧ r % d = b % d) := by
        ext r; simp only [Finset.mem_filter]; tauto
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    have h2 : ∑ r ∈ I.filter (fun r => r % d = b % d), (if r.Coprime D then (1 : ℝ) else 0) =
        ∑ r ∈ I.filter (fun r => r % d = b % d),
          ∑ e ∈ D.divisors, if e ∣ r then (ArithmeticFunction.moebius e : ℝ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro r _
      exact coprime_indicator_sum_moebius r D hD
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro e _
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
    have : I.filter (fun r => r % d = b % d ∧ e ∣ r) =
        I.filter (fun r => e ∣ r ∧ r % d = b % d) := by
      ext r; simp only [Finset.mem_filter]; tauto
    rw [this, mul_comm]
  have hmain : ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ)) =
      ∑ e ∈ D.divisors, (ArithmeticFunction.moebius e : ℝ) *
        ((I.card : ℝ) / ((e * d : ℕ) : ℝ)) := by
    have h1 : ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ)) =
        ((I.card : ℝ) / (d : ℝ)) * ((D.totient : ℝ) / (D : ℝ)) := by ring
    rw [h1, totient_div_eq_sum_moebius_div D hD, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro e _
    push_cast
    ring
  rw [hcard, hmain, ← Finset.sum_sub_distrib]
  calc |∑ e ∈ D.divisors,
          ((ArithmeticFunction.moebius e : ℝ) *
            ((I.filter (fun r => e ∣ r ∧ r % d = b % d)).card : ℝ) -
          (ArithmeticFunction.moebius e : ℝ) *
            ((I.card : ℝ) / ((e * d : ℕ) : ℝ)))|
      ≤ ∑ e ∈ D.divisors,
          |(ArithmeticFunction.moebius e : ℝ) *
            (((I.filter (fun r => e ∣ r ∧ r % d = b % d)).card : ℝ) -
              ((I.card : ℝ) / ((e * d : ℕ) : ℝ)))| := by
        have := Finset.abs_sum_le_sum_abs (s := D.divisors) (f := fun e =>
          (ArithmeticFunction.moebius e : ℝ) *
            ((I.filter (fun r => e ∣ r ∧ r % d = b % d)).card : ℝ) -
          (ArithmeticFunction.moebius e : ℝ) *
            ((I.card : ℝ) / ((e * d : ℕ) : ℝ)))
        refine le_trans this (le_of_eq (Finset.sum_congr rfl ?_))
        intro e _; congr 1; ring
    _ ≤ ∑ _e ∈ D.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro e he
        have hepos : 0 < e := Nat.pos_of_mem_divisors he
        have hed : e ∣ D := Nat.dvd_of_mem_divisors he
        have hcop_ed : e.Coprime d := (Nat.Coprime.coprime_dvd_right hed hcop).symm
        let crt := Nat.chineseRemainder hcop_ed 0 b
        set c := crt.1 % (e * d)
        have hqpos : 0 < e * d := Nat.mul_pos hepos hd
        have hc_lt : c < e * d := Nat.mod_lt _ hqpos
        have hfilt_eq : I.filter (fun r => e ∣ r ∧ r % d = b % d) =
            I.filter (fun r => r % (e * d) = c) := by
          ext r
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hrI, her, hrd⟩
            refine ⟨hrI, ?_⟩
            have h1 : r ≡ crt.1 [MOD e] := by
              have h0 : r ≡ 0 [MOD e] := Nat.modEq_zero_iff_dvd.mpr her
              exact h0.trans crt.2.1.symm
            have h2 : r ≡ crt.1 [MOD d] := by
              have h0 : r ≡ b [MOD d] := hrd
              exact h0.trans crt.2.2.symm
            have h3 : r ≡ crt.1 [MOD e * d] := (Nat.modEq_and_modEq_iff_modEq_mul hcop_ed).mp ⟨h1, h2⟩
            exact h3
          · rintro ⟨hrI, hrc⟩
            refine ⟨hrI, ?_, ?_⟩
            · have h1 : r ≡ crt.1 [MOD e] :=
                Nat.ModEq.of_mul_right d hrc
              have h2 : r ≡ 0 [MOD e] := h1.trans crt.2.1
              exact Nat.modEq_zero_iff_dvd.mp h2
            · have h1 : r ≡ crt.1 [MOD d] :=
                Nat.ModEq.of_mul_left e hrc
              have h2 : r ≡ b [MOD d] := h1.trans crt.2.2
              exact h2
        rw [hfilt_eq, abs_mul]
        have hμ : |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 := by
          have := ArithmeticFunction.abs_moebius_le_one (n := e)
          exact_mod_cast this
        have hdisc := abs_card_Ico_mod_sub_le L U (e * d) c hqpos hc_lt
        calc |(ArithmeticFunction.moebius e : ℝ)| *
              |((I.filter (fun r => r % (e * d) = c)).card : ℝ) -
                ((I.card : ℝ) / ((e * d : ℕ) : ℝ))|
            ≤ 1 * 1 := mul_le_mul hμ hdisc (abs_nonneg _) zero_le_one
          _ = 1 := mul_one 1
    _ = (D.divisors.card : ℝ) := by simp

lemma interval_I_is_Ico (R M q v t z a N : ℕ)
    (hN : 1 ≤ N) (ha : 1 ≤ a) (hq : 1 ≤ q) (ht : 1 ≤ t) :
    ∃ L_I U_I : ℕ,
      (Finset.Ico R (2 * R)).filter (fun r : ℕ =>
        M < (q / v) * r ∧ M < (t / z) * r ∧ a * r * q < N ∧ a * r * t < N) =
      Finset.Ico L_I U_I := by
  by_cases hzero : q / v = 0 ∨ t / z = 0
  · refine ⟨0, 0, ?_⟩
    ext r
    simp only [Finset.mem_filter, Finset.mem_Ico, Nat.not_lt_zero, and_false, iff_false]
    rintro ⟨_, h1, h2, _, _⟩
    rcases hzero with h | h
    · rw [h, zero_mul] at h1; omega
    · rw [h, zero_mul] at h2; omega
  push_neg at hzero
  have hqv : 0 < q / v := Nat.pos_of_ne_zero hzero.1
  have htz : 0 < t / z := Nat.pos_of_ne_zero hzero.2
  have haq : 0 < a * q := Nat.mul_pos ha hq
  have hat : 0 < a * t := Nat.mul_pos ha ht
  refine ⟨max R (max (M / (q / v) + 1) (M / (t / z) + 1)),
          min (2 * R) (min ((N - 1) / (a * q) + 1) ((N - 1) / (a * t) + 1)), ?_⟩
  ext r
  simp only [Finset.mem_filter, Finset.mem_Ico, le_min_iff, max_le_iff, lt_min_iff]
  have h1 : M < (q / v) * r ↔ M / (q / v) + 1 ≤ r := by
    rw [mul_comm, ← Nat.div_lt_iff_lt_mul hqv]
    omega
  have h2 : M < (t / z) * r ↔ M / (t / z) + 1 ≤ r := by
    rw [mul_comm, ← Nat.div_lt_iff_lt_mul htz]
    omega
  have h3 : a * r * q < N ↔ r < (N - 1) / (a * q) + 1 := by
    have hrw : a * r * q = r * (a * q) := by ring
    rw [hrw]
    have hlt : r * (a * q) < N ↔ r * (a * q) ≤ N - 1 := by omega
    rw [hlt, ← Nat.le_div_iff_mul_le haq]
    omega
  have h4 : a * r * t < N ↔ r < (N - 1) / (a * t) + 1 := by
    have hrw : a * r * t = r * (a * t) := by ring
    rw [hrw]
    have hlt : r * (a * t) < N ↔ r * (a * t) ≤ N - 1 := by omega
    rw [hlt, ← Nat.le_div_iff_mul_le hat]
    omega
  rw [h1, h2, h3, h4]
  tauto

/-- Canonical prime-power split of `m` relative to `l`:
    `m₂` gets every prime power `p^{v_p(m)}` dividing `l`, and `m₁` gets the rest. -/
def splitM2 (m l : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => m.factorization p ≤ l.factorization p),
    p ^ m.factorization p

def splitM1 (m l : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => ¬ m.factorization p ≤ l.factorization p),
    p ^ m.factorization p

lemma splitM1_mul_splitM2 {m : ℕ} (hm : m ≠ 0) (l : ℕ) :
    splitM1 m l * splitM2 m l = m := by
  unfold splitM1 splitM2
  rw [mul_comm]
  have h := Finset.prod_filter_mul_prod_filter_not m.primeFactors
    (fun p => m.factorization p ≤ l.factorization p) (fun p => p ^ m.factorization p)
  have hself : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hm
  rw [hself] at h
  exact h

lemma splitM1_coprime_splitM2 (m l : ℕ) :
    (splitM1 m l).Coprime (splitM2 m l) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hp1 : p ∣ splitM1 m l := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ splitM2 m l := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
  obtain ⟨q1, hq1, hpq1⟩ := hp.prime.exists_mem_finset_dvd hp1
  obtain ⟨q2, hq2, hpq2⟩ := hp.prime.exists_mem_finset_dvd hp2
  have hq1p : q1.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq1).1
  have hq2p : q2.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq2).1
  have h1 : p = q1 := (Nat.prime_dvd_prime_iff_eq hp hq1p).mp (hp.dvd_of_dvd_pow hpq1)
  have h2 : p = q2 := (Nat.prime_dvd_prime_iff_eq hp hq2p).mp (hp.dvd_of_dvd_pow hpq2)
  have hnotle : ¬ m.factorization p ≤ l.factorization p := by
    rw [h1]; exact (Finset.mem_filter.mp hq1).2
  have hle : m.factorization p ≤ l.factorization p := by
    rw [h2]; exact (Finset.mem_filter.mp hq2).2
  exact hnotle hle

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
    · subst hqp
      simp [hps]
    · have hne : p ≠ q := Ne.symm hqp
      simp [hne, hqp]

lemma splitM2_dvd {m l : ℕ} (hm : m ≠ 0) (hl : l ≠ 0) :
    splitM2 m l ∣ l := by
  have hm2_ne : splitM2 m l ≠ 0 := by
    intro h0
    have := splitM1_mul_splitM2 hm l
    rw [h0, mul_zero] at this
    exact hm this.symm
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
  have hm1_ne : splitM1 m l ≠ 0 := by
    intro h0
    have := splitM1_mul_splitM2 hm l
    rw [h0, zero_mul] at this
    exact hm this.symm
  have hlcm_ne : k.lcm l ≠ 0 := Nat.lcm_ne_zero hk hl
  rw [← Nat.factorization_le_iff_dvd hm hlcm_ne,
      ← Nat.factorization_le_iff_dvd hm1_ne hk]
  constructor
  · intro h p
    unfold splitM1
    rw [factorization_prod_prime_pow _ (fun r hr =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)]
    split_ifs with hp
    · have hp_not : ¬ m.factorization p ≤ l.factorization p := (Finset.mem_filter.mp hp).2
      have hmax : m.factorization p ≤ (k.lcm l).factorization p := h p
      rw [Nat.factorization_lcm hk hl, Finsupp.sup_apply] at hmax
      exact le_of_not_gt (fun hlt => by
        have : max (k.factorization p) (l.factorization p) < m.factorization p :=
          max_lt hlt (lt_of_not_ge hp_not)
        exact not_le_of_gt this hmax)
    · exact Nat.zero_le _
  · intro h p
    rw [Nat.factorization_lcm hk hl, Finsupp.sup_apply]
    by_cases hle : m.factorization p ≤ l.factorization p
    · exact le_max_of_le_right hle
    · have hp_in : p ∈ m.primeFactors.filter (fun r => ¬ m.factorization r ≤ l.factorization r) := by
        refine Finset.mem_filter.mpr ⟨?_, hle⟩
        have hpos : m.factorization p ≠ 0 := by omega
        have hsupp : p ∈ m.factorization.support := Finsupp.mem_support_iff.mpr hpos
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
    rw [hcop.symm.gcd_eq_one] at h
    exact_mod_cast h.symm
  have hkpos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hb_nonneg : (0 : ℤ) ≤ (inv * (N : ℤ)) % (k : ℤ) := Int.emod_nonneg _ (ne_of_gt hkpos)
  have hb_cast : (b : ℤ) = (inv * (N : ℤ)) % (k : ℤ) := Int.toNat_of_nonneg hb_nonneg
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
      rw [← hmax]
      simpa using (Nat.ModEq.add_left (min q t) h0)
    rcases le_total q t with hle | hle
    · rw [max_eq_right hle, min_eq_left hle] at h1
      exact h1.symm
    · rw [max_eq_left hle, min_eq_right hle] at h1
      exact h1
  have hb12_mod : b₁ ≡ b₂ [MOD g] := by
    have h1 : a * q * b₁ ≡ N [MOD g] := Nat.ModEq.of_dvd hgk hb₁
    have h2 : a * t * b₂ ≡ N [MOD g] := Nat.ModEq.of_dvd hgl hb₂
    have h3 : a * q * b₂ ≡ a * t * b₂ [MOD g] := by
      have := (hqt_mod.mul_left a).mul_right b₂
      simpa [mul_assoc] using this
    have h4 : a * q * b₁ ≡ a * q * b₂ [MOD g] := h1.trans (h2.symm.trans h3.symm)
    have hcop_g : g.Coprime (a * q) := Nat.Coprime.coprime_dvd_left hgk hcopk
    exact Nat.ModEq.cancel_left_of_coprime hcop_g h4
  set k' := k / g
  set l' := l / g
  have hk_eq : k = g * k' := (Nat.mul_div_cancel' hgk).symm
  have hl_eq : l = g * l' := (Nat.mul_div_cancel' hgl).symm
  have hcop' : k'.Coprime l' := Nat.coprime_div_gcd_div_gcd hg1
  have hs_eq : k.lcm l = g * k' * l' := by
    have hmul : g * k.lcm l = k * l := Nat.gcd_mul_lcm k l
    have hmul2 : g * (g * k' * l') = k * l := by
      conv_rhs => rw [hk_eq, hl_eq]
      ring
    exact Nat.eq_of_mul_eq_mul_left hg1 (hmul.trans hmul2.symm)
  have hs_pos : 0 < k.lcm l := Nat.lcm_pos hk hl
  have hbez : (k' : ℤ) * Nat.gcdA k' l' + (l' : ℤ) * Nat.gcdB k' l' = 1 := by
    have h := Nat.gcd_eq_gcd_ab k' l'
    rw [hcop'.gcd_eq_one] at h
    exact_mod_cast h.symm
  have hgdvdZ : (g : ℤ) ∣ ((b₂ : ℤ) - (b₁ : ℤ)) := by
    have h1 : (b₁ : ℤ) ≡ (b₂ : ℤ) [ZMOD (g : ℤ)] := by exact_mod_cast hb12_mod
    exact Int.modEq_iff_dvd.mp h1
  obtain ⟨c, hc⟩ := hgdvdZ
  set b_int : ℤ := (b₁ : ℤ) + (k : ℤ) * (Nat.gcdA k' l' * c)
  set b₀ : ℕ := (b_int % (k.lcm l : ℤ)).toNat
  have hb₀_cast : (b₀ : ℤ) = b_int % (k.lcm l : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  have hb₀_lt : b₀ < k.lcm l := by
    have hlt : b_int % (k.lcm l : ℤ) < (k.lcm l : ℤ) := Int.emod_lt_of_pos _ (by positivity)
    omega
  have hb₀_mod_k : b₀ ≡ b₁ [MOD k] := by
    rw [← Int.natCast_modEq_iff, hb₀_cast]
    have hks : (k : ℤ) ∣ (k.lcm l : ℤ) := by exact_mod_cast Nat.dvd_lcm_left k l
    have h1 : b_int % (k.lcm l : ℤ) ≡ b_int [ZMOD (k : ℤ)] :=
      Int.ModEq.of_dvd hks (Int.mod_modEq b_int (k.lcm l : ℤ))
    have h2 : b_int ≡ (b₁ : ℤ) [ZMOD (k : ℤ)] := by
      simp only [b_int, Int.ModEq, Int.add_emod, Int.mul_emod_right, add_zero, Int.emod_emod]
    exact h1.trans h2
  have hb₀_mod_l : b₀ ≡ b₂ [MOD l] := by
    rw [← Int.natCast_modEq_iff, hb₀_cast]
    have hls : (l : ℤ) ∣ (k.lcm l : ℤ) := by exact_mod_cast Nat.dvd_lcm_right k l
    have h1 : b_int % (k.lcm l : ℤ) ≡ b_int [ZMOD (l : ℤ)] :=
      Int.ModEq.of_dvd hls (Int.mod_modEq b_int (k.lcm l : ℤ))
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
      rw [h2]
      simp only [Int.ModEq, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod]
    exact h1.trans h3
  refine ⟨b₀, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hb₀_lt, ?_, ?_⟩
    · exact (hb₀_mod_k.mul_left (a * q)).trans hb₁
    · exact (hb₀_mod_l.mul_left (a * t)).trans hb₂
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    have hk_eq' : b ≡ b₀ [MOD k] := by
      have h1 : a * q * b ≡ a * q * b₀ [MOD k] :=
        hb.2.1.trans ((hb₀_mod_k.mul_left (a * q)).trans hb₁).symm
      exact Nat.ModEq.cancel_left_of_coprime hcopk h1
    have hl_eq' : b ≡ b₀ [MOD l] := by
      have h1 : a * t * b ≡ a * t * b₀ [MOD l] :=
        hb.2.2.trans ((hb₀_mod_l.mul_left (a * t)).trans hb₂).symm
      exact Nat.ModEq.cancel_left_of_coprime hcopl h1
    have hs_eq' : b ≡ b₀ [MOD k.lcm l] := by
      rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
      have hd1 : (k : ℤ) ∣ (b₀ : ℤ) - (b : ℤ) :=
        Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hk_eq')
      have hd2 : (l : ℤ) ∣ (b₀ : ℤ) - (b : ℤ) :=
        Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hl_eq')
      have hd3 : (k.lcm l : ℕ) ∣ ((b₀ : ℤ) - (b : ℤ)).natAbs := by
        exact Nat.lcm_dvd (Int.natCast_dvd.mp hd1) (Int.natCast_dvd.mp hd2)
      exact Int.natCast_dvd.mpr hd3
    have hm1 : b % (k.lcm l) = b := Nat.mod_eq_of_lt hb.1
    have hm2 : b₀ % (k.lcm l) = b₀ := Nat.mod_eq_of_lt hb₀_lt
    have hs_mod : b % k.lcm l = b₀ % k.lcm l := hs_eq'
    exact hm1.symm.trans (hs_mod.trans hm2)

/-- Canonical residue modulo `m₁ * m₂` determined solely by `(N, a, q, t, m₁, m₂)`. -/
noncomputable def canonResidue (N a q t m₁ m₂ : ℕ) : ℕ :=
  if h : ∃ b < m₁ * m₂, (a * q * b) % m₁ = N % m₁ ∧ (a * t * b) % m₂ = N % m₂
  then Classical.choose h else 0

lemma mod_eq_canonResidue {N a q t k l m b : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hcopk : k.Coprime (a * q)) (hcopl : l.Coprime (a * t))
    (hm_dvd : m ∣ k.lcm l)
    (hb1 : (a * q * b) % k = N % k) (hb2 : (a * t * b) % l = N % l) :
    b % m = canonResidue N a q t (splitM1 m l) (splitM2 m l) := by
  set m₁ := splitM1 m l
  set m₂ := splitM2 m l
  have hm0 : m ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hl0 : l ≠ 0 := by omega
  have hmul : m₁ * m₂ = m := splitM1_mul_splitM2 hm0 l
  have hm1_dvd : m₁ ∣ k := (dvd_lcm_iff_splitM1_dvd hm0 hk0 hl0).mp hm_dvd
  have hm2_dvd : m₂ ∣ l := splitM2_dvd hm0 hl0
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
  have hrlt : r < m := hmul ▸ hr.1
  have hlt1 : b % m < m := Nat.mod_lt b hm
  have hm_eq1 : (b % m) % m = b % m := Nat.mod_eq_of_lt hlt1
  have hm_eq2 : r % m = r := Nat.mod_eq_of_lt hrlt
  have h3'' : (b % m) % m = r % m := h3'
  exact hm_eq1.symm.trans (h3''.trans hm_eq2)

/-- Discrepancy factor `E(m₁, m₂)` independent of `x` and `y`. -/
noncomputable def discE (N a q t D m₁ m₂ : ℕ) (I : Finset ℕ) : ℝ :=
  let m := m₁ * m₂
  let b := canonResidue N a q t m₁ m₂
  ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
    (((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) -
      ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ)))

lemma abs_discE_le (N a q t D m₁ m₂ L_I U_I : ℕ)
    (hD : 1 ≤ D) (hm : 1 ≤ m₁ * m₂) (hcop : (m₁ * m₂).Coprime D) :
    |discE N a q t D m₁ m₂ (Finset.Ico L_I U_I)| ≤
      (D.divisors.card : ℝ) * ((m₁ * m₂ : ℕ) : ℝ) * (((m₁ * m₂).divisors.card : ℕ) : ℝ) := by
  unfold discE
  set m := m₁ * m₂
  set b := canonResidue N a q t m₁ m₂
  calc |∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
          ((((Finset.Ico L_I U_I).filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) -
            (((Finset.Ico L_I U_I).card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ)))|
      ≤ ∑ d ∈ m.divisors,
          |(d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
            ((((Finset.Ico L_I U_I).filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) -
              (((Finset.Ico L_I U_I).card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ m.divisors, (D.divisors.card : ℝ) * (m : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro d hd
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
        have hd_le : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_dvd hm hd_dvd
        have hcop_d : d.Coprime D := Nat.Coprime.coprime_dvd_left hd_dvd hcop
        have hμ : |(ArithmeticFunction.moebius (m / d) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m / d)
        have hdisc := abs_coprime_mod_discrepancy_Ico_le L_I U_I D d b hD hd_pos hcop_d
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ))]
        calc (d : ℝ) * |(ArithmeticFunction.moebius (m / d) : ℝ)| *
              |(((Finset.Ico L_I U_I).filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) -
                (((Finset.Ico L_I U_I).card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ))|
            ≤ (m : ℝ) * 1 * (D.divisors.card : ℝ) := by
              refine mul_le_mul (mul_le_mul hd_le hμ (abs_nonneg _) (by positivity))
                hdisc (abs_nonneg _) (by positivity)
          _ = (D.divisors.card : ℝ) * (m : ℝ) := by ring
    _ = (D.divisors.card : ℝ) * (m : ℝ) * (m.divisors.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

end AlpogeAquilaCutoffGap
