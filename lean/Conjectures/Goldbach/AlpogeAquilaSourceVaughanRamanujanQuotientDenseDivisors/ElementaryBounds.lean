import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientDenseDivisors.KernelSplit

open Finset

namespace GoldbachDenseDivisors

noncomputable section

/-! ### Part 1: Divisor, log, harmonic, and interval discrepancy bounds -/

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

lemma rpow_prod_primeFactors {n : ℕ} (hn : n ≠ 0) (δ : ℝ) :
    ((n : ℝ) ^ δ) = ∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℝ) ^ δ) := by
  have hfac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    (Nat.prod_primeFactors_pow_factorization hn)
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
          Finset.prod_le_prod₀ (fun x hx => hf0 x (Finset.mem_of_mem_filter x hx))
            (fun x hx => hfin x (Finset.mem_of_mem_filter x hx) (Finset.mem_filter.mp hx).2)
      _ = B ^ (s.filter (· ∈ t)).card := by simp
  have h2 : ∏ x ∈ s.filter (· ∉ t), f x ≤ 1 := by
    calc ∏ x ∈ s.filter (· ∉ t), f x
        ≤ ∏ _x ∈ s.filter (· ∉ t), (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun x hx => hf0 x (Finset.mem_of_mem_filter x hx))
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
  rw [Nat.card_divisors hn0, Nat.cast_prod, rpow_prod_primeFactors hn0 δ,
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

lemma harmonic_sum_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using
    harmonic_le_one_add_log N

/-! ### Part 2: Residue counting on intervals and coprime discrepancy -/

private lemma card_Ico_mod_period (a q c : ℕ) (hq : 0 < q) (hc : c < q) :
    ((Finset.Ico a (a + q)).filter (fun r => r % q = c)).card = 1 := by
  have hrem : a % q < q := Nat.mod_lt a hq
  let r₀ := if a % q ≤ c then a + (c - a % q) else a + q + c - a % q
  have hr₀_mem : r₀ ∈ (Finset.Ico a (a + q)).filter (fun r => r % q = c) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]
    by_cases hle : a % q ≤ c
    · have hr0 : r₀ = a + (c - a % q) := ite_eq_left hle
      rw [hr0]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have heq : a + (c - a % q) = q * (a / q) + c := by
        have := Nat.div_add_mod a q; omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    · have hr0 : r₀ = a + q + c - a % q := ite_eq_right hle
      rw [hr0]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have heq : a + q + c - a % q = q * (a / q + 1) + c := by
        have := Nat.div_add_mod a q; rw [Nat.mul_add, mul_one]; omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  rw [Finset.card_eq_one]
  refine ⟨r₀, ?_⟩
  ext r
  simp only [Finset.mem_singleton]
  constructor
  · intro hr
    have hr' := Finset.mem_filter.mp hr
    have hr0' := Finset.mem_filter.mp hr₀_mem
    have hI := Finset.mem_Ico.mp hr'.1
    have hI0 := Finset.mem_Ico.mp hr0'.1
    have hmod : r % q = r₀ % q := hr'.2.trans hr0'.2.symm
    have h1 := Nat.div_add_mod r q
    have h2 := Nat.div_add_mod r₀ q
    have hdiv_eq : r / q = r₀ / q := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : q * (r / q) + q ≤ q * (r₀ / q) := by
          have : r / q + 1 ≤ r₀ / q := hlt
          nlinarith
        omega
      · have : q * (r₀ / q) + q ≤ q * (r / q) := by
          have : r₀ / q + 1 ≤ r / q := hgt
          nlinarith
        omega
    rw [← h1, ← h2, hdiv_eq, hmod]
  · rintro rfl; exact hr₀_mem

private lemma card_Ico_mod_multiples (L q c m : ℕ) (hq : 0 < q) (hc : c < q) :
    ((Finset.Ico L (L + m * q)).filter (fun r => r % q = c)).card = m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Ico L (L + (k + 1) * q) =
        Finset.Ico L (L + k * q) ∪ Finset.Ico (L + k * q) (L + k * q + q) := by
      have heq : L + (k + 1) * q = L + k * q + q := by ring
      rw [heq]
      exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hdisj : Disjoint (Finset.Ico L (L + k * q)) (Finset.Ico (L + k * q) (L + k * q + q)) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      have h1 := (Finset.mem_Ico.mp hr1).2
      have h2 := (Finset.mem_Ico.mp hr2).1
      omega
    rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _)),
        ih, card_Ico_mod_period _ q c hq hc]

private lemma abs_card_Ico_mod_sub_le (L U q c : ℕ) (hq : 0 < q) (hc : c < q) :
    |(((Finset.Ico L U).filter (fun r => r % q = c)).card : ℝ) -
      ((Finset.Ico L U).card : ℝ) / (q : ℝ)| ≤ 1 := by
  by_cases hLU : U ≤ L
  · have hemp : Finset.Ico L U = ∅ := Finset.Ico_eq_empty_of_le hLU
    rw [hemp]; simp
  · push Not at hLU
    let len := U - L
    let m := len / q
    let rem := len % q
    have hlen : len = m * q + rem := by rw [mul_comm]; exact (Nat.div_add_mod len q).symm
    have hrem : rem < q := Nat.mod_lt len hq
    have hU : U = L + m * q + rem := by omega
    have hsplit : Finset.Ico L U =
        Finset.Ico L (L + m * q) ∪ Finset.Ico (L + m * q) (L + m * q + rem) := by
      rw [hU]
      exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hdisj : Disjoint (Finset.Ico L (L + m * q))
        (Finset.Ico (L + m * q) (L + m * q + rem)) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      have h1 := (Finset.mem_Ico.mp hr1).2
      have h2 := (Finset.mem_Ico.mp hr2).1
      omega
    have hcard_eq : ((Finset.Ico L U).filter (fun r => r % q = c)).card =
        m + ((Finset.Ico (L + m * q) (L + m * q + rem)).filter (fun r => r % q = c)).card := by
      rw [hsplit, Finset.filter_union,
          Finset.card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _)),
          card_Ico_mod_multiples L q c m hq hc]
    have hrem_le : ((Finset.Ico (L + m * q) (L + m * q + rem)).filter (fun r => r % q = c)).card ≤ 1 := by
      have hsub : Finset.Ico (L + m * q) (L + m * q + rem) ⊆
          Finset.Ico (L + m * q) (L + m * q + q) :=
        Finset.Ico_subset_Ico_right (by omega)
      calc _ ≤ ((Finset.Ico (L + m * q) (L + m * q + q)).filter (fun r => r % q = c)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ hsub)
        _ = 1 := card_Ico_mod_period _ q c hq hc
    have hIcard : ((Finset.Ico L U).card : ℝ) / (q : ℝ) = (m : ℝ) + (rem : ℝ) / (q : ℝ) := by
      rw [Nat.card_Ico]
      change (len : ℝ) / (q : ℝ) = _
      rw [hlen]
      push_cast
      have hq0 : (q : ℝ) ≠ 0 := by positivity
      field_simp [hq0]
    rw [hcard_eq, hIcard]
    push_cast
    have hrem0 : (0 : ℝ) ≤ (rem : ℝ) / (q : ℝ) := by positivity
    have hrem1 : (rem : ℝ) / (q : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (q : ℝ))]
      exact_mod_cast le_of_lt hrem
    have hr0 : (0 : ℝ) ≤
        (((Finset.Ico (L + m * q) (L + m * q + rem)).filter (fun r => r % q = c)).card : ℝ) :=
      Nat.cast_nonneg _
    have hr1 : (((Finset.Ico (L + m * q) (L + m * q + rem)).filter (fun r => r % q = c)).card : ℝ) ≤ 1 := by
      exact_mod_cast hrem_le
    rw [abs_le]
    constructor <;> linarith

lemma coprime_indicator_sum_moebius (r D : ℕ) (hD : 1 ≤ D) :
    (if r.Coprime D then (1 : ℝ) else 0) =
      ∑ e ∈ D.divisors, if e ∣ r then (ArithmeticFunction.moebius e : ℝ) else 0 := by
  have hD0 : D ≠ 0 := by omega
  have hg0 : r.gcd D ≠ 0 := fun h0 => hD0 (Nat.gcd_eq_zero_iff.mp h0).2
  have hfilt : D.divisors.filter (fun e => e ∣ r) = (r.gcd D).divisors := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨heD, _⟩, her⟩; exact ⟨Nat.dvd_gcd her heD, hg0⟩
    · rintro ⟨heg, _⟩; exact ⟨⟨heg.trans (Nat.gcd_dvd_right r D), hD0⟩, heg.trans (Nat.gcd_dvd_left r D)⟩
  rw [← Finset.sum_filter, hfilt]
  have hcoe : (∑ e ∈ (r.gcd D).divisors, (ArithmeticFunction.moebius e : ℤ)) =
      if r.gcd D = 1 then 1 else 0 := by
    have h := congr_arg (fun f : ArithmeticFunction ℤ => f (r.gcd D))
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
    exact h
  have hreal : (∑ e ∈ (r.gcd D).divisors, (ArithmeticFunction.moebius e : ℝ)) =
      if r.gcd D = 1 then 1 else 0 := by exact_mod_cast hcoe
  exact hreal.symm

lemma totient_div_eq_sum_moebius_div (D : ℕ) (hD : 1 ≤ D) :
    (D.totient : ℝ) / (D : ℝ) =
      ∑ e ∈ D.divisors, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) := by
  have htot : (D.totient : ℝ) =
      ∑ r ∈ Finset.range D, if r.Coprime D then (1 : ℝ) else 0 := by
    have hdef : D.totient = ((Finset.range D).filter (fun r => r.Coprime D)).card := by
      rw [Nat.totient]
      congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_range, Nat.coprime_comm]
    rw [hdef, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hreal : (D.totient : ℝ) =
      ∑ e ∈ D.divisors, (ArithmeticFunction.moebius e : ℝ) * ((D / e : ℕ) : ℝ) := by
    rw [htot]
    have h1 : ∑ r ∈ Finset.range D, (if r.Coprime D then (1 : ℝ) else 0) =
        ∑ r ∈ Finset.range D,
          ∑ e ∈ D.divisors, if e ∣ r then (ArithmeticFunction.moebius e : ℝ) else 0 :=
      Finset.sum_congr rfl (fun r _ => coprime_indicator_sum_moebius r D hD)
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hed : e ∣ D := Nat.dvd_of_mem_divisors he
    have hepos : 0 < e := Nat.pos_of_mem_divisors he
    have hcard : ((Finset.range D).filter (fun r => e ∣ r)).card = D / e := by
      have hrng : Finset.range D = Finset.Ico 0 (0 + (D / e) * e) := by
        rw [zero_add, Nat.div_mul_cancel hed]; exact Finset.range_eq_Ico D
      rw [hrng]
      have hf : (Finset.Ico 0 (0 + (D / e) * e)).filter (fun r => e ∣ r) =
          (Finset.Ico 0 (0 + (D / e) * e)).filter (fun r => r % e = 0) := by
        ext r; simp only [Finset.mem_filter, Nat.dvd_iff_mod_eq_zero]
      rw [hf]
      exact card_Ico_mod_multiples 0 e 0 (D / e) hepos hepos
    exact_mod_cast hcard
  rw [hreal, Finset.sum_div]
  refine Finset.sum_congr rfl fun e he => ?_
  have hed : e ∣ D := Nat.dvd_of_mem_divisors he
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors he
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hmul : ((e : ℝ) * ((D / e : ℕ) : ℝ)) = (D : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hed
  rw [div_eq_div_iff (ne_of_gt hDpos) (ne_of_gt hepos)]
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
          ∑ e ∈ D.divisors, if e ∣ r then (ArithmeticFunction.moebius e : ℝ) else 0 :=
      Finset.sum_congr rfl fun r _ => coprime_indicator_sum_moebius r D hD
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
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
    refine Finset.sum_congr rfl fun e _ => ?_
    push_cast; ring
  rw [hcard, hmain, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ e ∈ D.divisors,
          |(ArithmeticFunction.moebius e : ℝ) *
            (((I.filter (fun r => e ∣ r ∧ r % d = b % d)).card : ℝ) -
              ((I.card : ℝ) / ((e * d : ℕ) : ℝ)))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))
        congr 1; ring
    _ ≤ ∑ _e ∈ D.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum fun e he => ?_
        have hepos : 0 < e := Nat.pos_of_mem_divisors he
        have hed : e ∣ D := Nat.dvd_of_mem_divisors he
        have hcop_ed : e.Coprime d := (hcop.coprime_dvd_right hed).symm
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
            have h1 : r ≡ crt.1 [MOD e] := (Nat.modEq_zero_iff_dvd.mpr her).trans crt.2.1.symm
            have h2 : r ≡ crt.1 [MOD d] := hrd.trans crt.2.2.symm
            exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_ed).mp ⟨h1, h2⟩
          · rintro ⟨hrI, hrc⟩
            refine ⟨hrI, ?_, ?_⟩
            · exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.of_mul_right d hrc).trans crt.2.1)
            · exact (Nat.ModEq.of_mul_left e hrc).trans crt.2.2
        rw [hfilt_eq, abs_mul]
        have hμ : |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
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
  push Not at hzero
  have hqv : 0 < q / v := Nat.pos_of_ne_zero hzero.1
  have htz : 0 < t / z := Nat.pos_of_ne_zero hzero.2
  have haq : 0 < a * q := Nat.mul_pos ha hq
  have hat : 0 < a * t := Nat.mul_pos ha ht
  refine ⟨max R (max (M / (q / v) + 1) (M / (t / z) + 1)),
          min (2 * R) (min ((N - 1) / (a * q) + 1) ((N - 1) / (a * t) + 1)), ?_⟩
  ext r
  simp only [Finset.mem_filter, Finset.mem_Ico, max_le_iff, lt_min_iff]
  have h1 : M < (q / v) * r ↔ M / (q / v) + 1 ≤ r := by
    rw [mul_comm, ← Nat.div_lt_iff_lt_mul hqv]; omega
  have h2 : M < (t / z) * r ↔ M / (t / z) + 1 ≤ r := by
    rw [mul_comm, ← Nat.div_lt_iff_lt_mul htz]; omega
  have h3 : a * r * q < N ↔ r < (N - 1) / (a * q) + 1 := by
    have hrw : a * r * q = r * (a * q) := by ring
    rw [hrw]
    have hlt : r * (a * q) < N ↔ r * (a * q) ≤ N - 1 := by omega
    rw [hlt, ← Nat.le_div_iff_mul_le haq]; omega
  have h4 : a * r * t < N ↔ r < (N - 1) / (a * t) + 1 := by
    have hrw : a * r * t = r * (a * t) := by ring
    rw [hrw]
    have hlt : r * (a * t) < N ↔ r * (a * t) ≤ N - 1 := by omega
    rw [hlt, ← Nat.le_div_iff_mul_le hat]; omega
  rw [h1, h2, h3, h4]
  tauto

/-! ### Part 3: CRT uniqueness and Vaughan divisor sum bound -/

lemma solve_unit_mod {n c : ℕ} (hn : 0 < n) (hc : n.Coprime c) (N : ℕ) :
    ∃ b : ℕ, c * b ≡ N [MOD n] := by
  let f : Fin n → Fin n := fun x => ⟨c * x.val % n, Nat.mod_lt _ hn⟩
  have hi : Function.Injective f := by
    intro x y h
    have e : c * x.val ≡ c * y.val [MOD n] := congrArg Fin.val h
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hc e).eq_of_lt_of_lt x.isLt y.isLt)
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hi (⟨N % n, Nat.mod_lt _ hn⟩ : Fin n)
  exact ⟨x.val, congrArg Fin.val hx⟩

lemma crt_exists_unique {N a q t k l : ℕ}
    (hk : 0 < k) (hl : 0 < l)
    (hkc : k.Coprime (a * q)) (hlc : l.Coprime (a * t))
    (hg : k.gcd l ∣ max q t - min q t) :
    ∃! b : ℕ, b ∈ crtRoots N a q t k l := by
  obtain ⟨x, hx⟩ := solve_unit_mod hk hkc N
  obtain ⟨y, hy⟩ := solve_unit_mod hl hlc N
  have compat : q ≡ t [MOD k.gcd l] := by
    rcases le_total q t with h | h
    · exact (Nat.modEq_iff_dvd' h).mpr (by simpa [min_eq_left h, max_eq_right h] using hg)
    · exact ((Nat.modEq_iff_dvd' h).mpr (by simpa [min_eq_right h, max_eq_left h] using hg)).symm
  have hxy : x ≡ y [MOD k.gcd l] := by
    have e : a * q * x ≡ a * t * y [MOD k.gcd l] :=
      (hx.of_dvd (Nat.gcd_dvd_left _ _)).trans (hy.of_dvd (Nat.gcd_dvd_right _ _)).symm
    exact Nat.ModEq.cancel_left_of_coprime (hkc.coprime_dvd_left (Nat.gcd_dvd_left _ _))
      (e.trans ((compat.mul_left a).mul_right y).symm)
  let z := Nat.chineseRemainder' hxy
  have hz := Nat.chineseRemainder'_lt_lcm hxy hk.ne' hl.ne'
  have zk : a * q * z.val ≡ N [MOD k] := (z.property.1.mul_left (a * q)).trans hx
  have zl : a * t * z.val ≡ N [MOD l] := (z.property.2.mul_left (a * t)).trans hy
  refine ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz, zk, zl⟩, ?_⟩
  intro c hc
  obtain ⟨hcr, ck, cl⟩ := Finset.mem_filter.mp hc
  have ek : a * q * c ≡ a * q * z.val [MOD k] := ck.trans zk.symm
  have el : a * t * c ≡ a * t * z.val [MOD l] := cl.trans zl.symm
  exact (Nat.mod_lcm (Nat.ModEq.cancel_left_of_coprime hkc ek)
    (Nat.ModEq.cancel_left_of_coprime hlc el)).eq_of_lt_of_lt (Finset.mem_range.mp hcr) hz

lemma crtRoots_eq_singleton {N a q t k l : ℕ}
    (hk : 0 < k) (hl : 0 < l)
    (hkc : k.Coprime (a * q)) (hlc : l.Coprime (a * t))
    (hg : k.gcd l ∣ max q t - min q t) :
    ∃ b : ℕ, b ∈ crtRoots N a q t k l ∧ crtRoots N a q t k l = {b} := by
  obtain ⟨b, hb, huniq⟩ := crt_exists_unique hk hl hkc hlc hg
  refine ⟨b, hb, ?_⟩
  ext x
  simp only [Finset.mem_singleton]
  exact ⟨huniq x, fun h => h ▸ hb⟩

lemma sum_y_dvd_w_le (M₂ N : ℕ) (hM₂ : 1 ≤ M₂) (hN : 3 ≤ N) :
    (∑ y ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun y : ℕ × ℕ =>
        y.1 * y.2 ≤ N ∧ M₂ ∣ y.1 * y.2),
      |w_fn y| / ((y.1 * y.2 : ℕ) : ℝ)) ≤
      (2 * (Real.log (N : ℝ)) ^ 2) / (M₂ : ℝ) := by
  have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  set YSet := ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun y : ℕ × ℕ =>
    y.1 * y.2 ≤ N ∧ M₂ ∣ y.1 * y.2)
  have hpart : ∑ y ∈ YSet, |w_fn y| / ((y.1 * y.2 : ℕ) : ℝ) =
      ∑ l ∈ (Finset.Icc 1 N).filter (fun l => M₂ ∣ l),
        ∑ y ∈ YSet.filter (fun y : ℕ × ℕ => y.1 * y.2 = l), |w_fn y| / (l : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : ℕ × ℕ => y.1 * y.2)
          (t := (Finset.Icc 1 N).filter (fun l => M₂ ∣ l))]
    · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun y hy => ?_
      rw [(Finset.mem_filter.mp hy).2]
    · intro y hy
      simp only [YSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hy ⊢
      exact ⟨⟨Nat.mul_pos hy.1.1.1 hy.1.2.1, hy.2.1⟩, hy.2.2⟩
  rw [hpart]
  have hinner : ∀ l ∈ (Finset.Icc 1 N).filter (fun l => M₂ ∣ l),
      (∑ y ∈ YSet.filter (fun y : ℕ × ℕ => y.1 * y.2 = l), |w_fn y| / (l : ℝ)) ≤
        Real.log (N : ℝ) / (l : ℝ) := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hstep1 : ∑ y ∈ YSet.filter (fun y : ℕ × ℕ => y.1 * y.2 = l), |w_fn y| ≤
        ∑ y ∈ YSet.filter (fun y : ℕ × ℕ => y.1 * y.2 = l), ArithmeticFunction.vonMangoldt y.2 := by
      refine Finset.sum_le_sum fun y _ => ?_
      unfold w_fn
      rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hμ : |(ArithmeticFunction.moebius y.1 : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := y.1)
      simpa using mul_le_mul_of_nonneg_right hμ ArithmeticFunction.vonMangoldt_nonneg
    have hinj : Set.InjOn (fun y : ℕ × ℕ => y.2) (YSet.filter (fun y : ℕ × ℕ => y.1 * y.2 = l)) := by
      intro y₁ hy₁ y₂ hy₂ heq
      have h1 : y₁.1 * y₁.2 = l := (Finset.mem_filter.mp hy₁).2
      have h2 : y₂.1 * y₂.2 = l := (Finset.mem_filter.mp hy₂).2
      have hy1_pos : 0 < y₁.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hy₁).1).1).2).1
      have h2' : y₂.1 * y₁.2 = l := by dsimp only at heq; rw [heq]; exact h2
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right hy1_pos (h1.trans h2'.symm)) heq
    have hsub : (YSet.filter (fun y : ℕ × ℕ => y.1 * y.2 = l)).image (fun y : ℕ × ℕ => y.2) ⊆
        l.divisors := by
      intro d hd
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
      exact Nat.mem_divisors.mpr ⟨⟨y.1, by rw [mul_comm]; exact (Finset.mem_filter.mp hy).2.symm⟩, by omega⟩
    calc _ ≤ ∑ y ∈ YSet.filter (fun y : ℕ × ℕ => y.1 * y.2 = l), ArithmeticFunction.vonMangoldt y.2 := hstep1
      _ = ∑ d ∈ (YSet.filter (fun y : ℕ × ℕ => y.1 * y.2 = l)).image (fun y : ℕ × ℕ => y.2),
            ArithmeticFunction.vonMangoldt d := (Finset.sum_image (fun _ ha _ hb h => hinj ha hb h)).symm
      _ ≤ ∑ d ∈ l.divisors, ArithmeticFunction.vonMangoldt d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = Real.log (l : ℝ) := ArithmeticFunction.vonMangoldt_sum
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by exact_mod_cast hl.1.1) (by exact_mod_cast hl.1.2)
  calc _ ≤ ∑ l ∈ (Finset.Icc 1 N).filter (fun l => M₂ ∣ l), Real.log (N : ℝ) / (l : ℝ) :=
        Finset.sum_le_sum hinner
    _ = Real.log (N : ℝ) * ∑ l ∈ (Finset.Icc 1 N).filter (fun l => M₂ ∣ l), (1 : ℝ) / (l : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
    _ = Real.log (N : ℝ) * ∑ q ∈ Finset.Icc 1 (N / M₂), (1 : ℝ) / ((M₂ * q : ℕ) : ℝ) := by
        congr 1
        refine Finset.sum_nbij' (· / M₂) (M₂ * ·) ?_ ?_ ?_ ?_ ?_
        · intro l hl
          obtain ⟨hlI, hMl⟩ := Finset.mem_filter.mp hl
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hlI
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hMl) hM₂, Nat.div_le_div_right h2⟩
        · intro q hq
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hq
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨Nat.mul_pos hM₂ h1, (Nat.le_div_iff_mul_le hM₂).mp h2 |> fun h => by rwa [mul_comm]⟩,
            dvd_mul_right M₂ q⟩
        · intro l hl; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hl).2
        · intro q _; exact Nat.mul_div_cancel_left q hM₂
        · intro l hl; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hl).2]
    _ = (Real.log (N : ℝ) / (M₂ : ℝ)) * ∑ q ∈ Finset.Icc 1 (N / M₂), (1 : ℝ) / (q : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by push_cast; ring
    _ ≤ (Real.log (N : ℝ) / (M₂ : ℝ)) * (1 + Real.log ((N / M₂ : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le (N / M₂)) (by positivity)
    _ ≤ (Real.log (N : ℝ) / (M₂ : ℝ)) * (2 * Real.log (N : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hle : Real.log ((N / M₂ : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
          rcases Nat.eq_zero_or_pos (N / M₂) with h0 | hp
          · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
          · exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast Nat.div_le_self N M₂)
        linarith
    _ = (2 * (Real.log (N : ℝ)) ^ 2) / (M₂ : ℝ) := by ring

/-! ### Part 4: Outer budget and Part I (`F_small_d`) complete bound -/

lemma A_fn_abs_le (N h U q v : ℕ) : |A_fn N h U q v| ≤ ((q / v).divisors.card : ℝ) := by
  unfold A_fn
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _d ∈ (q / v).divisors.filter _, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d _
      rw [abs_mul]
      have ha : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      have hb : |(ArithmeticFunction.moebius ((q / v) / d) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := (q / v) / d)
      simpa using mul_le_mul ha hb (abs_nonneg _) zero_le_one
    _ ≤ _ := by
      simpa using (show (((q / v).divisors.filter _).card : ℝ) ≤ ((q / v).divisors.card : ℝ) by
        exact_mod_cast Finset.card_filter_le _ _)

lemma outer_budget_R (N R : ℕ) (hR : 0 < R)
    (Q : Finset ℕ) (T V : ℕ → Finset ℕ) (A : ℕ → ℕ → ℝ)
    (F : ℕ → ℕ → ℕ → ℕ → ℝ) (J Z : ℝ)
    (hJ : 0 ≤ J) (hZ : 0 ≤ Z) (hQ : Q.card * R ≤ N)
    (hqn : ∀ q ∈ Q, q ≤ N) (hT : ∀ q ∈ Q, T q ⊆ Q)
    (hV : ∀ q ∈ Q, V q ⊆ q.divisors)
    (hτ : ∀ n ≤ N, (n.divisors.card : ℝ) ≤ J)
    (hA : ∀ q ∈ Q, ∀ v ∈ V q, |A q v| ≤ ((q / v).divisors.card : ℝ))
    (hF : ∀ q ∈ Q, ∀ t ∈ T q, ∀ v ∈ V q, ∀ z ∈ V t, |F q t v z| ≤ Z * (R : ℝ)) :
    |∑ q ∈ Q, ∑ t ∈ T q, ∑ v ∈ V q, ∑ z ∈ V t, A q v * A t z * F q t v z| ≤
      ((N : ℝ) ^ 2 / (R : ℝ)) * J ^ 4 * Z := by
  have hv (q : ℕ) (hq : q ∈ Q) : ((V q).card : ℝ) ≤ J :=
    (by exact_mod_cast Finset.card_le_card (hV q hq) :
      ((V q).card : ℝ) ≤ (q.divisors.card : ℝ)).trans (hτ q (hqn q hq))
  have ha (q : ℕ) (hq : q ∈ Q) (v : ℕ) (hv' : v ∈ V q) : |A q v| ≤ J :=
    (hA q hq v hv').trans (hτ _ ((Nat.div_le_self _ _).trans (hqn q hq)))
  let W : ℝ := J * J * (Z * (R : ℝ))
  have hw : 0 ≤ W := by dsimp [W]; positivity
  have hsum_card (S : Finset ℕ) (f : ℕ → ℝ) (M : ℝ) (hf : ∀ i ∈ S, |f i| ≤ M) :
      |∑ i ∈ S, f i| ≤ (S.card : ℝ) * M :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hf).trans (by simp))
  have hterm (q : ℕ) (hq : q ∈ Q) (t : ℕ) (ht : t ∈ T q)
      (v : ℕ) (hv' : v ∈ V q) (z : ℕ) (hz : z ∈ V t) :
      |A q v * A t z * F q t v z| ≤ W := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (ha q hq v hv') (ha t (hT q hq ht) z hz) (abs_nonneg _) hJ)
      (hF q hq t ht v hv' z hz) (abs_nonneg _) (mul_nonneg hJ hJ)
  have hzsum (q : ℕ) (hq : q ∈ Q) (t : ℕ) (ht : t ∈ T q) (v : ℕ) (hv' : v ∈ V q) :
      |∑ z ∈ V t, A q v * A t z * F q t v z| ≤ J * W :=
    (hsum_card _ _ _ (hterm q hq t ht v hv')).trans
      (mul_le_mul_of_nonneg_right (hv t (hT q hq ht)) hw)
  have hvsum (q : ℕ) (hq : q ∈ Q) (t : ℕ) (ht : t ∈ T q) :
      |∑ v ∈ V q, ∑ z ∈ V t, A q v * A t z * F q t v z| ≤ J * (J * W) :=
    (hsum_card _ _ _ (hzsum q hq t ht)).trans
      (mul_le_mul_of_nonneg_right (hv q hq) (mul_nonneg hJ hw))
  have htsum (q : ℕ) (hq : q ∈ Q) :
      |∑ t ∈ T q, ∑ v ∈ V q, ∑ z ∈ V t, A q v * A t z * F q t v z| ≤
        (Q.card : ℝ) * (J * (J * W)) := by
    apply (hsum_card _ _ _ (hvsum q hq)).trans
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hJ (mul_nonneg hJ hw))
    exact_mod_cast Finset.card_le_card (hT q hq)
  have hc : (Q.card : ℝ) * (R : ℝ) ≤ (N : ℝ) := by exact_mod_cast hQ
  have hr : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hqr : (Q.card : ℝ) ^ 2 * (R : ℝ) ≤ (N : ℝ) ^ 2 / (R : ℝ) := by
    rw [le_div_iff₀ hr]
    calc _ = ((Q.card : ℝ) * (R : ℝ)) ^ 2 := by ring
      _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hc 2
  calc
    _ ≤ (Q.card : ℝ) * ((Q.card : ℝ) * (J * (J * W))) := hsum_card _ _ _ htsum
    _ = (Q.card : ℝ) ^ 2 * (R : ℝ) * (J ^ 4 * Z) := by dsimp [W]; ring
    _ ≤ ((N : ℝ) ^ 2 / (R : ℝ)) * (J ^ 4 * Z) :=
        mul_le_mul_of_nonneg_right hqr (mul_nonneg (pow_nonneg hJ 4) hZ)
    _ = _ := by ring

/-- Weighted Vaughan pair sum with single `g / (k * l)` factor (saves `G₀` vs `g^2 / (k * l)`!). -/
lemma weighted_pairs_single_g (N G : ℕ) (hN : 3 ≤ N) (Z : ℝ) (hZ : 0 ≤ Z)
    (X : Finset (ℕ × ℕ)) (Y : ℕ × ℕ → Finset (ℕ × ℕ))
    (F : ℕ × ℕ → ℕ × ℕ → ℝ)
    (hX : X ⊆ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun x : ℕ × ℕ => x.1 * x.2 ≤ N))
    (hY : ∀ x ∈ X, Y x ⊆ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun y : ℕ × ℕ => y.1 * y.2 ≤ N))
    (hF : ∀ x ∈ X, ∀ y ∈ Y x,
      let k := x.1 * x.2
      let l := y.1 * y.2
      let g := k.gcd l
      g ∈ Finset.Icc 1 G ∧ |F x y| ≤ Z * ((g : ℝ) / ((k : ℝ) * (l : ℝ)))) :
    |∑ x ∈ X, ∑ y ∈ Y x, w_fn x * w_fn y * F x y| ≤
      Z * (1 + Real.log (G : ℝ)) * (2 * (Real.log (N : ℝ)) ^ 2) ^ 2 := by
  classical
  let T := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun x : ℕ × ℕ => x.1 * x.2 ≤ N
  let f : ℕ → ℕ × ℕ → ℝ := fun g x =>
    if g ∣ x.1 * x.2 then |w_fn x| / ((x.1 * x.2 : ℕ) : ℝ) else 0
  let H : ℝ := 2 * (Real.log (N : ℝ)) ^ 2
  have hf (g : ℕ) (x : ℕ × ℕ) : 0 ≤ f g x := by dsimp [f]; split <;> positivity
  have hsum (g : ℕ) (hg : g ∈ Finset.Icc 1 G) : (∑ x ∈ T, f g x) ≤ H / (g : ℝ) := by
    have hg₁ : 1 ≤ g := (Finset.mem_Icc.mp hg).1
    have hrew : ∑ x ∈ T, f g x = ∑ x ∈ T.filter (fun x => g ∣ x.1 * x.2),
        |w_fn x| / ((x.1 * x.2 : ℕ) : ℝ) := by
      dsimp only [f]
      rw [← Finset.sum_filter]
    rw [hrew]
    simpa only [T, H, Finset.filter_filter] using sum_y_dvd_w_le g N hg₁ hN
  have hterm (x : ℕ × ℕ) (hx : x ∈ X) (y : ℕ × ℕ) (hy : y ∈ Y x) :
      |w_fn x * w_fn y * F x y| ≤ ∑ g ∈ Finset.Icc 1 G, Z * (g : ℝ) * f g x * f g y := by
    let k := x.1 * x.2
    let l := y.1 * y.2
    let g := k.gcd l
    obtain ⟨hg, hb⟩ := hF x hx y hy
    calc
      _ = |w_fn x| * |w_fn y| * |F x y| := by simp only [abs_mul]
      _ ≤ |w_fn x| * |w_fn y| * (Z * ((g : ℝ) / ((k : ℝ) * (l : ℝ)))) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = Z * (g : ℝ) * f g x * f g y := by
          dsimp [f, k, l]
          rw [ite_eq_left (Nat.gcd_dvd_left (x.1 * x.2) (y.1 * y.2)),
              ite_eq_left (Nat.gcd_dvd_right (x.1 * x.2) (y.1 * y.2))]
          push_cast; ring
      _ ≤ _ := Finset.single_le_sum
          (fun j _ => mul_nonneg (mul_nonneg (mul_nonneg hZ (Nat.cast_nonneg j)) (hf j x)) (hf j y)) hg
  calc
    _ ≤ ∑ x ∈ X, ∑ y ∈ Y x, |w_fn x * w_fn y * F x y| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x ∈ X, ∑ y ∈ Y x, ∑ g ∈ Finset.Icc 1 G, Z * (g : ℝ) * f g x * f g y :=
      Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hterm x hx y hy
    _ ≤ ∑ x ∈ T, ∑ y ∈ T, ∑ g ∈ Finset.Icc 1 G, Z * (g : ℝ) * f g x * f g y := by
      calc
        _ ≤ ∑ x ∈ X, ∑ y ∈ T, ∑ g ∈ Finset.Icc 1 G, Z * (g : ℝ) * f g x * f g y :=
          Finset.sum_le_sum fun x hx =>
            Finset.sum_le_sum_of_subset_of_nonneg (hY x hx) fun y _ _ =>
              Finset.sum_nonneg fun g _ => by positivity
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hX fun x _ _ =>
          Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun g _ => by positivity
    _ = ∑ g ∈ Finset.Icc 1 G, Z * (g : ℝ) * (∑ x ∈ T, f g x) ^ 2 := by
      simp_rw [Finset.sum_comm (s := T) (t := Finset.Icc 1 G)]
      apply Finset.sum_congr rfl
      intro g _
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, pow_two, mul_assoc]
    _ ≤ ∑ g ∈ Finset.Icc 1 G, Z * (H ^ 2 * ((1 : ℝ) / (g : ℝ))) := by
      apply Finset.sum_le_sum
      intro g hg
      have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hg).1
      have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => hf g x) (hsum g hg) 2
      have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ Z * (g : ℝ) by positivity)
      refine hmul.trans_eq ?_
      field_simp [hgpos.ne']
    _ = Z * (∑ g ∈ Finset.Icc 1 G, (1 : ℝ) / (g : ℝ)) * H ^ 2 := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring
    _ ≤ _ := by
      gcongr
      exact harmonic_sum_le G

/-- Pointwise bound on `F_small_d` using `abs_coprime_mod_discrepancy_Ico_le`. -/
lemma abs_F_small_d_le (N a q t D k l R Y L_I U_I : ℕ) (B : ℝ)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hD : 1 ≤ D) (hY : 1 ≤ Y)
    (hklD : (k.lcm l).Coprime D) (hkq : k.Coprime (a * q)) (hlt : l.Coprime (a * t))
    (hgap : k.gcd l ∣ max q t - min q t)
    (hB : 0 ≤ B) (hDcard : (D.divisors.card : ℝ) ≤ B)
    (hτ : ∀ n : ℕ, 1 ≤ n → n ≤ k.lcm l → (n.divisors.card : ℝ) ≤ B) :
    |F_small_d N a q t D k l R Y (Finset.Ico L_I U_I)| ≤
      (B ^ 3 * ((R : ℝ) / (Y : ℝ))) * ((k.gcd l : ℝ) / ((k : ℝ) * (l : ℝ))) := by
  let s := k.lcm l
  let g := k.gcd l
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left l hk
  have hs : 1 ≤ s := Nat.lcm_pos hk hl
  have hgs : g ∣ s := (Nat.gcd_dvd_left k l).trans (Nat.dvd_lcm_left k l)
  have hsg : 1 ≤ s / g := Nat.div_pos (Nat.le_of_dvd hs hgs) hg
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  obtain ⟨b, _, hsing⟩ := crtRoots_eq_singleton hk hl hkq hlt hgap
  unfold F_small_d
  dsimp only
  change |(_ / ((s / g : ℕ) : ℝ))| ≤ _
  rw [hsing, Finset.sum_singleton, abs_div,
      show |((s / g : ℕ) : ℝ)| = ((s / g : ℕ) : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  have hsg_mul : ((s / g : ℕ) : ℝ) * (g : ℝ) ^ 2 = (k : ℝ) * (l : ℝ) := by
    have hh : (s / g) * g ^ 2 = k * l := by
      calc (s / g) * g ^ 2 = ((s / g) * g) * g := by ring
        _ = s * g := by rw [Nat.div_mul_cancel hgs]
        _ = k * l := by rw [mul_comm]; exact Nat.gcd_mul_lcm k l
    exact_mod_cast hh
  have hinner : |∑ m ∈ (s / g).divisors.filter (fun m =>
        R < g * m ^ 2 ∧ ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊ < exclusive (g * m) l ∧
          ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊ < exclusive (g * m) k),
      ∑ d ∈ m.divisors.filter (fun d => g * d ≤ R ∧ g * d * Y ≤ R),
        (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
          discTerm D g d b (Finset.Ico L_I U_I)| ≤
      B ^ 3 * ((R : ℝ) / ((g : ℝ) * (Y : ℝ))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    let Mset := (s / g).divisors.filter (fun m =>
      R < g * m ^ 2 ∧ ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊ < exclusive (g * m) l ∧
        ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊ < exclusive (g * m) k)
    have hMcard : (Mset.card : ℝ) ≤ B :=
      (by exact_mod_cast Finset.card_filter_le _ _ :
        (Mset.card : ℝ) ≤ ((s / g).divisors.card : ℝ)).trans
          (hτ (s / g) hsg (Nat.div_le_self s g))
    change ∑ m ∈ Mset, _ ≤ _
    calc
      _ ≤ ∑ m ∈ Mset, (B ^ 2 * ((R : ℝ) / ((g : ℝ) * (Y : ℝ)))) := by
        apply Finset.sum_le_sum
        intro m hm
        have hm_div := (Finset.mem_filter.mp hm).1
        have hm1 : 1 ≤ m := Nat.pos_of_mem_divisors hm_div
        have hms : m ∣ s / g := Nat.dvd_of_mem_divisors hm_div
        have hgms : g * m ∣ s := (Nat.dvd_div_iff_mul_dvd hgs).mp hms
        have hm_le : m ≤ s := Nat.le_of_dvd hs ((dvd_mul_left m g).trans hgms)
        let Dset := m.divisors.filter (fun d => g * d ≤ R ∧ g * d * Y ≤ R)
        have hmcard : (Dset.card : ℝ) ≤ B :=
          (by exact_mod_cast Finset.card_filter_le _ _ :
            (Dset.card : ℝ) ≤ (m.divisors.card : ℝ)).trans (hτ m hm1 hm_le)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        change ∑ d ∈ Dset, _ ≤ _
        calc
          _ ≤ ∑ _d ∈ Dset, (B * ((R : ℝ) / ((g : ℝ) * (Y : ℝ)))) := by
            apply Finset.sum_le_sum
            intro d hd
            obtain ⟨hd_div, _, hgdY⟩ := Finset.mem_filter.mp hd
            have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_div
            have hgd_dvd : g * d ∣ s := (Nat.mul_dvd_mul_left g (Nat.dvd_of_mem_divisors hd_div)).trans hgms
            have hgd_cop : (g * d).Coprime D := hklD.coprime_dvd_left hgd_dvd
            have hdisc : |discTerm D g d b (Finset.Ico L_I U_I)| ≤ (D.divisors.card : ℝ) := by
              unfold discTerm
              have hcast : ((D : ℝ) * (g : ℝ) * (d : ℝ)) = ((D : ℝ) * ((g * d : ℕ) : ℝ)) := by
                push_cast; ring
              rw [hcast]
              exact abs_coprime_mod_discrepancy_Ico_le L_I U_I D (g * d) b hD (Nat.mul_pos hg hd1) hgd_cop
            have hd_le : (d : ℝ) ≤ (R : ℝ) / ((g : ℝ) * (Y : ℝ)) := by
              rw [le_div_iff₀ (by positivity)]
              have : (g : ℝ) * (d : ℝ) * (Y : ℝ) ≤ (R : ℝ) := by exact_mod_cast hgdY
              linarith
            have hμ : |(ArithmeticFunction.moebius (m / d) : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m / d)
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
            calc
              _ ≤ ((R : ℝ) / ((g : ℝ) * (Y : ℝ))) * 1 * B :=
                mul_le_mul (mul_le_mul hd_le hμ (abs_nonneg _) (by positivity))
                  (hdisc.trans hDcard) (abs_nonneg _) (by positivity)
              _ = _ := by ring
          _ = (Dset.card : ℝ) * (B * ((R : ℝ) / ((g : ℝ) * (Y : ℝ)))) := by
            simp [nsmul_eq_mul]
          _ ≤ B * (B * ((R : ℝ) / ((g : ℝ) * (Y : ℝ)))) :=
            mul_le_mul_of_nonneg_right hmcard (by positivity)
          _ = _ := by ring
      _ = (Mset.card : ℝ) * (B ^ 2 * ((R : ℝ) / ((g : ℝ) * (Y : ℝ)))) := by
        simp [nsmul_eq_mul]
      _ ≤ B * (B ^ 2 * ((R : ℝ) / ((g : ℝ) * (Y : ℝ)))) :=
        mul_le_mul_of_nonneg_right hMcard (by positivity)
      _ = _ := by ring
  have hsg0 : (0 : ℝ) < ((s / g : ℕ) : ℝ) := by exact_mod_cast hsg
  have hg0 : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  refine (div_le_div_of_nonneg_right hinner hsg0.le).trans_eq ?_
  field_simp [hsg0.ne', hg0.ne', hYpos.ne', hk0.ne', hl0.ne']
  linear_combination -(B ^ 3 * (R : ℝ)) * hsg_mul

/-- Complete Part I (`F_small_d`) total outer bound: power saving `N^(-1/200000)`. -/
theorem small_d_total_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N →
      let L := Real.log (N : ℝ)
      let U := ⌊(N : ℝ) ^ (1 / 100 : ℝ)⌋₊
      let M := ⌊(N : ℝ) ^ (11 / 20 : ℝ)⌋₊
      let J := ⌊(N : ℝ) ^ (1 / 2000 : ℝ)⌋₊
      let K := ⌊(N : ℝ) ^ (1 / 250 : ℝ)⌋₊
      let G := ⌊(N : ℝ) ^ (1 / 10000 : ℝ)⌋₊
      let G₀ := ⌊(N : ℝ) ^ (1 / 20000 : ℝ)⌋₊
      let H := ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊
      let Y := ⌊(N : ℝ) ^ (1 / 100000 : ℝ)⌋₊
      ∀ a h V W R : ℕ, 1 ≤ a → 1 ≤ h → h ∣ a → a.Coprime N →
        (a : ℝ) ≤ L ^ 42 → (h : ℝ) ≤ L ^ 15 →
        L ^ 70 ≤ (V : ℝ) → V ≤ W → (W : ℝ) ≤ (N : ℝ) ^ (9 / 20 : ℝ) →
        1 ≤ R → (R : ℝ) ≤ (N : ℝ) ^ (51 / 100 : ℝ) →
        let Q : Finset ℕ := (Finset.Icc 1 ((N - 1) / (a * R))).filter (fun q : ℕ =>
          q.Coprime N ∧ (N : ℝ) ^ (49 / 100 : ℝ) < (q : ℝ))
        let VQ := fun q : ℕ => q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)
        |∑ q ∈ Q, ∑ t ∈ Q.filter (fun t => q.gcd t ≤ U ∧ (q + H < t ∨ t + H < q)),
          ∑ v ∈ VQ q, ∑ z ∈ VQ t,
            let I := (Finset.Ico R (2 * R)).filter (fun r : ℕ =>
              M < (q / v) * r ∧ M < (t / z) * r ∧ a * r * q < N ∧ a * r * t < N)
            ∑ x ∈ (S_fn N a q J).filter (fun x : ℕ × ℕ => K < x.1 * x.2),
              ∑ y ∈ (S_fn N a t J).filter (fun y : ℕ × ℕ =>
                K < y.1 * y.2 ∧ R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
                  (x.1 * x.2).gcd (y.1 * y.2) ≤ G₀ ∧
                  (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t),
                A_fn N h U q v * A_fn N h U t z * w_fn x * w_fn y *
                  F_small_d N a q t (h * N) (x.1 * x.2) (y.1 * y.2) R Y I| ≤
          C * ((N : ℝ) ^ 2 / (R : ℝ)) * (N : ℝ) ^ (-(1 / 200000 : ℝ)) := by
  set δ : ℝ := 1 / 100000000
  have hδ : 0 < δ := by norm_num [δ]
  obtain ⟨Kdiv, hKdiv, hDiv⟩ := card_divisors_le_const_rpow δ hδ
  set A : ℝ := Kdiv + 2 * (1 / δ) ^ 2 + 2
  have hKdiv_le_A : Kdiv ≤ A := by
    have h1 : 0 ≤ 2 * (1 / δ) ^ 2 := by positivity
    dsimp [A]; linarith
  have h2d_le_A : 2 * (1 / δ) ^ 2 ≤ A := by dsimp [A]; linarith
  have h1d_le_A : 1 + 1 / δ ≤ A := by
    have hsq : 0 ≤ (1 / δ - 1) ^ 2 := sq_nonneg _
    have h1 : 1 / δ ≤ (1 / δ) ^ 2 + 1 := by nlinarith
    have h2 : 0 ≤ (1 / δ) ^ 2 := sq_nonneg _
    dsimp [A]; linarith
  have hA1 : 1 ≤ A := by
    have h1 : 0 ≤ 2 * (1 / δ) ^ 2 := by positivity
    dsimp [A]; linarith
  refine ⟨2 * A ^ 10, by positivity, ?_⟩
  intro N hN L U M J K G G₀ H Y a h V W R ha hh hha _ _ hhL _ _ _ hR _ Q VQ
  have hN1 : 1 ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  have hNr1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNr0 : (0 : ℝ) < (N : ℝ) := by linarith
  set X := (N : ℝ) ^ δ
  have hX1 : 1 ≤ X := Real.one_le_rpow hNr1 hδ.le
  set B : ℝ := A * X ^ 16
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le hA1 (one_le_pow₀ hX1)
  have hB0 : 0 ≤ B := by linarith
  have hτ : ∀ n : ℕ, 1 ≤ n → n ≤ N ^ 16 → (n.divisors.card : ℝ) ≤ B := by
    intro n hn hlim
    calc
      (n.divisors.card : ℝ) ≤ Kdiv * (n : ℝ) ^ δ := hDiv n hn
      _ ≤ Kdiv * ((N : ℝ) ^ 16) ^ δ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlim) hδ.le) hKdiv.le
      _ = Kdiv * X ^ 16 := by
          dsimp [X]
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hNr0.le,
              ← Real.rpow_mul hNr0.le, mul_comm _ δ]
      _ ≤ B := mul_le_mul_of_nonneg_right hKdiv_le_A (by positivity)
  have hlog_bd : 2 * (Real.log (N : ℝ)) ^ 2 ≤ B := by
    have hl := log_le_inv_mul_rpow δ hδ hNr1
    calc 2 * (Real.log (N : ℝ)) ^ 2 ≤ 2 * ((1 / δ) * X) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hNr1) hl 2) (by norm_num)
      _ = (2 * (1 / δ) ^ 2) * X ^ 2 := by ring
      _ ≤ A * X ^ 16 := mul_le_mul h2d_le_A (pow_le_pow_right₀ hX1 (by norm_num))
          (by positivity) (by positivity)
  have hlogG_bd : 1 + Real.log (G₀ : ℝ) ≤ B := by
    have hG0_le : (G₀ : ℝ) ≤ (N : ℝ) :=
      (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hNr1 (by norm_num))
    have hlG : Real.log (G₀ : ℝ) ≤ Real.log (N : ℝ) := by
      rcases Nat.eq_zero_or_pos G₀ with h0 | hp
      · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_nonneg hNr1
      · exact Real.log_le_log (by exact_mod_cast hp) hG0_le
    have hl := log_le_inv_mul_rpow δ hδ hNr1
    have h1 : 1 + Real.log (N : ℝ) ≤ (1 + 1 / δ) * X := by
      rw [add_mul, one_mul]
      linarith
    calc 1 + Real.log (G₀ : ℝ) ≤ 1 + Real.log (N : ℝ) := by linarith
      _ ≤ (1 + 1 / δ) * X := h1
      _ ≤ A * X ^ 16 := mul_le_mul h1d_le_A (le_self_pow₀ hX1 (by decide : 16 ≠ 0))
          (by positivity) (by positivity)
  have hY1 : 1 ≤ Y := Nat.le_floor (Real.one_le_rpow hNr1 (by norm_num))
  have hY_ge : (N : ℝ) ^ (1 / 100000 : ℝ) / 2 ≤ (Y : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 100000 : ℝ) := Real.one_le_rpow hNr1 (by norm_num)
    have h2 : (N : ℝ) ^ (1 / 100000 : ℝ) - 1 < (Y : ℝ) := by
      have := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 100000 : ℝ)); linarith
    have h3 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY1
    linarith
  have hinvY : (1 : ℝ) / (Y : ℝ) ≤ 2 * (N : ℝ) ^ (-(1 / 100000 : ℝ)) := by
    rw [Real.rpow_neg hNr0.le]
    have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
    have hPpos : (0 : ℝ) < (N : ℝ) ^ (1 / 100000 : ℝ) := by positivity
    rw [div_le_iff₀ hYpos]
    have h1 : (N : ℝ) ^ (1 / 100000 : ℝ) ≤ 2 * (Y : ℝ) := by linarith
    calc (1 : ℝ) = ((N : ℝ) ^ (1 / 100000 : ℝ))⁻¹ * (N : ℝ) ^ (1 / 100000 : ℝ) :=
          (inv_mul_cancel₀ hPpos.ne').symm
      _ ≤ ((N : ℝ) ^ (1 / 100000 : ℝ))⁻¹ * (2 * (Y : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * ((N : ℝ) ^ (1 / 100000 : ℝ))⁻¹ * (Y : ℝ) := by ring
  let D := h * N
  have hD1 : 1 ≤ D := Nat.mul_pos hh hN1
  have hDN : D ≤ N ^ 16 := by
    have hLn : L ≤ (N : ℝ) := by
      change Real.log (N : ℝ) ≤ _
      linarith [Real.log_le_sub_one_of_pos hNr0]
    have hp : (h : ℝ) ≤ (N : ℝ) ^ 15 :=
      hhL.trans (pow_le_pow_left₀ (Real.log_nonneg hNr1) hLn 15)
    have hp' : h ≤ N ^ 15 := by exact_mod_cast hp
    exact (Nat.mul_le_mul_right N hp').trans_eq (by ring)
  have hDτ : (D.divisors.card : ℝ) ≤ B := hτ D hD1 hDN
  let T (q : ℕ) := Q.filter (fun t => q.gcd t ≤ U ∧ (q + H < t ∨ t + H < q))
  let I (q t v z : ℕ) := (Finset.Ico R (2 * R)).filter fun r =>
    M < (q / v) * r ∧ M < (t / z) * r ∧ a * r * q < N ∧ a * r * t < N
  let Xq (q : ℕ) := (S_fn N a q J).filter fun x => K < x.1 * x.2
  let Yqt (q t : ℕ) (x : ℕ × ℕ) := (S_fn N a t J).filter fun y =>
    K < y.1 * y.2 ∧ R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
      (x.1 * x.2).gcd (y.1 * y.2) ≤ G₀ ∧ (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t
  let FF (q t v z : ℕ) :=
    ∑ x ∈ Xq q, ∑ y ∈ Yqt q t x, w_fn x * w_fn y *
      F_small_d N a q t D (x.1 * x.2) (y.1 * y.2) R Y (I q t v z)
  have hQg : Q ⊆ Finset.Icc 1 ((N - 1) / (a * R)) := filter_subset _ _
  have hqR : Q.card * R ≤ N := by
    have hc : Q.card ≤ (N - 1) / (a * R) := by
      simpa [Nat.card_Icc] using Finset.card_le_card hQg
    calc Q.card * R ≤ ((N - 1) / (a * R)) * R := Nat.mul_le_mul_right _ hc
      _ ≤ ((N - 1) / (a * R)) * (a * R) :=
          Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_right R ha)
      _ ≤ N - 1 := Nat.div_mul_le_self _ _
      _ ≤ N := Nat.sub_le _ _
  have hqN (q : ℕ) (hq : q ∈ Q) : q ≤ N :=
    (Finset.mem_Icc.mp (hQg hq)).2.trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have hq1 (q : ℕ) (hq : q ∈ Q) : 1 ≤ q := (Finset.mem_Icc.mp (hQg hq)).1
  let XY := ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun x : ℕ × ℕ => x.1 * x.2 ≤ N)
  have hSX (q : ℕ) (x : ℕ × ℕ) (hx : x ∈ S_fn N a q J) :
      x ∈ XY ∧ 1 ≤ x.1 * x.2 ∧ x.1 * x.2 ≤ N ∧ (x.1 * x.2).Coprime (a * q * N) := by
    obtain ⟨hh', hxN, hc⟩ := Finset.mem_filter.mp hx
    obtain ⟨hf, hs⟩ := Finset.mem_product.mp hh'
    obtain ⟨hf₁, hf₂⟩ := Finset.mem_Icc.mp hf
    obtain ⟨hs₁, hs₂⟩ := Finset.mem_Icc.mp hs
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hf₂⟩, Finset.mem_Icc.mpr ⟨by omega, hs₂⟩⟩, hxN⟩,
      Nat.mul_pos (by omega) (by omega), hxN, hc⟩
  have hXV (q : ℕ) : Xq q ⊆ XY := fun x hx => (hSX q x (Finset.mem_filter.mp hx).1).1
  have hYV (q t : ℕ) (x : ℕ × ℕ) : Yqt q t x ⊆ XY :=
    fun y hy => (hSX t y (Finset.mem_filter.mp hy).1).1
  let Z : ℝ := 2 * B ^ 6 * (N : ℝ) ^ (-(1 / 100000 : ℝ))
  have hZ0 : 0 ≤ Z := by dsimp [Z]; positivity
  have hFF (q : ℕ) (hq : q ∈ Q) (t : ℕ) (ht : t ∈ T q)
      (v : ℕ) (_ : v ∈ VQ q) (z : ℕ) (_ : z ∈ VQ t) :
      |FF q t v z| ≤ Z * (R : ℝ) := by
    have htQ : t ∈ Q := (Finset.mem_filter.mp ht).1
    obtain ⟨L_I, U_I, hI⟩ := interval_I_is_Ico R M q v t z a N hN1 ha (hq1 q hq) (hq1 t htQ)
    have hp (x : ℕ × ℕ) (hx : x ∈ Xq q) (y : ℕ × ℕ) (hy : y ∈ Yqt q t x) :
        let k := x.1 * x.2
        let l := y.1 * y.2
        let g := k.gcd l
        g ∈ Finset.Icc 1 G₀ ∧
          |F_small_d N a q t D k l R Y (I q t v z)| ≤
            (B ^ 3 * ((R : ℝ) / (Y : ℝ))) * ((g : ℝ) / ((k : ℝ) * (l : ℝ))) := by
      obtain ⟨_, hk, hkN, hkco⟩ := hSX q x (Finset.mem_filter.mp hx).1
      obtain ⟨_, hl, hlN, hlco⟩ := hSX t y (Finset.mem_filter.mp hy).1
      obtain ⟨_, _, _, hgMax, hgap⟩ := Finset.mem_filter.mp hy
      refine ⟨Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left (y.1 * y.2) hk, hgMax⟩, ?_⟩
      have hkq : (x.1 * x.2).Coprime (a * q) := hkco.coprime_dvd_right (dvd_mul_right _ _)
      have hlt : (y.1 * y.2).Coprime (a * t) := hlco.coprime_dvd_right (dvd_mul_right _ _)
      have hkD : (x.1 * x.2).Coprime D :=
        hkco.coprime_dvd_right (Nat.mul_dvd_mul_right (hha.trans (dvd_mul_right _ _)) N)
      have hlD : (y.1 * y.2).Coprime D :=
        hlco.coprime_dvd_right (Nat.mul_dvd_mul_right (hha.trans (dvd_mul_right _ _)) N)
      have hklD : ((x.1 * x.2).lcm (y.1 * y.2)).Coprime D :=
        (hkD.mul_left hlD).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
      have hklN : (x.1 * x.2).lcm (y.1 * y.2) ≤ N ^ 16 :=
        (Nat.le_of_dvd (Nat.mul_pos hk hl) (Nat.lcm_dvd_mul _ _)).trans
          ((Nat.mul_le_mul hkN hlN).trans (by
            simpa [pow_two] using Nat.pow_le_pow_right hN1 (by decide : 2 ≤ 16)))
      change |F_small_d N a q t D (x.1 * x.2) (y.1 * y.2) R Y (I q t v z)| ≤ _
      change I q t v z = Finset.Ico L_I U_I at hI
      rw [hI]
      exact abs_F_small_d_le N a q t D (x.1 * x.2) (y.1 * y.2) R Y L_I U_I B
        hk hl hD1 hY1 hklD hkq hlt hgap hB0 hDτ
        (fun n hn hnkl => hτ n hn (hnkl.trans hklN))
    have hwp := weighted_pairs_single_g N G₀ hN3 (B ^ 3 * ((R : ℝ) / (Y : ℝ)))
      (by positivity) (Xq q) (Yqt q t)
      (fun x y => F_small_d N a q t D (x.1 * x.2) (y.1 * y.2) R Y (I q t v z))
      (hXV q) (fun x _ => hYV q t x) hp
    calc |FF q t v z|
        ≤ (B ^ 3 * ((R : ℝ) / (Y : ℝ))) * (1 + Real.log (G₀ : ℝ)) *
            (2 * (Real.log (N : ℝ)) ^ 2) ^ 2 := hwp
      _ ≤ (B ^ 3 * ((R : ℝ) * (2 * (N : ℝ) ^ (-(1 / 100000 : ℝ))))) * B * B ^ 2 := by
          have hRY : (R : ℝ) / (Y : ℝ) ≤ (R : ℝ) * (2 * (N : ℝ) ^ (-(1 / 100000 : ℝ))) := by
            rw [div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_left hinvY (Nat.cast_nonneg R)
          have h1 : B ^ 3 * ((R : ℝ) / (Y : ℝ)) ≤
              B ^ 3 * ((R : ℝ) * (2 * (N : ℝ) ^ (-(1 / 100000 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hRY (by positivity)
          have h2 : (2 * (Real.log (N : ℝ)) ^ 2) ^ 2 ≤ B ^ 2 :=
            pow_le_pow_left₀ (by positivity) hlog_bd 2
          exact mul_le_mul (mul_le_mul h1 hlogG_bd (by
            have : 0 ≤ Real.log (G₀ : ℝ) := Real.log_natCast_nonneg G₀
            linarith) (by positivity)) h2 (by positivity) (by positivity)
      _ = Z * (R : ℝ) := by dsimp [Z]; ring
  have hmain := outer_budget_R N R hR Q T VQ (A_fn N h U) FF B Z hB0 hZ0 hqR hqN
    (fun _ _ => filter_subset _ _) (fun _ _ => filter_subset _ _)
    (fun n hn => by
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simpa using hB0
      · exact hτ n hn0 (hn.trans (Nat.le_self_pow (by decide) N)))
    (fun q _ v _ => A_fn_abs_le N h U q v) hFF
  have heq :
      (∑ q ∈ Q, ∑ t ∈ T q, ∑ v ∈ VQ q, ∑ z ∈ VQ t,
        ∑ x ∈ Xq q, ∑ y ∈ Yqt q t x,
          A_fn N h U q v * A_fn N h U t z * w_fn x * w_fn y *
            F_small_d N a q t D (x.1 * x.2) (y.1 * y.2) R Y (I q t v z)) =
      ∑ q ∈ Q, ∑ t ∈ T q, ∑ v ∈ VQ q, ∑ z ∈ VQ t,
        A_fn N h U q v * A_fn N h U t z * FF q t v z := by
    apply Finset.sum_congr rfl; intro q _
    apply Finset.sum_congr rfl; intro t _
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro z _
    dsimp only [FF]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    ring
  change |∑ q ∈ Q, ∑ t ∈ T q, ∑ v ∈ VQ q, ∑ z ∈ VQ t,
      ∑ x ∈ Xq q, ∑ y ∈ Yqt q t x,
        A_fn N h U q v * A_fn N h U t z * w_fn x * w_fn y *
          F_small_d N a q t D (x.1 * x.2) (y.1 * y.2) R Y (I q t v z)| ≤ _
  rw [heq]
  apply hmain.trans
  have hpow : B ^ 10 * (N : ℝ) ^ (-(1 / 100000 : ℝ)) ≤ A ^ 10 * (N : ℝ) ^ (-(1 / 200000 : ℝ)) := by
    dsimp [B, X]
    rw [mul_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 : (((N : ℝ) ^ δ) ^ 16) ^ 10 = (N : ℝ) ^ (δ * 160) := by
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hNr0.le]
      norm_num
    rw [h1, ← Real.rpow_add hNr0]
    exact Real.rpow_le_rpow_of_exponent_le hNr1 (by norm_num [δ])
  calc ((N : ℝ) ^ 2 / (R : ℝ)) * B ^ 4 * Z
      = ((N : ℝ) ^ 2 / (R : ℝ)) * (2 * (B ^ 10 * (N : ℝ) ^ (-(1 / 100000 : ℝ)))) := by
        dsimp [Z]; ring
    _ ≤ ((N : ℝ) ^ 2 / (R : ℝ)) * (2 * (A ^ 10 * (N : ℝ) ^ (-(1 / 200000 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)
    _ = (2 * A ^ 10) * ((N : ℝ) ^ 2 / (R : ℝ)) * (N : ℝ) ^ (-(1 / 200000 : ℝ)) := by ring

end

end GoldbachDenseDivisors
