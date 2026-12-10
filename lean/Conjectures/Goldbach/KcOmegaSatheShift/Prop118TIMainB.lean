import Mathlib
import Conjectures.Goldbach.KcOmegaSatheShift.Spec
import Conjectures.Goldbach.KcOmegaSatheShift.Prop118TypeIRed
import Conjectures.Goldbach.KcOmegaSatheShift.Prop118TypeIAux
import Conjectures.Goldbach.KcOmegaSatheShift.Prop118TIMainA
import Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB

/-!
# Proof of shifted `TIMain`: the Type I main-term asymptotic

Combines `Prop118TIMainA` (`core_bound`), truncated twin-prime constant bounds (`C2_bounds`),
and rough totient approximation at fixed nonzero shift `b` to prove `tiMain_proof : TIMain`.
-/

namespace KcSatheShift
namespace TIM

noncomputable section

open Finset Filter
open scoped BigOperators Classical Topology

/-! ## Local factors of `C2` -/

def tC (n : ℕ) : ℝ := if Nat.Prime n ∧ 2 < n then 1 - 1 / ((n : ℝ) - 1) ^ 2 else 1

lemma C2_eq_tprod : C2 = ∏' n, tC n := rfl

lemma tC_bounds (n : ℕ) : 0 ≤ tC n ∧ tC n ≤ 1 := by
  unfold tC
  split_ifs with h
  · have h3 : (3 : ℝ) ≤ n := by exact_mod_cast h.2
    have h4 : (4 : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := by nlinarith
    have h5 : 1 / ((n : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    have h6 : 0 ≤ 1 / ((n : ℝ) - 1) ^ 2 := by positivity
    constructor <;> linarith
  · norm_num

lemma one_sub_tC_le (n : ℕ) (hn : 3 ≤ n) :
    1 - tC n ≤ 1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1) := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have e : 1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1) = 1 / (((n : ℝ) - 2) * ((n : ℝ) - 1)) := by
    rw [div_sub_div _ _ (by linarith) (by linarith)]; congr 1; ring
  rw [e]
  unfold tC
  split_ifs
  · have : 1 / ((n : ℝ) - 1) ^ 2 ≤ 1 / (((n : ℝ) - 2) * ((n : ℝ) - 1)) :=
      one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    linarith
  · simp only [sub_self]
    have : (0 : ℝ) < ((n : ℝ) - 2) * ((n : ℝ) - 1) := by nlinarith
    positivity

lemma tC_multipliable : Multipliable tC := by
  have hf : Summable (fun n : ℕ => tC n - 1) := by
    refine Summable.of_norm_bounded ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 4)
      (fun n => ?_)
    unfold tC
    split_ifs with h
    · have h3 : (3 : ℝ) ≤ n := by exact_mod_cast h.2
      rw [show 1 - 1 / ((n : ℝ) - 1) ^ 2 - 1 = -(1 / ((n : ℝ) - 1) ^ 2) by ring, norm_neg,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [show (4 : ℝ) * ((n : ℝ) ^ 2)⁻¹ = 1 / ((n : ℝ) ^ 2 / 4) by field_simp]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    · simp only [sub_self, norm_zero]; positivity
  have := Real.multipliable_one_add_of_summable hf
  simpa using this

lemma trunc_tC (Z : ℕ) (hZ : 3 ≤ Z) (n : ℕ) (hn : Z + 1 ≤ n) :
    (∏ k ∈ range (Z + 1), tC k) * (1 - 1 / ((Z : ℝ) - 1) + 1 / ((n : ℝ) - 2)) ≤
      ∏ k ∈ range n, tC k ∧ ∏ k ∈ range n, tC k ≤ ∏ k ∈ range (Z + 1), tC k := by
  set C := ∏ k ∈ range (Z + 1), tC k
  have hC0 : 0 ≤ C := prod_nonneg fun k _ => (tC_bounds k).1
  have hZ3 : (3 : ℝ) ≤ Z := by exact_mod_cast hZ
  induction n, hn using Nat.le_induction with
  | base =>
    push_cast
    constructor
    · apply le_of_eq; rw [show (Z : ℝ) + 1 - 2 = Z - 1 by ring]; ring
    · exact le_rfl
  | succ n hn ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [prod_range_succ]
    have hn3 : 3 ≤ n := by omega
    have hn' : (Z : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have ht := tC_bounds n
    have hd := one_sub_tC_le n hn3
    have hPn0 : 0 ≤ ∏ k ∈ range n, tC k := prod_nonneg fun k _ => (tC_bounds k).1
    have ha1 : 1 / ((n : ℝ) - 2) ≤ 1 / ((Z : ℝ) - 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have ha2 : 1 / ((Z : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have ha3 : 0 ≤ 1 / ((n : ℝ) - 2) := by
      have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      positivity
    set a := 1 - 1 / ((Z : ℝ) - 1) + 1 / ((n : ℝ) - 2)
    have ha0 : 0 ≤ a := by linarith
    have ha1' : a ≤ 1 := by linarith
    constructor
    · push_cast
      have e : (n : ℝ) + 1 - 2 = (n : ℝ) - 1 := by ring
      rw [e]
      calc C * (1 - 1 / ((Z : ℝ) - 1) + 1 / ((n : ℝ) - 1)) ≤ C * (a * tC n) := by
            apply mul_le_mul_of_nonneg_left _ hC0
            nlinarith
        _ = (C * a) * tC n := by ring
        _ ≤ (∏ k ∈ range n, tC k) * tC n := mul_le_mul_of_nonneg_right ih1 ht.1
    · calc (∏ k ∈ range n, tC k) * tC n ≤ (∏ k ∈ range n, tC k) * 1 :=
            mul_le_mul_of_nonneg_left ht.2 hPn0
        _ ≤ C := by linarith

lemma C2_bounds (Z : ℕ) (hZ : 3 ≤ Z) :
    (∏ k ∈ range (Z + 1), tC k) * (1 - 1 / ((Z : ℝ) - 1)) ≤ C2 ∧ C2 ≤ ∏ k ∈ range (Z + 1), tC k := by
  have ht := tC_multipliable.hasProd.tendsto_prod_nat
  rw [← C2_eq_tprod] at ht
  have hev : ∀ᶠ n in atTop, Z + 1 ≤ n := eventually_ge_atTop _
  have hC0 : 0 ≤ ∏ k ∈ range (Z + 1), tC k := prod_nonneg fun k _ => (tC_bounds k).1
  constructor
  · refine ge_of_tendsto ht (hev.mono fun n hn => ?_)
    have h := (trunc_tC Z hZ n hn).1
    have : 0 ≤ 1 / ((n : ℝ) - 2) := by
      have : (Z : ℝ) + 1 ≤ n := by exact_mod_cast hn
      have h3 : (3 : ℝ) ≤ Z := by exact_mod_cast hZ
      have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      positivity
    nlinarith
  · exact le_of_tendsto ht (hev.mono fun n hn => (trunc_tC Z hZ n hn).2)

/-! ## Elementary exponential-vs-polynomial decay and product helpers -/

lemma ev_rpow_le_exp_rpow (B c α : ℝ) (hc : 0 < c) (hα : 0 < α) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → L ^ B ≤ Real.exp (c * L ^ α) := by
  set M : ℝ := max B 0 + 1
  have hM0 : 0 < M := by positivity
  set n : ℕ := Nat.ceil (M / α)
  have hnα : M ≤ (n : ℝ) * α := by
    have h1 : M / α ≤ (n : ℝ) := Nat.le_ceil _
    rwa [div_le_iff₀ hα] at h1
  set L₀ : ℝ := max 1 ((n.factorial : ℝ) / c ^ n)
  refine ⟨L₀, le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL0 : 0 < L := by linarith
  have hLfac : (n.factorial : ℝ) / c ^ n ≤ L := le_trans (le_max_right _ _) hL
  have hexp : (c * L ^ α) ^ n / (n.factorial : ℝ) ≤ Real.exp (c * L ^ α) :=
    Real.pow_div_factorial_le_exp _ (by positivity) n
  have hpow : L ^ M ≤ (L ^ α) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, mul_comm]
    exact Real.rpow_le_rpow_of_exponent_le hL1 hnα
  have hB1 : L ^ B * L ≤ L ^ M := by
    rw [show L ^ B * L = L ^ (B + 1) by rw [Real.rpow_add_one hL0.ne']]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [le_max_left B 0])
  have hc1 : (n.factorial : ℝ) ≤ c ^ n * L := by
    rw [div_le_iff₀ (by positivity)] at hLfac; linarith
  have hstep : L ^ B ≤ c ^ n * L ^ M / (n.factorial : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have hLBM : L ^ B * (c ^ n * L) ≤ c ^ n * L ^ M := by
      have := mul_le_mul_of_nonneg_left hB1 (by positivity : 0 ≤ c ^ n)
      linarith
    have h1 := mul_le_mul_of_nonneg_left hc1 (Real.rpow_nonneg hL0.le B)
    linarith
  calc L ^ B ≤ c ^ n * L ^ M / (n.factorial : ℝ) := hstep
    _ ≤ c ^ n * (L ^ α) ^ n / (n.factorial : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (c * L ^ α) ^ n / (n.factorial : ℝ) := by rw [mul_pow]
    _ ≤ Real.exp (c * L ^ α) := hexp

lemma ev_log_ge_real (L₀ : ℝ) : ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → L₀ ≤ Real.log (x : ℝ) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop L₀))
  exact ⟨x₀, fun x hx => hx₀ x hx⟩

lemma prod_le_one_real {α : Type*} (s : Finset α) (f : α → ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ s, f x ≤ 1) : ∏ x ∈ s, f x ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ x ∈ s, 0 ≤ f x := fun x hx => h0 x (Finset.mem_insert_of_mem hx)
    have hs1 : ∀ x ∈ s, f x ≤ 1 := fun x hx => h1 x (Finset.mem_insert_of_mem hx)
    have hps := ih hs0 hs1
    have hps0 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg hs0
    nlinarith

lemma prod_le_prod_subset_real {α : Type*} {s t : Finset α} (hsub : s ⊆ t) (f : α → ℝ)
    (h0 : ∀ x ∈ t, 0 ≤ f x) (h1 : ∀ x ∈ t, f x ≤ 1) :
    ∏ x ∈ t, f x ≤ ∏ x ∈ s, f x := by
  rw [← Finset.prod_sdiff hsub]
  have hp1 : ∏ x ∈ t \ s, f x ≤ 1 :=
    prod_le_one_real (t \ s) f (fun x hx => h0 x (Finset.mem_sdiff.mp hx).1)
      (fun x hx => h1 x (Finset.mem_sdiff.mp hx).1)
  have hps : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg (fun x hx => h0 x (hsub hx))
  nlinarith

lemma prod_le_prod_real {α : Type*} (s : Finset α) (f g : α → ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ x ∈ s, 0 ≤ f x := fun x hx => h0 x (Finset.mem_insert_of_mem hx)
    have hs1 : ∀ x ∈ s, f x ≤ g x := fun x hx => h1 x (Finset.mem_insert_of_mem hx)
    exact mul_le_mul ha1 (ih hs0 hs1) (Finset.prod_nonneg hs0) (le_trans ha0 ha1)

lemma abs_moebius_le_one (d : ℕ) : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  by_cases h : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

/-! ## Rough totient approximation -/

lemma totient_eq_mul_prod (d : ℕ) :
    (Nat.totient d : ℝ) = (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hid := Nat.totient_mul_prod_primeFactors d
  have hpos : ∀ p ∈ d.primeFactors, (0 : ℝ) < p := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hcast : (Nat.totient d : ℝ) * ∏ p ∈ d.primeFactors, (p : ℝ) =
      (d : ℝ) * ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) hid
    push_cast at this
    rw [this]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have hPpos : 0 < ∏ p ∈ d.primeFactors, (p : ℝ) := Finset.prod_pos hpos
  have hratio : ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) =
      (∏ p ∈ d.primeFactors, (p : ℝ)) * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp; field_simp [(hpos p hp).ne']
  rw [hratio] at hcast
  exact mul_right_cancel₀ hPpos.ne' (by rw [hcast]; ring)

lemma inv_totient_sub_inv_le (z : ℝ) (hz : 0 < z) (d : ℕ) (hd : 1 ≤ d)
    (hr : ∀ p ∈ d.primeFactors, z < (p : ℝ)) (hω : (d.primeFactors.card : ℝ) ≤ z / 2) :
    |(1 : ℝ) / (Nat.totient d : ℝ) - 1 / (d : ℝ)| ≤
      (2 * (d.primeFactors.card : ℝ) / z) / (d : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hφpos : (0 : ℝ) < Nat.totient d := by exact_mod_cast (Nat.totient_pos.mpr (by omega))
  have hφle : (Nat.totient d : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
  have hge0 : 0 ≤ (1 : ℝ) / (Nat.totient d : ℝ) - 1 / (d : ℝ) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hφpos hφle)
  rw [abs_of_nonneg hge0]
  have hsum : ∑ p ∈ d.primeFactors, (1 / (p : ℝ)) ≤ (d.primeFactors.card : ℝ) / z := by
    calc ∑ p ∈ d.primeFactors, (1 / (p : ℝ)) ≤ ∑ _p ∈ d.primeFactors, (1 / z) := by
          apply Finset.sum_le_sum; intro p hp
          exact one_div_le_one_div_of_le hz (hr p hp).le
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hprod := one_sub_sum_le_prod d.primeFactors (fun p => 1 / (p : ℝ)) (by
    intro p hp
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact h1⟩)
  have hdiff : (d : ℝ) - (Nat.totient d : ℝ) ≤ (d : ℝ) * ((d.primeFactors.card : ℝ) / z) := by
    rw [totient_eq_mul_prod]
    have h1 : 1 - ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) ≤ (d.primeFactors.card : ℝ) / z := by
      linarith
    calc (d : ℝ) - (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))
        = (d : ℝ) * (1 - ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))) := by ring
      _ ≤ (d : ℝ) * ((d.primeFactors.card : ℝ) / z) :=
          mul_le_mul_of_nonneg_left h1 hd0.le
  have h2φ : (d : ℝ) ≤ 2 * (Nat.totient d : ℝ) :=
    le_two_mul_totient z hz d (by omega) hr hω
  have hinv : (1 : ℝ) / (Nat.totient d : ℝ) ≤ 2 / (d : ℝ) := by
    rw [div_le_div_iff₀ hφpos hd0]; linarith
  calc (1 : ℝ) / (Nat.totient d : ℝ) - 1 / (d : ℝ)
      = ((d : ℝ) - (Nat.totient d : ℝ)) / ((Nat.totient d : ℝ) * (d : ℝ)) := by
          field_simp [hφpos.ne', hd0.ne']
    _ ≤ ((d : ℝ) * ((d.primeFactors.card : ℝ) / z)) / ((Nat.totient d : ℝ) * (d : ℝ)) :=
          div_le_div_of_nonneg_right hdiff (by positivity)
    _ = ((d.primeFactors.card : ℝ) / z) * (1 / (Nat.totient d : ℝ)) := by
          field_simp [hφpos.ne', hd0.ne']
    _ ≤ ((d.primeFactors.card : ℝ) / z) * (2 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (2 * (d.primeFactors.card : ℝ) / z) / (d : ℝ) := by ring

/-! ## Prime set `P0` and `coP` bridge at shift modulus `h = |b|` -/

def P0 (z : ℝ) (h m : ℕ) : Finset ℕ :=
  (Finset.range (Nat.floor z + 1)).filter Nat.Prime ∪ (m * h).primeFactors

lemma mem_P0_iff {z : ℝ} (hz : 0 ≤ z) {h m p : ℕ} (hmh : m * h ≠ 0) :
    p ∈ P0 z h m ↔ p.Prime ∧ ((p : ℝ) ≤ z ∨ p ∣ m * h) := by
  unfold P0
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
    · exact ⟨h2, Or.inl ((Nat.le_floor_iff hz).mp (by omega))⟩
    · exact ⟨h1, Or.inr h2⟩
  · rintro ⟨hp, h1 | h2⟩
    · left; exact ⟨by have := Nat.le_floor h1; omega, hp⟩
    · right; exact ⟨hp, h2, hmh⟩

lemma coP_P0_iff_pos {z : ℝ} (hz : 0 ≤ z) {h m d : ℕ} (hd : 1 ≤ d) (hmh : m * h ≠ 0) :
    coP (P0 z h m) d ↔ (∀ p ∈ d.primeFactors, z < (p : ℝ)) ∧ Nat.Coprime d (m * h) := by
  unfold coP
  constructor
  · intro hco
    refine ⟨fun p hp => ?_, ?_⟩
    · have hnot := hco p hp
      rw [mem_P0_iff hz hmh] at hnot
      have hpP := Nat.prime_of_mem_primeFactors hp
      by_contra hle; push Not at hle
      exact hnot ⟨hpP, Or.inl hle⟩
    · rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpd1 : p ∣ d := dvd_trans hpd (Nat.gcd_dvd_left d (m * h))
      have hpd2 : p ∣ m * h := dvd_trans hpd (Nat.gcd_dvd_right d (m * h))
      have hmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd1, by omega⟩
      exact hco p hmem ((mem_P0_iff hz hmh).mpr ⟨hp, Or.inr hpd2⟩)
  · rintro ⟨h1, h2⟩ p hp hmem
    rw [mem_P0_iff hz hmh] at hmem
    rcases hmem.2 with hle | hdv
    · linarith [h1 p hp]
    · have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hp1 : p ∣ 1 := h2.gcd_eq_one ▸ Nat.dvd_gcd hpd hdv
      exact hmem.1.one_lt.ne' (Nat.dvd_one.mp hp1)

lemma nuz_eq_Rr_mul_mu (x d : ℕ) (hd : 1 ≤ d) :
    nuz x d = Rr (zcut x) d * (ArithmeticFunction.moebius d : ℝ) := by
  unfold nuz Rr
  by_cases hd1 : d = 1
  · subst hd1; simp
  · have hiff : zcut x < (d.minFac : ℝ) ↔ ∀ p ∈ d.primeFactors, zcut x < (p : ℝ) := by
      constructor
      · intro h p hp
        have hle : d.minFac ≤ p :=
          Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
            (Nat.dvd_of_mem_primeFactors hp)
        exact lt_of_lt_of_le h (by exact_mod_cast hle)
      · intro h
        have hmem : d.minFac ∈ d.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hd1, Nat.minFac_dvd d, by omega⟩
        exact h d.minFac hmem
    simp only [hd1, false_or]
    by_cases hc : ∀ p ∈ d.primeFactors, zcut x < (p : ℝ)
    · rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.mpr hc) h),
        ite_eq_left_iff.mpr (fun h => absurd hc h), one_mul]
    · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hc),
        ite_eq_right_iff.mpr (fun h => absurd h hc), zero_mul]

lemma even_mul_int_iff (b : ℤ) (m : ℕ) : Even (b * (m : ℤ)) ↔ Even (Int.natAbs b * m) := by
  rw [even_iff_two_dvd, even_iff_two_dvd]
  have h1 : (2 : ℤ) ∣ b * (m : ℤ) ↔ 2 ∣ Int.natAbs (b * (m : ℤ)) := Int.ofNat_dvd_left
  rw [h1, Int.natAbs_mul, Int.natAbs_natCast]

/-! ## Euler product identity for `Vz * PiP P0 1` -/

lemma Vz_bounds (b : ℤ) (x m : ℕ) : 0 ≤ Vz b x m ∧ Vz b x m ≤ 1 := by
  unfold Vz
  constructor
  · apply Finset.prod_nonneg
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).2.1
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
    have h1 : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  · apply prod_le_one_real
    · intro p hp
      have hpP := (Finset.mem_filter.mp hp).2.1
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
      have h1 : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    · intro p hp
      have hpP := (Finset.mem_filter.mp hp).2.1
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
      have h0 : 0 ≤ 1 / ((p : ℝ) - 1) := by apply div_nonneg <;> linarith
      linarith

lemma Vz_eq_zero_of_odd (b : ℤ) (x m : ℕ) (hz : 2 ≤ zcut x) (hodd : ¬ Even (b * (m : ℤ))) :
    Vz b x m = 0 := by
  unfold Vz
  apply Finset.prod_eq_zero (i := 2)
  · rw [Finset.mem_filter, Finset.mem_range]
    have h2nd : ¬ 2 ∣ m * Int.natAbs b := by
      intro h; apply hodd
      rw [even_mul_int_iff, mul_comm]; exact even_iff_two_dvd.mpr h
    have hfl : 2 ≤ Nat.floor (zcut x) := Nat.le_floor (by exact_mod_cast hz)
    exact ⟨by omega, Nat.prime_two, h2nd⟩
  · norm_num

lemma Vz_mul_PiP_eq (b : ℤ) (hb : b ≠ 0) (x m : ℕ) (hm : 1 ≤ m)
    (hcop : Nat.Coprime m (Int.natAbs b)) (heven : Even (b * (m : ℤ))) :
    Vz b x m * PiP (P0 (zcut x) (Int.natAbs b) m) 1 =
      2 * (∏ p ∈ (P0 (zcut x) (Int.natAbs b) m).filter (fun p => 2 < p), tC p) *
        ((∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          rhoFn m) := by
  set h := Int.natAbs b
  have hh1 : 1 ≤ h := Int.natAbs_pos.mpr hb
  set z := zcut x
  have hz0 : 0 ≤ z := (Real.exp_pos _).le
  have hmh : m * h ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have h2dvd : 2 ∣ m * h := by
    rw [even_mul_int_iff] at heven
    rw [mul_comm]; exact even_iff_two_dvd.mp heven
  have hP0_prime : (P0 z h m).filter Nat.Prime = P0 z h m := by
    ext p; simp only [Finset.mem_filter, mem_P0_iff hz0 hmh]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', h'.1⟩⟩
  have hPi : PiP (P0 z h m) 1 = ∏ p ∈ P0 z h m, (1 - 1 / (p : ℝ))⁻¹ := by
    unfold PiP; rw [hP0_prime]
    apply Finset.prod_congr rfl; intro p _
    rw [Real.rpow_neg_one, one_div]
  set P2 := (P0 z h m).filter (fun p => 2 < p) with hP2def
  have hP0_eq : P0 z h m = insert 2 P2 := by
    ext p
    simp only [Finset.mem_insert, hP2def, Finset.mem_filter, mem_P0_iff hz0 hmh]
    constructor
    · rintro ⟨hp, hcond⟩
      rcases eq_or_lt_of_le hp.two_le with rfl | hlt
      · left; rfl
      · right; exact ⟨⟨hp, hcond⟩, hlt⟩
    · rintro (rfl | ⟨h', _⟩)
      · exact ⟨Nat.prime_two, Or.inr h2dvd⟩
      · exact h'
  have h2nmem : 2 ∉ P2 := by simp [hP2def]
  rw [hPi, hP0_eq, Finset.prod_insert h2nmem]
  have h2val : (1 - 1 / (2 : ℝ))⁻¹ = 2 := by norm_num
  rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, h2val]
  have hP2_split := (Finset.prod_filter_mul_prod_filter_not P2 (fun p => p ∣ m * h)
    (fun p => (1 - 1 / (p : ℝ))⁻¹)).symm
  rw [hP2_split]
  have hVz_set : (Finset.range (Nat.floor z + 1)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ m * h) =
      P2.filter (fun p => ¬ p ∣ m * h) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, hP2def, mem_P0_iff hz0 hmh]
    constructor
    · rintro ⟨h1, hp, hnd⟩
      have hne2 : p ≠ 2 := by rintro rfl; exact hnd h2dvd
      exact ⟨⟨⟨hp, Or.inl ((Nat.le_floor_iff hz0).mp (by omega))⟩,
        lt_of_le_of_ne hp.two_le (Ne.symm hne2)⟩, hnd⟩
    · rintro ⟨⟨⟨hp, hle | hdv⟩, _⟩, hnd⟩
      · exact ⟨by have := Nat.le_floor hle; omega, hp, hnd⟩
      · exact absurd hdv hnd
  have hdvd_set : P2.filter (fun p => p ∣ m * h) = (m * h).primeFactors.filter (fun p => 2 < p) := by
    ext p
    simp only [Finset.mem_filter, hP2def, mem_P0_iff hz0 hmh, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨hp, _⟩, h2⟩, hdv⟩; exact ⟨⟨hp, hdv, hmh⟩, h2⟩
    · rintro ⟨⟨hp, hdv, _⟩, h2⟩; exact ⟨⟨⟨hp, Or.inr hdv⟩, h2⟩, hdv⟩
  have hmh_fac : (∏ p ∈ (m * h).primeFactors.filter (fun p => 2 < p),
        ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
      (∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        rhoFn m := by
    unfold rhoFn
    rw [Nat.primeFactors_mul (by omega) (by omega), Finset.filter_union,
      Finset.prod_union (Finset.disjoint_filter_filter hcop.disjoint_primeFactors), mul_comm]
  have hid_nd : ∀ p ∈ P2.filter (fun p => ¬ p ∣ m * h),
      (1 - 1 / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ))⁻¹ = tC p := by
    intro p hp
    rw [Finset.mem_filter, hP2def, Finset.mem_filter, mem_P0_iff hz0 hmh] at hp
    have hpP := hp.1.1.1
    have h2 : (2 : ℝ) < p := by exact_mod_cast hp.1.2
    unfold tC
    rw [ite_eq_left_iff.mpr (fun h' => absurd ⟨hpP, hp.1.2⟩ h')]
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  have hid_d : ∀ p ∈ P2.filter (fun p => p ∣ m * h),
      (1 - 1 / (p : ℝ))⁻¹ = tC p * (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    intro p hp
    rw [Finset.mem_filter, hP2def, Finset.mem_filter, mem_P0_iff hz0 hmh] at hp
    have hpP := hp.1.1.1
    have h2 : (2 : ℝ) < p := by exact_mod_cast hp.1.2
    unfold tC
    rw [ite_eq_left_iff.mpr (fun h' => absurd ⟨hpP, hp.1.2⟩ h')]
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp; ring
  have h1 : Vz b x m * (∏ p ∈ P2.filter (fun p => ¬ p ∣ m * h), (1 - 1 / (p : ℝ))⁻¹) =
      ∏ p ∈ P2.filter (fun p => ¬ p ∣ m * h), tC p := by
    unfold Vz
    rw [hVz_set, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hid_nd
  have h2 : (∏ p ∈ P2.filter (fun p => p ∣ m * h), (1 - 1 / (p : ℝ))⁻¹) =
      (∏ p ∈ P2.filter (fun p => p ∣ m * h), tC p) *
        (∏ p ∈ (m * h).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    rw [← hdvd_set, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hid_d
  have hP2_tC : (∏ p ∈ P2.filter (fun p => p ∣ m * h), tC p) *
      (∏ p ∈ P2.filter (fun p => ¬ p ∣ m * h), tC p) = ∏ p ∈ P2, tC p :=
    Finset.prod_filter_mul_prod_filter_not P2 (fun p => p ∣ m * h) tC
  rw [← hmh_fac]
  calc Vz b x m * (2 * ((∏ p ∈ P2.filter (fun p => p ∣ m * h), (1 - 1 / (p : ℝ))⁻¹) *
          (∏ p ∈ P2.filter (fun p => ¬ p ∣ m * h), (1 - 1 / (p : ℝ))⁻¹)))
      = 2 * (∏ p ∈ P2.filter (fun p => p ∣ m * h), (1 - 1 / (p : ℝ))⁻¹) *
          (Vz b x m * (∏ p ∈ P2.filter (fun p => ¬ p ∣ m * h), (1 - 1 / (p : ℝ))⁻¹)) := by ring
    _ = 2 * ((∏ p ∈ P2.filter (fun p => p ∣ m * h), tC p) *
          (∏ p ∈ (m * h).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2))) *
          (∏ p ∈ P2.filter (fun p => ¬ p ∣ m * h), tC p) := by rw [h1, h2]
    _ = 2 * ((∏ p ∈ P2.filter (fun p => p ∣ m * h), tC p) *
          (∏ p ∈ P2.filter (fun p => ¬ p ∣ m * h), tC p)) *
          (∏ p ∈ (m * h).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
        ring
    _ = 2 * (∏ p ∈ P2, tC p) *
          (∏ p ∈ (m * h).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
        rw [hP2_tC]

lemma prod_tC_sub_C2_le (z : ℝ) (hz : 3 ≤ z) (h m : ℕ) (hmh : m * h ≠ 0) :
    |∏ p ∈ (P0 z h m).filter (fun p => 2 < p), tC p - C2| ≤ 1 / ((Nat.floor z : ℝ) - 1) := by
  set Z := Nat.floor z
  have hZ3 : 3 ≤ Z := Nat.le_floor hz
  have hZ3R : (3 : ℝ) ≤ Z := by exact_mod_cast hZ3
  set P2 := (P0 z h m).filter (fun p => 2 < p) with hP2def
  set M := max (Z + 1) (m * h + 1)
  have hM3 : 3 ≤ M - 1 := by omega
  have hMsucc : (M - 1) + 1 = M := by omega
  have hZ_eq : ∏ k ∈ Finset.range (Z + 1), tC k =
      ∏ k ∈ (Finset.range (Z + 1)).filter (fun p => p.Prime ∧ 2 < p), tC k := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl; intro k _
    unfold tC; split_ifs <;> rfl
  have hM_eq : ∏ k ∈ Finset.range M, tC k =
      ∏ k ∈ (Finset.range M).filter (fun p => p.Prime ∧ 2 < p), tC k := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl; intro k _
    unfold tC; split_ifs <;> rfl
  have hsub1 : (Finset.range (Z + 1)).filter (fun p => p.Prime ∧ 2 < p) ⊆ P2 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    rw [hP2def, Finset.mem_filter, mem_P0_iff (by linarith) hmh]
    exact ⟨⟨hp.2.1, Or.inl ((Nat.le_floor_iff (by linarith)).mp (by omega))⟩, hp.2.2⟩
  have hsub2 : P2 ⊆ (Finset.range M).filter (fun p => p.Prime ∧ 2 < p) := by
    intro p hp
    rw [hP2def, Finset.mem_filter, mem_P0_iff (by linarith) hmh] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hp.1.1, hp.2⟩
    rcases hp.1.2 with hle | hdv
    · have : p ≤ Z := Nat.le_floor hle
      omega
    · have : p ≤ m * h := Nat.le_of_dvd (Nat.pos_of_ne_zero hmh) hdv
      omega
  have hP2_le_Z : ∏ p ∈ P2, tC p ≤ ∏ k ∈ Finset.range (Z + 1), tC k := by
    rw [hZ_eq]
    exact prod_le_prod_subset_real hsub1 tC
      (fun k _ => (tC_bounds k).1) (fun k _ => (tC_bounds k).2)
  have hM_le_P2 : ∏ k ∈ Finset.range M, tC k ≤ ∏ p ∈ P2, tC p := by
    rw [hM_eq]
    exact prod_le_prod_subset_real hsub2 tC
      (fun k _ => (tC_bounds k).1) (fun k _ => (tC_bounds k).2)
  have hC2_Z := C2_bounds Z hZ3
  have hC2_M := C2_bounds (M - 1) hM3
  rw [hMsucc] at hC2_M
  have hC2_le_P2 : C2 ≤ ∏ p ∈ P2, tC p := le_trans hC2_M.2 hM_le_P2
  have hPZ_le1 : ∏ k ∈ Finset.range (Z + 1), tC k ≤ 1 :=
    prod_le_one_real _ tC (fun k _ => (tC_bounds k).1) (fun k _ => (tC_bounds k).2)
  have hPZ_nn : 0 ≤ ∏ k ∈ Finset.range (Z + 1), tC k :=
    Finset.prod_nonneg (fun k _ => (tC_bounds k).1)
  rw [abs_of_nonneg (sub_nonneg.mpr hC2_le_P2)]
  have h1 : (∏ k ∈ Finset.range (Z + 1), tC k) - C2 ≤
      (∏ k ∈ Finset.range (Z + 1), tC k) * (1 / ((Z : ℝ) - 1)) := by linarith [hC2_Z.1]
  have h2 : (∏ k ∈ Finset.range (Z + 1), tC k) * (1 / ((Z : ℝ) - 1)) ≤ 1 / ((Z : ℝ) - 1) := by
    have : (0 : ℝ) ≤ 1 / ((Z : ℝ) - 1) := by apply div_nonneg <;> linarith
    nlinarith
  linarith

/-! ## Elementary upper bounds for `ρ(m h)` and `PiP P0 (1 - σ)` -/

lemma rho_prod_le (K : ℕ) (hK : 2 ≤ K) :
    ∏ p ∈ K.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
      Real.exp 6 * (2 * Real.log (K : ℝ) + 1) ^ 3 := by
  have hK0 : K ≠ 0 := by omega
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  set M := Nat.floor (2 * Real.log (K : ℝ)) + 1 with hMdef
  have hMpos : (0 : ℝ) < M := by positivity
  have hMge : 2 * Real.log (K : ℝ) ≤ (M : ℝ) := by
    rw [hMdef]; push_cast; linarith [Nat.lt_floor_add_one (2 * Real.log (K : ℝ))]
  have hMle : (M : ℝ) ≤ 2 * Real.log (K : ℝ) + 1 := by
    rw [hMdef]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 2 * Real.log (K : ℝ))]
  have hfac : ∏ p ∈ K.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
      Real.exp (3 * ∑ p ∈ K.primeFactors.filter (fun p => 2 < p), (1 : ℝ) / p) := by
    rw [Finset.mul_sum, Real.exp_sum]
    apply prod_le_prod_real
    · intro p hp
      have h2 : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      apply div_nonneg <;> linarith
    · intro p hp
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      have hstep : ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 1 + 3 * (1 / (p : ℝ)) := by
        rw [div_le_iff₀ (by linarith)]
        have hp0 : (0 : ℝ) < p := by linarith
        field_simp; nlinarith
      exact le_trans hstep (by linarith [Real.add_one_le_exp (3 * (1 / (p : ℝ)))])
  set S := K.primeFactors.filter (fun p => 2 < p)
  have hsum : ∑ p ∈ S, (1 : ℝ) / p ≤ 2 + Real.log (M : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ M)]
    have h1 : ∑ p ∈ S.filter (fun p => p ≤ M), (1 : ℝ) / p ≤ 1 + Real.log (M : ℝ) := by
      have hsub : S.filter (fun p => p ≤ M) ⊆ Finset.Icc 1 M := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_filter] at hp
        rw [Finset.mem_Icc]
        exact ⟨by omega, hp.2⟩
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
        (sum_inv_Icc_le M)
    have h2 : ∑ p ∈ S.filter (fun p => ¬ p ≤ M), (1 : ℝ) / p ≤ 1 := by
      have hle : ∑ p ∈ S.filter (fun p => ¬ p ≤ M), (1 : ℝ) / p ≤
          ((S.filter (fun p => ¬ p ≤ M)).card : ℝ) * (1 / (M : ℝ)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro p hp
        have hgt : M < p := not_le.mp (Finset.mem_filter.mp hp).2
        exact one_div_le_one_div_of_le hMpos (by exact_mod_cast hgt.le)
      have hcard : ((S.filter (fun p => ¬ p ≤ M)).card : ℝ) ≤ 2 * Real.log (K : ℝ) := by
        have hsub : S.filter (fun p => ¬ p ≤ M) ⊆ K.primeFactors :=
          (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        exact le_trans (by exact_mod_cast Finset.card_le_card hsub)
          (card_primeFactors_le_log K hK0)
      calc ∑ p ∈ S.filter (fun p => ¬ p ≤ M), (1 : ℝ) / p
          ≤ (2 * Real.log (K : ℝ)) * (1 / (M : ℝ)) :=
            le_trans hle (mul_le_mul_of_nonneg_right hcard (by positivity))
        _ ≤ (M : ℝ) * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_right hMge (by positivity)
        _ = 1 := by field_simp
    linarith
  calc ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2)
      ≤ Real.exp (3 * (2 + Real.log (M : ℝ))) :=
        le_trans hfac (Real.exp_le_exp.mpr (by linarith))
    _ = Real.exp 6 * (M : ℝ) ^ 3 := by
        rw [show 3 * (2 + Real.log (M : ℝ)) = 6 + (3 : ℕ) * Real.log (M : ℝ) by push_cast; ring,
          Real.exp_add, Real.exp_nat_mul, Real.exp_log hMpos]
    _ ≤ Real.exp 6 * (2 * Real.log (K : ℝ) + 1) ^ 3 := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact pow_le_pow_left₀ hMpos.le hMle 3

lemma PiP_P0_bound (h : ℕ) (hh : 1 ≤ h) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ m : ℕ, 1 ≤ m → m ≤ 2 * x →
      PiP (P0 (zcut x) h m) (1 - 1 / (4 * Real.log (x : ℝ) ^ ((3 : ℝ) / 10))) ≤
        C1 * Real.log (x : ℝ) ^ 3 := by
  obtain ⟨Cm, hCm⟩ := Mertens.sum_prime_div_eq_log_log
  set C := max Cm 0
  obtain ⟨L1, _, hL1⟩ := ev_rpow_le_exp_rpow 2 (3 / 4 : ℝ) (3 / 10 : ℝ) (by norm_num) (by norm_num)
  obtain ⟨x1, hx1⟩ := ev_log_ge_real (max 16 (max L1 ((2 : ℝ) ^ ((10 : ℝ) / 3))))
  refine ⟨4 * Real.exp (3 * C + 1), by positivity, max (max x1 h) 4, ?_⟩
  intro x hx m hm hmx
  have hx1' : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hhx : h ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx4 : 4 ≤ x := le_trans (le_max_right _ _) hx
  have hLbig := hx1 x hx1'
  set L : ℝ := Real.log (x : ℝ) with hLdef
  set z : ℝ := zcut x with hzdef
  set σ : ℝ := 1 / (4 * L ^ ((3 : ℝ) / 10)) with hσdef
  have hL16 : 16 ≤ L := le_trans (le_max_left _ _) hLbig
  have hL_L1 : L1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLbig
  have hL_pow : (2 : ℝ) ^ ((10 : ℝ) / 3) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLbig
  have hL0 : 0 < L := by linarith
  have hLz2 : 2 ≤ L ^ ((3 : ℝ) / 10) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ ((10 : ℝ) / 3)) ^ ((3 : ℝ) / 10) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ L ^ ((3 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) hL_pow (by norm_num)
  have hz4 : 4 ≤ z := by
    have h1 := Real.add_one_le_exp (L ^ ((3 : ℝ) / 10) / 2)
    have h2 : (L ^ ((3 : ℝ) / 10) / 2 + 1) ^ 2 ≤ z := by
      calc (L ^ ((3 : ℝ) / 10) / 2 + 1) ^ 2 ≤ (Real.exp (L ^ ((3 : ℝ) / 10) / 2)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = z := by rw [← Real.exp_nat_mul, hzdef, zcut]; congr 1; ring
    nlinarith
  have h12L : 12 * L ≤ Real.exp ((3 / 4 : ℝ) * L ^ ((3 : ℝ) / 10)) := by
    have := hL1 L hL_L1
    have hsq : L ^ (2 : ℝ) = L * L := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    rw [hsq] at this; nlinarith
  have hσ_pos : 0 < σ := by positivity
  have hσ_le : σ ≤ 1 / 4 := by
    rw [hσdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hmh0 : m * h ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hP0_prime : (P0 z h m).filter Nat.Prime = P0 z h m := by
    ext p
    rw [Finset.mem_filter]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', ((mem_P0_iff (by linarith) hmh0).mp h').1⟩⟩
  unfold PiP
  rw [hP0_prime]
  rw [← Finset.prod_filter_mul_prod_filter_not (P0 z h m) (fun p : ℕ => (p : ℝ) ≤ z)]
  have hPartA : (∏ p ∈ (P0 z h m).filter (fun p : ℕ => (p : ℝ) ≤ z),
        (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹) ≤ 4 * Real.exp (3 * C) * L ^ 3 := by
    set S1 := (P0 z h m).filter (fun p : ℕ => (p : ℝ) ≤ z)
    rw [← Finset.prod_filter_mul_prod_filter_not S1 (fun p => p = 2)]
    have h2le : ∏ p ∈ S1.filter (fun p => p = 2), (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ ≤ 4 := by
      have hfac2 : (1 - ((2 : ℕ) : ℝ) ^ (-(1 - σ)))⁻¹ ≤ 4 := by
        have h2pow : (2 : ℝ) ^ (-(1 - σ)) ≤ 3 / 4 := by
          have h1 : (2 : ℝ) ^ (-(1 - σ)) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have h2 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 4 := by
            have h4 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) = ((2 : ℝ) ^ (3 / 4 : ℝ))⁻¹ :=
              Real.rpow_neg (by norm_num) _
            rw [h4, inv_le_comm₀ (by positivity) (by norm_num)]
            have h6 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (2 : ℝ) ^ 3 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            have h7 : (4 / 3 : ℝ) ^ 4 ≤ ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 := by rw [h6]; norm_num
            have h8 := le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h7
            linarith
          exact le_trans h1 h2
        rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      by_cases h2in : 2 ∈ S1
      · have heq : S1.filter (fun p => p = 2) = {2} := by
          ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h' => h'.2, fun h' => ⟨h' ▸ h2in, h'⟩⟩
        rw [heq, Finset.prod_singleton]; exact hfac2
      · have hemp : S1.filter (fun p => p = 2) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro p hp h'; exact h2in (h' ▸ hp)
        rw [hemp, Finset.prod_empty]; norm_num
    have hodd_le : ∏ p ∈ S1.filter (fun p => ¬ p = 2), (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ ≤
        Real.exp (3 * C) * L ^ 3 := by
      have hfac_odd : ∀ p ∈ S1.filter (fun p => ¬ p = 2),
          (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ ≤ Real.exp (3 * ((1 : ℝ) / p)) := by
        intro p hp
        rw [Finset.mem_filter] at hp
        have hpP : p.Prime := ((mem_P0_iff (by linarith) hmh0).mp (Finset.mem_filter.mp hp.1).1).1
        have hpz : (p : ℝ) ≤ z := (Finset.mem_filter.mp hp.1).2
        have h3 : (3 : ℝ) ≤ p := by
          have : 3 ≤ p := lt_of_le_of_ne hpP.two_le (Ne.symm hp.2)
          exact_mod_cast this
        have hp0 : (0 : ℝ) < p := by linarith
        have hpσ : (p : ℝ) ^ σ ≤ 3 / 2 := by
          have hlogp : Real.log (p : ℝ) ≤ L ^ ((3 : ℝ) / 10) := by
            rw [Real.log_le_iff_le_exp hp0]; exact hpz
          have h1 : σ * Real.log (p : ℝ) ≤ 1 / 4 := by
            rw [hσdef, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          have h2 : (p : ℝ) ^ σ = Real.exp (σ * Real.log (p : ℝ)) := by
            rw [Real.rpow_def_of_pos hp0, mul_comm]
          rw [h2]
          have hexp14 : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
            have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; norm_num
            have he3 : Real.exp 1 ≤ (3 / 2 : ℝ) ^ 4 := by
              have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
            exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) (by linarith)
          exact le_trans (Real.exp_le_exp.mpr h1) hexp14
        have hpow_le : (p : ℝ) ^ (-(1 - σ)) ≤ (3 / 2) / (p : ℝ) := by
          rw [show -(1 - σ) = σ + (-1 : ℝ) by ring, Real.rpow_add hp0, Real.rpow_neg_one,
            ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_right hpσ hp0.le
        have hinv_le : (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ ≤ 1 + 3 * ((1 : ℝ) / p) := by
          have hden : (1 : ℝ) / 2 ≤ 1 - (p : ℝ) ^ (-(1 - σ)) := by
            have : (3 / 2 : ℝ) / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
            linarith
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          have hsub : 1 - (3 / 2) / (p : ℝ) ≤ 1 - (p : ℝ) ^ (-(1 - σ)) := by linarith
          calc (1 : ℝ) ≤ (1 + 3 * ((1 : ℝ) / p)) * (1 - (3 / 2) / (p : ℝ)) := by
                field_simp; nlinarith
            _ ≤ (1 + 3 * ((1 : ℝ) / p)) * (1 - (p : ℝ) ^ (-(1 - σ))) :=
                mul_le_mul_of_nonneg_left hsub (by positivity)
        exact le_trans hinv_le (by linarith [Real.add_one_le_exp (3 * ((1 : ℝ) / p))])
      have hprod_exp : ∏ p ∈ S1.filter (fun p => ¬ p = 2), (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ ≤
          Real.exp (3 * ∑ p ∈ S1.filter (fun p => ¬ p = 2), (1 : ℝ) / p) := by
        rw [Finset.mul_sum, Real.exp_sum]
        apply prod_le_prod_real _ _ _ _ hfac_odd
        intro p hp
        have hpP : p.Prime :=
          ((mem_P0_iff (by linarith) hmh0).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
        have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
        have hlt1 : (p : ℝ) ^ (-(1 - σ)) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
        exact inv_nonneg.mpr (by linarith)
      have hsub_z : S1.filter (fun p => ¬ p = 2) ⊆
          (Finset.Ioc 0 (Nat.floor z)).filter Nat.Prime := by
        intro p hp
        rw [Finset.mem_filter] at hp
        have hp1 := Finset.mem_filter.mp hp.1
        have hpP := ((mem_P0_iff (by linarith) hmh0).mp hp1.1).1
        rw [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨hpP.pos, Nat.le_floor hp1.2⟩, hpP⟩
      have hsum_le : ∑ p ∈ S1.filter (fun p => ¬ p = 2), (1 : ℝ) / p ≤ Real.log L + C := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / p)
          hsub_z (fun _ _ _ => by positivity)
        have h2 := (abs_le.mp (le_trans (hCm z (by linarith)) (le_max_left Cm 0))).2
        have hloglog : Real.log (Real.log z) = ((3 : ℝ) / 10) * Real.log L := by
          rw [hzdef, zcut, Real.log_exp, Real.log_rpow hL0]
        have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
        have hζL : ((3 : ℝ) / 10) * Real.log L ≤ Real.log L := by nlinarith
        linarith
      calc ∏ p ∈ S1.filter (fun p => ¬ p = 2), (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹
          ≤ Real.exp (3 * (Real.log L + C)) :=
            le_trans hprod_exp (Real.exp_le_exp.mpr (by linarith))
        _ = Real.exp (3 * C) * L ^ 3 := by
            rw [show 3 * (Real.log L + C) = 3 * C + (3 : ℕ) * Real.log L by push_cast; ring,
              Real.exp_add, Real.exp_nat_mul, Real.exp_log hL0]
    have hodd_nn : 0 ≤ ∏ p ∈ S1.filter (fun p => ¬ p = 2), (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ := by
      apply Finset.prod_nonneg; intro p hp
      have hpP := ((mem_P0_iff (by linarith) hmh0).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
      have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
      have hlt1 : (p : ℝ) ^ (-(1 - σ)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
      exact inv_nonneg.mpr (by linarith)
    calc _ ≤ 4 * (Real.exp (3 * C) * L ^ 3) :=
          mul_le_mul h2le hodd_le hodd_nn (by norm_num)
      _ = 4 * Real.exp (3 * C) * L ^ 3 := by ring
  have hPartB : (∏ p ∈ (P0 z h m).filter (fun p : ℕ => ¬ (p : ℝ) ≤ z),
        (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹) ≤ Real.exp 1 := by
    set S2 := (P0 z h m).filter (fun p : ℕ => ¬ (p : ℝ) ≤ z)
    have hsub : S2 ⊆ (m * h).primeFactors := by
      intro p hp
      rw [Finset.mem_filter, mem_P0_iff (by linarith) hmh0] at hp
      rcases hp.1.2 with hle | hdv
      · exact absurd hle hp.2
      · exact Nat.mem_primeFactors.mpr ⟨hp.1.1, hdv, hmh0⟩
    have hcard : (S2.card : ℝ) ≤ 6 * L := by
      have h1 : (S2.card : ℝ) ≤ ((m * h).primeFactors.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h2 := card_primeFactors_le_log (m * h) hmh0
      have hmhle : ((m * h : ℕ) : ℝ) ≤ (x : ℝ) ^ 3 := by
        have hnat : m * h ≤ x ^ 3 := by
          calc m * h ≤ (2 * x) * x := Nat.mul_le_mul hmx hhx
            _ = 2 * x ^ 2 := by ring
            _ ≤ x * x ^ 2 := Nat.mul_le_mul_right (x ^ 2) (by omega)
            _ = x ^ 3 := by ring
        exact_mod_cast hnat
      have h3 : Real.log ((m * h : ℕ) : ℝ) ≤ 3 * L := by
        have hpos : (0 : ℝ) < ((m * h : ℕ) : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hmh0)
        have h' := Real.log_le_log hpos hmhle
        rw [Real.log_pow] at h'; simpa using h'
      linarith
    have hfac : ∀ p ∈ S2, (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ ≤ Real.exp (2 * z ^ (-(3 / 4 : ℝ))) := by
      intro p hp
      have hgt : z < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
      have hpow : (p : ℝ) ^ (-(1 - σ)) ≤ z ^ (-(3 / 4 : ℝ)) := by
        calc (p : ℝ) ^ (-(1 - σ)) ≤ (p : ℝ) ^ (-(3 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ ≤ z ^ (-(3 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by linarith) hgt.le (by norm_num)
      have hz34 : z ^ (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
        calc z ^ (-(3 / 4 : ℝ)) ≤ (4 : ℝ) ^ (-(3 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hz4 (by norm_num)
          _ ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 1 / 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              norm_num
      have hinv : (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ ≤ 1 + 2 * z ^ (-(3 / 4 : ℝ)) := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        have hsub' : 1 - z ^ (-(3 / 4 : ℝ)) ≤ 1 - (p : ℝ) ^ (-(1 - σ)) := by linarith
        have ht0 : 0 ≤ z ^ (-(3 / 4 : ℝ)) := by positivity
        calc (1 : ℝ) ≤ (1 + 2 * z ^ (-(3 / 4 : ℝ))) * (1 - z ^ (-(3 / 4 : ℝ))) := by nlinarith
          _ ≤ (1 + 2 * z ^ (-(3 / 4 : ℝ))) * (1 - (p : ℝ) ^ (-(1 - σ))) :=
              mul_le_mul_of_nonneg_left hsub' (by positivity)
      exact le_trans hinv (by linarith [Real.add_one_le_exp (2 * z ^ (-(3 / 4 : ℝ)))])
    calc ∏ p ∈ S2, (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹
        ≤ ∏ _p ∈ S2, Real.exp (2 * z ^ (-(3 / 4 : ℝ))) := by
          apply prod_le_prod_real _ _ _ _ hfac
          intro p hp
          have hgt : z < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
          have hlt1 : (p : ℝ) ^ (-(1 - σ)) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
          exact inv_nonneg.mpr (by linarith)
      _ = Real.exp ((S2.card : ℝ) * (2 * z ^ (-(3 / 4 : ℝ)))) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          have hzexp : z ^ (-(3 / 4 : ℝ)) = (Real.exp ((3 / 4 : ℝ) * L ^ ((3 : ℝ) / 10)))⁻¹ := by
            rw [hzdef, zcut, ← Real.exp_mul,
              show L ^ ((3 : ℝ) / 10) * -(3 / 4 : ℝ) = -((3 / 4 : ℝ) * L ^ ((3 : ℝ) / 10)) by ring,
              Real.exp_neg]
          rw [hzexp]
          have h1 : (S2.card : ℝ) * (2 * (Real.exp ((3 / 4 : ℝ) * L ^ ((3 : ℝ) / 10)))⁻¹) ≤
              (6 * L) * (2 * (Real.exp ((3 / 4 : ℝ) * L ^ ((3 : ℝ) / 10)))⁻¹) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
          have h2 : (6 * L) * (2 * (Real.exp ((3 / 4 : ℝ) * L ^ ((3 : ℝ) / 10)))⁻¹) ≤ 1 := by
            rw [show (6 * L) * (2 * (Real.exp ((3 / 4 : ℝ) * L ^ ((3 : ℝ) / 10)))⁻¹) =
              (12 * L) / Real.exp ((3 / 4 : ℝ) * L ^ ((3 : ℝ) / 10)) by ring,
              div_le_one (Real.exp_pos _)]
            exact h12L
          linarith
  have hBnn : 0 ≤ ∏ p ∈ (P0 z h m).filter (fun p : ℕ => ¬ (p : ℝ) ≤ z),
      (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ := by
    apply Finset.prod_nonneg; intro p hp
    have hgt : z < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
    have hlt1 : (p : ℝ) ^ (-(1 - σ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    exact inv_nonneg.mpr (by linarith)
  calc _ ≤ (4 * Real.exp (3 * C) * L ^ 3) * Real.exp 1 :=
        mul_le_mul hPartA hPartB hBnn (by positivity)
    _ = 4 * Real.exp (3 * C + 1) * L ^ 3 := by rw [Real.exp_add]; ring

/-! ## Proof of shifted `TIMain` -/

set_option maxHeartbeats 800000 in
theorem tiMain_proof : TIMain := by
  intro b hb lam hlam hlam8 A hA
  set h := Int.natAbs b
  have hh1 : 1 ≤ h := Int.natAbs_pos.mpr hb
  obtain ⟨Kc, hKc, hcore⟩ := core_bound
  obtain ⟨Cp, hCp, xp, hPiP⟩ := PiP_P0_bound h hh1
  obtain ⟨Lz, _, hLz⟩ := ev_rpow_le_exp_rpow (A + 6) 1 ((3 : ℝ) / 10) one_pos (by norm_num)
  obtain ⟨Ls, _, hLs⟩ := ev_rpow_le_exp_rpow (A + 7) (lam / 100) ((7 : ℝ) / 10) (by positivity) (by norm_num)
  obtain ⟨Lv, _, hLv⟩ := ev_rpow_le_exp_rpow (A + 7) (lam / 1000) 1 (by positivity) one_pos
  obtain ⟨xu, hxu⟩ := ev_log_ge_real
    (max (max 16 ((2 : ℝ) ^ ((10 : ℝ) / 3))) (max (max Lz Ls) (max Lv (200 / lam))))
  set Ctot : ℝ := 1500 * Real.exp 6 + 64 * Kc * Cp + 100
  refine ⟨Ctot, by positivity, max (max xp xu) (max h 4), ?_⟩
  intro x hx m hm hcop hmx y hy0 hyL
  have hxp' : xp ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxu' : xu ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hhx : h ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : 4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx1 : 1 ≤ x := by omega
  have hxpos : (0 : ℝ) < x := by positivity
  set L : ℝ := Real.log (x : ℝ) with hLdef
  have hLbig := hxu x hxu'
  have hL16 : 16 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLbig
  have hL_pow : (2 : ℝ) ^ ((10 : ℝ) / 3) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLbig
  have hL_Lz : Lz ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) hLbig)
  have hL_Ls : Ls ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) hLbig)
  have hL_Lv : Lv ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) hLbig)
  have hL_lam : 200 / lam ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) hLbig)
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  set z : ℝ := zcut x with hzdef
  have hLz2 : 2 ≤ L ^ ((3 : ℝ) / 10) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ ((10 : ℝ) / 3)) ^ ((3 : ℝ) / 10) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ L ^ ((3 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) hL_pow (by norm_num)
  have hz_ge : L ^ (A + 6) ≤ z := by
    have := hLz L hL_Lz
    rwa [one_mul] at this
  have hz4 : 4 ≤ z := by
    have h1 : L ^ (6 : ℝ) ≤ L ^ (A + 6) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : (4 : ℝ) ≤ L ^ (6 : ℝ) := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : (2 : ℝ) ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
      norm_num at this; linarith
    linarith
  by_cases heven : Even (b * (m : ℤ))
  swap
  · have hVz0 : Vz b x m = 0 := Vz_eq_zero_of_odd b x m (by linarith) heven
    have hSbe0 : Sbe b m = 0 := by
      unfold Sbe
      rw [ite_eq_right_iff.mpr (fun h' => absurd h'.2 heven)]
    rw [hVz0, zero_mul, hSbe0, sub_zero, abs_zero]
    positivity
  have hmh0 : m * h ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hmh2 : 2 ≤ m * h := by
    have hevN : Even (h * m) := (even_mul_int_iff b m).mp heven
    have h2dvd : 2 ∣ m * h := by rw [mul_comm]; exact even_iff_two_dvd.mp hevN
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hmh0) h2dvd
  set U : ℕ := Ucut lam x with hUdef
  set P := P0 z h m with hPdef
  have hU_le_x : U ≤ x := by
    have h1 : (x : ℝ) ^ (lam / 10) ≤ (x : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (x : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx1) (by linarith)
    exact Nat.floor_le_of_le (by exact_mod_cast h1)
  have hU2_le_x : U * U ≤ x := by
    have hUle : (U : ℝ) ≤ (x : ℝ) ^ (lam / 10) := Nat.floor_le (by positivity)
    have h1 : ((U * U : ℕ) : ℝ) ≤ (x : ℝ) := by
      push_cast
      calc (U : ℝ) * (U : ℝ) ≤ (x : ℝ) ^ (lam / 10) * (x : ℝ) ^ (lam / 10) :=
            mul_le_mul hUle hUle (by positivity) (by positivity)
        _ = (x : ℝ) ^ (lam / 5) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        _ ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx1) (by linarith)
        _ = (x : ℝ) := Real.rpow_one _
    exact_mod_cast h1
  have hω_le : ∀ d : ℕ, 1 ≤ d → d ≤ x → (d.primeFactors.card : ℝ) ≤ z / 2 := by
    intro d hd hdx
    have h1 := card_primeFactors_le_log d (by omega)
    have h2 : Real.log (d : ℝ) ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast hdx)
    have h3 : 4 * L ≤ z := by
      have ha : L ^ (2 : ℝ) ≤ L ^ (A + 6) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hb' : L ^ (2 : ℝ) = L * L := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
      rw [hb'] at ha; nlinarith
    linarith
  have htot : ∀ d : ℕ, 1 ≤ d → d ≤ x → (∀ p ∈ d.primeFactors, z < (p : ℝ)) →
      |(1 : ℝ) / (Nat.totient d : ℝ) - 1 / (d : ℝ)| ≤ (4 * L / z) / (d : ℝ) := by
    intro d hd hdx hr
    have h1 := inv_totient_sub_inv_le z (by linarith) d hd hr (hω_le d hd hdx)
    have h2 := card_primeFactors_le_log d (by omega)
    have h3 : Real.log (d : ℝ) ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast hdx)
    have h4 : 2 * (d.primeFactors.card : ℝ) / z ≤ 4 * L / z :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    exact le_trans h1 (div_le_div_of_nonneg_right h4 (by positivity))
  have hH_U : ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) ≤ 2 * L := by
    have h1 := sum_inv_Icc_le U
    have h2 : Real.log (U : ℝ) ≤ L := by
      by_cases hU0 : U = 0
      · rw [hU0]; simp; linarith
      · exact Real.log_le_log (by positivity) (by exact_mod_cast hU_le_x)
    linarith
  have hS1_diff : |(∑ d ∈ Finset.Icc 1 U, feT b x m d) - TP P U| ≤ 8 * L ^ 2 / z := by
    unfold TP
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |feT b x m d - (if coP P d then (ArithmeticFunction.moebius d : ℝ) else 0) / (d : ℝ)| ≤
          (4 * L / z) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      unfold feT
      rw [nuz_eq_Rr_mul_mu x d hd1]
      by_cases hco : coP P d
      · obtain ⟨hr, hcd⟩ := (coP_P0_iff_pos (by linarith) hd1 hmh0).mp hco
        rw [ite_eq_left_iff.mpr (fun h' => absurd hcd h'),
          ite_eq_left_iff.mpr (fun h' => absurd hco h')]
        have hRr : Rr z d = 1 := by unfold Rr; exact ite_eq_left_iff.mpr (fun h' => absurd hr h')
        rw [← hzdef, hRr, one_mul]
        have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_le_one d
        have heq : (ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ) -
            (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) =
            (ArithmeticFunction.moebius d : ℝ) * (1 / (Nat.totient d : ℝ) - 1 / (d : ℝ)) := by ring
        rw [heq, abs_mul]
        calc |(ArithmeticFunction.moebius d : ℝ)| * |(1 : ℝ) / (Nat.totient d : ℝ) - 1 / (d : ℝ)|
            ≤ 1 * ((4 * L / z) / (d : ℝ)) :=
              mul_le_mul hmu (htot d hd1 (le_trans hdU hU_le_x) hr) (abs_nonneg _) zero_le_one
          _ = (4 * L / z) * ((1 : ℝ) / (d : ℝ)) := by ring
      · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hco), zero_div, sub_zero]
        have h0 : (if Nat.Coprime d (m * h) then
            Rr z d * (ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ) else 0) = 0 := by
          split_ifs with hcd
          · have hnr : ¬ (∀ p ∈ d.primeFactors, z < (p : ℝ)) := fun hr =>
              hco ((coP_P0_iff_pos (by linarith) hd1 hmh0).mpr ⟨hr, hcd⟩)
            have hRr0 : Rr z d = 0 := by unfold Rr; exact ite_eq_right_iff.mpr (fun h' => absurd h' hnr)
            rw [hRr0, zero_mul, zero_div]
          · rfl
        rw [← hzdef, h0, abs_zero]; positivity
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, (4 * L / z) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hpt
      _ = (4 * L / z) * ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (4 * L / z) * (2 * L) := mul_le_mul_of_nonneg_left hH_U (by positivity)
      _ = 8 * L ^ 2 / z := by ring
  have hS2_diff : |(∑ d ∈ Finset.Icc 1 U, feT b x m d * Real.log (d : ℝ)) - TlP P U| ≤
      8 * L ^ 3 / z := by
    unfold TlP
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |feT b x m d * Real.log (d : ℝ) -
          (if coP P d then (ArithmeticFunction.moebius d : ℝ) else 0) * Real.log (d : ℝ) / (d : ℝ)| ≤
          (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      have hlogd0 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
      have hlogdL : Real.log (d : ℝ) ≤ L :=
        Real.log_le_log (by positivity) (by exact_mod_cast le_trans hdU hU_le_x)
      unfold feT
      rw [nuz_eq_Rr_mul_mu x d hd1]
      by_cases hco : coP P d
      · obtain ⟨hr, hcd⟩ := (coP_P0_iff_pos (by linarith) hd1 hmh0).mp hco
        rw [ite_eq_left_iff.mpr (fun h' => absurd hcd h'),
          ite_eq_left_iff.mpr (fun h' => absurd hco h')]
        have hRr : Rr z d = 1 := by unfold Rr; exact ite_eq_left_iff.mpr (fun h' => absurd hr h')
        rw [← hzdef, hRr, one_mul]
        have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_le_one d
        have heq : (ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ) * Real.log (d : ℝ) -
            (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) / (d : ℝ) =
            (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
              (1 / (Nat.totient d : ℝ) - 1 / (d : ℝ)) := by ring
        rw [heq, abs_mul, abs_mul, abs_of_nonneg hlogd0]
        calc |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) *
              |(1 : ℝ) / (Nat.totient d : ℝ) - 1 / (d : ℝ)|
            ≤ (1 * L) * ((4 * L / z) / (d : ℝ)) :=
              mul_le_mul (mul_le_mul hmu hlogdL hlogd0 zero_le_one)
                (htot d hd1 (le_trans hdU hU_le_x) hr) (abs_nonneg _) (by positivity)
          _ = (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) := by ring
      · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hco), zero_mul, zero_div, sub_zero]
        have h0 : (if Nat.Coprime d (m * h) then
            Rr z d * (ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ) else 0) = 0 := by
          split_ifs with hcd
          · have hnr : ¬ (∀ p ∈ d.primeFactors, z < (p : ℝ)) := fun hr =>
              hco ((coP_P0_iff_pos (by linarith) hd1 hmh0).mpr ⟨hr, hcd⟩)
            have hRr0 : Rr z d = 0 := by unfold Rr; exact ite_eq_right_iff.mpr (fun h' => absurd h' hnr)
            rw [hRr0, zero_mul, zero_div]
          · rfl
        rw [← hzdef, h0, zero_mul, abs_zero]; positivity
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hpt
      _ = (4 * L ^ 2 / z) * ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (4 * L ^ 2 / z) * (2 * L) := mul_le_mul_of_nonneg_left hH_U (by positivity)
      _ = 8 * L ^ 3 / z := by ring
  set LamSum : ℝ := ∑ l ∈ Finset.Icc 1 U,
      (if coP P l then ArithmeticFunction.vonMangoldt l else 0) / (l : ℝ) with hLamSum
  have hLamSum_bounds : 0 ≤ LamSum ∧ LamSum ≤ 2 * L ^ 2 := by
    constructor
    · apply Finset.sum_nonneg; intro l _
      split_ifs
      · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
      · simp
    · calc LamSum ≤ ∑ l ∈ Finset.Icc 1 U, L * ((1 : ℝ) / (l : ℝ)) := by
            apply Finset.sum_le_sum; intro l hl
            obtain ⟨hl1, hlU⟩ := Finset.mem_Icc.mp hl
            split_ifs
            · have hΛ := ArithmeticFunction.vonMangoldt_le_log (n := l)
              have hlogl : Real.log (l : ℝ) ≤ L :=
                Real.log_le_log (by positivity) (by exact_mod_cast le_trans hlU hU_le_x)
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (le_trans hΛ hlogl) (Nat.cast_nonneg _)
            · rw [zero_div]; positivity
        _ = L * ∑ l ∈ Finset.Icc 1 U, (1 : ℝ) / (l : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ L * (2 * L) := mul_le_mul_of_nonneg_left hH_U hL0.le
        _ = 2 * L ^ 2 := by ring
  have hS3_diff : |(∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 U,
        (if Nat.Coprime (d * l) (m * h) then
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
            Rr z (d * l) / (Nat.totient (d * l) : ℝ) else 0)) -
        LamSum * TP P U| ≤ 16 * L ^ 4 / z := by
    have hprod_eq : LamSum * TP P U = ∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 U,
        (if coP P (d * l) then
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l : ℕ) : ℝ)
        else 0) := by
      unfold TP
      rw [hLamSum, mul_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro d hd
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l hl
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      obtain ⟨hl1, _⟩ := Finset.mem_Icc.mp hl
      have hco_mul : coP P (d * l) ↔ coP P d ∧ coP P l := by
        unfold coP
        rw [Nat.primeFactors_mul (by omega) (by omega)]
        simp only [Finset.mem_union]
        exact ⟨fun h' => ⟨fun p hp => h' p (Or.inl hp), fun p hp => h' p (Or.inr hp)⟩,
          fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩
      by_cases hdP : coP P d <;> by_cases hlP : coP P l
      · have hdl : coP P (d * l) := hco_mul.mpr ⟨hdP, hlP⟩
        rw [ite_eq_left_iff.mpr (fun h' => absurd hdP h'),
          ite_eq_left_iff.mpr (fun h' => absurd hlP h'),
          ite_eq_left_iff.mpr (fun h' => absurd hdl h')]
        push_cast; ring
      · have hdl : ¬ coP P (d * l) := fun h' => hlP (hco_mul.mp h').2
        rw [ite_eq_right_iff.mpr (fun h' => absurd h' hlP),
          ite_eq_right_iff.mpr (fun h' => absurd h' hdl)]; simp
      · have hdl : ¬ coP P (d * l) := fun h' => hdP (hco_mul.mp h').1
        rw [ite_eq_right_iff.mpr (fun h' => absurd h' hdP),
          ite_eq_right_iff.mpr (fun h' => absurd h' hdl)]; simp
      · have hdl : ¬ coP P (d * l) := fun h' => hdP (hco_mul.mp h').1
        rw [ite_eq_right_iff.mpr (fun h' => absurd h' hdP),
          ite_eq_right_iff.mpr (fun h' => absurd h' hdl)]; simp
    rw [hprod_eq, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |(∑ l ∈ Finset.Icc 1 U,
            (if Nat.Coprime (d * l) (m * h) then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
                Rr z (d * l) / (Nat.totient (d * l) : ℝ) else 0)) -
          (∑ l ∈ Finset.Icc 1 U,
            (if coP P (d * l) then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l : ℕ) : ℝ)
            else 0))| ≤ (8 * L ^ 3 / z) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hinner : ∀ l ∈ Finset.Icc 1 U,
          |(if Nat.Coprime (d * l) (m * h) then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
                Rr z (d * l) / (Nat.totient (d * l) : ℝ) else 0) -
            (if coP P (d * l) then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l : ℕ) : ℝ)
            else 0)| ≤ (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (l : ℝ)) := by
        intro l hl
        obtain ⟨hl1, hlU⟩ := Finset.mem_Icc.mp hl
        have hdl1 : 1 ≤ d * l := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        have hdlx : d * l ≤ x := le_trans (Nat.mul_le_mul hdU hlU) hU2_le_x
        by_cases hco : coP P (d * l)
        · obtain ⟨hr, hcd⟩ := (coP_P0_iff_pos (by linarith) hdl1 hmh0).mp hco
          rw [ite_eq_left_iff.mpr (fun h' => absurd hcd h'),
            ite_eq_left_iff.mpr (fun h' => absurd hco h')]
          have hRr : Rr z (d * l) = 1 := by unfold Rr; exact ite_eq_left_iff.mpr (fun h' => absurd hr h')
          rw [hRr, mul_one]
          have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_le_one d
          have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt l := ArithmeticFunction.vonMangoldt_nonneg
          have hΛL : ArithmeticFunction.vonMangoldt l ≤ L :=
            le_trans ArithmeticFunction.vonMangoldt_le_log
              (Real.log_le_log (by positivity) (by exact_mod_cast le_trans hlU hU_le_x))
          have heq : (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l /
                (Nat.totient (d * l) : ℝ) -
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l : ℕ) : ℝ) =
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
                (1 / (Nat.totient (d * l) : ℝ) - 1 / ((d * l : ℕ) : ℝ)) := by ring
          rw [heq, abs_mul, abs_mul, abs_of_nonneg hΛ0]
          calc |(ArithmeticFunction.moebius d : ℝ)| * ArithmeticFunction.vonMangoldt l *
                |(1 : ℝ) / (Nat.totient (d * l) : ℝ) - 1 / ((d * l : ℕ) : ℝ)|
              ≤ (1 * L) * ((4 * L / z) / ((d * l : ℕ) : ℝ)) :=
                mul_le_mul (mul_le_mul hmu hΛL hΛ0 zero_le_one)
                  (htot (d * l) hdl1 hdlx hr) (abs_nonneg _) (by positivity)
            _ = (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (l : ℝ)) := by
                push_cast; ring
        · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hco), sub_zero]
          have h0 : (if Nat.Coprime (d * l) (m * h) then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
                Rr z (d * l) / (Nat.totient (d * l) : ℝ) else 0) = 0 := by
            split_ifs with hcd
            · have hnr : ¬ (∀ p ∈ (d * l).primeFactors, z < (p : ℝ)) := fun hr =>
                hco ((coP_P0_iff_pos (by linarith) hdl1 hmh0).mpr ⟨hr, hcd⟩)
              have hRr0 : Rr z (d * l) = 0 := by
                unfold Rr; exact ite_eq_right_iff.mpr (fun h' => absurd h' hnr)
              rw [hRr0, mul_zero, zero_div]
            · rfl
          rw [h0, abs_zero]; positivity
      calc _ ≤ ∑ l ∈ Finset.Icc 1 U,
            ((4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ))) * ((1 : ℝ) / (l : ℝ)) :=
            Finset.sum_le_sum hinner
        _ = ((4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ))) * ∑ l ∈ Finset.Icc 1 U, (1 : ℝ) / (l : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ ((4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ))) * (2 * L) :=
            mul_le_mul_of_nonneg_left hH_U (by positivity)
        _ = (8 * L ^ 3 / z) * ((1 : ℝ) / (d : ℝ)) := by ring
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, (8 * L ^ 3 / z) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hpt
      _ = (8 * L ^ 3 / z) * ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (8 * L ^ 3 / z) * (2 * L) := mul_le_mul_of_nonneg_left hH_U (by positivity)
      _ = 16 * L ^ 4 / z := by ring
  set σ : ℝ := 1 / (4 * L ^ ((3 : ℝ) / 10)) with hσdef
  have hσ_pos : 0 < σ := by positivity
  have hσ_lt1 : σ < 1 := by
    rw [hσdef, div_lt_one (by positivity)]; linarith
  set V : ℕ := Nat.floor (Real.sqrt (U : ℝ))
  have hVV : V * V ≤ U := by
    have h1 : ((V * V : ℕ) : ℝ) ≤ (U : ℝ) := by
      push_cast
      have hle : (V : ℝ) ≤ Real.sqrt (U : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      calc (V : ℝ) * (V : ℝ) ≤ Real.sqrt (U : ℝ) * Real.sqrt (U : ℝ) :=
            mul_le_mul hle hle (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
        _ = (U : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    exact_mod_cast h1
  have hV_ge : (x : ℝ) ^ (lam / 25) ≤ (V : ℝ) := by
    have hxlam_ge : (4 : ℝ) ≤ (x : ℝ) ^ (lam / 100) := by
      rw [Real.rpow_def_of_pos hxpos]
      have h1 : 2 ≤ L * (lam / 100) := by
        rw [div_le_iff₀ hlam] at hL_lam; linarith
      have h2 := Real.add_one_le_exp (L * (lam / 100) / 2)
      have h3 : (L * (lam / 100) / 2 + 1) ^ 2 ≤ Real.exp (L * (lam / 100)) := by
        calc (L * (lam / 100) / 2 + 1) ^ 2 ≤ (Real.exp (L * (lam / 100) / 2)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h2 2
          _ = Real.exp (L * (lam / 100)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      nlinarith
    have hU_ge : (x : ℝ) ^ (lam / 10) / 2 ≤ (U : ℝ) := by
      have h1 : (x : ℝ) ^ (lam / 10) - 1 < (U : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (2 : ℝ) ≤ (x : ℝ) ^ (lam / 10) := by
        have := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx1)
          (show lam / 100 ≤ lam / 10 by linarith)
        linarith
      linarith
    have hsqrt_ge : 2 * (x : ℝ) ^ (lam / 25) ≤ Real.sqrt (U : ℝ) := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
      have hpow : (2 * (x : ℝ) ^ (lam / 25)) ^ 2 = 4 * (x : ℝ) ^ (2 * lam / 25) := by
        rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
          ← Real.rpow_natCast ((x : ℝ) ^ (lam / 25)), ← Real.rpow_mul hxpos.le]
        congr 2; push_cast; ring
      rw [hpow]
      have hstep : 4 * (x : ℝ) ^ (2 * lam / 25) ≤ (x : ℝ) ^ (lam / 100) * (x : ℝ) ^ (2 * lam / 25) :=
        mul_le_mul_of_nonneg_right hxlam_ge (by positivity)
      have hstep2 : (x : ℝ) ^ (lam / 100) * (x : ℝ) ^ (2 * lam / 25) = (x : ℝ) ^ (9 * lam / 100) := by
        rw [← Real.rpow_add hxpos]; congr 1; ring
      have hstep3 : 2 * (x : ℝ) ^ (9 * lam / 100) ≤ (x : ℝ) ^ (lam / 10) := by
        have hmul := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (x : ℝ) ^ (lam / 100) by linarith)
          (show 0 ≤ (x : ℝ) ^ (9 * lam / 100) by positivity)
        rw [← Real.rpow_add hxpos] at hmul
        convert hmul using 2; ring
      linarith
    have hVlt := Nat.sub_one_lt_floor (Real.sqrt (U : ℝ))
    have h1le : (1 : ℝ) ≤ (x : ℝ) ^ (lam / 25) := Real.one_le_rpow (by exact_mod_cast hx1) (by positivity)
    linarith
  have hV1 : 1 ≤ V := by
    have h1 : (1 : ℝ) ≤ (V : ℝ) := le_trans (Real.one_le_rpow (by exact_mod_cast hx1) (by positivity)) hV_ge
    exact_mod_cast h1
  obtain ⟨hTP, hTlP⟩ := hcore P σ hσ_pos hσ_lt1 U V hV1 hVV
  have hPiP_le : PiP P (1 - σ) ≤ Cp * L ^ 3 := hPiP x hxp' m hm hmx
  have hV_decay : (V : ℝ) ^ (-(1 : ℝ) / 40) + (V : ℝ) ^ (-σ) ≤ 2 * L ^ (-(A + 7)) := by
    have h1 : (V : ℝ) ^ (-(1 : ℝ) / 40) ≤ L ^ (-(A + 7)) := by
      have ha : (V : ℝ) ^ (-(1 : ℝ) / 40) ≤ ((x : ℝ) ^ (lam / 25)) ^ (-(1 : ℝ) / 40) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hV_ge (by norm_num)
      have hb' : ((x : ℝ) ^ (lam / 25)) ^ (-(1 : ℝ) / 40) = (Real.exp ((lam / 1000) * L))⁻¹ := by
        rw [← Real.rpow_mul hxpos.le, Real.rpow_def_of_pos hxpos, ← Real.exp_neg]
        congr 1; rw [← hLdef]; ring
      rw [hb'] at ha
      have hc := hLv L hL_Lv
      rw [Real.rpow_one] at hc
      have hd : (Real.exp ((lam / 1000) * L))⁻¹ ≤ L ^ (-(A + 7)) := by
        rw [Real.rpow_neg hL0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hL0 _) hc
      exact le_trans ha hd
    have h2 : (V : ℝ) ^ (-σ) ≤ L ^ (-(A + 7)) := by
      have ha : (V : ℝ) ^ (-σ) ≤ ((x : ℝ) ^ (lam / 25)) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hV_ge (by linarith)
      have hb' : ((x : ℝ) ^ (lam / 25)) ^ (-σ) = (Real.exp ((lam / 100) * L ^ ((7 : ℝ) / 10)))⁻¹ := by
        rw [← Real.rpow_mul hxpos.le, Real.rpow_def_of_pos hxpos, ← Real.exp_neg]
        congr 1
        rw [← hLdef, hσdef]
        have hLpow : L * (L ^ ((3 : ℝ) / 10))⁻¹ = L ^ ((7 : ℝ) / 10) := by
          rw [show ((7 : ℝ) / 10) = 1 + -((3 : ℝ) / 10) by norm_num,
            Real.rpow_add hL0, Real.rpow_one, Real.rpow_neg hL0.le]
        calc L * (lam / 25 * -(1 / (4 * L ^ ((3 : ℝ) / 10))))
            = -((lam / 100) * (L * (L ^ ((3 : ℝ) / 10))⁻¹)) := by ring
          _ = -((lam / 100) * L ^ ((7 : ℝ) / 10)) := by rw [hLpow]
      rw [hb'] at ha
      have hc := hLs L hL_Ls
      have hd : (Real.exp ((lam / 100) * L ^ ((7 : ℝ) / 10)))⁻¹ ≤ L ^ (-(A + 7)) := by
        rw [Real.rpow_neg hL0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hL0 _) hc
      exact le_trans ha hd
    linarith
  have hTP_le : |TP P U| ≤ 2 * Kc * Cp * L ^ (-(A + 4)) := by
    have h1 : Kc * ((V : ℝ) ^ (-(1 : ℝ) / 40) + (V : ℝ) ^ (-σ)) * PiP P (1 - σ) ≤
        Kc * (2 * L ^ (-(A + 7))) * (Cp * L ^ 3) := by
      apply mul_le_mul _ hPiP_le (PiP_nonneg P (1 - σ) (by linarith)) (by positivity)
      exact mul_le_mul_of_nonneg_left hV_decay (by linarith)
    have h2 : Kc * (2 * L ^ (-(A + 7))) * (Cp * L ^ 3) = 2 * Kc * Cp * L ^ (-(A + 4)) := by
      rw [show L ^ 3 = L ^ (3 : ℝ) by norm_cast]
      calc Kc * (2 * L ^ (-(A + 7))) * (Cp * L ^ (3 : ℝ))
          = 2 * Kc * Cp * (L ^ (-(A + 7)) * L ^ (3 : ℝ)) := by ring
        _ = 2 * Kc * Cp * L ^ (-(A + 4)) := by rw [← Real.rpow_add hL0]; congr 2; ring
    linarith
  have hTlP_le : |TlP P U + PiP P 1| ≤ 4 * Kc * Cp * L ^ (-(A + 3)) := by
    have hlogU : 1 + Real.log (U : ℝ) ≤ 2 * L := by
      have h2 : Real.log (U : ℝ) ≤ L := by
        by_cases hU0 : U = 0
        · rw [hU0]; simp; linarith
        · exact Real.log_le_log (by positivity) (by exact_mod_cast hU_le_x)
      linarith
    have h1 : Kc * (1 + Real.log (U : ℝ)) * ((V : ℝ) ^ (-(1 : ℝ) / 40) + (V : ℝ) ^ (-σ)) *
          PiP P (1 - σ) ≤
        Kc * (2 * L) * (2 * L ^ (-(A + 7))) * (Cp * L ^ 3) := by
      apply mul_le_mul _ hPiP_le (PiP_nonneg P (1 - σ) (by linarith)) (by positivity)
      apply mul_le_mul _ hV_decay (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hlogU (by linarith)
    have h2 : Kc * (2 * L) * (2 * L ^ (-(A + 7))) * (Cp * L ^ 3) =
        4 * Kc * Cp * L ^ (-(A + 3)) := by
      have hL4 : L * L ^ 3 = L ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      calc Kc * (2 * L) * (2 * L ^ (-(A + 7))) * (Cp * L ^ 3)
          = 4 * Kc * Cp * (L ^ (-(A + 7)) * (L * L ^ 3)) := by ring
        _ = 4 * Kc * Cp * (L ^ (-(A + 7)) * L ^ (4 : ℝ)) := by rw [hL4]
        _ = 4 * Kc * Cp * L ^ (-(A + 3)) := by rw [← Real.rpow_add hL0]; congr 2; ring
    linarith
  have hEuler_diff : |Vz b x m * PiP P 1 - Sbe b m| ≤ 1500 * Real.exp 6 * L ^ (-A) := by
    have hVeq := Vz_mul_PiP_eq b hb x m hm hcop heven
    have hSbe_eq : Sbe b m =
        2 * C2 * ((∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          rhoFn m) := by
      unfold Sbe Sb
      rw [ite_eq_left_iff.mpr (fun h' => absurd ⟨hcop, heven⟩ h')]
      ring
    have hmh_fac : (∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        rhoFn m = ∏ p ∈ (m * h).primeFactors.filter (fun p => 2 < p),
          ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      unfold rhoFn
      rw [Nat.primeFactors_mul (by omega) (by omega), Finset.filter_union,
        Finset.prod_union (Finset.disjoint_filter_filter hcop.disjoint_primeFactors), mul_comm]
    rw [hVeq, hSbe_eq, hmh_fac]
    have hsub : 2 * (∏ p ∈ P.filter (fun p => 2 < p), tC p) *
          (∏ p ∈ (m * h).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) -
        2 * C2 *
          (∏ p ∈ (m * h).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
        2 * (∏ p ∈ P.filter (fun p => 2 < p), tC p - C2) *
          (∏ p ∈ (m * h).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      ring
    rw [hsub, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hprod_nn : 0 ≤ ∏ p ∈ (m * h).primeFactors.filter (fun p => 2 < p),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      apply Finset.prod_nonneg; intro p hp
      have h2 : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      apply div_nonneg <;> linarith
    rw [abs_of_nonneg hprod_nn]
    have hC2diff := prod_tC_sub_C2_le z (by linarith) h m hmh0
    have hrho := rho_prod_le (m * h) hmh2
    have hlogmh : Real.log ((m * h : ℕ) : ℝ) ≤ 3 * L := by
      have hnat : m * h ≤ x ^ 3 := by
        calc m * h ≤ (2 * x) * x := Nat.mul_le_mul hmx hhx
          _ = 2 * x ^ 2 := by ring
          _ ≤ x * x ^ 2 := Nat.mul_le_mul_right (x ^ 2) (by omega)
          _ = x ^ 3 := by ring
      have hmhle : ((m * h : ℕ) : ℝ) ≤ (x : ℝ) ^ 3 := by exact_mod_cast hnat
      have hpos : (0 : ℝ) < ((m * h : ℕ) : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hmh0)
      have h' := Real.log_le_log hpos hmhle
      rw [Real.log_pow] at h'; simpa using h'
    have hrho_L : ∏ p ∈ (m * h).primeFactors.filter (fun p => 2 < p),
          ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 375 * Real.exp 6 * L ^ 3 := by
      have h1 : 2 * Real.log ((m * h : ℕ) : ℝ) + 1 ≤ 7 * L := by linarith
      have h2 : (2 * Real.log ((m * h : ℕ) : ℝ) + 1) ^ 3 ≤ (7 * L) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      calc _ ≤ Real.exp 6 * (7 * L) ^ 3 := le_trans hrho (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
        _ = 343 * Real.exp 6 * L ^ 3 := by ring
        _ ≤ 375 * Real.exp 6 * L ^ 3 := by
            have : 0 ≤ Real.exp 6 * L ^ 3 := by positivity
            linarith
    have hZinv : 1 / ((Nat.floor z : ℝ) - 1) ≤ 2 / z := by
      have hfl : z - 1 < (Nat.floor z : ℝ) := Nat.sub_one_lt_floor z
      have hden : z / 2 ≤ (Nat.floor z : ℝ) - 1 := by linarith
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have hL3z' : L ^ 3 / z ≤ L ^ (-A) := by
      have h1 : L ^ (A + 3) ≤ z := le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hz_ge
      rw [div_le_iff₀ (by linarith)]
      have h2 : L ^ 3 = L ^ (-A) * L ^ (A + 3) := by
        rw [← Real.rpow_add hL0, show -A + (A + 3) = ((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL0.le _)
    calc 2 * |∏ p ∈ P.filter (fun p => 2 < p), tC p - C2| *
          (∏ p ∈ (m * h).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2))
        ≤ 2 * (2 / z) * (375 * Real.exp 6 * L ^ 3) := by
          apply mul_le_mul _ hrho_L hprod_nn (by positivity)
          exact mul_le_mul_of_nonneg_left (le_trans hC2diff hZinv) (by norm_num)
      _ = 1500 * Real.exp 6 * (L ^ 3 / z) := by ring
      _ ≤ 1500 * Real.exp 6 * L ^ (-A) := mul_le_mul_of_nonneg_left hL3z' (by positivity)
  have hDm_split : Dm lam b x m y - PiP P 1 =
      y * ((∑ d ∈ Finset.Icc 1 U, feT b x m d) - TP P U) -
      ((∑ d ∈ Finset.Icc 1 U, feT b x m d * Real.log (d : ℝ)) - TlP P U) -
      ((∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 U,
        (if Nat.Coprime (d * l) (m * h) then
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
            Rr z (d * l) / (Nat.totient (d * l) : ℝ) else 0)) - LamSum * TP P U) +
      (y - LamSum) * TP P U - (TlP P U + PiP P 1) := by
    unfold Dm
    have hlin : (∑ d ∈ Finset.Icc 1 U, feT b x m d * (y - Real.log (d : ℝ))) =
        y * (∑ d ∈ Finset.Icc 1 U, feT b x m d) -
        (∑ d ∈ Finset.Icc 1 U, feT b x m d * Real.log (d : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro d _; ring
    rw [hlin, ← hzdef]; ring
  have hL_pow_le : ∀ k : ℕ, (k : ℝ) ≤ 6 → L ^ k / z ≤ L ^ (-A) := by
    intro k hk
    have h1 : L ^ (A + (k : ℝ)) ≤ z := le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hz_ge
    rw [div_le_iff₀ (by linarith)]
    have h2 : L ^ k = L ^ (-A) * L ^ (A + (k : ℝ)) := by
      rw [← Real.rpow_add hL0, show -A + (A + (k : ℝ)) = (k : ℝ) by ring, Real.rpow_natCast]
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL0.le _)
  have hDm_err : |Dm lam b x m y - PiP P 1| ≤ (64 * Kc * Cp + 100) * L ^ (-A) := by
    rw [hDm_split]
    have ha1 : |y * ((∑ d ∈ Finset.Icc 1 U, feT b x m d) - TP P U)| ≤ 8 * L ^ (-A) := by
      rw [abs_mul, abs_of_nonneg hy0]
      calc y * |(∑ d ∈ Finset.Icc 1 U, feT b x m d) - TP P U|
          ≤ L * (8 * L ^ 2 / z) := mul_le_mul hyL hS1_diff (abs_nonneg _) hL0.le
        _ = 8 * (L ^ 3 / z) := by ring
        _ ≤ 8 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 3 (by norm_num)) (by norm_num)
    have ha2 : |(∑ d ∈ Finset.Icc 1 U, feT b x m d * Real.log (d : ℝ)) - TlP P U| ≤
        8 * L ^ (-A) := by
      calc _ ≤ 8 * L ^ 3 / z := hS2_diff
        _ = 8 * (L ^ 3 / z) := by ring
        _ ≤ 8 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 3 (by norm_num)) (by norm_num)
    have ha3 : |(∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 U,
          (if Nat.Coprime (d * l) (m * h) then
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
              Rr z (d * l) / (Nat.totient (d * l) : ℝ) else 0)) - LamSum * TP P U| ≤
        16 * L ^ (-A) := by
      calc _ ≤ 16 * L ^ 4 / z := hS3_diff
        _ = 16 * (L ^ 4 / z) := by ring
        _ ≤ 16 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 4 (by norm_num)) (by norm_num)
    have ha4 : |(y - LamSum) * TP P U| ≤ 6 * Kc * Cp * L ^ (-A) := by
      rw [abs_mul]
      have hyLam : |y - LamSum| ≤ 3 * L ^ 2 := by
        rw [abs_le]
        have hLL : L ≤ L ^ 2 := by nlinarith
        constructor <;> linarith [hLamSum_bounds.1, hLamSum_bounds.2]
      calc |y - LamSum| * |TP P U|
          ≤ (3 * L ^ 2) * (2 * Kc * Cp * L ^ (-(A + 4))) :=
            mul_le_mul hyLam hTP_le (abs_nonneg _) (by positivity)
        _ = 6 * Kc * Cp * (L ^ 2 * L ^ (-(A + 4))) := by ring
        _ ≤ 6 * Kc * Cp * L ^ (-A) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [show L ^ 2 = L ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hL0]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have ha5 : |TlP P U + PiP P 1| ≤ 4 * Kc * Cp * L ^ (-A) := by
      calc |TlP P U + PiP P 1| ≤ 4 * Kc * Cp * L ^ (-(A + 3)) := hTlP_le
        _ ≤ 4 * Kc * Cp * L ^ (-A) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
    have htri : ∀ a1 a2 a3 a4 a5 : ℝ, |a1 - a2 - a3 + a4 - a5| ≤ |a1| + |a2| + |a3| + |a4| + |a5| := by
      intro a1 a2 a3 a4 a5
      calc |a1 - a2 - a3 + a4 - a5| ≤ |a1 - a2 - a3 + a4| + |a5| := abs_sub _ _
        _ ≤ |a1 - a2 - a3| + |a4| + |a5| := by linarith [abs_add_le (a1 - a2 - a3) a4]
        _ ≤ |a1 - a2| + |a3| + |a4| + |a5| := by linarith [abs_sub (a1 - a2) a3]
        _ ≤ |a1| + |a2| + |a3| + |a4| + |a5| := by linarith [abs_sub a1 a2]
    have hLneg0 : 0 ≤ L ^ (-A) := Real.rpow_nonneg hL0.le _
    have hsum5 : 8 * L ^ (-A) + 8 * L ^ (-A) + 16 * L ^ (-A) + 6 * Kc * Cp * L ^ (-A) +
        4 * Kc * Cp * L ^ (-A) ≤ (64 * Kc * Cp + 100) * L ^ (-A) := by
      have hcoef : (32 + 10 * Kc * Cp) ≤ (64 * Kc * Cp + 100) := by
        have : 0 ≤ Kc * Cp := by positivity
        linarith
      calc 8 * L ^ (-A) + 8 * L ^ (-A) + 16 * L ^ (-A) + 6 * Kc * Cp * L ^ (-A) +
            4 * Kc * Cp * L ^ (-A)
          = (32 + 10 * Kc * Cp) * L ^ (-A) := by ring
        _ ≤ (64 * Kc * Cp + 100) * L ^ (-A) := mul_le_mul_of_nonneg_right hcoef hLneg0
    exact le_trans (htri _ _ _ _ _) (le_trans (add_le_add (add_le_add (add_le_add (add_le_add ha1 ha2) ha3) ha4) ha5) hsum5)
  have hVz_b := Vz_bounds b x m
  have hsplit_fin : Vz b x m * Dm lam b x m y - Sbe b m =
      Vz b x m * (Dm lam b x m y - PiP P 1) + (Vz b x m * PiP P 1 - Sbe b m) := by ring
  rw [hsplit_fin]
  calc |Vz b x m * (Dm lam b x m y - PiP P 1) + (Vz b x m * PiP P 1 - Sbe b m)|
      ≤ |Vz b x m * (Dm lam b x m y - PiP P 1)| + |Vz b x m * PiP P 1 - Sbe b m| := abs_add_le _ _
    _ ≤ 1 * ((64 * Kc * Cp + 100) * L ^ (-A)) + 1500 * Real.exp 6 * L ^ (-A) := by
        apply add_le_add _ hEuler_diff
        rw [abs_mul, abs_of_nonneg hVz_b.1]
        exact mul_le_mul hVz_b.2 hDm_err (abs_nonneg _) zero_le_one
    _ = Ctot * L ^ (-A) := by ring

end

end TIM
end KcSatheShift
