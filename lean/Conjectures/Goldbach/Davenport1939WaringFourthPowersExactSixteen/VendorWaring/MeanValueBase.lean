import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors


/- SPDX-License-Identifier: Apache-2.0
Original source: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8639aa2a71f44296f6514b2fbaf3464ba565a987/lean/Conjectures/Goldbach/HardyLittlewood1922WaringAsymptoticMajorMinor/MeanValueBase.lean
Relocated as a private standalone proof dependency; original source credit retained.
License terms: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8639aa2a71f44296f6514b2fbaf3464ba565a987/LICENSE
-/
/- Adapted from the analytic number theory library by lixiang90 (Apache-2.0), as vendored in goldbach-proofs. -/
/-!
# Vinogradov Mean Value, Hua's Lemma, and Complete Exponential Sums

This file develops multi-dimensional Vinogradov mean values, Hua's lemma, and bounds for complete
polynomial exponential sums modulo `q`:

- `torusIntegral`, `torusIntegralC`, `vinogradovF`, `vinogradovJ`, `vinogradovSolutionCount`, and
  the exact Diophantine solution-count identity `vinogradovJ_eq_card_solutions`.
- `hua_lemma_step` and `hua_lemma`: the `2^k`-th moment estimate on `[0, 1]` for degree-`k`
  Weyl sums `∑_{1 ≤ n ≤ N} exp (2πi α n^k)`, proved by induction via `j`-fold Weyl differencing
  and the elementary divisor bound.
- `completeExpSum`, `completeExpSum_mul_coprime` (Chinese Remainder Theorem multiplicativity),
  `completeExpSum_quadratic_bound`, `completeExpSum_prime_bound`,
  `completeExpSum_prime_pow_intermediate`, `completeExpSum_prime_pow_reduction`, and the sharp
  general bounds `completeExpSum_bound` and `completeExpSum_bound_rpow`.
-/

noncomputable section

open Complex Finset
open scoped BigOperators

namespace AnalyticNumberTheory.ExponentialSums

/-! ## Private additive character and elementary divisor helper -/

def hlWaring_vmvE (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * α * Complex.I)

lemma hlWaring_vmvE_zero : hlWaring_vmvE 0 = 1 := by
  simp [hlWaring_vmvE]

lemma hlWaring_vmvE_add (α β : ℝ) : hlWaring_vmvE (α + β) = hlWaring_vmvE α * hlWaring_vmvE β := by
  simp only [hlWaring_vmvE, Complex.ofReal_add]
  rw [← Complex.exp_add]
  congr 1
  ring

private lemma vmvE_sub (α β : ℝ) : hlWaring_vmvE (α - β) = hlWaring_vmvE α * hlWaring_vmvE (-β) := by
  simpa [sub_eq_add_neg] using hlWaring_vmvE_add α (-β)

private lemma vmvE_neg (α : ℝ) : hlWaring_vmvE (-α) = (hlWaring_vmvE α)⁻¹ := by
  simp only [hlWaring_vmvE, Complex.ofReal_neg, ← Complex.exp_neg]
  congr 1
  ring

lemma hlWaring_star_vmvE (α : ℝ) : star (hlWaring_vmvE α) = hlWaring_vmvE (-α) := by
  simp only [hlWaring_vmvE, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]
  ring

lemma hlWaring_vmv_norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, RCLike.mul_conj]
  push_cast
  rfl

lemma hlWaring_vmv_succ_le_two_pow (j : ℕ) : j + 1 ≤ 2 ^ j := by
  induction j with
  | zero => norm_num
  | succ m ih => rw [pow_succ']; omega

lemma hlWaring_prod_const_le_of_subset_of_one_le {α : Type*} {s t : Finset α} {B : ℝ}
    (hst : s ⊆ t) (hB : 1 ≤ B) :
    (∏ _a ∈ s, B) ≤ ∏ _a ∈ t, B := by
  simp only [Finset.prod_const]
  exact pow_le_pow_right₀ hB (Finset.card_le_card hst)

lemma hlWaring_vmv_intervalIntegral_re {f : ℝ → ℂ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 1) :
    ∫ x in (0 : ℝ)..1, (f x).re = (∫ x in (0 : ℝ)..1, f x).re :=
  intervalIntegral.intervalIntegral_re hf

lemma hlWaring_norm_vmvE (α : ℝ) : ‖hlWaring_vmvE α‖ = 1 := by
  rw [hlWaring_vmvE]
  have hre : (2 * Real.pi * (α : ℂ) * Complex.I).re = 0 := by
    simp [mul_assoc]
  rw [Complex.norm_exp, hre, Real.exp_zero]

lemma hlWaring_continuous_vmvE : Continuous hlWaring_vmvE := by
  unfold hlWaring_vmvE
  fun_prop

private lemma vmvE_int_eq_one (m : ℤ) : hlWaring_vmvE (m : ℝ) = 1 := by
  rw [hlWaring_vmvE]
  have h : (2 : ℂ) * Real.pi * ((m : ℝ) : ℂ) * Complex.I =
      (m : ℤ) * (2 * Real.pi * Complex.I) := by
    simp only [Complex.ofReal_intCast]
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I m

lemma hlWaring_vmvE_eq_of_int_sub {α β : ℝ} {m : ℤ} (h : α - β = m) : hlWaring_vmvE α = hlWaring_vmvE β := by
  have hα : α = β + m := by linarith
  rw [hα, hlWaring_vmvE_add, vmvE_int_eq_one, mul_one]

private lemma vmvE_pow_nat (α : ℝ) (n : ℕ) : (hlWaring_vmvE α) ^ n = hlWaring_vmvE (α * n) := by
  simp only [hlWaring_vmvE, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma hlWaring_intervalIntegral_vmvE_int (m : ℤ) :
    ∫ t in (0 : ℝ)..1, hlWaring_vmvE ((m : ℝ) * t) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm
    simp [hlWaring_vmvE_zero]
  · let c : ℂ := 2 * Real.pi * (m : ℝ) * Complex.I
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Int.cast_eq_zero, hm, Complex.I_ne_zero, or_self, not_false_eq_true]
    have hrew : (fun t : ℝ => hlWaring_vmvE ((m : ℝ) * t)) = fun t : ℝ => Complex.exp (c * t) := by
      ext t
      simp only [hlWaring_vmvE, c, Complex.ofReal_mul]
      congr 1
      ring
    rw [hrew, integral_exp_mul_complex hc]
    have h1 : Complex.exp (c * (1 : ℝ)) = 1 := by
      simp only [c, Complex.ofReal_one, mul_one]
      exact vmvE_int_eq_one m
    have h0 : Complex.exp (c * (0 : ℝ)) = 1 := by
      simp [c]
    rw [h1, h0, sub_self, zero_div]

lemma hlWaring_vmvE_eq_one_iff_int (α : ℝ) : hlWaring_vmvE α = 1 ↔ ∃ m : ℤ, α = m := by
  constructor
  · intro h
    rw [hlWaring_vmvE, Complex.exp_eq_one_iff] at h
    rcases h with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have him := congrArg Complex.im hm
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hre : 2 * Real.pi * α = m * (2 * Real.pi) := by
      simpa [mul_assoc, Complex.ofReal_mul, Complex.mul_im] using him
    exact mul_left_cancel₀ h2pi (by linarith)
  · rintro ⟨m, rfl⟩
    exact vmvE_int_eq_one m

lemma hlWaring_completeExpSum_linear_int_eq (q : ℕ) (hq : 1 ≤ q) (c : ℤ) :
    ∑ x ∈ Finset.range q, hlWaring_vmvE ((c : ℝ) * (x : ℝ) / q) =
      if (q : ℤ) ∣ c then (q : ℂ) else 0 := by
  have hrew : ∀ x : ℕ, hlWaring_vmvE ((c : ℝ) * (x : ℝ) / q) = (hlWaring_vmvE ((c : ℝ) / q)) ^ x := by
    intro x
    rw [vmvE_pow_nat]
    congr 1
    ring
  simp_rw [hrew]
  split_ifs with hdvd
  · rcases hdvd with ⟨m, hm⟩
    have hz : hlWaring_vmvE ((c : ℝ) / q) = 1 := by
      refine (hlWaring_vmvE_eq_one_iff_int _).mpr ⟨m, ?_⟩
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have hc : (c : ℝ) = (q : ℝ) * (m : ℝ) := by exact_mod_cast hm
      rw [hc]
      field_simp [hq0]
    simp [hz]
  · have hz1 : hlWaring_vmvE ((c : ℝ) / q) ≠ 1 := by
      intro hz
      rcases (hlWaring_vmvE_eq_one_iff_int _).mp hz with ⟨m, hm⟩
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have hc : (c : ℝ) = (q : ℝ) * (m : ℝ) := (div_eq_iff hq0).mp hm |>.trans (mul_comm _ _)
      have hci : c = (q : ℤ) * m := by exact_mod_cast hc
      exact hdvd ⟨m, hci⟩
    rw [geom_sum_eq hz1 q, vmvE_pow_nat]
    have hzq : hlWaring_vmvE ((c : ℝ) / q * (q : ℝ)) = 1 := by
      refine (hlWaring_vmvE_eq_one_iff_int _).mpr ⟨c, ?_⟩
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      field_simp [hq0]
    rw [hzq, sub_self, zero_div]

private lemma vmv_nat_add_one_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => norm_num
  | succ a ih =>
      rw [pow_succ']
      omega

private lemma vmv_prime_pow_divisors_le_of_large {δ : ℝ} (_hδ : 0 < δ) {p : ℕ}
    (hp2 : (2 : ℝ) ≤ (p : ℝ) ^ δ) (a : ℕ) :
    ((a + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ (a * δ) := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hpow : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast vmv_nat_add_one_le_two_pow a
  calc ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := hpow
    _ ≤ ((p : ℝ) ^ δ) ^ a := pow_le_pow_left₀ zero_le_two hp2 a
    _ = (p : ℝ) ^ ((a : ℝ) * δ) := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ δ) a, ← Real.rpow_mul hp0, mul_comm]

private lemma vmv_prime_pow_divisors_le_all {δ : ℝ} (hδ : 0 < δ) {p : ℕ} (hp : 2 ≤ p)
    (a : ℕ) :
    ((a + 1 : ℕ) : ℝ) ≤ (1 / min 1 (δ * Real.log 2)) * (p : ℝ) ^ (a * δ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let η : ℝ := min 1 (δ * Real.log 2)
  have hη_pos : 0 < η := lt_min zero_lt_one (mul_pos hδ hlog2)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ δ * Real.log 2 := min_le_right _ _
  have hexp : η * (a + 1 : ℝ) ≤ (2 : ℝ) ^ ((a : ℝ) * δ) := by
    have hlin : η * ((a : ℝ) + 1) ≤ (a : ℝ) * (δ * Real.log 2) + 1 := by
      have h1 : η * (a : ℝ) ≤ (a : ℝ) * (δ * Real.log 2) := by
        calc η * (a : ℝ) ≤ (δ * Real.log 2) * (a : ℝ) :=
              mul_le_mul_of_nonneg_right hη2 (Nat.cast_nonneg a)
          _ = (a : ℝ) * (δ * Real.log 2) := mul_comm _ _
      linarith only [h1, hη1]
    have hexp_le : (a : ℝ) * (δ * Real.log 2) + 1 ≤ Real.exp ((a : ℝ) * (δ * Real.log 2)) :=
      Real.add_one_le_exp _
    have hrpow : Real.exp ((a : ℝ) * (δ * Real.log 2)) = (2 : ℝ) ^ ((a : ℝ) * δ) := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      congr 1
      ring
    linarith only [hlin, hexp_le, hrpow]
  have hp_rpow : (2 : ℝ) ^ ((a : ℝ) * δ) ≤ (p : ℝ) ^ ((a : ℝ) * δ) :=
    Real.rpow_le_rpow zero_le_two (by exact_mod_cast hp) (by positivity)
  have hmul : η * ((a + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ ((a : ℝ) * δ) := by
    push_cast
    exact hexp.trans hp_rpow
  have hdiv : ((a + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ ((a : ℝ) * δ) / η :=
    (le_div_iff₀' hη_pos).mpr hmul
  simpa [div_eq_mul_inv, mul_comm] using hdiv

lemma hlWaring_vmv_card_divisors_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let B : ℝ := 1 / min 1 (δ * Real.log 2)
  have hB1 : 1 ≤ B := by
    have hη_pos : 0 < min 1 (δ * Real.log 2) := lt_min zero_lt_one (mul_pos hδ hlog2)
    have hη1 : min 1 (δ * Real.log 2) ≤ 1 := min_le_left _ _
    exact (one_le_div hη_pos).mpr hη1
  have hmain : ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤
        (∏ _p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ^ δ < 2), B) * (n : ℝ) ^ δ := by
    intro n hn
    induction n using Nat.strongRecOn with
    | ind n ih =>
        by_cases hn1 : n = 1
        · subst hn1
          simp
        · have hn2 : 2 ≤ n := by omega
          let p := n.minFac
          have hp : p.Prime := Nat.minFac_prime hn1
          let q₁ := p ^ n.factorization p
          let q₂ := n / q₁
          have hq_mul : q₁ * q₂ = n := Nat.ordProj_mul_ordCompl_eq_self n p
          have hn0 : n ≠ 0 := by omega
          have hcop_p : Nat.Coprime p q₂ := Nat.coprime_ordCompl hp hn0
          have hcop : Nat.Coprime q₁ q₂ := hcop_p.pow_left (n.factorization p)
          have hq₂_pos : 1 ≤ q₂ := Nat.ordCompl_pos p hn0
          have hp_dvd : p ∣ n := Nat.minFac_dvd n
          have hp_fac : 1 ≤ n.factorization p :=
            (hp.dvd_iff_one_le_factorization hn0).mp hp_dvd
          have hp_le_q₁ : p ≤ q₁ := by
            have h1 : p ^ 1 ≤ p ^ (n.factorization p) := Nat.pow_le_pow_right hp.pos hp_fac
            simpa [q₁] using h1
          have hq₂_lt : q₂ < n := by
            calc q₂ = 1 * q₂ := (one_mul q₂).symm
              _ < p * q₂ := Nat.mul_lt_mul_of_pos_right hp.one_lt hq₂_pos
              _ ≤ q₁ * q₂ := Nat.mul_le_mul_right q₂ hp_le_q₁
              _ = n := hq_mul
          have ih2 := ih q₂ hq₂_lt hq₂_pos
          have hcard_mul : n.divisors.card = q₁.divisors.card * q₂.divisors.card := by
            rw [← hq_mul]
            exact Nat.Coprime.card_divisors_mul hcop
          have hq₁_card : q₁.divisors.card = n.factorization p + 1 := by
            dsimp only [q₁]
            rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
          have hq₁_bound :
              (q₁.divisors.card : ℝ) ≤
                (if (p : ℝ) ^ δ < 2 then B else 1) * (q₁ : ℝ) ^ δ := by
            rw [hq₁_card]
            have hq₁_cast : (q₁ : ℝ) ^ δ = (p : ℝ) ^ ((n.factorization p : ℝ) * δ) := by
              dsimp only [q₁]
              push_cast
              rw [← Real.rpow_natCast (p : ℝ) (n.factorization p),
                ← Real.rpow_mul (Nat.cast_nonneg p)]
            rw [hq₁_cast]
            split_ifs with hlt
            · exact vmv_prime_pow_divisors_le_all hδ hp.two_le (n.factorization p)
            · rw [one_mul]
              exact vmv_prime_pow_divisors_le_of_large hδ (not_lt.mp hlt) (n.factorization p)
          have hq₁0 : q₁ ≠ 0 := (Nat.ordProj_pos n p).ne'
          have hq₂0 : q₂ ≠ 0 := by omega
          have hpf : n.primeFactors = insert p q₂.primeFactors := by
            rw [← hq_mul, Nat.primeFactors_mul hq₁0 hq₂0]
            have hq₁_pf : q₁.primeFactors = {p} := by
              dsimp only [q₁]
              exact Nat.primeFactors_prime_pow (by omega : n.factorization p ≠ 0) hp
            rw [hq₁_pf, Finset.singleton_union]
          have hp_not_mem : p ∉ q₂.primeFactors := by
            intro hm
            exact Nat.not_dvd_ordCompl hp hn0 (Nat.dvd_of_mem_primeFactors hm)
          have hfilt :
              n.primeFactors.filter (fun r : ℕ => (r : ℝ) ^ δ < 2) =
                if (p : ℝ) ^ δ < 2 then
                  insert p (q₂.primeFactors.filter (fun r : ℕ => (r : ℝ) ^ δ < 2))
                else q₂.primeFactors.filter (fun r : ℕ => (r : ℝ) ^ δ < 2) := by
            rw [hpf]
            ext r
            simp only [Finset.mem_filter, Finset.mem_insert]
            split_ifs with hlt <;> simp only [Finset.mem_insert, Finset.mem_filter]
            · constructor
              · rintro ⟨rfl | hr, hrlt⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hr, hrlt⟩
              · rintro (rfl | ⟨hr, hrlt⟩)
                · exact ⟨Or.inl rfl, hlt⟩
                · exact ⟨Or.inr hr, hrlt⟩
            · constructor
              · rintro ⟨rfl | hr, hrlt⟩
                · exact False.elim (hlt hrlt)
                · exact ⟨hr, hrlt⟩
              · rintro ⟨hr, hrlt⟩
                exact ⟨Or.inr hr, hrlt⟩
          have hp_not_filt : p ∉ q₂.primeFactors.filter (fun r : ℕ => (r : ℝ) ^ δ < 2) :=
            fun h => hp_not_mem (Finset.mem_filter.mp h).1
          have hprod_eq :
              ∏ _r ∈ n.primeFactors.filter (fun r : ℕ => (r : ℝ) ^ δ < 2), B =
                (if (p : ℝ) ^ δ < 2 then B else 1) *
                  ∏ _r ∈ q₂.primeFactors.filter (fun r : ℕ => (r : ℝ) ^ δ < 2), B := by
            rw [hfilt]
            split_ifs with hlt
            · rw [Finset.prod_insert hp_not_filt]
            · rw [one_mul]
          have hnrpow : (n : ℝ) ^ δ = (q₁ : ℝ) ^ δ * (q₂ : ℝ) ^ δ := by
            rw [← hq_mul]
            push_cast
            exact Real.mul_rpow (Nat.cast_nonneg q₁) (Nat.cast_nonneg q₂)
          rw [hprod_eq, hnrpow, hcard_mul]
          push_cast
          have h1 : 0 ≤ (q₁.divisors.card : ℝ) := Nat.cast_nonneg _
          have h2 : 0 ≤ (q₂.divisors.card : ℝ) := Nat.cast_nonneg _
          have h3 : 0 ≤ (if (p : ℝ) ^ δ < 2 then B else 1) * (q₁ : ℝ) ^ δ := by positivity
          calc (q₁.divisors.card : ℝ) * (q₂.divisors.card : ℝ)
              ≤ ((if (p : ℝ) ^ δ < 2 then B else 1) * (q₁ : ℝ) ^ δ) *
                  ((∏ _r ∈ q₂.primeFactors.filter (fun r : ℕ => (r : ℝ) ^ δ < 2), B) *
                    (q₂ : ℝ) ^ δ) := mul_le_mul hq₁_bound ih2 h2 h3
            _ = _ := by ring
  let M : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / δ)) + 1
  let U : Finset ℕ := (Finset.range M).filter Nat.Prime
  let C : ℝ := ∏ _p ∈ U, B
  have hC_pos : 0 < C := Finset.prod_pos fun _ _ => lt_of_lt_of_le zero_lt_one hB1
  refine ⟨C, hC_pos, fun n hn => ?_⟩
  have hsub : n.primeFactors.filter (fun p : ℕ => (p : ℝ) ^ δ < 2) ⊆ U := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    simp only [U, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, Nat.prime_of_mem_primeFactors hp.1⟩
    have hp_lt_pow : (p : ℝ) < (2 : ℝ) ^ (1 / δ) := by
      have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp.1).pos
      calc (p : ℝ) = ((p : ℝ) ^ δ) ^ (1 / δ) := by
            rw [← Real.rpow_mul hp0.le, mul_one_div_cancel hδ.ne', Real.rpow_one]
        _ < (2 : ℝ) ^ (1 / δ) := Real.rpow_lt_rpow (by positivity) hp.2 (div_pos zero_lt_one hδ)
    have hp_le_ceil : p ≤ Nat.ceil ((2 : ℝ) ^ (1 / δ)) :=
      Nat.lt_of_lt_of_le (Nat.lt_ceil.mpr hp_lt_pow) le_rfl |>.le
    omega
  have hprod_le :
      ∏ _p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ^ δ < 2), B ≤ C :=
    hlWaring_prod_const_le_of_subset_of_one_le hsub hB1
  exact (hmain n hn).trans (mul_le_mul_of_nonneg_right hprod_le (by positivity))

/-! ## Torus integrals and Vinogradov mean value J_{s,k}(N) -/

/-- Iterated integral over `[0, 1]^k` for a real-valued function on `Fin k → ℝ`. -/
noncomputable def torusIntegral : ∀ k : ℕ, ((Fin k → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | k + 1, f => ∫ t in (0 : ℝ)..1, torusIntegral k (fun α => f (Fin.cons t α))

/-- Iterated integral over `[0, 1]^k` for a complex-valued function on `Fin k → ℝ`. -/
noncomputable def torusIntegralC : ∀ k : ℕ, ((Fin k → ℝ) → ℂ) → ℂ
  | 0, f => f Fin.elim0
  | k + 1, f => ∫ t in (0 : ℝ)..1, torusIntegralC k (fun α => f (Fin.cons t α))

/-- Vinogradov exponential sum `∑_{1 ≤ n ≤ N} exp (2πi ∑_{j=1}^k α_j n^j)`. -/
def vinogradovF (k N : ℕ) (α : Fin k → ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N,
    Complex.exp (2 * Real.pi * (∑ j : Fin k, α j * (n : ℝ) ^ ((j : ℕ) + 1)) * Complex.I)

/-- Vinogradov mean value `J_{s,k}(N) = ∫_{[0,1]^k} ‖vinogradovF k N α‖^(2s) dα`. -/
noncomputable def vinogradovJ (s k N : ℕ) : ℝ :=
  torusIntegral k (fun α => ‖vinogradovF k N α‖ ^ (2 * s))

/-- Number of tuples `(x, y) ∈ [1, N]^s × [1, N]^s` satisfying `∑ x_i^j = ∑ y_i^j` for all
`1 ≤ j ≤ k`. -/
def vinogradovSolutionCount (s k N : ℕ) : ℕ :=
  let P := Fintype.piFinset (fun _ : Fin s => Finset.Icc 1 N)
  ((P ×ˢ P).filter fun xy =>
    ∀ j : Fin k, ∑ i : Fin s, (xy.1 i : ℕ) ^ ((j : ℕ) + 1) =
      ∑ i : Fin s, (xy.2 i : ℕ) ^ ((j : ℕ) + 1)).card

/-- Character of the real unit torus at an integral frequency vector. -/
def torusChar (k : ℕ) (m : Fin k → ℤ) (α : Fin k → ℝ) : ℂ :=
  ∏ j : Fin k, hlWaring_vmvE (α j * (m j : ℝ))

@[simp] theorem torusChar_zero (k : ℕ) (α : Fin k → ℝ) : torusChar k 0 α = 1 := by
  simp [torusChar,hlWaring_vmvE_zero]

theorem torusChar_add {k : ℕ} (m n : Fin k → ℤ) (α : Fin k → ℝ) :
    torusChar k (m+n) α = torusChar k m α * torusChar k n α := by
  simp [torusChar,mul_add,hlWaring_vmvE_add,prod_mul_distrib]

theorem torusChar_neg {k : ℕ} (m : Fin k → ℤ) (α : Fin k → ℝ) :
    torusChar k (-m) α = star (torusChar k m α) := by
  simp [torusChar,star_prod,hlWaring_star_vmvE]

theorem continuous_torusChar {k : ℕ} (m : Fin k → ℤ) : Continuous (torusChar k m) := by
  unfold torusChar
  exact continuous_finsetProd _ fun i _ => hlWaring_continuous_vmvE.comp ((continuous_apply i).mul continuous_const)

/-- Orthogonality of a finite linear combination of torus characters. -/
theorem torusIntegralC_char_sum_eq :
    ∀ (k : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℂ) (m : ι → Fin k → ℤ),
      torusIntegralC k (fun α => ∑ i ∈ s, c i * torusChar k (m i) α) =
        ∑ i ∈ s, c i * (if ∀ j : Fin k, m i j = 0 then (1 : ℂ) else 0)
  | 0, _, s, c, m => by
      simp [torusIntegralC, torusChar]
  | k + 1, _, s, c, m => by
      have hinner : ∀ t : ℝ,
          torusIntegralC k
            (fun α => ∑ i ∈ s, c i * torusChar (k + 1) (m i) (Fin.cons t α)) =
          ∑ i ∈ s,
            (c i * (if ∀ j : Fin k, m i j.succ = 0 then (1 : ℂ) else 0)) *
              hlWaring_vmvE ((m i 0 : ℝ) * t) := by
        intro t
        have hrew : (fun α : Fin k → ℝ =>
              ∑ i ∈ s, c i * torusChar (k + 1) (m i) (Fin.cons t α)) =
            fun α : Fin k → ℝ =>
              ∑ i ∈ s, (c i * hlWaring_vmvE ((m i 0 : ℝ) * t)) *
                torusChar k (fun j : Fin k => m i j.succ) α := by
          ext α
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [torusChar]
          rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [mul_comm t (m i 0 : ℝ)]
          ring
        rw [hrew, torusIntegralC_char_sum_eq k s _ _]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      simp only [torusIntegralC]
      simp_rw [hinner]
      have hint : ∀ i ∈ s, IntervalIntegrable
          (fun t : ℝ => (c i * (if ∀ j : Fin k, m i j.succ = 0 then (1 : ℂ) else 0)) *
            hlWaring_vmvE ((m i 0 : ℝ) * t)) MeasureTheory.volume 0 1 := by
        intro i _
        refine Continuous.intervalIntegrable ?_ 0 1
        exact continuous_const.mul (hlWaring_continuous_vmvE.comp (continuous_const.mul continuous_id))
      rw [intervalIntegral.integral_finsetSum hint]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul, hlWaring_intervalIntegral_vmvE_int (m i 0)]
      by_cases h0 : m i 0 = 0 <;> by_cases hsucc : ∀ j : Fin k, m i j.succ = 0
      · have hall : ∀ j : Fin (k + 1), m i j = 0 := Fin.forall_fin_succ.mpr ⟨h0, hsucc⟩
        simp [h0, hsucc, hall]
      · have hnot : ¬ ∀ j : Fin (k + 1), m i j = 0 := fun hf => hsucc (Fin.forall_fin_succ.mp hf).2
        simp [h0, hsucc, hnot]
      · have hnot : ¬ ∀ j : Fin (k + 1), m i j = 0 := fun hf => h0 (Fin.forall_fin_succ.mp hf).1
        simp [h0, hsucc, hnot]
      · have hnot : ¬ ∀ j : Fin (k + 1), m i j = 0 := fun hf => h0 (Fin.forall_fin_succ.mp hf).1
        simp [h0, hsucc, hnot]

/-- The real part of a character sum commutes with integration over the torus. -/
theorem torusIntegral_re_char_sum :
    ∀ (k : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℂ) (m : ι → Fin k → ℤ),
      torusIntegral k (fun α => (∑ i ∈ s, c i * torusChar k (m i) α).re) =
        (torusIntegralC k (fun α => ∑ i ∈ s, c i * torusChar k (m i) α)).re
  | 0, _, s, c, m => by
      simp [torusIntegral, torusIntegralC]
  | k + 1, _, s, c, m => by
      have hstep : ∀ t : ℝ,
          torusIntegral k
            (fun α => (∑ i ∈ s, c i * torusChar (k + 1) (m i) (Fin.cons t α)).re) =
          (torusIntegralC k
            (fun α => ∑ i ∈ s, c i * torusChar (k + 1) (m i) (Fin.cons t α))).re := by
        intro t
        have hrew : (fun α : Fin k → ℝ =>
              ∑ i ∈ s, c i * torusChar (k + 1) (m i) (Fin.cons t α)) =
            fun α : Fin k → ℝ =>
              ∑ i ∈ s, (c i * hlWaring_vmvE ((m i 0 : ℝ) * t)) *
                torusChar k (fun j : Fin k => m i j.succ) α := by
          ext α
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [torusChar]
          rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [mul_comm t (m i 0 : ℝ)]
          ring
        have hrew_re :
            (fun α : Fin k → ℝ => (∑ i ∈ s, c i * torusChar (k + 1) (m i) (Fin.cons t α)).re) =
            fun α : Fin k → ℝ =>
              (∑ i ∈ s, (c i * hlWaring_vmvE ((m i 0 : ℝ) * t)) *
                torusChar k (fun j : Fin k => m i j.succ) α).re := by
          ext α
          exact congrArg Complex.re (congrFun hrew α)
        rw [hrew, hrew_re, torusIntegral_re_char_sum k s _ _]
      have hinner : ∀ t : ℝ,
          torusIntegralC k
            (fun α => ∑ i ∈ s, c i * torusChar (k + 1) (m i) (Fin.cons t α)) =
          ∑ i ∈ s,
            (c i * (if ∀ j : Fin k, m i j.succ = 0 then (1 : ℂ) else 0)) *
              hlWaring_vmvE ((m i 0 : ℝ) * t) := by
        intro t
        have hrew : (fun α : Fin k → ℝ =>
              ∑ i ∈ s, c i * torusChar (k + 1) (m i) (Fin.cons t α)) =
            fun α : Fin k → ℝ =>
              ∑ i ∈ s, (c i * hlWaring_vmvE ((m i 0 : ℝ) * t)) *
                torusChar k (fun j : Fin k => m i j.succ) α := by
          ext α
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [torusChar]
          rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [mul_comm t (m i 0 : ℝ)]
          ring
        rw [hrew, torusIntegralC_char_sum_eq k s _ _]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hint : IntervalIntegrable
          (fun t : ℝ => torusIntegralC k
            (fun α => ∑ i ∈ s, c i * torusChar (k + 1) (m i) (Fin.cons t α)))
          MeasureTheory.volume 0 1 := by
        simp_rw [hinner]
        refine Continuous.intervalIntegrable ?_ 0 1
        refine continuous_finsetSum s fun i _ => ?_
        exact continuous_const.mul (hlWaring_continuous_vmvE.comp (continuous_const.mul continuous_id))
      simp only [torusIntegral, torusIntegralC]
      simp_rw [hstep]
      exact hlWaring_vmv_intervalIntegral_re hint

/-- Exact Diophantine identity expressing the Vinogradov mean value `vinogradovJ s k N` as the
number of integer solutions `(x, y) ∈ [1, N]^{2s}` to `∑ x_i^j = ∑ y_i^j` (`1 ≤ j ≤ k`). -/
theorem vinogradovJ_eq_card_solutions (s k N : ℕ) :
    vinogradovJ s k N = (vinogradovSolutionCount s k N : ℝ) := by
  let S_N : Finset ℕ := Finset.Icc 1 N
  let P := Fintype.piFinset (fun _ : Fin s => S_N)
  let m_xy : (Fin s → ℕ) × (Fin s → ℕ) → Fin k → ℤ := fun p j =>
    ∑ i : Fin s, (p.1 i : ℤ) ^ ((j : ℕ) + 1) -
      ∑ i : Fin s, (p.2 i : ℤ) ^ ((j : ℕ) + 1)
  have hnorm_eq : ∀ α : Fin k → ℝ,
      ‖vinogradovF k N α‖ ^ (2 * s) =
        (∑ p ∈ P ×ˢ P, (1 : ℂ) * torusChar k (m_xy p) α).re := by
    intro α
    have hpowC : ((‖vinogradovF k N α‖ ^ (2 * s) : ℝ) : ℂ) =
        (vinogradovF k N α * star (vinogradovF k N α)) ^ s := by
      rw [← hlWaring_vmv_norm_sq_eq_mul_star, ← Complex.ofReal_pow, ← pow_mul]
    have hbase : vinogradovF k N α * star (vinogradovF k N α) =
        ∑ q ∈ S_N ×ˢ S_N,
          torusChar k (fun j : Fin k => (q.1 : ℤ) ^ ((j : ℕ) + 1) - (q.2 : ℤ) ^ ((j : ℕ) + 1)) α := by
      rw [vinogradovF, star_sum, Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hchar : ∀ n : ℕ,
          Complex.exp (2 * Real.pi * (∑ j : Fin k, α j * (n : ℝ) ^ ((j : ℕ) + 1)) * Complex.I) =
            ∏ j : Fin k, hlWaring_vmvE (α j * ((n : ℤ) ^ ((j : ℕ) + 1) : ℝ)) := by
        intro n
        have hsum : (2 : ℂ) * Real.pi * ↑(∑ j : Fin k, α j * (n : ℝ) ^ ((j : ℕ) + 1)) * Complex.I =
            ∑ j : Fin k, (2 : ℂ) * Real.pi * ↑(α j * ((n : ℤ) ^ ((j : ℕ) + 1) : ℝ)) * Complex.I := by
          push_cast
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hsum, Complex.exp_sum]
        rfl
      rw [hchar x, hchar y, star_prod]
      simp_rw [hlWaring_star_vmvE, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← hlWaring_vmvE_add]
      congr 1
      push_cast
      ring
    have hpow_sum :
        (vinogradovF k N α * star (vinogradovF k N α)) ^ s =
          ∑ p ∈ P ×ˢ P, (1 : ℂ) * torusChar k (m_xy p) α := by
      rw [hbase, Finset.sum_pow']
      let Q := Fintype.piFinset (fun _ : Fin s => S_N ×ˢ S_N)
      let φ : (Fin s → ℕ) × (Fin s → ℕ) → Fin s → ℕ × ℕ :=
        fun p i => (p.1 i, p.2 i)
      have hQ : (P ×ˢ P).image φ = Q := by
        ext f
        simp only [Finset.mem_image, Finset.mem_product, P, Q, Fintype.mem_piFinset, Prod.exists]
        constructor
        · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩ i
          exact ⟨hx i, hy i⟩
        · intro hf
          refine ⟨fun i => (f i).1, fun i => (f i).2,
            ⟨fun i => (hf i).1, fun i => (hf i).2⟩, rfl⟩
      have hφ_inj : Set.InjOn φ ↑(P ×ˢ P) := by
        intro p₁ _ p₂ _ h
        ext i
        · exact congrArg (fun g => (g i).1) h
        · exact congrArg (fun g => (g i).2) h
      change (∑ p ∈ Q, _) = _
      rw [← hQ, Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h => hφ_inj hp₁ hp₂ h)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [one_mul]
      dsimp only [torusChar, φ, m_xy]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hsumE : ∀ g : Fin s → ℝ, (∏ i : Fin s, hlWaring_vmvE (g i)) = hlWaring_vmvE (∑ i : Fin s, g i) := by
        intro g
        induction Finset.univ (α := Fin s) using Finset.induction_on with
        | empty => simp [hlWaring_vmvE_zero]
        | insert a t ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, hlWaring_vmvE_add, ih]
      rw [hsumE]
      congr 1
      push_cast
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    have hre := congrArg Complex.re (hpowC.trans hpow_sum)
    simpa only [Complex.ofReal_re] using hre
  dsimp only [vinogradovJ]
  simp_rw [hnorm_eq]
  rw [torusIntegral_re_char_sum k (P ×ˢ P) (fun _ => 1) m_xy,
    torusIntegralC_char_sum_eq k (P ×ˢ P) (fun _ => 1) m_xy]
  simp only [one_mul, Complex.re_sum]
  dsimp only [vinogradovSolutionCount]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hiff : (∀ j : Fin k, m_xy p j = 0) ↔
      ∀ j : Fin k, ∑ i : Fin s, (p.1 i : ℕ) ^ ((j : ℕ) + 1) =
        ∑ i : Fin s, (p.2 i : ℕ) ^ ((j : ℕ) + 1) := by
    refine forall_congr' fun j => ?_
    dsimp only [m_xy]
    rw [sub_eq_zero]
    constructor
    · intro h
      exact_mod_cast h
    · intro h
      exact_mod_cast h
  by_cases h1 : ∀ j : Fin k, m_xy p j = 0
  · simp [h1, hiff.mp h1]
  · simp [h1, show ¬ ∀ j : Fin k, ∑ i : Fin s, (p.1 i : ℕ) ^ ((j : ℕ) + 1) =
        ∑ i : Fin s, (p.2 i : ℕ) ^ ((j : ℕ) + 1) from fun h2 => h1 (hiff.mpr h2)]

/-- Nonnegativity of `vinogradovJ s k N`. -/
theorem vinogradovJ_nonneg (s k N : ℕ) : 0 ≤ vinogradovJ s k N := by
  rw [vinogradovJ_eq_card_solutions]
  exact Nat.cast_nonneg _

/-! ## Weyl differencing and Hua's lemma -/


end AnalyticNumberTheory.ExponentialSums
