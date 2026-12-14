import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
From the Apache-2.0 toolkit maintained by Visio-Vanitas. Module paths adapted for Goldbach.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/UniversalDivisorHeckeSquaring.lean
-/

namespace SieveParity.UniversalDivisorHeckeSquaring

open scoped BigOperators

 

 
def IsYSmooth (y a : ℕ) : Prop :=
  0 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → p ≤ y


 
theorem exists_smooth_divisor_in_window {y : ℕ} (hy : 2 ≤ y) :
    ∀ a : ℕ, IsYSmooth y a → ∀ {T : ℝ}, 1 ≤ T → T ≤ (a : ℝ) →
      ∃ d : ℕ, d ∣ a ∧ 0 < d ∧ T / (y : ℝ) < (d : ℝ) ∧ (d : ℝ) ≤ T := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro hsm T hT1 hTa
    by_cases haT : (a : ℝ) ≤ T
    · refine ⟨a, dvd_refl a, hsm.1, ?_, haT⟩
      rw [le_antisymm haT hTa]
      exact div_lt_self (by linarith) (by exact_mod_cast (by omega : 1 < y))
    · push Not at haT
      have ha1 : 1 < a := by exact_mod_cast lt_of_le_of_lt hT1 haT
      obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
      let a' : ℕ := a / p
      have ha'_mul : a' * p = a := Nat.div_mul_cancel hpa
      have ha'_pos : 0 < a' := Nat.pos_of_ne_zero fun h0 => by
        have : a = 0 := by rw [← ha'_mul, h0, zero_mul]
        omega
      have ha'_dvd : a' ∣ a := ⟨p, ha'_mul.symm⟩
      have ha'_sm : IsYSmooth y a' :=
        ⟨ha'_pos, fun q hq hqa' => hsm.2 q hq (hqa'.trans ha'_dvd)⟩
      by_cases hTa' : (a' : ℝ) ≤ T
      · refine ⟨a', ha'_dvd, ha'_pos, ?_, hTa'⟩
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
        have ha_eq : (a : ℝ) = (a' : ℝ) * (p : ℝ) := by exact_mod_cast ha'_mul.symm
        calc
          T / (y : ℝ) ≤ T / (p : ℝ) :=
            div_le_div_of_nonneg_left (by linarith) hp_pos (Nat.cast_le.mpr (hsm.2 p hp hpa))
          _ < (a : ℝ) / (p : ℝ) := div_lt_div_of_pos_right haT hp_pos
          _ = (a' : ℝ) := by rw [ha_eq, mul_div_cancel_right₀ _ hp_pos.ne']
      · push Not at hTa'
        obtain ⟨d, hda', hdpos, hdlo, hdhi⟩ :=
          ih a' (Nat.div_lt_self hsm.1 hp.one_lt) ha'_sm hT1 hTa'.le
        exact ⟨d, hda'.trans ha'_dvd, hdpos, hdlo, hdhi⟩

 
theorem exists_smooth_divisor_in_window_le {y a : ℕ} {T : ℝ}
    (hy : 1 ≤ y) (hsm : IsYSmooth y a) (hT1 : 1 ≤ T) (hTa : T ≤ (a : ℝ)) :
    ∃ d : ℕ, d ∣ a ∧ 0 < d ∧ T / (y : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ T := by
  rcases eq_or_lt_of_le hy with rfl | hy2
  · have ha1 : a = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd hne
      have := hsm.2 p hp hpa; have := hp.two_le; omega
    subst ha1
    refine ⟨1, dvd_refl 1, Nat.zero_lt_one, ?_, ?_⟩ <;> simp at hTa ⊢ <;> linarith
  · obtain ⟨d, hda, hdpos, hdlo, hdhi⟩ := exists_smooth_divisor_in_window hy2 a hsm hT1 hTa
    exact ⟨d, hda, hdpos, hdlo.le, hdhi⟩

 


 
theorem hecke_prime_power_mobius_split (p : ℕ) (lam : ℕ → ℂ) (χp : ℂ)
    (hmult : ∀ r s : ℕ, lam (p ^ r) * lam (p ^ s) =
      ∑ j ∈ Finset.range (min r s + 1), χp ^ j * lam (p ^ (r + s - 2 * j)))
    {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    lam (p ^ (r + s)) = lam (p ^ r) * lam (p ^ s) - χp * lam (p ^ (r - 1)) * lam (p ^ (s - 1)) := by
  have h1 := hmult r s
  have h2 := hmult (r - 1) (s - 1)
  have hmin : min r s = min (r - 1) (s - 1) + 1 := by omega
  rw [hmin, Finset.sum_range_succ'] at h1
  have htail :
      ∑ k ∈ Finset.range (min (r - 1) (s - 1) + 1), χp ^ (k + 1) * lam (p ^ (r + s - 2 * (k + 1))) =
        χp * (lam (p ^ (r - 1)) * lam (p ^ (s - 1))) := by
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show r + s - 2 * (k + 1) = r - 1 + (s - 1) - 2 * k by omega, pow_succ']; ring
  rw [htail, pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero] at h1
  linear_combination -h1


 
theorem hecke_sqfree_squaring_cauchy_schwarz (lam χ : ℕ → ℂ) (b D2 : ℕ)
    (hχ : ∀ e, ‖χ e‖ ≤ 1)
    (hsq : lam (b * D2) * lam D2 = ∑ e ∈ D2.divisors, χ e * lam (b * (D2 / e) ^ 2)) :
    ‖lam (b * D2) * lam D2‖ ^ 2 ≤
      (D2.divisors.card : ℝ) * ∑ e ∈ D2.divisors, ‖lam (b * (D2 / e) ^ 2)‖ ^ 2 := by
  have htri : ‖lam (b * D2) * lam D2‖ ≤ ∑ e ∈ D2.divisors, ‖lam (b * (D2 / e) ^ 2)‖ := by
    rw [hsq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ e)
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans sq_sum_le_card_mul_sum_sq

 

private lemma norm_pow_le_rpow_mul {z : ℂ} {C x θ : ℝ} (n : ℕ)
    (hx : 0 ≤ x) (h : ‖z‖ ≤ C * x ^ θ) :
    ‖z‖ ^ n ≤ C ^ n * x ^ ((n : ℝ) * θ) := by
  have hn := pow_le_pow_left₀ (norm_nonneg z) h n
  have hr : (C * x ^ θ) ^ n = C ^ n * x ^ ((n : ℝ) * θ) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ θ), ← Real.rpow_mul hx, mul_comm θ (n : ℝ)]
  linarith

private lemma case1_rpow_factor {θ y q_star : ℝ} {d b : ℕ}
    (hθ : 0 ≤ θ) (hy : 0 < y) (hq : 0 < q_star) (hd : 0 < d) (hb : 0 < b)
    (hd_lo : q_star ^ 2 / y ≤ (d : ℝ)) :
    (d : ℝ) ^ (2 * θ) * (b : ℝ) ^ (4 * θ) ≤
      y ^ (2 * θ) * ((d * b : ℝ) / q_star) ^ (4 * θ) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hqsq : q_star ^ 2 ≤ y * (d : ℝ) := by have := (div_le_iff₀ hy).mp hd_lo; linarith
  have hpow := Real.rpow_le_rpow (by positivity) hqsq (by linarith : 0 ≤ 2 * θ)
  have hq4 : q_star ^ (4 * θ) ≤ y ^ (2 * θ) * (d : ℝ) ^ (2 * θ) := by
    have hl : (q_star ^ 2) ^ (2 * θ) = q_star ^ (4 * θ) := by
      rw [← Real.rpow_natCast q_star 2, ← Real.rpow_mul hq.le]; congr 1; push_cast; ring
    rwa [hl, Real.mul_rpow hy.le hdpos.le] at hpow
  have hrhs :
      y ^ (2 * θ) * ((d * b : ℝ) / q_star) ^ (4 * θ) =
        (y ^ (2 * θ) * (d : ℝ) ^ (2 * θ) / q_star ^ (4 * θ)) *
          ((d : ℝ) ^ (2 * θ) * (b : ℝ) ^ (4 * θ)) := by
    rw [Real.div_rpow (by positivity) hq.le, Real.mul_rpow hdpos.le hbpos.le,
      show (d : ℝ) ^ (4 * θ) = (d : ℝ) ^ (2 * θ) * (d : ℝ) ^ (2 * θ) by
        rw [← Real.rpow_add hdpos]; congr 1; ring]
    ring
  rw [hrhs]
  exact le_mul_of_one_le_left (by positivity) ((one_le_div (Real.rpow_pos_of_pos hq _)).mpr hq4)


 
theorem universal_hecke_fourth_moment_case1 {ι : Type*} (I : Finset ι) (ω : ι → ℝ)
    (lam : ι → ℕ → ℂ) {θ y q_star C_d C_b K : ℝ} {d b : ℕ}
    (hθ : 0 ≤ θ) (hy : 0 < y) (hq : 0 < q_star) (hd : 0 < d) (hb : 0 < b)
    (hd_lo : q_star ^ 2 / y ≤ (d : ℝ))
    (hω : ∀ f ∈ I, 0 ≤ ω f)
    (hmult : ∀ f ∈ I, lam f (d * b) = lam f d * lam f b)
    (hKS_d : ∀ f ∈ I, ‖lam f d‖ ≤ C_d * (d : ℝ) ^ θ)
    (hKS_b : ∀ f ∈ I, ‖lam f b‖ ≤ C_b * (b : ℝ) ^ θ)
    (hKuz : ∑ f ∈ I, ω f * ‖lam f d‖ ^ 2 ≤ K) :
    ∑ f ∈ I, ω f * ‖lam f (d * b)‖ ^ 4 ≤
      C_d ^ 2 * C_b ^ 4 * y ^ (2 * θ) * K * ((d * b : ℝ) / q_star) ^ (4 * θ) := by
  have hKnn : 0 ≤ K :=
    (Finset.sum_nonneg fun f hf => mul_nonneg (hω f hf) (sq_nonneg _)).trans hKuz
  have hpt : ∀ f ∈ I, ω f * ‖lam f (d * b)‖ ^ 4 ≤
      (C_d ^ 2 * C_b ^ 4 * (d : ℝ) ^ (2 * θ) * (b : ℝ) ^ (4 * θ)) * (ω f * ‖lam f d‖ ^ 2) := by
    intro f hf
    have hd2 : ‖lam f d‖ ^ 2 ≤ C_d ^ 2 * (d : ℝ) ^ (2 * θ) := by
      simpa using norm_pow_le_rpow_mul 2 (Nat.cast_nonneg d) (hKS_d f hf)
    have hb4 : ‖lam f b‖ ^ 4 ≤ C_b ^ 4 * (b : ℝ) ^ (4 * θ) := by
      simpa using norm_pow_le_rpow_mul 4 (Nat.cast_nonneg b) (hKS_b f hf)
    have hdb := mul_le_mul hd2 hb4 (by positivity) (by positivity)
    calc
      ω f * ‖lam f (d * b)‖ ^ 4
          = (‖lam f d‖ ^ 2 * ‖lam f b‖ ^ 4) * (ω f * ‖lam f d‖ ^ 2) := by
            rw [hmult f hf, norm_mul]; ring
      _ ≤ ((C_d ^ 2 * (d : ℝ) ^ (2 * θ)) * (C_b ^ 4 * (b : ℝ) ^ (4 * θ))) *
            (ω f * ‖lam f d‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hdb (mul_nonneg (hω f hf) (sq_nonneg _))
      _ = (C_d ^ 2 * C_b ^ 4 * (d : ℝ) ^ (2 * θ) * (b : ℝ) ^ (4 * θ)) *
            (ω f * ‖lam f d‖ ^ 2) := by ring
  calc
    ∑ f ∈ I, ω f * ‖lam f (d * b)‖ ^ 4
        ≤ (C_d ^ 2 * C_b ^ 4 * (d : ℝ) ^ (2 * θ) * (b : ℝ) ^ (4 * θ)) *
            ∑ f ∈ I, ω f * ‖lam f d‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
    _ ≤ (C_d ^ 2 * C_b ^ 4 * (d : ℝ) ^ (2 * θ) * (b : ℝ) ^ (4 * θ)) * K :=
        mul_le_mul_of_nonneg_left hKuz (by positivity)
    _ = C_d ^ 2 * C_b ^ 4 * K * ((d : ℝ) ^ (2 * θ) * (b : ℝ) ^ (4 * θ)) := by ring
    _ ≤ C_d ^ 2 * C_b ^ 4 * K * (y ^ (2 * θ) * ((d * b : ℝ) / q_star) ^ (4 * θ)) :=
        mul_le_mul_of_nonneg_left (case1_rpow_factor hθ hy hq hd hb hd_lo) (by positivity)
    _ = C_d ^ 2 * C_b ^ 4 * y ^ (2 * θ) * K * ((d * b : ℝ) / q_star) ^ (4 * θ) := by ring


 
theorem case2_hecke_squaring_arg_le_qstar_sq {a' b D2 e : ℕ} {q_star : ℝ}
    (ha' : a' = b * D2) (ha'_pos : 0 < a') (hD2_hi : (D2 : ℝ) ≤ q_star ^ 2 / (a' : ℝ)) :
    ((b * (D2 / e) ^ 2 : ℕ) : ℝ) ≤ (a' : ℝ) * (D2 : ℝ) ∧ (a' : ℝ) * (D2 : ℝ) ≤ q_star ^ 2 := by
  have hle_nat : b * (D2 / e) ^ 2 ≤ a' * D2 := by
    rw [ha', mul_assoc, ← sq]
    exact Nat.mul_le_mul_left b (Nat.pow_le_pow_left (Nat.div_le_self D2 e) 2)
  have hmul := (le_div_iff₀ (Nat.cast_pos.mpr ha'_pos)).mp hD2_hi
  exact ⟨by exact_mod_cast hle_nat, by linarith⟩



 
theorem universal_hecke_fourth_moment_case2 {ι : Type*} (I : Finset ι) (ω : ι → ℝ)
    (lam : ι → ℕ → ℂ) (χ : ℕ → ℂ) {θ y q_star C_b K : ℝ} {a' b D2 : ℕ}
    (hθ : 0 ≤ θ) (hy : 0 < y) (hq : 0 < q_star) (hb : 0 < b) (hD2 : 0 < D2) (ha' : a' = b * D2)
    (hD2_lo : q_star ^ 2 / (y * (a' : ℝ)) ≤ (D2 : ℝ))
    (hω : ∀ f ∈ I, 0 ≤ ω f)
    (hmult_norm : ∀ f ∈ I, ‖lam f a'‖ = ‖lam f b‖ * ‖lam f D2‖)
    (hχ : ∀ e, ‖χ e‖ ≤ 1)
    (hsq : ∀ f ∈ I, lam f a' * lam f D2 = ∑ e ∈ D2.divisors, χ e * lam f (b * (D2 / e) ^ 2))
    (hKS_b : ∀ f ∈ I, ‖lam f b‖ ≤ C_b * (b : ℝ) ^ θ)
    (hKuz : ∀ e ∈ D2.divisors, ∑ f ∈ I, ω f * ‖lam f (b * (D2 / e) ^ 2)‖ ^ 2 ≤ K) :
    ∑ f ∈ I, ω f * ‖lam f a'‖ ^ 4 ≤
      C_b ^ 2 * (D2.divisors.card : ℝ) ^ 2 * y ^ (2 * θ) * K * ((a' : ℝ) / q_star) ^ (4 * θ) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have ha'eq : (a' : ℝ) = (b : ℝ) * (D2 : ℝ) := by exact_mod_cast ha'
  have ha'pos : (0 : ℝ) < (a' : ℝ) := by rw [ha'eq]; positivity
  have hKnn : 0 ≤ K :=
    (Finset.sum_nonneg fun f hf => mul_nonneg (hω f hf) (sq_nonneg _)).trans
      (hKuz 1 (Nat.one_mem_divisors.mpr hD2.ne'))
  have hpt : ∀ f ∈ I, ω f * ‖lam f a'‖ ^ 4 ≤
      (C_b ^ 2 * (b : ℝ) ^ (2 * θ) * (D2.divisors.card : ℝ)) *
        ∑ e ∈ D2.divisors, ω f * ‖lam f (b * (D2 / e) ^ 2)‖ ^ 2 := by
    intro f hf
    have hb2 : ‖lam f b‖ ^ 2 ≤ C_b ^ 2 * (b : ℝ) ^ (2 * θ) := by
      simpa using norm_pow_le_rpow_mul 2 (Nat.cast_nonneg b) (hKS_b f hf)
    have hcs : ‖lam f a' * lam f D2‖ ^ 2 ≤
        (D2.divisors.card : ℝ) * ∑ e ∈ D2.divisors, ‖lam f (b * (D2 / e) ^ 2)‖ ^ 2 := by
      simpa [← ha'] using hecke_sqfree_squaring_cauchy_schwarz (lam f) χ b D2 hχ (by rw [← ha']; exact hsq f hf)
    have h4eq : ‖lam f a'‖ ^ 4 = ‖lam f b‖ ^ 2 * ‖lam f a' * lam f D2‖ ^ 2 := by
      have h2 := congrArg (fun x : ℝ => x ^ 2) (hmult_norm f hf)
      rw [norm_mul, mul_pow]
      nlinarith only [h2]
    rw [h4eq, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hb2 hcs (sq_nonneg _) (by positivity))
      (hω f hf)).trans_eq (by ring)
  have hb_rpow : (b : ℝ) ^ (2 * θ) ≤ y ^ (2 * θ) * ((a' : ℝ) / q_star) ^ (4 * θ) := by
    have hmul : q_star ^ 2 ≤ (D2 : ℝ) * (y * (a' : ℝ)) := (div_le_iff₀ (by positivity)).mp hD2_lo
    have hmul' : (b : ℝ) * q_star ^ 2 ≤ y * (a' : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_left hmul hbpos.le).trans_eq (by rw [ha'eq]; ring)
    have hb_ub : (b : ℝ) ≤ y * ((a' : ℝ) / q_star) ^ 2 :=
      ((le_div_iff₀ (by positivity : 0 < q_star ^ 2)).mpr hmul').trans_eq (by ring)
    calc
      (b : ℝ) ^ (2 * θ) ≤ (y * ((a' : ℝ) / q_star) ^ 2) ^ (2 * θ) :=
        Real.rpow_le_rpow hbpos.le hb_ub (by linarith)
      _ = y ^ (2 * θ) * ((a' : ℝ) / q_star) ^ (4 * θ) := by
        rw [Real.mul_rpow hy.le (sq_nonneg _), ← Real.rpow_natCast ((a' : ℝ) / q_star) 2,
          ← Real.rpow_mul (by positivity)]
        congr 2; push_cast; ring
  calc
    ∑ f ∈ I, ω f * ‖lam f a'‖ ^ 4
        ≤ (C_b ^ 2 * (b : ℝ) ^ (2 * θ) * (D2.divisors.card : ℝ)) *
            ∑ e ∈ D2.divisors, ∑ f ∈ I, ω f * ‖lam f (b * (D2 / e) ^ 2)‖ ^ 2 := by
          rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_le_sum hpt
    _ ≤ (C_b ^ 2 * (b : ℝ) ^ (2 * θ) * (D2.divisors.card : ℝ)) * ∑ _e ∈ D2.divisors, K :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hKuz) (by positivity)
    _ = C_b ^ 2 * (D2.divisors.card : ℝ) ^ 2 * K * (b : ℝ) ^ (2 * θ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ C_b ^ 2 * (D2.divisors.card : ℝ) ^ 2 * K *
          (y ^ (2 * θ) * ((a' : ℝ) / q_star) ^ (4 * θ)) :=
        mul_le_mul_of_nonneg_left hb_rpow (by positivity)
    _ = C_b ^ 2 * (D2.divisors.card : ℝ) ^ 2 * y ^ (2 * θ) * K *
          ((a' : ℝ) / q_star) ^ (4 * θ) := by ring

end SieveParity.UniversalDivisorHeckeSquaring
