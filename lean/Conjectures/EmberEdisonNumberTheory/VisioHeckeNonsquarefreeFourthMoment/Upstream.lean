import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/UniversalDivisorHeckeSquaring.lean#L289-L360
-/

namespace SieveParity.UniversalDivisorHeckeSquaring
open ArithmeticFunction
open scoped BigOperators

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

theorem general_nonsqfree_mobius_fourth_moment_case1 {ι : Type*} (I : Finset ι) (ω : ι → ℝ)
    (lam : ι → ℕ → ℂ) (G : Finset ℕ) {θ y q_star C_d C_b τ_g K : ℝ} {d b : ℕ}
    (hθ : 0 ≤ θ) (hy : 0 < y) (hq : 0 < q_star) (hd : 0 < d) (hb : 0 < b)
    (hd_lo : q_star ^ 2 / y ≤ (d : ℝ))
    (hω : ∀ f ∈ I, 0 ≤ ω f)
    (hmob : ∀ f ∈ I, ‖lam f (d * b)‖ ^ 2 ≤
      τ_g * ∑ g ∈ G, ‖lam f (d / g)‖ ^ 2 * ‖lam f (b / g)‖ ^ 2)
    (hKS_d : ∀ f ∈ I, ∀ g ∈ G, ‖lam f (d / g)‖ ≤ C_d * ((d / g : ℕ) : ℝ) ^ θ)
    (hKS_b : ∀ f ∈ I, ∀ g ∈ G, ‖lam f (b / g)‖ ≤ C_b * ((b / g : ℕ) : ℝ) ^ θ)
    (hKuz : ∀ g ∈ G, ∑ f ∈ I, ω f * ‖lam f (d / g)‖ ^ 2 ≤ K) :
    ∑ f ∈ I, ω f * ‖lam f (d * b)‖ ^ 4 ≤
      τ_g ^ 2 * (G.card : ℝ) ^ 2 * C_d ^ 2 * C_b ^ 4 * y ^ (2 * θ) * K *
        ((d * b : ℝ) / q_star) ^ (4 * θ) := by
  have hGK_nn : 0 ≤ (G.card : ℝ) * K := by
    calc
      0 ≤ ∑ g ∈ G, ∑ f ∈ I, ω f * ‖lam f (d / g)‖ ^ 2 :=
        Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun f hf => mul_nonneg (hω f hf) (sq_nonneg _)
      _ ≤ ∑ _g ∈ G, K := Finset.sum_le_sum hKuz
      _ = (G.card : ℝ) * K := by rw [Finset.sum_const, nsmul_eq_mul]
  have hpt : ∀ f ∈ I, ω f * ‖lam f (d * b)‖ ^ 4 ≤
      (τ_g ^ 2 * (G.card : ℝ) * C_d ^ 2 * C_b ^ 4 * (d : ℝ) ^ (2 * θ) * (b : ℝ) ^ (4 * θ)) *
        ∑ g ∈ G, ω f * ‖lam f (d / g)‖ ^ 2 := by
    intro f hf
    have hsq1 : ‖lam f (d * b)‖ ^ 4 ≤
        τ_g ^ 2 * (G.card : ℝ) * ∑ g ∈ G, (‖lam f (d / g)‖ ^ 2 * ‖lam f (b / g)‖ ^ 2) ^ 2 := by
      have h1 := pow_le_pow_left₀ (sq_nonneg _) (hmob f hf) 2
      have h2 := mul_le_mul_of_nonneg_left
        (sq_sum_le_card_mul_sum_sq (s := G) (f := fun g => ‖lam f (d / g)‖ ^ 2 * ‖lam f (b / g)‖ ^ 2))
        (sq_nonneg τ_g)
      nlinarith only [h1, h2]
    have hinner : ∀ g ∈ G, (‖lam f (d / g)‖ ^ 2 * ‖lam f (b / g)‖ ^ 2) ^ 2 ≤
        (C_d ^ 2 * C_b ^ 4 * (d : ℝ) ^ (2 * θ) * (b : ℝ) ^ (4 * θ)) * ‖lam f (d / g)‖ ^ 2 := by
      intro g hg
      have hd2' : ‖lam f (d / g)‖ ^ 2 ≤ C_d ^ 2 * ((d / g : ℕ) : ℝ) ^ (2 * θ) := by
        simpa using norm_pow_le_rpow_mul 2 (Nat.cast_nonneg _) (hKS_d f hf g hg)
      have hb4' : ‖lam f (b / g)‖ ^ 4 ≤ C_b ^ 4 * ((b / g : ℕ) : ℝ) ^ (4 * θ) := by
        simpa using norm_pow_le_rpow_mul 4 (Nat.cast_nonneg _) (hKS_b f hf g hg)
      have hd2 : ‖lam f (d / g)‖ ^ 2 ≤ C_d ^ 2 * (d : ℝ) ^ (2 * θ) :=
        hd2'.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.div_le_self d g)) (by linarith))
          (sq_nonneg _))
      have hb4 : ‖lam f (b / g)‖ ^ 4 ≤ C_b ^ 4 * (b : ℝ) ^ (4 * θ) :=
        hb4'.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.div_le_self b g)) (by linarith))
          (by positivity))
      have hdb := mul_le_mul hd2 hb4 (by positivity) (by positivity)
      exact (show (‖lam f (d / g)‖ ^ 2 * ‖lam f (b / g)‖ ^ 2) ^ 2 =
        (‖lam f (d / g)‖ ^ 2 * ‖lam f (b / g)‖ ^ 4) * ‖lam f (d / g)‖ ^ 2 by ring).trans_le
        ((mul_le_mul_of_nonneg_right hdb (sq_nonneg _)).trans_eq (by ring))
    have h4 : ‖lam f (d * b)‖ ^ 4 ≤
        (τ_g ^ 2 * (G.card : ℝ) * C_d ^ 2 * C_b ^ 4 * (d : ℝ) ^ (2 * θ) * (b : ℝ) ^ (4 * θ)) *
          ∑ g ∈ G, ‖lam f (d / g)‖ ^ 2 :=
      (hsq1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by positivity))).trans_eq
        (by rw [← Finset.mul_sum]; ring)
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left h4 (hω f hf)).trans_eq (by ring)
  calc
    ∑ f ∈ I, ω f * ‖lam f (d * b)‖ ^ 4
        ≤ (τ_g ^ 2 * (G.card : ℝ) * C_d ^ 2 * C_b ^ 4 * (d : ℝ) ^ (2 * θ) * (b : ℝ) ^ (4 * θ)) *
            ∑ g ∈ G, ∑ f ∈ I, ω f * ‖lam f (d / g)‖ ^ 2 := by
          rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_le_sum hpt
    _ ≤ (τ_g ^ 2 * (G.card : ℝ) * C_d ^ 2 * C_b ^ 4 * (d : ℝ) ^ (2 * θ) * (b : ℝ) ^ (4 * θ)) *
          ∑ _g ∈ G, K :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hKuz) (by positivity)
    _ = (τ_g ^ 2 * (G.card : ℝ) * C_d ^ 2 * C_b ^ 4 * ((G.card : ℝ) * K)) *
          ((d : ℝ) ^ (2 * θ) * (b : ℝ) ^ (4 * θ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (τ_g ^ 2 * (G.card : ℝ) * C_d ^ 2 * C_b ^ 4 * ((G.card : ℝ) * K)) *
          (y ^ (2 * θ) * ((d * b : ℝ) / q_star) ^ (4 * θ)) :=
        mul_le_mul_of_nonneg_left (case1_rpow_factor hθ hy hq hd hb hd_lo) (by positivity)
    _ = τ_g ^ 2 * (G.card : ℝ) ^ 2 * C_d ^ 2 * C_b ^ 4 * y ^ (2 * θ) * K *
          ((d * b : ℝ) / q_star) ^ (4 * θ) := by ring

end SieveParity.UniversalDivisorHeckeSquaring
