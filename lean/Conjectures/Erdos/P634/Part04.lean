import Mathlib
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Int.Star
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-
Adapted from Vico Bonfioli, erdos_634_proof (MIT License).
Copyright (c) 2026 Vico Bonfioli.
Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files, to deal in the Software
without restriction, including without limitation the rights to use, copy,
modify, merge, publish, distribute, sublicense, and/or sell copies of the
Software, subject to the MIT License terms.
Modified for compiler 4.36.0 multi-file packaging and Erdős 634 n=19 bridge.
-/

section PackMod_04_01
namespace Erdos634.AngleArithmetic

theorem no_right_angle (x y : Nat) : ¬ (2 * x = 3 ∧ 2 * y = 2) := by omega

theorem no_perpendicular_cut : ¬ ∃ x y : Nat, 2 * x = 3 ∧ 2 * y = 2 := by
  intro h
  obtain ⟨x, y, hx, hy⟩ := h
  exact no_right_angle x y ⟨hx, hy⟩

theorem apex_forced (na nb ng : Nat) (hx : na + 2 * ng = 3) (hy : nb + ng = 0) :
    na = 3 ∧ nb = 0 ∧ ng = 0 := by omega

theorem beta_corner_forced (na nb ng : Nat) (hx : na + 2 * ng = 0) (hy : nb + ng = 1) :
    na = 0 ∧ nb = 1 ∧ ng = 0 := by omega

theorem pi_vertex (na nb ng : Nat) (hx : na + 2 * ng = 3) (hy : nb + ng = 2) :
    (na = 3 ∧ nb = 2 ∧ ng = 0) ∨ (na = 1 ∧ nb = 1 ∧ ng = 1) := by omega

theorem gamma_trap (na nb ng : Nat) (hx : na + 2 * ng = 3) (hy : nb + ng = 2) : ng ≤ 1 := by omega

theorem alpha_beta_corner (na nb ng : Nat) (hx : na + 2 * ng = 1) (hy : nb + ng = 1) :
    na = 1 ∧ nb = 1 ∧ ng = 0 := by omega

theorem beta_lt_pi3_1_2 : 1 * (3 * (2 * 2) - 1 * 1) > 2 * 2 * 2 := by decide
theorem beta_lt_pi3_2_3 : 2 * (3 * (3 * 3) - 2 * 2) > 3 * 3 * 3 := by decide
theorem beta_lt_pi3_3_4 : 3 * (3 * (4 * 4) - 3 * 3) > 4 * 4 * 4 := by decide

theorem cube_ge_three_sq (f : Nat) (h : 3 ≤ f) : 3 * (f * f) ≤ f * (f * f) :=
  Nat.mul_le_mul_right (f * f) h

theorem beta_ge_pi3_e1 (f : Nat) (h : 3 ≤ f) : 1 * (3 * (f * f) - 1 * 1) < f * f * f := by
  have hc := cube_ge_three_sq f h
  have hf : 3 * (f * f) ≤ f * f * f := by
    have : f * (f * f) = f * f * f := by
      rw [Nat.mul_assoc]
    omega
  have hpos : 0 < f * f := Nat.mul_pos (by omega) (by omega)
  omega

theorem unique_e1_beta_lt_pi3 (f : Nat) (h : 3 ≤ f) :
    (1 * (3 * (2 * 2) - 1 * 1) > 2 * 2 * 2) ∧ ¬ (1 * (3 * (f * f) - 1 * 1) > f * f * f) := by
  refine ⟨beta_lt_pi3_1_2, ?_⟩
  have := beta_ge_pi3_e1 f h
  omega

end Erdos634.AngleArithmetic
end PackMod_04_01

section PackMod_04_02
namespace Erdos634.MarchRecurrence

theorem shift_to_fibonacci (a : ℕ → ℤ)
    (h : ∀ n, a (n + 2) = a (n + 1) + a n + 2) :
    ∀ n, (a (n + 2) + 2) = (a (n + 1) + 2) + (a n + 2) := by
  intro n; rw [h n]; ring

theorem fibonacci_to_shift (b : ℕ → ℤ)
    (h : ∀ n, b (n + 2) = b (n + 1) + b n) :
    ∀ n, (b (n + 2) - 2) = (b (n + 1) - 2) + (b n - 2) + 2 := by
  intro n; rw [h n]; ring

theorem march_counts (a : ℕ → ℤ) (n : ℕ)
    (hstep : a (n + 2) = (a (n + 1) + a n) + 2) :
    a (n + 2) - a (n + 1) - a n = 2 := by omega

theorem golden_ratio_growth : ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5) / 2 + 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [h5]

theorem seeds_check : (299 : ℤ) + 506 + 2 = 807 ∧ (506 : ℤ) + 807 + 2 = 1315 := by
  constructor <;> norm_num

theorem flush_displacement (b c : ℤ) : (b - b) = 0 ∧ (c - c) = 0 := by omega

theorem offset_displacement (f : ℕ) (hf : 1 ≤ f) :
    (f * f) - (f * f - 1) = 1 := by
  have : 1 ≤ f * f := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

theorem step_gives_recurrence (a : ℕ → ℤ) (n : ℕ)
    (hflush : ∀ m, a (m + 2) = a (m + 1) + a m + 2) :
    a (n + 2) = a (n + 1) + a n + 2 := hflush n

theorem junction_forces_single_alpha (x y z : ℕ) (h1 : x + 2 * z = 1) (h2 : y + z = 0) :
    x = 1 ∧ y = 0 ∧ z = 0 := by omega

theorem second_family_shift (a : ℕ → ℤ) (n : ℕ)
    (h : a (n + 2) = 3 * a (n + 1) - a n - 31) :
    (a (n + 2) - 31) = 3 * (a (n + 1) - 31) - (a n - 31) := by omega

theorem second_family_base : (3 : ℤ) * 235 - 109 - 31 = 565 := by norm_num

theorem first_family_base : (205 : ℤ) + 92 + 2 = 299 := by norm_num

end Erdos634.MarchRecurrence
end PackMod_04_02

section PackMod_04_03
namespace Erdos634.NonIntegrality

theorem k_not_dvd (a k c : ℤ) (ha : 0 < a) (hk : 0 < k) (hc : 0 < c)
    (hcop : IsCoprime a k) (heq : c ^ 2 = a ^ 2 + a * k ^ 2 + (k ^ 2) ^ 2) :
    ¬ (k ∣ (a + k ^ 2 - c)) := by
  intro hdvd
  
  have hca : a < c := by nlinarith
  have hcab : c < a + k ^ 2 := by nlinarith
  
  have hdvd' : k ∣ (c - a) := by
    have : c - a = k ^ 2 - (a + k ^ 2 - c) := by ring
    rw [this]
    exact dvd_sub (Dvd.intro k (by ring)) hdvd
  obtain ⟨t, ht⟩ := hdvd'
  have ht0 : 0 < t := by nlinarith
  have htk : t < k := by nlinarith
  
  have hkey : a * (2 * t - k) = k * (k - t) * (k + t) := by
    have hc' : c = a + k * t := by linarith [ht]
    have hexp : k * (a * (2 * t - k) - (k - t) * (k + t) * k) = 0 := by
      rw [hc'] at heq; nlinarith [heq]
    have hk0 : k ≠ 0 := ne_of_gt hk
    have := mul_eq_zero.mp hexp
    rcases this with h | h
    · exact absurd h hk0
    · linarith [h]
  
  have hdvd2 : k ∣ a * (2 * t - k) := ⟨(k - t) * (k + t), by linarith [hkey]⟩
  have hdvd3 : k ∣ (2 * t - k) := (hcop.symm.dvd_of_dvd_mul_left hdvd2)
  have hdvd4 : k ∣ 2 * t := by
    have : 2 * t = (2 * t - k) + k := by ring
    rw [this]; exact dvd_add hdvd3 dvd_rfl
  obtain ⟨u, hu⟩ := hdvd4
  have hu1 : u = 1 := by nlinarith
  have h2t : 2 * t = k := by rw [hu, hu1]; ring
  
  rw [h2t] at hkey
  
  have hzero : (0:ℤ) = k * (k - t) * (k + t) := by linarith [hkey]
  have hpos : 0 < k * (k - t) * (k + t) := by
    apply mul_pos (mul_pos hk (by linarith)) (by linarith)
  linarith [hzero, hpos]

end Erdos634.NonIntegrality
end PackMod_04_03

section PackMod_04_04
namespace Erdos634.BaseBetaQuad

def Dq (e f : ℚ) : ℚ := 4 * f ^ 2 - e ^ 2

def qmul (e f : ℚ) (z w : ℚ × ℚ) : ℚ × ℚ :=
  (z.1 * w.1 - Dq e f * (z.2 * w.2), z.1 * w.2 + z.2 * w.1)

def qconj (z : ℚ × ℚ) : ℚ × ℚ := (z.1, -z.2)

def zetaQ (e f : ℚ) : ℚ × ℚ := ((2 * f ^ 2 - e ^ 2) / (2 * f ^ 2), e / (2 * f ^ 2))

def xiQ (e f : ℚ) : ℚ × ℚ := (e * (3 * f ^ 2 - e ^ 2) / (2 * f ^ 3), (f ^ 2 - e ^ 2) / (2 * f ^ 3))

theorem qmul_comm (e f : ℚ) (z w : ℚ × ℚ) : qmul e f z w = qmul e f w z := by
  simp only [qmul, Prod.mk.injEq]; constructor <;> ring

theorem qmul_assoc (e f : ℚ) (z w v : ℚ × ℚ) :
    qmul e f (qmul e f z w) v = qmul e f z (qmul e f w v) := by
  simp only [qmul, Prod.mk.injEq]; constructor <;> ring

theorem qmul_one (e f : ℚ) (z : ℚ × ℚ) : qmul e f z (1, 0) = z := by
  simp [qmul]

theorem zetaQ_norm_one (e f : ℚ) (hf : f ≠ 0) :
    qmul e f (zetaQ e f) (qconj (zetaQ e f)) = (1, 0) := by
  simp only [qmul, qconj, zetaQ, Dq, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

theorem xiQ_norm_one (e f : ℚ) (hf : f ≠ 0) :
    qmul e f (xiQ e f) (qconj (xiQ e f)) = (1, 0) := by
  simp only [qmul, qconj, xiQ, Dq, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

theorem xiQ_sq_zetaQ_cube (e f : ℚ) (hf : f ≠ 0) :
    qmul e f (qmul e f (xiQ e f) (xiQ e f))
      (qmul e f (zetaQ e f) (qmul e f (zetaQ e f) (zetaQ e f))) = (-1, 0) := by
  simp only [qmul, xiQ, zetaQ, Dq, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

end Erdos634.BaseBetaQuad
end PackMod_04_04

section PackMod_04_05
namespace Erdos634.Row8Arith

theorem divisor_product {a b c : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    (c + a - b) * (c + b - a) = 3 * a * b := by linear_combination hc2

theorem F4_factor_alpha {a b c : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    (a - c) * (c + a - b) = -(b * (2 * a + b - c)) := by linear_combination -hc2

theorem F4_factor_beta {a b c : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    (a + c) * (c + b - a) = b * (2 * a + b + c) := by linear_combination hc2

theorem F4_M_product {a b c : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    (a - c) * (a + c) = -(b * (a + b)) := by linear_combination -hc2

theorem F3_denominator_product {a b c : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    (c + a - b) * (c + b - a) = 3 * a * b := divisor_product hc2

theorem F2_denominator_product {a b c : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    (c + a - b) * (c + b - a) = 3 * a * b := divisor_product hc2

theorem divisor_alpha_pos {a b c : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < c + a - b := by
  have hcb : b ^ 2 < c ^ 2 := by nlinarith [mul_pos ha hb]
  nlinarith [sq_nonneg (c - b), sq_nonneg (c + b)]

theorem divisor_beta_pos {a b c : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < c + b - a := by
  have hca : a ^ 2 < c ^ 2 := by nlinarith [mul_pos ha hb]
  nlinarith [sq_nonneg (c - a), sq_nonneg (c + a)]

end Erdos634.Row8Arith
end PackMod_04_05

section PackMod_04_06
namespace Erdos634.EqSpecAlgebra

variable {a b c S : ℝ}

theorem XY_eq (h : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    (c + a - b) * (c + b - a) = 3 * (a * b) := by nlinarith [h]

theorem st_eq (X Y s t N : ℝ) (hX : s * X = 3 * S) (hY : t * Y = 3 * S)
    (hXY : X * Y = 3 * (a * b)) (hN : N * (a * b) = S ^ 2) (hab : a * b ≠ 0) :
    s * t * (a * b) = 3 * N * (a * b) := by
  have h1 : (s * X) * (t * Y) = 9 * S ^ 2 := by rw [hX, hY]; ring
  have h2 : (s * t) * (X * Y) = 9 * S ^ 2 := by linarith [h1, mul_comm X t]
  rw [hXY] at h2
  nlinarith [h2, hN]

theorem disc_eq (s t N : ℝ) (hab : a * b ≠ 0)
    (hs : s * (c + a - b) = 3 * S) (ht : t * (c + b - a) = 3 * S)
    (hc : c ^ 2 = a ^ 2 + a * b + b ^ 2) (hN : N * (a * b) = S ^ 2)
    (hsv : s * (a * b) = S * (c + b - a)) (htv : t * (a * b) = S * (c + a - b)) :
    ((t - s) ^ 2 + 16 * N) * (a * b) ^ 2 = (2 * S * (a + b)) ^ 2 := by
  have hts : (t - s) * (a * b) = S * ((c + a - b) - (c + b - a)) := by
    rw [sub_mul, htv, hsv]; ring
  have hts' : (t - s) * (a * b) = S * (2 * a - 2 * b) := by rw [hts]; ring
  have hsq : ((t - s) * (a * b)) ^ 2 = (S * (2 * a - 2 * b)) ^ 2 := by rw [hts']
  linear_combination hsq + 16 * (a * b) * hN

theorem converse_triple (u v q : ℝ) (h : q ^ 2 = (v - u) ^ 2 + 16 * (u * v / 3)) :
    (2 * (u + v)) ^ 2 = (q + (v - u)) ^ 2 + (q + (v - u)) * (q - (v - u)) + (q - (v - u)) ^ 2 := by
  nlinarith [h]

end Erdos634.EqSpecAlgebra
end PackMod_04_06

section PackMod_04_07
namespace Erdos634.GammaCascade

theorem cascade (n : ℕ) (hn : 1 ≤ n) (place : ℕ → ℕ)
    (hplace : ∀ i, 1 ≤ i → i ≤ n → place i = i - 1 ∨ place i = i)
    (hinj : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → i ≠ j → place i ≠ place j)
    (hends : ∀ i, 1 ≤ i → i ≤ n → place i ≠ 0 ∧ place i ≠ n) : False := by
  
  have key : ∀ i, 1 ≤ i → i ≤ n → place i = i := by
    intro i
    induction i with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hle
      rcases hplace (m + 1) (by omega) hle with h | h
      · 
        simp only [Nat.add_sub_cancel] at h
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · exact absurd h (hends 1 (by omega) hle).1
        · have hm' : place m = m := ih hm (by omega)
          exact absurd (h.trans hm'.symm) (hinj (m + 1) m (by omega) hle hm (by omega) (by omega))
      · exact h
  exact (hends n hn (le_refl n)).2 (key n hn (le_refl n))

theorem cascade_witness (n : ℕ) :
    (∀ i, 1 ≤ i → i ≤ n → (fun j => j) i = i - 1 ∨ (fun j => j) i = i) ∧
    (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → i ≠ j → (fun k => k) i ≠ (fun k => k) j) :=
  ⟨fun i _ _ => Or.inr rfl, fun i j _ _ _ _ h => h⟩

end Erdos634.GammaCascade
end PackMod_04_07

section PackMod_04_08
namespace Erdos634.FillerGeneral

theorem filler_b_general {R : Type*} [CommRing R] (f : R) :
    (f ^ 2 - 1) ^ 2 + 4 * f ^ 6 - (3 * f ^ 2 - 1) ^ 2 = 4 * f ^ 2 * (f ^ 2 - 1) ^ 2 := by
  ring

theorem filler_c_general {R : Type*} [CommRing R] (f : R) :
    (3 * f ^ 2 - 1) ^ 2 + (4 * f ^ 6 - (3 * f ^ 2 - 1) ^ 2) = 4 * f ^ 2 * (f ^ 2) ^ 2 := by
  ring

theorem filler_consistent (f : ℝ) (hf : f ≠ 0) :
    ((f ^ 2 - 1) / (2 * f)) ^ 2 + (f ^ 4 - ((3 * f ^ 2 - 1) / (2 * f)) ^ 2) = (f ^ 2 - 1) ^ 2 := by
  field_simp
  ring

theorem filler_b_general_ef {R : Type*} [CommRing R] (e f : R) :
    e ^ 2 * (f ^ 2 - e ^ 2) ^ 2 + 4 * f ^ 6 - e ^ 2 * (3 * f ^ 2 - e ^ 2) ^ 2
      = 4 * f ^ 2 * (f ^ 2 - e ^ 2) ^ 2 := by
  ring

theorem filler_c_general_ef {R : Type*} [CommRing R] (e f : R) :
    e ^ 2 * (3 * f ^ 2 - e ^ 2) ^ 2 + (4 * f ^ 6 - e ^ 2 * (3 * f ^ 2 - e ^ 2) ^ 2)
      = 4 * f ^ 2 * (f ^ 2) ^ 2 := by
  ring

theorem filler_consistent_ef (e f : ℝ) (hf : f ≠ 0) :
    (e * (f ^ 2 - e ^ 2) / (2 * f)) ^ 2
        + (f ^ 4 - (e * (3 * f ^ 2 - e ^ 2) / (2 * f)) ^ 2)
      = (f ^ 2 - e ^ 2) ^ 2 := by
  field_simp
  ring

end Erdos634.FillerGeneral
end PackMod_04_08

section PackMod_04_09
namespace Erdos634.Draft.RAArith

theorem ra_arith {N : ℕ} {e f K : ℤ} (hN : N.Prime) (he : 0 < e) (hef : e < f) (hK : 0 < K)
    (hEq : (N : ℤ) * (f + e) = K ^ 2 * (f - e)) :
    ∃ σ : ℤ, 0 < σ ∧ f ^ 2 - e ^ 2 = N * σ ^ 2 ∧ (f - e) * K = N * σ := by
  have hNp : Prime (N : ℤ) := Nat.prime_iff_prime_int.mp hN
  have hN0 : (0 : ℤ) < N := by exact_mod_cast hN.pos
  have hk2 : ((f - e) * K) ^ 2 = N * (f ^ 2 - e ^ 2) := by
    have : ((f - e) * K) ^ 2 = (f - e) * (K ^ 2 * (f - e)) := by ring
    rw [this, ← hEq]; ring
  have hdvd : (N : ℤ) ∣ ((f - e) * K) ^ 2 := ⟨f ^ 2 - e ^ 2, hk2⟩
  obtain ⟨σ, hσ⟩ := hNp.dvd_of_dvd_pow hdvd
  have hkpos : 0 < (f - e) * K := mul_pos (by linarith) hK
  have hσpos : 0 < σ := by
    by_contra hle; push Not at hle; nlinarith
  refine ⟨σ, hσpos, ?_, hσ⟩
  have : (N : ℤ) * ((N : ℤ) * σ ^ 2) = N * (f ^ 2 - e ^ 2) := by
    rw [← hk2, hσ]; ring
  exact (mul_left_cancel₀ hN0.ne' this).symm

end Erdos634.Draft.RAArith
end PackMod_04_09

