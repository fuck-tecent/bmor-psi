import Mathlib
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.AssemblyPrep

/-!
# GRH Mertens Interval Formula and Combinatorial Tools

Proves four self-contained helper theorems for `KcOmegaVeryShortV2`:
1. `mertens_interval_grh`: `∑_{A ≤ p ≤ B} 1 / p = log (log B) - log (log A) + O(A^(-1/4))`
   from `grh_prime_count_vs_inv_log`.
2. `esymm_vs_pow_div_factorial`: `0 ≤ s^t / t! - e_t ≤ t * M * s^(t - 1)`.
3. `incl_excl_hit`: exact finite inclusion-exclusion over subsets of size `1 .. j`.
4. `sum_inv_log_vs_div_log`: `|∑_{n = 3}^M 1 / log n - M / log M| ≤ 20 * M * log log M / (log M)^2`.
-/

namespace KcOmegaVeryShortV2.MertensGrh

open Finset Real
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.MajorArcs
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Elementary log bound and real summation by parts -/

/-- For `u ≥ 1`, `log u ≤ 8 * u ^ (1 / 8)`. -/
lemma log_le_eight_rpow_one_eighth {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ 8 * u ^ (1 / 8 : ℝ) := by
  have hu_pos : 0 < u := by linarith
  have h1 : Real.log (u ^ (1 / 8 : ℝ)) ≤ u ^ (1 / 8 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos _)
  rw [Real.log_rpow hu_pos] at h1
  linarith

/-- Real summation by parts on `Icc a b` for `w n = 1 / n`. -/
lemma sum_by_parts_inv {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc a b, (1 / (n : ℝ)) * f n =
      (1 / (b : ℝ)) * (∑ n ∈ Finset.Icc a b, f n) +
      ∑ n ∈ Finset.Icc a (b - 1), (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) * (∑ k ∈ Finset.Icc a n, f k) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton,
        Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
  | succ k hk ih =>
    have hI1 : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : k + 1 ∉ Finset.Icc a k := by simp only [Finset.mem_Icc, not_and, not_le]; omega
    have hsub : k + 1 - 1 = k := by omega
    have hI2 : Finset.Icc a k = insert k (Finset.Icc a (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : k ∉ Finset.Icc a (k - 1) := by simp only [Finset.mem_Icc, not_and, not_le]; omega
    have hsum2 : ∑ n ∈ Finset.Icc a k, (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) * (∑ m ∈ Finset.Icc a n, f m) =
        (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) * (∑ m ∈ Finset.Icc a k, f m) +
        ∑ n ∈ Finset.Icc a (k - 1), (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) * (∑ m ∈ Finset.Icc a n, f m) := by
      conv_lhs => rw [hI2]
      rw [Finset.sum_insert hnot2]
    rw [hI1, Finset.sum_insert hnot1, ih, hsub, Finset.sum_insert hnot1, hsum2]
    ring

/-- Telescoping identity for `∑_{n ∈ Icc a (b - 1)} (1 / n - 1 / (n + 1))`. -/
lemma sum_inv_sub_succ {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a (b - 1), (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) =
      1 / (a : ℝ) - 1 / (b : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
  | succ k hk ih =>
    have hsub : k + 1 - 1 = k := by omega
    have hI : Finset.Icc a k = insert k (Finset.Icc a (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Icc a (k - 1) := by simp only [Finset.mem_Icc, not_and, not_le]; omega
    rw [hsub, hI, Finset.sum_insert hnot, ih]
    ring

/-- Single dyadic block `[a, b]` (`16 ≤ a ≤ b ≤ 2 * a`) error for `∑ 1/p - ∑ 1/(n log n)`. -/
lemma dyadic_prime_inv_vs_inv_nlogn {C_4 : ℝ} (hC4 : 0 < C_4)
    (hPC : ∀ (A B : ℕ), 3 ≤ A → A ≤ B →
      |(((Finset.Icc A B).filter Nat.Prime).card : ℝ) -
        ∑ n ∈ Finset.Icc A B, 1 / Real.log (n : ℝ)| ≤
      C_4 * Real.sqrt (B : ℝ) * (Real.log (2 * (B : ℝ) + 2)) ^ 2)
    {a b : ℕ} (ha : 16 ≤ a) (hab : a ≤ b) (hb2a : b ≤ 2 * a) :
    |(∑ p ∈ (Finset.Icc a b).filter Nat.Prime, 1 / (p : ℝ)) -
      ∑ n ∈ Finset.Icc a b, 1 / ((n : ℝ) * Real.log (n : ℝ))| ≤
      200 * C_4 / (a : ℝ) ^ (1 / 4 : ℝ) := by
  let f : ℕ → ℝ := fun n => (if Nat.Prime n then (1 : ℝ) else 0) - 1 / Real.log (n : ℝ)
  have hEq : (∑ p ∈ (Finset.Icc a b).filter Nat.Prime, 1 / (p : ℝ)) -
      ∑ n ∈ Finset.Icc a b, 1 / ((n : ℝ) * Real.log (n : ℝ)) =
      ∑ n ∈ Finset.Icc a b, (1 / (n : ℝ)) * f n := by
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [f]
    split_ifs <;> ring
  rw [hEq, sum_by_parts_inv (by omega) hab f]
  let E : ℝ := C_4 * Real.sqrt (2 * (a : ℝ)) * (Real.log (4 * (a : ℝ) + 2)) ^ 2
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hE_nn : 0 ≤ E := by dsimp [E]; positivity
  have hS_bd : ∀ t : ℕ, a ≤ t → t ≤ b → |∑ k ∈ Finset.Icc a t, f k| ≤ E := by
    intro t hat htb
    have hrew : ∑ k ∈ Finset.Icc a t, f k =
        (((Finset.Icc a t).filter Nat.Prime).card : ℝ) - ∑ k ∈ Finset.Icc a t, 1 / Real.log (k : ℝ) := by
      dsimp [f]; rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hrew]
    have h1 := hPC a t (by omega) hat
    have ht2a : (t : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast (show t ≤ 2 * a by omega)
    have hsq : Real.sqrt (t : ℝ) ≤ Real.sqrt (2 * (a : ℝ)) := Real.sqrt_le_sqrt ht2a
    have hlog : Real.log (2 * (t : ℝ) + 2) ≤ Real.log (4 * (a : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog_nn : 0 ≤ Real.log (2 * (t : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])
    refine h1.trans ?_
    dsimp [E]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsq hC4.le) (pow_le_pow_left₀ hlog_nn hlog 2) (sq_nonneg _) (by positivity)
  have hstep1 : |(1 / (b : ℝ)) * (∑ n ∈ Finset.Icc a b, f n) +
      ∑ n ∈ Finset.Icc a (b - 1), (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) * (∑ k ∈ Finset.Icc a n, f k)| ≤
      (1 / (a : ℝ)) * E := by
    have htri := abs_add_le ((1 / (b : ℝ)) * (∑ n ∈ Finset.Icc a b, f n))
      (∑ n ∈ Finset.Icc a (b - 1), (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) * (∑ k ∈ Finset.Icc a n, f k))
    have hA : |(1 / (b : ℝ)) * (∑ n ∈ Finset.Icc a b, f n)| ≤ (1 / (b : ℝ)) * E := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hS_bd b hab le_rfl) (by positivity)
    have hB : |∑ n ∈ Finset.Icc a (b - 1), (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) * (∑ k ∈ Finset.Icc a n, f k)| ≤
        (1 / (a : ℝ) - 1 / (b : ℝ)) * E := by
      calc |∑ n ∈ Finset.Icc a (b - 1), (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) * (∑ k ∈ Finset.Icc a n, f k)|
          ≤ ∑ n ∈ Finset.Icc a (b - 1), |(1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) * (∑ k ∈ Finset.Icc a n, f k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc a (b - 1), (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) * E := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnI := Finset.mem_Icc.mp hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
            have hdiff_nn : 0 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
              have := one_div_le_one_div_of_le hn_pos (show (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ n)
              linarith
            rw [abs_mul, abs_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_left (hS_bd n hnI.1 (by omega)) hdiff_nn
        _ = (∑ n ∈ Finset.Icc a (b - 1), (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))) * E := (Finset.sum_mul _ _ _).symm
        _ = (1 / (a : ℝ) - 1 / (b : ℝ)) * E := by rw [sum_inv_sub_succ (by omega) hab]
    linarith
  refine hstep1.trans ?_
  -- Bound (1 / a) * E ≤ 200 * C_4 / a^(1/4)
  have h4a2_le : 4 * (a : ℝ) + 2 ≤ 5 * (a : ℝ) := by
    have : (16 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  have hlog_bd : Real.log (4 * (a : ℝ) + 2) ≤ 8 * (5 * (a : ℝ)) ^ (1 / 8 : ℝ) := by
    have ha16 : (16 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    exact (Real.log_le_log (by positivity) h4a2_le).trans (log_le_eight_rpow_one_eighth (by linarith))
  have hlog_sq : (Real.log (4 * (a : ℝ) + 2)) ^ 2 ≤ 64 * (5 * (a : ℝ)) ^ (1 / 4 : ℝ) := by
    have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_bd 2
    rw [mul_pow, ← Real.rpow_natCast ((5 * (a : ℝ)) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1; exact h1
  have h5_14 : (5 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    have h1 : (5 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
    have h2 := Real.rpow_le_rpow (by norm_num) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hE_le : E ≤ 200 * C_4 * (a : ℝ) ^ (3 / 4 : ℝ) := by
    dsimp [E]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (a : ℝ)]
    have h5a : (5 * (a : ℝ)) ^ (1 / 4 : ℝ) = (5 : ℝ) ^ (1 / 4 : ℝ) * (a : ℝ) ^ (1 / 4 : ℝ) :=
      Real.mul_rpow (by norm_num) ha_pos.le
    have hprod_rpow : (a : ℝ) ^ (1 / 2 : ℝ) * (a : ℝ) ^ (1 / 4 : ℝ) = (a : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have h1 : C_4 * (Real.sqrt 2 * (a : ℝ) ^ (1 / 2 : ℝ)) * (Real.log (4 * (a : ℝ) + 2)) ^ 2 ≤
        C_4 * ((3 / 2 : ℝ) * (a : ℝ) ^ (1 / 2 : ℝ)) * (64 * (2 * (a : ℝ) ^ (1 / 4 : ℝ))) := by
      have hA : C_4 * (Real.sqrt 2 * (a : ℝ) ^ (1 / 2 : ℝ)) ≤ C_4 * ((3 / 2 : ℝ) * (a : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq2 (by positivity)) hC4.le
      have hB : (Real.log (4 * (a : ℝ) + 2)) ^ 2 ≤ 64 * (2 * (a : ℝ) ^ (1 / 4 : ℝ)) := by
        refine hlog_sq.trans ?_
        rw [h5a]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5_14 (by positivity)) (by norm_num)
      exact mul_le_mul hA hB (sq_nonneg _) (by positivity)
    have hrew : C_4 * ((3 / 2 : ℝ) * (a : ℝ) ^ (1 / 2 : ℝ)) * (64 * (2 * (a : ℝ) ^ (1 / 4 : ℝ))) =
        192 * C_4 * ((a : ℝ) ^ (1 / 2 : ℝ) * (a : ℝ) ^ (1 / 4 : ℝ)) := by ring
    rw [hrew, hprod_rpow] at h1
    have hnn : 0 ≤ C_4 * (a : ℝ) ^ (3 / 4 : ℝ) := by positivity
    linarith
  calc (1 / (a : ℝ)) * E ≤ (1 / (a : ℝ)) * (200 * C_4 * (a : ℝ) ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hE_le (by positivity)
    _ = 200 * C_4 / (a : ℝ) ^ (1 / 4 : ℝ) := by
        have ha_eq : (a : ℝ) = (a : ℝ) ^ (3 / 4 : ℝ) * (a : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add ha_pos]; norm_num
        have hpos1 : (a : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
        have hpos2 : (a : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
        rw [one_div_mul_eq_div, div_eq_div_iff ha_pos.ne' hpos2]
        calc 200 * C_4 * (a : ℝ) ^ (3 / 4 : ℝ) * (a : ℝ) ^ (1 / 4 : ℝ)
            = 200 * C_4 * ((a : ℝ) ^ (3 / 4 : ℝ) * (a : ℝ) ^ (1 / 4 : ℝ)) := by ring
          _ = 200 * C_4 * (a : ℝ) := by rw [← ha_eq]

/-- Dyadic-block summation of `dyadic_prime_inv_vs_inv_nlogn` for arbitrary `16 ≤ A ≤ B`. -/
lemma prime_inv_vs_inv_nlogn_all {C_4 : ℝ} (hC4 : 0 < C_4)
    (hPC : ∀ (A B : ℕ), 3 ≤ A → A ≤ B →
      |(((Finset.Icc A B).filter Nat.Prime).card : ℝ) -
        ∑ n ∈ Finset.Icc A B, 1 / Real.log (n : ℝ)| ≤
      C_4 * Real.sqrt (B : ℝ) * (Real.log (2 * (B : ℝ) + 2)) ^ 2) :
    ∀ (k : ℕ) (A B : ℕ), 16 ≤ A → A ≤ B → B < 2 ^ (k + 1) * A →
      |(∑ p ∈ (Finset.Icc A B).filter Nat.Prime, 1 / (p : ℝ)) -
        ∑ n ∈ Finset.Icc A B, 1 / ((n : ℝ) * Real.log (n : ℝ))| ≤
      3000 * C_4 / (A : ℝ) ^ (1 / 4 : ℝ) := by
  have hgeom : (200 : ℝ) + 3000 / (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 3000 := by
    have h2_14 : (11 / 10 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (11 / 10 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) := by norm_num
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
    have hdiv : 3000 / (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 3000 / (11 / 10 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2_14
    linarith
  intro k
  induction k with
  | zero =>
    intro A B hA hAB hB
    have hB2A : B ≤ 2 * A := by omega
    have h1 := dyadic_prime_inv_vs_inv_nlogn hC4 hPC hA hAB hB2A
    have hnn : 0 ≤ C_4 / (A : ℝ) ^ (1 / 4 : ℝ) := by positivity
    linarith [show 200 * C_4 / (A : ℝ) ^ (1 / 4 : ℝ) = 200 * (C_4 / (A : ℝ) ^ (1 / 4 : ℝ)) by ring,
              show 3000 * C_4 / (A : ℝ) ^ (1 / 4 : ℝ) = 3000 * (C_4 / (A : ℝ) ^ (1 / 4 : ℝ)) by ring]
  | succ k ih =>
    intro A B hA hAB hB
    by_cases hle : B ≤ 2 * A
    · have h1 := dyadic_prime_inv_vs_inv_nlogn hC4 hPC hA hAB hle
      have hnn : 0 ≤ C_4 / (A : ℝ) ^ (1 / 4 : ℝ) := by positivity
      linarith [show 200 * C_4 / (A : ℝ) ^ (1 / 4 : ℝ) = 200 * (C_4 / (A : ℝ) ^ (1 / 4 : ℝ)) by ring,
                show 3000 * C_4 / (A : ℝ) ^ (1 / 4 : ℝ) = 3000 * (C_4 / (A : ℝ) ^ (1 / 4 : ℝ)) by ring]
    · push Not at hle
      have hdisj : Disjoint (Finset.Icc A (2 * A - 1)) (Finset.Icc (2 * A) B) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_Icc] at hx1 hx2; omega
      have hunion : Finset.Icc A B = Finset.Icc A (2 * A - 1) ∪ Finset.Icc (2 * A) B := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hsplit_p : (Finset.Icc A B).filter Nat.Prime =
          (Finset.Icc A (2 * A - 1)).filter Nat.Prime ∪ (Finset.Icc (2 * A) B).filter Nat.Prime := by
        rw [hunion, Finset.filter_union]
      have hdisj_p : Disjoint ((Finset.Icc A (2 * A - 1)).filter Nat.Prime) ((Finset.Icc (2 * A) B).filter Nat.Prime) :=
        Finset.disjoint_filter_filter hdisj
      rw [hsplit_p, Finset.sum_union hdisj_p, hunion, Finset.sum_union hdisj]
      have hrew : (∑ p ∈ (Finset.Icc A (2 * A - 1)).filter Nat.Prime, 1 / (p : ℝ)) +
            (∑ p ∈ (Finset.Icc (2 * A) B).filter Nat.Prime, 1 / (p : ℝ)) -
            ((∑ n ∈ Finset.Icc A (2 * A - 1), 1 / ((n : ℝ) * Real.log (n : ℝ))) +
             (∑ n ∈ Finset.Icc (2 * A) B, 1 / ((n : ℝ) * Real.log (n : ℝ)))) =
          ((∑ p ∈ (Finset.Icc A (2 * A - 1)).filter Nat.Prime, 1 / (p : ℝ)) -
            ∑ n ∈ Finset.Icc A (2 * A - 1), 1 / ((n : ℝ) * Real.log (n : ℝ))) +
          ((∑ p ∈ (Finset.Icc (2 * A) B).filter Nat.Prime, 1 / (p : ℝ)) -
            ∑ n ∈ Finset.Icc (2 * A) B, 1 / ((n : ℝ) * Real.log (n : ℝ))) := by ring
      rw [hrew]
      have h1 := dyadic_prime_inv_vs_inv_nlogn hC4 hPC hA (by omega : A ≤ 2 * A - 1) (by omega)
      have h2 := ih (2 * A) B (by omega) (by omega) (by
        have : 2 ^ (k + 1 + 1) * A = 2 ^ (k + 1) * (2 * A) := by rw [pow_succ]; ring
        omega)
      have h2A_rpow : ((2 * A : ℕ) : ℝ) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ) := by
        push_cast; exact Real.mul_rpow (by norm_num) (Nat.cast_nonneg A)
      rw [h2A_rpow] at h2
      have htri := abs_add_le
        ((∑ p ∈ (Finset.Icc A (2 * A - 1)).filter Nat.Prime, 1 / (p : ℝ)) -
          ∑ n ∈ Finset.Icc A (2 * A - 1), 1 / ((n : ℝ) * Real.log (n : ℝ)))
        ((∑ p ∈ (Finset.Icc (2 * A) B).filter Nat.Prime, 1 / (p : ℝ)) -
          ∑ n ∈ Finset.Icc (2 * A) B, 1 / ((n : ℝ) * Real.log (n : ℝ)))
      have hnn : 0 ≤ C_4 / (A : ℝ) ^ (1 / 4 : ℝ) := by positivity
      have hcomb : 200 * C_4 / (A : ℝ) ^ (1 / 4 : ℝ) +
          3000 * C_4 / ((2 : ℝ) ^ (1 / 4 : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ)) =
          (200 + 3000 / (2 : ℝ) ^ (1 / 4 : ℝ)) * (C_4 / (A : ℝ) ^ (1 / 4 : ℝ)) := by ring
      have htarget : 3000 * C_4 / (A : ℝ) ^ (1 / 4 : ℝ) = 3000 * (C_4 / (A : ℝ) ^ (1 / 4 : ℝ)) := by ring
      have hmul := mul_le_mul_of_nonneg_right hgeom hnn
      linarith

/-- Mean-value step for `log (log (n + 1)) - log (log n)` on `[n, n + 1]` (`n ≥ 16`). -/
lemma log_log_succ_sub_bounds {n : ℕ} (hn : 16 ≤ n) :
    1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) ∧
    Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) ≤
      1 / ((n : ℝ) * Real.log (n : ℝ)) := by
  have hnR : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcont : ContinuousOn (fun x : ℝ => Real.log (Real.log x)) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    intro x hx
    have hx3 : (3 : ℝ) ≤ x := by linarith [hx.1]
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    exact ((Real.continuousAt_log hlogx.ne').comp (Real.continuousAt_log (by linarith))).continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ => Real.log (Real.log t)) (1 / (x * Real.log x)) x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
    have h1 : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log hx_pos.ne'
    have h2 : HasDerivAt Real.log ((Real.log x)⁻¹) (Real.log x) := Real.hasDerivAt_log hlogx.ne'
    have h3 : HasDerivAt (fun t : ℝ => Real.log (Real.log t)) ((Real.log x)⁻¹ * x⁻¹) x := h2.comp x h1
    convert h3 using 1
    rw [one_div, mul_inv, mul_comm]
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ => Real.log (Real.log t)) hlt hcont
    (fun x hx => (hdiff x hx).differentiableAt.differentiableWithinAt)
  have hderiv_eq : deriv (fun t : ℝ => Real.log (Real.log t)) c = 1 / (c * Real.log c) :=
    (hdiff c hc).deriv
  rw [hderiv_eq] at hslope
  have hden1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
  rw [hden1, div_one] at hslope
  have hc_lo : (n : ℝ) ≤ c := hc.1.le
  have hc_hi : c ≤ ((n + 1 : ℕ) : ℝ) := hc.2.le
  have hlog_n : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog_c : 0 < Real.log c := Real.log_pos (by linarith)
  have hlog_le1 : Real.log (n : ℝ) ≤ Real.log c := Real.log_le_log (by linarith) hc_lo
  have hlog_le2 : Real.log c ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_le_log (by linarith) hc_hi
  rw [← hslope]
  constructor
  · exact one_div_le_one_div_of_le (mul_pos (by linarith) hlog_c)
      (mul_le_mul hc_hi hlog_le2 hlog_c.le (by linarith))
  · exact one_div_le_one_div_of_le (mul_pos (by linarith) hlog_n)
      (mul_le_mul hc_lo hlog_le1 hlog_n.le (by linarith))

/-- Comparing `∑_{n ∈ Icc A B} 1 / (n * log n)` with `log (log B) - log (log A)` for `16 ≤ A ≤ B`. -/
lemma sum_inv_nlogn_vs_log_log {A B : ℕ} (hA : 16 ≤ A) (hAB : A ≤ B) :
    |(∑ n ∈ Finset.Icc A B, 1 / ((n : ℝ) * Real.log (n : ℝ))) -
      (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))| ≤ 2 / (A : ℝ) := by
  have hlo : ∑ n ∈ Finset.Icc A (B - 1), 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) := by
    induction B, hAB using Nat.le_induction with
    | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
    | succ k hk ih =>
      have hsub : k + 1 - 1 = k := by omega
      have hI : Finset.Icc A k = insert k (Finset.Icc A (k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k ∉ Finset.Icc A (k - 1) := by simp only [Finset.mem_Icc, not_and, not_le]; omega
      rw [hsub, hI, Finset.sum_insert hnot]
      have hstep := (log_log_succ_sub_bounds (n := k) (by omega)).1
      linarith
  have hhi : Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) ≤
      ∑ n ∈ Finset.Icc A (B - 1), 1 / ((n : ℝ) * Real.log (n : ℝ)) := by
    clear hlo
    induction B, hAB using Nat.le_induction with
    | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
    | succ k hk ih =>
      have hsub : k + 1 - 1 = k := by omega
      have hI : Finset.Icc A k = insert k (Finset.Icc A (k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k ∉ Finset.Icc A (k - 1) := by simp only [Finset.mem_Icc, not_and, not_le]; omega
      rw [hsub, hI, Finset.sum_insert hnot]
      have hstep := (log_log_succ_sub_bounds (n := k) (by omega)).2
      linarith
  have hS_hi : ∑ n ∈ Finset.Icc A (B - 1), 1 / ((n : ℝ) * Real.log (n : ℝ)) =
      (∑ n ∈ Finset.Icc A B, 1 / ((n : ℝ) * Real.log (n : ℝ))) - 1 / ((B : ℝ) * Real.log (B : ℝ)) := by
    have hI : Finset.Icc A B = insert B (Finset.Icc A (B - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : B ∉ Finset.Icc A (B - 1) := by simp only [Finset.mem_Icc, not_and, not_le]; omega
    rw [hI, Finset.sum_insert hnot]; ring
  have hS_lo : ∑ n ∈ Finset.Icc A (B - 1), 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) =
      (∑ n ∈ Finset.Icc A B, 1 / ((n : ℝ) * Real.log (n : ℝ))) - 1 / ((A : ℝ) * Real.log (A : ℝ)) := by
    have hshift : ∑ n ∈ Finset.Icc A (B - 1), 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) =
        ∑ m ∈ Finset.Icc (A + 1) B, 1 / ((m : ℝ) * Real.log (m : ℝ)) := by
      refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
      · intro n₁ _ n₂ _ h; omega
      · intro m hm; rw [Finset.mem_Icc] at hm; refine ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hshift]
    have hI : Finset.Icc A B = insert A (Finset.Icc (A + 1) B) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : A ∉ Finset.Icc (A + 1) B := by simp only [Finset.mem_Icc, not_and, not_le]; omega
    rw [hI, Finset.sum_insert hnot]; ring
  have hlogA1 : (1 : ℝ) ≤ Real.log (A : ℝ) := by
    have hA16 : (16 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    have he : Real.exp 1 ≤ (A : ℝ) := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hlogB1 : (1 : ℝ) ≤ Real.log (B : ℝ) :=
    hlogA1.trans (Real.log_le_log (by exact_mod_cast (show 0 < A by omega)) (by exact_mod_cast hAB))
  have hinvA : 1 / ((A : ℝ) * Real.log (A : ℝ)) ≤ 1 / (A : ℝ) := by
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
    exact one_div_le_one_div_of_le hApos (le_mul_of_one_le_right hApos.le hlogA1)
  have hinvB_le : 1 / ((B : ℝ) * Real.log (B : ℝ)) ≤ 1 / (A : ℝ) := by
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
    have hAB_R : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
    exact one_div_le_one_div_of_le hApos (hAB_R.trans (le_mul_of_one_le_right hBpos.le hlogB1))
  have hinvA_nn : 0 ≤ 1 / ((A : ℝ) * Real.log (A : ℝ)) := by positivity
  have hinvB : 0 ≤ 1 / ((B : ℝ) * Real.log (B : ℝ)) := by positivity
  rw [hS_lo] at hlo; rw [hS_hi] at hhi
  rw [abs_le]
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have h1A_nn : 0 ≤ 1 / (A : ℝ) := by positivity
  constructor <;> linarith [show 2 / (A : ℝ) = 2 * (1 / (A : ℝ)) by ring]

/-- Complete GRH Mertens interval formula on `[A, B]` (`16 ≤ A ≤ B`). -/
theorem mertens_interval_grh
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C_Mert : ℝ, 0 < C_Mert ∧ ∀ (A B : ℕ), 16 ≤ A → A ≤ B →
      |(∑ p ∈ (Finset.Icc A B).filter Nat.Prime, 1 / (p : ℝ)) -
        (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))| ≤
      C_Mert / (A : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C_4, hC4, hPC⟩ := grh_prime_count_vs_inv_log hGRH
  refine ⟨3000 * C_4 + 4, by positivity, ?_⟩
  intro A B hA hAB
  let k : ℕ := Nat.log 2 (B / A) + 1
  have hB_lt : B < 2 ^ (k + 1) * A := by
    have h1 : B / A < 2 ^ k := by
      dsimp [k]
      have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (B / A)
      exact h
    have h2 : B < (B / A + 1) * A := by
      have hdm := Nat.div_add_mod B A
      have hml := Nat.mod_lt B (by omega : 0 < A)
      nlinarith
    have h3 : (B / A + 1) * A ≤ 2 ^ (k + 1) * A := by
      have : B / A + 1 ≤ 2 ^ (k + 1) := by
        have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
        omega
      exact Nat.mul_le_mul_right A this
    omega
  have h1 := prime_inv_vs_inv_nlogn_all hC4 hPC k A B hA hAB hB_lt
  have h2 := sum_inv_nlogn_vs_log_log hA hAB
  have h2A : 2 / (A : ℝ) ≤ 4 / (A : ℝ) ^ (1 / 4 : ℝ) := by
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
    have hle : (A : ℝ) ^ (1 / 4 : ℝ) ≤ (A : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
    have hstep := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_pos_of_pos (by linarith) _) hle
    have hnn : 0 ≤ 2 / (A : ℝ) ^ (1 / 4 : ℝ) := by positivity
    linarith [show 4 / (A : ℝ) ^ (1 / 4 : ℝ) = 2 * (2 / (A : ℝ) ^ (1 / 4 : ℝ)) by ring]
  have htri := abs_sub_le
    (∑ p ∈ (Finset.Icc A B).filter Nat.Prime, 1 / (p : ℝ))
    (∑ n ∈ Finset.Icc A B, 1 / ((n : ℝ) * Real.log (n : ℝ)))
    (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))
  have hrew : (3000 * C_4 + 4) / (A : ℝ) ^ (1 / 4 : ℝ) =
      3000 * C_4 / (A : ℝ) ^ (1 / 4 : ℝ) + 4 / (A : ℝ) ^ (1 / 4 : ℝ) := by ring
  linarith

/-! ### 2. Elementary symmetric polynomial vs `s^t / t!` -/

/-- Exact relation `s * e_t - (t + 1) * e_{t+1} = ∑_{T, |T|=t} (∑_{r ∈ T} a r) * ∏_{x ∈ T} a x`. -/
lemma esymm_step_identity (P : Finset ℕ) (a : ℕ → ℝ) (t : ℕ) :
    (∑ r ∈ P, a r) * (∑ T ∈ P.powersetCard t, ∏ x ∈ T, a x) -
      ((t + 1 : ℕ) : ℝ) * (∑ U ∈ P.powersetCard (t + 1), ∏ x ∈ U, a x) =
    ∑ T ∈ P.powersetCard t, (∑ r ∈ T, a r) * (∏ x ∈ T, a x) := by
  have hleft : (∑ r ∈ P, a r) * (∑ T ∈ P.powersetCard t, ∏ x ∈ T, a x) =
      (∑ T ∈ P.powersetCard t, ∑ r ∈ P \ T, a r * ∏ x ∈ T, a x) +
      (∑ T ∈ P.powersetCard t, (∑ r ∈ T, a r) * (∏ x ∈ T, a x)) := by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTsub : T ⊆ P := (Finset.mem_powersetCard.mp hT).1
    rw [Finset.sum_mul]
    have h1 := (Finset.sum_sdiff (s₁ := T) (s₂ := P) hTsub (f := fun r => a r * ∏ x ∈ T, a x)).symm
    linarith
  have hcount : ∑ T ∈ P.powersetCard t, ∑ r ∈ P \ T, a r * ∏ x ∈ T, a x =
      ((t + 1 : ℕ) : ℝ) * (∑ U ∈ P.powersetCard (t + 1), ∏ x ∈ U, a x) := by
    let S : Finset (Σ _ : Finset ℕ, ℕ) := (P.powersetCard t).sigma (fun T => P \ T)
    have hsig : ∑ T ∈ P.powersetCard t, ∑ r ∈ P \ T, a r * ∏ x ∈ T, a x =
        ∑ p ∈ S, ∏ x ∈ insert p.2 p.1, a x := by
      dsimp [S]; rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.prod_insert (Finset.mem_sdiff.mp hr).2]
    rw [hsig]
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := S) (t := P.powersetCard (t + 1))
      (g := fun p => insert p.2 p.1) (by
        intro p hp
        dsimp [S] at hp
        rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.insert_subset_iff.mpr ⟨hp.2.1, hp.1.1⟩, ?_⟩
        rw [Finset.card_insert_of_notMem hp.2.2, hp.1.2])
      (fun p => ∏ x ∈ insert p.2 p.1, a x)).symm
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hUcard : U.card = t + 1 := (Finset.mem_powersetCard.mp hU).2
    have hUsub : U ⊆ P := (Finset.mem_powersetCard.mp hU).1
    have hconst : ∑ p ∈ S.filter (fun p => insert p.2 p.1 = U), ∏ x ∈ insert p.2 p.1, a x =
        ((S.filter (fun p => insert p.2 p.1 = U)).card : ℝ) * ∏ x ∈ U, a x := by
      have heq : ∑ p ∈ S.filter (fun p => insert p.2 p.1 = U), ∏ x ∈ insert p.2 p.1, a x =
          ∑ _p ∈ S.filter (fun p => insert p.2 p.1 = U), ∏ x ∈ U, a x :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      rw [heq, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    congr 1
    have hcard_eq : (S.filter (fun p => insert p.2 p.1 = U)).card = U.card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rw [← hp.2]
        exact Finset.mem_insert_self p.2 p.1
      · intro p₁ h₁ p₂ h₂ heq
        rw [Finset.mem_filter] at h₁ h₂
        dsimp [S] at h₁ h₂
        rw [Finset.mem_sigma, Finset.mem_sdiff] at h₁ h₂
        have h1' : p₁.1 = U.erase p₁.2 := by
          rw [← h₁.1.2.2 |> fun h => Finset.erase_insert h, h₁.2]
        have h2' : p₂.1 = U.erase p₂.2 := by
          rw [← h₂.1.2.2 |> fun h => Finset.erase_insert h, h₂.2]
        have hT_eq : p₁.1 = p₂.1 := by rw [h1', h2', heq]
        cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq hT_eq ⊢
        exact ⟨hT_eq, heq⟩
      · intro r hr
        refine ⟨⟨U.erase r, r⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨?_, Finset.insert_erase hr⟩
        dsimp [S]
        rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff]
        refine ⟨⟨(Finset.erase_subset r U).trans hUsub, ?_⟩, hUsub hr, Finset.notMem_erase r U⟩
        rw [Finset.card_erase_of_mem hr, hUcard]; omega
    rw [hcard_eq, hUcard]
  linarith

/-- Quantitative comparison between elementary symmetric sum `e_t` and `s^t / t!`. -/
lemma esymm_vs_pow_div_factorial (P : Finset ℕ) (a : ℕ → ℝ) (M : ℝ)
    (ha_nn : ∀ r ∈ P, 0 ≤ a r) (ha_le : ∀ r ∈ P, a r ≤ M) (hM : 0 ≤ M) :
    ∀ t : ℕ, 1 ≤ t →
      let s := ∑ r ∈ P, a r
      let e := ∑ T ∈ P.powersetCard t, ∏ x ∈ T, a x
      0 ≤ s ^ t / (Nat.factorial t : ℝ) - e ∧
      s ^ t / (Nat.factorial t : ℝ) - e ≤ (t : ℝ) * M * s ^ (t - 1) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    dsimp only
    have he1 : ∑ T ∈ P.powersetCard 1, ∏ x ∈ T, a x = ∑ r ∈ P, a r := by
      refine Finset.sum_bij (fun T _ => T.min' (by
        have : T.card = 1 := (Finset.mem_powersetCard.mp ‹_›).2
        exact Finset.card_pos.mp (by omega))) ?_ ?_ ?_ ?_
      · intro T hT
        have hsub := (Finset.mem_powersetCard.mp hT).1
        have hc := (Finset.mem_powersetCard.mp hT).2
        exact hsub (Finset.min'_mem T (Finset.card_pos.mp (by omega)))
      · intro T₁ h₁ T₂ h₂ heq
        obtain ⟨x₁, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp h₁).2
        obtain ⟨x₂, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp h₂).2
        simp only [Finset.min'_singleton] at heq; rw [heq]
      · intro r hr
        refine ⟨{r}, Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hr, Finset.card_singleton r⟩, ?_⟩
        simp only [Finset.min'_singleton]
      · intro T hT
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hT).2
        simp only [Finset.min'_singleton, Finset.prod_singleton]
    rw [he1, pow_one, Nat.factorial_one, Nat.cast_one, div_one, sub_self]
    exact ⟨le_rfl, by rw [Nat.sub_self, pow_zero, mul_one, one_mul]; exact hM⟩
  | succ k hk ih =>
    dsimp only at ih ⊢
    set s := ∑ r ∈ P, a r
    set ek := ∑ T ∈ P.powersetCard k, ∏ x ∈ T, a x
    set ek1 := ∑ U ∈ P.powersetCard (k + 1), ∏ x ∈ U, a x
    have hs_nn : 0 ≤ s := Finset.sum_nonneg ha_nn
    have hek_nn : 0 ≤ ek := Finset.sum_nonneg fun T hT =>
      Finset.prod_nonneg fun x hx => ha_nn x ((Finset.mem_powersetCard.mp hT).1 hx)
    have hstep := esymm_step_identity P a k
    have hrem_nn : 0 ≤ ∑ T ∈ P.powersetCard k, (∑ r ∈ T, a r) * (∏ x ∈ T, a x) :=
      Finset.sum_nonneg fun T hT => mul_nonneg
        (Finset.sum_nonneg fun r hr => ha_nn r ((Finset.mem_powersetCard.mp hT).1 hr))
        (Finset.prod_nonneg fun x hx => ha_nn x ((Finset.mem_powersetCard.mp hT).1 hx))
    have hrem_le : ∑ T ∈ P.powersetCard k, (∑ r ∈ T, a r) * (∏ x ∈ T, a x) ≤ (k : ℝ) * M * ek := by
      calc _ ≤ ∑ T ∈ P.powersetCard k, ((k : ℝ) * M) * (∏ x ∈ T, a x) := by
            refine Finset.sum_le_sum fun T hT => ?_
            have hTsub := (Finset.mem_powersetCard.mp hT).1
            have hTcard := (Finset.mem_powersetCard.mp hT).2
            have hsum_le : ∑ r ∈ T, a r ≤ (k : ℝ) * M := by
              calc ∑ r ∈ T, a r ≤ ∑ _r ∈ T, M := Finset.sum_le_sum fun r hr => ha_le r (hTsub hr)
                _ = (T.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
                _ = (k : ℝ) * M := by rw [hTcard]
            exact mul_le_mul_of_nonneg_right hsum_le (Finset.prod_nonneg fun x hx => ha_nn x (hTsub hx))
        _ = (k : ℝ) * M * ek := (Finset.mul_sum _ _ _).symm
    have hfact_succ : ((Nat.factorial (k + 1) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hdiff_id : s ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) - ek1 =
        (s / ((k + 1 : ℕ) : ℝ)) * (s ^ k / (Nat.factorial k : ℝ) - ek) +
        (s * ek - ((k + 1 : ℕ) : ℝ) * ek1) / ((k + 1 : ℕ) : ℝ) := by
      rw [hfact_succ, pow_succ]
      field_simp [hk1_pos.ne', (show (Nat.factorial k : ℝ) ≠ 0 by positivity)]
      ring
    rw [hdiff_id, hstep]
    constructor
    · exact add_nonneg (mul_nonneg (div_nonneg hs_nn hk1_pos.le) ih.1) (div_nonneg hrem_nn hk1_pos.le)
    · have hek_le : ek ≤ s ^ k := by
        have h1 : ek ≤ s ^ k / (Nat.factorial k : ℝ) := by linarith [ih.1]
        have hf1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
        exact h1.trans (div_le_self (pow_nonneg hs_nn k) hf1)
      have hterm1 : (s / ((k + 1 : ℕ) : ℝ)) * (s ^ k / (Nat.factorial k : ℝ) - ek) ≤
          (k : ℝ) / ((k + 1 : ℕ) : ℝ) * M * s ^ k := by
        have h1 := mul_le_mul_of_nonneg_left ih.2 (div_nonneg hs_nn hk1_pos.le)
        have hpow : s * s ^ (k - 1) = s ^ k := by
          conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
        calc _ ≤ (s / ((k + 1 : ℕ) : ℝ)) * ((k : ℝ) * M * s ^ (k - 1)) := h1
          _ = (k : ℝ) / ((k + 1 : ℕ) : ℝ) * M * (s * s ^ (k - 1)) := by ring
          _ = (k : ℝ) / ((k + 1 : ℕ) : ℝ) * M * s ^ k := by rw [hpow]
      have hterm2 : (∑ T ∈ P.powersetCard k, (∑ r ∈ T, a r) * (∏ x ∈ T, a x)) / ((k + 1 : ℕ) : ℝ) ≤
          (k : ℝ) / ((k + 1 : ℕ) : ℝ) * M * s ^ k := by
        have h1 := div_le_div_of_nonneg_right (hrem_le.trans (mul_le_mul_of_nonneg_left hek_le (by positivity))) hk1_pos.le
        exact h1.trans (le_of_eq (by ring))
      have hcoef : (k : ℝ) / ((k + 1 : ℕ) : ℝ) + (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        rw [← add_div, div_le_iff₀ hk1_pos]
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hMs_nn : 0 ≤ M * s ^ k := by positivity
      have hsub_eq : k + 1 - 1 = k := by omega
      rw [hsub_eq]
      have hcomb := mul_le_mul_of_nonneg_right hcoef hMs_nn
      linarith

/-! ### 3. Exact finite inclusion-exclusion identity -/

/-- Exact inclusion-exclusion over subsets of size `1 .. j` when `|A| ≤ j`. -/
lemma incl_excl_hit {P : Finset ℕ} {j m : ℕ}
    (hP_prime : ∀ r ∈ P, r.Prime)
    (hcard_le : (P.filter (fun r => r ∣ m)).card ≤ j) :
    (if ∃ r ∈ P, r ∣ m then (1 : ℝ) else 0) =
      ∑ t ∈ Finset.Icc 1 j, (-1 : ℝ) ^ (t - 1) *
        ∑ T ∈ P.powersetCard t, if (∏ r ∈ T, r) ∣ m then (1 : ℝ) else 0 := by
  let A : Finset ℕ := P.filter (fun r => r ∣ m)
  have hterm : ∀ t ∈ Finset.Icc 1 j,
      (∑ T ∈ P.powersetCard t, if (∏ r ∈ T, r) ∣ m then (1 : ℝ) else 0) =
        (Nat.choose A.card t : ℝ) := by
    intro t _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (P.powersetCard t).filter (fun T => (∏ r ∈ T, r) ∣ m) = A.powersetCard t := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hTP, hTc⟩, hdvd⟩
        refine ⟨fun r hr => Finset.mem_filter.mpr ⟨hTP hr, (Finset.dvd_prod_of_mem _ hr).trans hdvd⟩, hTc⟩
      · rintro ⟨hTA, hTc⟩
        refine ⟨⟨fun r hr => (Finset.mem_filter.mp (hTA hr)).1, hTc⟩, ?_⟩
        exact Finset.prod_primes_dvd m
          (fun r hr => (hP_prime r (Finset.mem_filter.mp (hTA hr)).1).prime)
          (fun r hr => (Finset.mem_filter.mp (hTA hr)).2)
    rw [hfilt, Finset.card_powersetCard]
  rw [Finset.sum_congr rfl fun t ht => by rw [hterm t ht]]
  by_cases hhit : ∃ r ∈ P, r ∣ m
  · rw [if_pos hhit]
    have hA_pos : 1 ≤ A.card := by
      rcases hhit with ⟨r, hrP, hrdvd⟩
      exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hrP, hrdvd⟩⟩
    have hsplit : ∑ t ∈ Finset.Icc 1 j, (-1 : ℝ) ^ (t - 1) * (Nat.choose A.card t : ℝ) =
        ∑ t ∈ Finset.Icc 1 A.card, (-1 : ℝ) ^ (t - 1) * (Nat.choose A.card t : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hcard_le) fun t ht hnot => ?_
      rw [Finset.mem_Icc] at ht hnot
      have hgt : A.card < t := by omega
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    rw [hsplit]
    have hbin : ((-1 : ℝ) + (1 : ℝ)) ^ A.card =
        ∑ t ∈ Finset.range (A.card + 1), (-1 : ℝ) ^ t * (Nat.choose A.card t : ℝ) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun t _ => by rw [one_pow, mul_one]
    rw [neg_add_cancel, zero_pow (by omega : A.card ≠ 0)] at hbin
    have hrange : Finset.range (A.card + 1) = insert 0 (Finset.Icc 1 A.card) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot0 : 0 ∉ Finset.Icc 1 A.card := by simp only [Finset.mem_Icc, not_and]; omega
    rw [hrange, Finset.sum_insert hnot0, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbin
    have hneg : ∑ t ∈ Finset.Icc 1 A.card, (-1 : ℝ) ^ t * (Nat.choose A.card t : ℝ) =
        -(∑ t ∈ Finset.Icc 1 A.card, (-1 : ℝ) ^ (t - 1) * (Nat.choose A.card t : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have hpow : (-1 : ℝ) ^ t = -((-1 : ℝ) ^ (t - 1)) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
        ring
      rw [hpow]; ring
    linarith
  · rw [if_neg hhit]
    have hA0 : A.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r hr hdv; exact hhit ⟨r, hr, hdv⟩
    rw [hA0]
    symm
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-! ### 4. Elementary evaluation of `∑_{n=3}^M 1 / log n` vs `M / log M` -/

/-- For `M ≥ 10000`, `|∑_{n ∈ Icc 3 M} 1 / log n - M / log M| ≤ 20 * M * log log M / (log M)^2`. -/
lemma sum_inv_log_vs_div_log {M : ℕ} (hM : 10000 ≤ M) :
    |(∑ n ∈ Finset.Icc 3 M, 1 / Real.log (n : ℝ)) - (M : ℝ) / Real.log (M : ℝ)| ≤
      20 * (M : ℝ) * Real.log (Real.log (M : ℝ)) / (Real.log (M : ℝ)) ^ 2 := by
  have hMR : (10000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogM_ge4 : (4 : ℝ) ≤ Real.log (M : ℝ) := by
    have h1 : Real.exp 4 ≤ (M : ℝ) := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hpow : (Real.exp 1) ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 4
      linarith [show (3 : ℝ) ^ 4 = 81 by norm_num]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) h1
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
  have hL2M_ge1 : (1 : ℝ) ≤ Real.log (Real.log (M : ℝ)) := by
    have he : Real.exp 1 ≤ Real.log (M : ℝ) := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hL2M_le_half : 2 * Real.log (Real.log (M : ℝ)) ≤ Real.log (M : ℝ) / 2 := by
    have h1 : Real.log (Real.log (M : ℝ) / 4) ≤ Real.log (M : ℝ) / 4 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.log_div hlogM_pos.ne' (by norm_num)] at h1
    have hlog4 : Real.log 4 ≤ 2 := by
      have h1' : (4 : ℝ) ≤ Real.exp 2 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) h1'
    have hlogM_ge9 : (9 : ℝ) ≤ Real.log (M : ℝ) := by
      have he : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h9 : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
      have hpow : (Real.exp 1) ^ 9 ≤ (272 / 100 : ℝ) ^ 9 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 9
      have hnum : (272 / 100 : ℝ) ^ 9 < 10000 := by norm_num
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 9) (by linarith)
    -- Use log(x) ≤ x / 4 for x ≥ 9? Actually 2 log x ≤ x / 2 iff log x ≤ x / 4.
    -- Since log(x/4) ≤ x/4 - 1 and log 4 < 1.4, log x ≤ x/4 + 0.4; better: log(x / 8) ≤ x/8 - 1 => log x ≤ x/8 + log 8 - 1 ≤ x/8 + 1.1 ≤ x/4 for x ≥ 9!
    have h2 : Real.log (Real.log (M : ℝ) / 8) ≤ Real.log (M : ℝ) / 8 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.log_div hlogM_pos.ne' (by norm_num)] at h2
    have hlog8 : Real.log 8 ≤ 21 / 10 := by
      have h1' : (8 : ℝ) ≤ Real.exp (21 / 10) := by
        have he : (271 / 100 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow : (271 / 100 : ℝ) ^ 21 ≤ (Real.exp 1) ^ 21 := pow_le_pow_left₀ (by norm_num) he 21
        have hexp : (Real.exp 1) ^ 21 = (Real.exp (21 / 10)) ^ 10 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
        have h810 : (8 : ℝ) ^ 10 ≤ (271 / 100 : ℝ) ^ 21 := by norm_num
        have h10 : (8 : ℝ) ^ 10 ≤ (Real.exp (21 / 10)) ^ 10 := h810.trans (hpow.trans_eq hexp)
        exact le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (Real.exp_pos _).le h10
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) h1'
    linarith
  let K : ℕ := ⌊(M : ℝ) / (Real.log (M : ℝ)) ^ 2⌋₊
  have hK_le_M : K ≤ M := by
    have h1 : (K : ℝ) ≤ (M : ℝ) / (Real.log (M : ℝ)) ^ 2 := Nat.floor_le (by positivity)
    have h2 : (M : ℝ) / (Real.log (M : ℝ)) ^ 2 ≤ (M : ℝ) := div_le_self (by linarith) (by nlinarith)
    exact_mod_cast h1.trans h2
  have hK_ge3 : 3 ≤ K := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (by positivity)]
    have hlogM_le : Real.log (M : ℝ) ≤ 8 * (M : ℝ) ^ (1 / 8 : ℝ) := log_le_eight_rpow_one_eighth (by linarith)
    -- Simpler: log M ≤ √M / 2 for M ≥ 10000: log(M^(1/4)) ≤ M^(1/4) => log M ≤ 4 M^(1/4) => (log M)^2 ≤ 16 √M ≤ M / 3
    have hq : Real.log (M : ℝ) ≤ 4 * (M : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < (M : ℝ)) (1 / 4))
      rw [Real.log_rpow (by linarith)] at h1; linarith
    have hsq : (Real.log (M : ℝ)) ^ 2 ≤ 16 * Real.sqrt (M : ℝ) := by
      have h1 := pow_le_pow_left₀ hlogM_pos.le hq 2
      rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by linarith)] at h1
      rw [Real.sqrt_eq_rpow]; norm_num at h1 ⊢; exact h1
    have h100 : (100 : ℝ) ≤ Real.sqrt (M : ℝ) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    have hM_eq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt (by linarith)
    push_cast; nlinarith
  -- Split Icc 3 M = Icc 3 K ∪ Icc (K + 1) M
  have hdisj : Disjoint (Finset.Icc 3 K) (Finset.Icc (K + 1) M) := by
    rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  have hunion : Finset.Icc 3 M = Finset.Icc 3 K ∪ Finset.Icc (K + 1) M := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hunion, Finset.sum_union hdisj]
  -- Lower bound on ∑_{n ∈ Icc 3 M} 1 / log n ≥ (M - 2) / log M
  have hlower : ((M : ℝ) - 2) / Real.log (M : ℝ) ≤
      (∑ n ∈ Finset.Icc 3 K, 1 / Real.log (n : ℝ)) + ∑ n ∈ Finset.Icc (K + 1) M, 1 / Real.log (n : ℝ) := by
    rw [← Finset.sum_union hdisj, ← hunion]
    calc ((M : ℝ) - 2) / Real.log (M : ℝ) = ((Finset.Icc 3 M).card : ℝ) * (1 / Real.log (M : ℝ)) := by
          rw [Nat.card_Icc]; have : M + 1 - 3 = M - 2 := by omega
          rw [this, Nat.cast_sub (by omega : 2 ≤ M)]; push_cast; ring
      _ = ∑ _n ∈ Finset.Icc 3 M, 1 / Real.log (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.Icc 3 M, 1 / Real.log (n : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnI := Finset.mem_Icc.mp hn
          have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
          exact one_div_le_one_div_of_le hlogn (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hnI.2))
  -- Upper bound on first piece: ≤ K ≤ M / (log M)^2
  have hpart1 : ∑ n ∈ Finset.Icc 3 K, 1 / Real.log (n : ℝ) ≤ (M : ℝ) / (Real.log (M : ℝ)) ^ 2 := by
    calc _ ≤ ∑ _n ∈ Finset.Icc 3 K, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
            have he : Real.exp 1 ≤ (n : ℝ) := by linarith [Real.exp_one_lt_d9]
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
          exact div_le_one_of_le₀ h1 (by linarith)
      _ = ((Finset.Icc 3 K).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (K : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (show K + 1 - 3 ≤ K by omega)
      _ ≤ (M : ℝ) / (Real.log (M : ℝ)) ^ 2 := Nat.floor_le (by positivity)
  -- Upper bound on second piece: for n ≥ K + 1, n > M / (log M)^2 so log n ≥ log M - 2 log log M
  have hpart2 : ∑ n ∈ Finset.Icc (K + 1) M, 1 / Real.log (n : ℝ) ≤
      (M : ℝ) / Real.log (M : ℝ) + 4 * (M : ℝ) * Real.log (Real.log (M : ℝ)) / (Real.log (M : ℝ)) ^ 2 := by
    have hterm : ∀ n ∈ Finset.Icc (K + 1) M,
        1 / Real.log (n : ℝ) ≤ 1 / (Real.log (M : ℝ) - 2 * Real.log (Real.log (M : ℝ))) := by
      intro n hn
      have hnK : (M : ℝ) / (Real.log (M : ℝ)) ^ 2 < (n : ℝ) :=
        lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
      have hlogn : Real.log (M : ℝ) - 2 * Real.log (Real.log (M : ℝ)) ≤ Real.log (n : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hnK.le
        rw [Real.log_div (by linarith) (by positivity), Real.log_pow] at h1
        push_cast at h1; exact h1
      exact one_div_le_one_div_of_le (by linarith) hlogn
    have hcard : ((Finset.Icc (K + 1) M).card : ℝ) ≤ (M : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show M + 1 - (K + 1) ≤ M by omega)
    have hinv_diff : 1 / (Real.log (M : ℝ) - 2 * Real.log (Real.log (M : ℝ))) ≤
        1 / Real.log (M : ℝ) + 4 * Real.log (Real.log (M : ℝ)) / (Real.log (M : ℝ)) ^ 2 := by
      have hden_pos : 0 < Real.log (M : ℝ) - 2 * Real.log (Real.log (M : ℝ)) := by linarith
      have hdiff : 1 / (Real.log (M : ℝ) - 2 * Real.log (Real.log (M : ℝ))) - 1 / Real.log (M : ℝ) =
          2 * Real.log (Real.log (M : ℝ)) / ((Real.log (M : ℝ) - 2 * Real.log (Real.log (M : ℝ))) * Real.log (M : ℝ)) := by
        field_simp [hden_pos.ne', hlogM_pos.ne']; ring
      have hden_ge : (Real.log (M : ℝ)) ^ 2 / 2 ≤ (Real.log (M : ℝ) - 2 * Real.log (Real.log (M : ℝ))) * Real.log (M : ℝ) := by
        nlinarith
      have hquot : 2 * Real.log (Real.log (M : ℝ)) / ((Real.log (M : ℝ) - 2 * Real.log (Real.log (M : ℝ))) * Real.log (M : ℝ)) ≤
          4 * Real.log (Real.log (M : ℝ)) / (Real.log (M : ℝ)) ^ 2 := by
        calc _ ≤ 2 * Real.log (Real.log (M : ℝ)) / ((Real.log (M : ℝ)) ^ 2 / 2) :=
              div_le_div_of_nonneg_left (by linarith) (by positivity) hden_ge
          _ = 4 * Real.log (Real.log (M : ℝ)) / (Real.log (M : ℝ)) ^ 2 := by ring
      linarith
    calc _ ≤ ∑ _n ∈ Finset.Icc (K + 1) M, (1 / (Real.log (M : ℝ) - 2 * Real.log (Real.log (M : ℝ)))) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc (K + 1) M).card : ℝ) * (1 / (Real.log (M : ℝ) - 2 * Real.log (Real.log (M : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (1 / Real.log (M : ℝ) + 4 * Real.log (Real.log (M : ℝ)) / (Real.log (M : ℝ)) ^ 2) :=
          mul_le_mul hcard hinv_diff (div_nonneg zero_le_one (by linarith)) (by linarith)
      _ = (M : ℝ) / Real.log (M : ℝ) + 4 * (M : ℝ) * Real.log (Real.log (M : ℝ)) / (Real.log (M : ℝ)) ^ 2 := by ring
  -- Combine upper and lower bounds
  have h2_le : 2 / Real.log (M : ℝ) ≤ 20 * (M : ℝ) * Real.log (Real.log (M : ℝ)) / (Real.log (M : ℝ)) ^ 2 := by
    rw [div_le_div_iff₀ hlogM_pos (by positivity)]
    have hlogM_le : Real.log (M : ℝ) ≤ (M : ℝ) := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h1 : 2 * (Real.log (M : ℝ)) ^ 2 ≤ 2 * (M : ℝ) * Real.log (M : ℝ) := by nlinarith
    have h2 : 2 * (M : ℝ) * Real.log (M : ℝ) ≤ 20 * (M : ℝ) * Real.log (Real.log (M : ℝ)) * Real.log (M : ℝ) := by
      have : 2 * (M : ℝ) ≤ 20 * (M : ℝ) * Real.log (Real.log (M : ℝ)) := by nlinarith
      nlinarith
    linarith
  have h1_le : (M : ℝ) / (Real.log (M : ℝ)) ^ 2 ≤ (M : ℝ) * Real.log (Real.log (M : ℝ)) / (Real.log (M : ℝ)) ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  have hnn : 0 ≤ (M : ℝ) * Real.log (Real.log (M : ℝ)) / (Real.log (M : ℝ)) ^ 2 := by positivity
  rw [abs_le]
  constructor
  · have hrew : ((M : ℝ) - 2) / Real.log (M : ℝ) = (M : ℝ) / Real.log (M : ℝ) - 2 / Real.log (M : ℝ) := by ring
    linarith
  · have hrew2 : 4 * (M : ℝ) * Real.log (Real.log (M : ℝ)) / (Real.log (M : ℝ)) ^ 2 =
        4 * ((M : ℝ) * Real.log (Real.log (M : ℝ)) / (Real.log (M : ℝ)) ^ 2) := by ring
    have hrew3 : 20 * (M : ℝ) * Real.log (Real.log (M : ℝ)) / (Real.log (M : ℝ)) ^ 2 =
        20 * ((M : ℝ) * Real.log (Real.log (M : ℝ)) / (Real.log (M : ℝ)) ^ 2) := by ring
    linarith

end
end KcOmegaVeryShortV2.MertensGrh
