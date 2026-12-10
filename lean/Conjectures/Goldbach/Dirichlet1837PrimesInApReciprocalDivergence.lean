import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

namespace Conjectures.Goldbach.Dirichlet1837Aux

noncomputable section

private def f (n : ℕ) : ℝ :=
  1 / ((n : ℝ) * Real.log (n : ℝ))

private lemma f_pos {n : ℕ} (hn : 2 ≤ n) : 0 < f n := by
  unfold f
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  positivity

private lemma f_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ f n := (f_pos hn).le

private lemma abel_Icc_two (u g : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ Finset.Icc 2 N, u n * g n =
      (∑ k ∈ Finset.Icc 2 N, u k) * g N +
        ∑ n ∈ Finset.Icc 2 (N - 1), (∑ k ∈ Finset.Icc 2 n, u k) * (g n - g (n + 1)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have h1 : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm1 : m + 1 ∉ Finset.Icc 2 m := by simp
    have h2 : Finset.Icc 2 (m + 1 - 1) = insert m (Finset.Icc 2 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm2 : m ∉ Finset.Icc 2 (m - 1) := by
      simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
    rw [h1, Finset.sum_insert hm1, Finset.sum_insert hm1, ih, h2, Finset.sum_insert hm2]
    ring

private lemma abel_nat_Icc_two (g : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) :
    (N : ℝ) * g N + ∑ n ∈ Finset.Icc 2 (N - 1), (n : ℝ) * (g n - g (n + 1)) =
      g 2 + ∑ n ∈ Finset.Icc 2 N, g n := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp; ring
  | succ m hm ih =>
    have h1 : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm1 : m + 1 ∉ Finset.Icc 2 m := by simp
    have h2 : Finset.Icc 2 (m + 1 - 1) = insert m (Finset.Icc 2 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm2 : m ∉ Finset.Icc 2 (m - 1) := by
      simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
    rw [h1, Finset.sum_insert hm1, h2, Finset.sum_insert hm2]
    push_cast
    linarith

private lemma log_log_step_bounds (k : ℕ) (hk : 2 ≤ k) :
    f (k + 1) ≤ Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) ∧
      Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) ≤ f k := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlt : (k : ℝ) < (k : ℝ) + 1 := by linarith
  have hderiv : ∀ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1),
      HasDerivAt (fun t : ℝ => Real.log (Real.log t)) (1 / (x * Real.log x)) x := by
    intro x hx
    have hx1 : 1 < x := by linarith [hx.1]
    have hx0 : x ≠ 0 := by linarith
    have hlogx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    have hcomp : HasDerivAt (fun t : ℝ => Real.log (Real.log t)) ((Real.log x)⁻¹ * x⁻¹) x :=
      (Real.hasDerivAt_log hlogx).comp x (Real.hasDerivAt_log hx0)
    have heq : (Real.log x)⁻¹ * x⁻¹ = 1 / (x * Real.log x) := by
      rw [one_div, mul_inv_rev]
    rwa [heq] at hcomp
  have hcont : ContinuousOn (fun t : ℝ => Real.log (Real.log t)) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1),
      HasDerivAt (fun t : ℝ => Real.log (Real.log t)) (1 / (x * Real.log x)) x :=
    fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => Real.log (Real.log t))
    (fun x => 1 / (x * Real.log x)) hlt hcont hdiff
  have hsub : ((k : ℝ) + 1) - (k : ℝ) = 1 := by ring
  rw [hsub, div_one] at hslope
  have hc1 : 1 < c := by linarith [hc.1]
  have hk1 : (1 : ℝ) < (k : ℝ) := by linarith
  have hkpos : 0 < (k : ℝ) * Real.log (k : ℝ) := mul_pos (by linarith) (Real.log_pos hk1)
  have hcpos : 0 < c * Real.log c := mul_pos (by linarith) (Real.log_pos hc1)
  have hkc : (k : ℝ) * Real.log (k : ℝ) ≤ c * Real.log c :=
    mul_le_mul hc.1.le (Real.log_le_log (by linarith) hc.1.le) (Real.log_pos hk1).le (by linarith)
  have hck1 : c * Real.log c ≤ ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) :=
    mul_le_mul hc.2.le (Real.log_le_log (by linarith) hc.2.le) (Real.log_pos hc1).le (by linarith)
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast, ← hslope]
  unfold f
  rw [hcast]
  exact ⟨one_div_le_one_div_of_le hcpos hck1, one_div_le_one_div_of_le hkpos hkc⟩

private lemma telescope_log_log (N : ℕ) (hN : 3 ≤ N) :
    ∑ k ∈ Finset.Icc 2 (N - 1),
        (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
      Real.log (Real.log (N : ℝ)) - Real.log (Real.log (2 : ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    norm_num
  | succ m hm ih =>
    have hset : Finset.Icc 2 (m + 1 - 1) = insert m (Finset.Icc 2 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : m ∉ Finset.Icc 2 (m - 1) := by
      simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
    rw [hset, Finset.sum_insert hnm, ih]
    ring

private lemma sum_f_shift (N : ℕ) (hN : 3 ≤ N) :
    ∑ k ∈ Finset.Icc 2 (N - 1), f (k + 1) = (∑ n ∈ Finset.Icc 2 N, f n) - f 2 := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h23 : Finset.Icc 2 3 = {2, 3} := by decide
    have h22 : Finset.Icc 2 (3 - 1) = {2} := by decide
    rw [h23, h22]
    simp
  | succ m hm ih =>
    have h1 : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm1 : m + 1 ∉ Finset.Icc 2 m := by simp
    have h2 : Finset.Icc 2 (m + 1 - 1) = insert m (Finset.Icc 2 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm2 : m ∉ Finset.Icc 2 (m - 1) := by
      simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
    rw [h1, Finset.sum_insert hm1, h2, Finset.sum_insert hm2, ih]
    ring

private lemma sum_f_sub_log_log_abs_le (N : ℕ) (hN : 3 ≤ N) :
    |(∑ n ∈ Finset.Icc 2 N, f n) - Real.log (Real.log (N : ℝ))| ≤
      |Real.log (Real.log (2 : ℝ))| + f 2 := by
  have hlo : ∑ k ∈ Finset.Icc 2 (N - 1), f (k + 1) ≤
      ∑ k ∈ Finset.Icc 2 (N - 1),
        (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) :=
    Finset.sum_le_sum fun k hk => (log_log_step_bounds k (Finset.mem_Icc.mp hk).1).1
  have hhi : ∑ k ∈ Finset.Icc 2 (N - 1),
        (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) ≤
      ∑ k ∈ Finset.Icc 2 (N - 1), f k :=
    Finset.sum_le_sum fun k hk => (log_log_step_bounds k (Finset.mem_Icc.mp hk).1).2
  rw [telescope_log_log N hN, sum_f_shift N hN] at hlo
  rw [telescope_log_log N hN] at hhi
  have hsub : ∑ k ∈ Finset.Icc 2 (N - 1), f k ≤ ∑ n ∈ Finset.Icc 2 N, f n := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk _; exact f_nonneg (Finset.mem_Icc.mp hk).1
  have hf2 : 0 ≤ f 2 := f_nonneg (by omega)
  have habs := neg_abs_le (Real.log (Real.log (2 : ℝ)))
  have habs2 := le_abs_self (Real.log (Real.log (2 : ℝ)))
  rw [abs_le]
  constructor <;> linarith

private lemma f_sub_succ_bounds (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ f n - f (n + 1) ∧
      f n - f (n + 1) ≤ (1 / Real.log 2 + 1 / (Real.log 2) ^ 2) / (n : ℝ) ^ 2 := by
  unfold f
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hL1 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
  have hL1p : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hL1
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hL12 : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log hn0 (by linarith)
  have hL2p : 0 < Real.log ((n : ℝ) + 1) := lt_of_lt_of_le hL1p hL12
  have hL2 : Real.log 2 ≤ Real.log ((n : ℝ) + 1) := hL1.trans hL12
  have hdiff_eq :
      1 / ((n : ℝ) * Real.log (n : ℝ)) - 1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) =
        1 / ((n : ℝ) * ((n : ℝ) + 1) * Real.log (n : ℝ)) +
          (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) /
            (((n : ℝ) + 1) * Real.log (n : ℝ) * Real.log ((n : ℝ) + 1)) := by
    field_simp
    ring
  rw [hdiff_eq]
  have hlog_diff : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    have hq : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by field_simp
    rw [← Real.log_div (by linarith) hn0.ne', hq]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (n : ℝ) by positivity)]
  have h1 : 0 ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1) * Real.log (n : ℝ)) := by positivity
  have h2 : 0 ≤ (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) /
      (((n : ℝ) + 1) * Real.log (n : ℝ) * Real.log ((n : ℝ) + 1)) :=
    div_nonneg (sub_nonneg.mpr hL12) (by positivity)
  constructor
  · linarith
  · have ht1 : 1 / ((n : ℝ) * ((n : ℝ) + 1) * Real.log (n : ℝ)) ≤
        1 / ((n : ℝ) ^ 2 * Real.log 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hsq : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
      exact mul_le_mul hsq hL1 hlog2.le (by positivity)
    have ht2 : (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) /
        (((n : ℝ) + 1) * Real.log (n : ℝ) * Real.log ((n : ℝ) + 1)) ≤
        1 / ((n : ℝ) ^ 2 * (Real.log 2) ^ 2) := by
      have hnum : (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) /
          (((n : ℝ) + 1) * Real.log (n : ℝ) * Real.log ((n : ℝ) + 1)) ≤
          (1 / (n : ℝ)) / (((n : ℝ) + 1) * Real.log (n : ℝ) * Real.log ((n : ℝ) + 1)) :=
        div_le_div_of_nonneg_right hlog_diff (by positivity)
      have hrew : (1 / (n : ℝ)) / (((n : ℝ) + 1) * Real.log (n : ℝ) * Real.log ((n : ℝ) + 1)) =
          1 / ((n : ℝ) * ((n : ℝ) + 1) * (Real.log (n : ℝ) * Real.log ((n : ℝ) + 1))) := by
        field_simp
      rw [hrew] at hnum
      refine hnum.trans ?_
      apply one_div_le_one_div_of_le (by positivity)
      have hsq : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
      have hlsq : (Real.log 2) ^ 2 ≤ Real.log (n : ℝ) * Real.log ((n : ℝ) + 1) := by
        rw [sq]
        exact mul_le_mul hL1 hL2 hlog2.le hL1p.le
      exact mul_le_mul hsq hlsq (sq_nonneg _) (by positivity)
    have hrhs : 1 / ((n : ℝ) ^ 2 * Real.log 2) + 1 / ((n : ℝ) ^ 2 * (Real.log 2) ^ 2) =
        (1 / Real.log 2 + 1 / (Real.log 2) ^ 2) / (n : ℝ) ^ 2 := by
      field_simp
    linarith

private lemma log_two_q_n_sq_le (q n : ℕ) (hq : 1 ≤ q) (hn : 2 ≤ n) :
    (Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 2 ≤
      (2 * (Real.log (2 * (q : ℝ))) ^ 2 + 128) * (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hq0 : (0 : ℝ) < 2 * (q : ℝ) := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_mul : Real.log (2 * (q : ℝ) * (n : ℝ)) = Real.log (2 * (q : ℝ)) + Real.log (n : ℝ) :=
    Real.log_mul hq0.ne' hn0.ne'
  rw [hlog_mul]
  have hsq_add : (Real.log (2 * (q : ℝ)) + Real.log (n : ℝ)) ^ 2 ≤
      2 * (Real.log (2 * (q : ℝ))) ^ 2 + 2 * (Real.log (n : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (Real.log (2 * (q : ℝ)) - Real.log (n : ℝ))]
  have hlog_eighth : Real.log (n : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 := Real.log_rpow hn0 (1 / 8 : ℝ)
    have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 (1 / 8 : ℝ))
    linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlog_sq : (Real.log (n : ℝ)) ^ 2 ≤ 64 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hle : (Real.log (n : ℝ)) ^ 2 ≤ (8 * (n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_eighth 2
    have hrp : ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      norm_num
    calc
      (Real.log (n : ℝ)) ^ 2 ≤ (8 * (n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := hle
      _ = 64 * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by ring
      _ = 64 * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [hrp]
  have h1le : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  nlinarith [sq_nonneg (Real.log (2 * (q : ℝ)))]

private lemma geom_sum_Icc_two_le (p N : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ Finset.Icc 2 N, (1 / (p : ℝ)) ^ k ≤ 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  by_cases hN : N < 2
  · have hemp : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    have hdiff : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / (((p : ℝ) - 1) * (p : ℝ)) := by
      field_simp; ring
    rw [hdiff]
    positivity
  · push Not at hN
    have htel : (1 - 1 / (p : ℝ)) * (∑ k ∈ Finset.Icc 2 N, (1 / (p : ℝ)) ^ k) =
        (1 / (p : ℝ)) ^ 2 - (1 / (p : ℝ)) ^ (N + 1) := by
      induction N, hN using Nat.le_induction with
      | base =>
        simp
        ring
      | succ m hm ih =>
        have h1 : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hm1 : m + 1 ∉ Finset.Icc 2 m := by simp
        rw [h1, Finset.sum_insert hm1, mul_add, ih]
        ring
    have h1mr : 0 < 1 - 1 / (p : ℝ) := by
      have : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by field_simp
      rw [this]
      positivity
    have hle : (1 - 1 / (p : ℝ)) * (∑ k ∈ Finset.Icc 2 N, (1 / (p : ℝ)) ^ k) ≤
        (1 / (p : ℝ)) ^ 2 := by
      rw [htel]
      have : 0 ≤ (1 / (p : ℝ)) ^ (N + 1) := by positivity
      linarith
    have hdiv : ∑ k ∈ Finset.Icc 2 N, (1 / (p : ℝ)) ^ k ≤
        (1 / (p : ℝ)) ^ 2 / (1 - 1 / (p : ℝ)) :=
      (le_div_iff₀' h1mr).mpr hle
    have hsim : (1 / (p : ℝ)) ^ 2 / (1 - 1 / (p : ℝ)) =
        1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
      field_simp
      ring
    linarith

private lemma telescope_inv_Icc_two (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ Finset.Icc 2 N, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) = 1 - 1 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    norm_num
  | succ m hm ih =>
    have h1 : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm1 : m + 1 ∉ Finset.Icc 2 m := by simp
    rw [h1, Finset.sum_insert hm1, ih]
    push_cast
    ring

private lemma nonprime_vonMangoldt_f_sum_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ Nat.Prime n),
        ArithmeticFunction.vonMangoldt n * f n ≤ 1 := by
  classical
  let Spp := (Finset.Icc 2 N).filter (fun n => IsPrimePow n ∧ ¬ Nat.Prime n)
  have hfilt : ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ Nat.Prime n),
      ArithmeticFunction.vonMangoldt n * f n =
      ∑ n ∈ Spp, ArithmeticFunction.vonMangoldt n * f n := by
    symm
    apply Finset.sum_subset
    · intro n hn
      simp only [Spp, Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.2⟩
    · intro n hn hnot
      simp only [Finset.mem_filter] at hn
      simp only [Spp, Finset.mem_filter, not_and] at hnot
      have hnp : ¬ IsPrimePow n := fun hpp => hnot hn.1 hpp hn.2
      simp [ArithmeticFunction.vonMangoldt_apply, hnp]
  rw [hfilt]
  let phi : ℕ → ℕ × ℕ := fun n => (n.minFac, n.factorization n.minFac)
  have hpp_eq : ∀ n ∈ Spp,
      Nat.Prime n.minFac ∧ 2 ≤ n.minFac ∧ n.minFac ≤ N ∧
        2 ≤ n.factorization n.minFac ∧ n.factorization n.minFac ≤ N ∧
        n = n.minFac ^ (n.factorization n.minFac) := by
    intro n hn
    simp only [Spp, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn2, hnN⟩, hpp, hnotp⟩
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, k, hp, hk, hpk⟩
    have hmin : n.minFac = p := by
      rw [← hpk]
      have hdiv : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd _
      have hmp : Nat.Prime (p ^ k).minFac :=
        Nat.minFac_prime (Nat.one_lt_pow hk.ne' hp.one_lt).ne'
      have hd : (p ^ k).minFac ∣ p := hmp.dvd_of_dvd_pow hdiv
      exact (hp.eq_one_or_self_of_dvd _ hd).resolve_left hmp.ne_one
    have hfac : n.factorization p = k := by
      rw [← hpk, hp.factorization_pow, Finsupp.single_eq_same]
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at hpk
      exact hnotp (hpk ▸ hp)
    have hpN : p ≤ N := by
      have : p ≤ p ^ k := Nat.le_self_pow hk.ne' p
      omega
    have hkN : k ≤ N := by
      have h2k : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
      have h2p : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      omega
    rw [hmin, hfac]
    exact ⟨hp, hp.two_le, hpN, hk2, hkN, hpk.symm⟩
  have hterm : ∀ n ∈ Spp,
      ArithmeticFunction.vonMangoldt n * f n ≤ (1 / ((phi n).1 : ℝ)) ^ (phi n).2 := by
    intro n hn
    rcases hpp_eq n hn with ⟨hp, hp2, _, hk2, _, hpow⟩
    have hk1 : (phi n).2 ≠ 0 := by dsimp [phi]; omega
    have hvm : ArithmeticFunction.vonMangoldt n = Real.log ((phi n).1 : ℝ) := by
      dsimp [phi]
      conv_lhs => rw [hpow]
      rw [ArithmeticFunction.vonMangoldt_apply_pow hk1, ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hlogp : 0 < Real.log ((phi n).1 : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < (phi n).1 by dsimp [phi]; omega))
    have hlogn : Real.log (n : ℝ) = ((phi n).2 : ℝ) * Real.log ((phi n).1 : ℝ) := by
      dsimp [phi]
      conv_lhs => rw [hpow]
      push_cast
      exact Real.log_pow _ _
    have hncast : (n : ℝ) = ((phi n).1 : ℝ) ^ (phi n).2 := by
      dsimp [phi]
      conv_lhs => rw [hpow]
      push_cast
      rfl
    unfold f
    rw [hvm, hlogn, hncast]
    have hkeq : Real.log ((phi n).1 : ℝ) *
        (1 / (((phi n).1 : ℝ) ^ (phi n).2 * (((phi n).2 : ℝ) * Real.log ((phi n).1 : ℝ)))) =
        (1 / ((phi n).2 : ℝ)) * (1 / ((phi n).1 : ℝ)) ^ (phi n).2 := by
      have hkpos : ((phi n).2 : ℝ) ≠ 0 := by exact_mod_cast hk1
      have hppos : ((phi n).1 : ℝ) ≠ 0 := by
        have : 2 ≤ (phi n).1 := hp2
        positivity
      rw [one_div_pow]
      field_simp [hlogp.ne', hkpos, hppos]
    rw [hkeq]
    have hkge1 : (1 : ℝ) ≤ ((phi n).2 : ℝ) := by exact_mod_cast (show 1 ≤ (phi n).2 by dsimp [phi]; omega)
    have hinv : 1 / ((phi n).2 : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hkge1
    calc
      (1 / ((phi n).2 : ℝ)) * (1 / ((phi n).1 : ℝ)) ^ (phi n).2
          ≤ 1 * (1 / ((phi n).1 : ℝ)) ^ (phi n).2 :=
        mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = (1 / ((phi n).1 : ℝ)) ^ (phi n).2 := one_mul _
  have hinj : Set.InjOn phi (Spp : Set ℕ) := by
    intro a ha b hb hab
    have hae := (hpp_eq a ha).2.2.2.2.2
    have hbe := (hpp_eq b hb).2.2.2.2.2
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    dsimp [phi] at h1 h2
    rw [hae, hbe, h2, h1]
  have hsub : Spp.image phi ⊆ (Finset.Icc 2 N) ×ˢ (Finset.Icc 2 N) := by
    intro pk hpk
    rcases Finset.mem_image.mp hpk with ⟨n, hn, rfl⟩
    rcases hpp_eq n hn with ⟨_, hp2, hpN, hk2, hkN, _⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, hpN⟩, Finset.mem_Icc.mpr ⟨hk2, hkN⟩⟩
  calc
    ∑ n ∈ Spp, ArithmeticFunction.vonMangoldt n * f n
        ≤ ∑ n ∈ Spp, (1 / ((phi n).1 : ℝ)) ^ (phi n).2 := Finset.sum_le_sum hterm
    _ = ∑ pk ∈ Spp.image phi, (1 / (pk.1 : ℝ)) ^ pk.2 :=
      (Finset.sum_image (f := fun pk : ℕ × ℕ => (1 / (pk.1 : ℝ)) ^ pk.2)
        (fun a ha b hb hab => hinj ha hb hab)).symm
    _ ≤ ∑ pk ∈ (Finset.Icc 2 N) ×ˢ (Finset.Icc 2 N), (1 / (pk.1 : ℝ)) ^ pk.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro pk _ _
      positivity
    _ = ∑ p ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N, (1 / (p : ℝ)) ^ k :=
      Finset.sum_product _ _ _
    _ ≤ ∑ p ∈ Finset.Icc 2 N, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) :=
      Finset.sum_le_sum fun p hp => geom_sum_Icc_two_le p N (Finset.mem_Icc.mp hp).1
    _ = 1 - 1 / (N : ℝ) := telescope_inv_Icc_two N hN
    _ ≤ 1 := by
      have : 0 ≤ 1 / (N : ℝ) := by positivity
      linarith

private lemma prime_ap_bound_main (q a : ℕ) (hq : 1 ≤ q) (hcop : Nat.Coprime a q)
    (inst : DecidablePred (fun p : ℕ => Nat.Prime p ∧ Nat.mod p q = Nat.mod a q)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 3 ≤ N →
        |(Finset.sum (@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.mod p q = Nat.mod a q)
            inst (Finset.Icc 2 N)) (fun p : ℕ => (1 : ℝ) / (p : ℝ))) -
          ((1 : ℝ) / (Nat.totient q : ℝ)) * Real.log (Real.log (N : ℝ))| ≤ C := by
  classical
  obtain ⟨C0, hC0, hAP⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  let w : ℕ → ℝ := fun k =>
    if Nat.mod k q = Nat.mod a q then ArithmeticFunction.vonMangoldt k else 0
  let psi : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 2 n, w k
  let E : ℕ → ℝ := fun n => psi n - (n : ℝ) / (Nat.totient q : ℝ)
  have hpsi_eq : ∀ n : ℕ,
      psi n = ∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
        ArithmeticFunction.vonMangoldt k := by
    intro n
    rw [Finset.sum_filter]
    change ∑ k ∈ Finset.Icc 2 n, w k = ∑ k ∈ Finset.range (n + 1), w k
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
      omega
    · intro k hk hnot
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_Icc, not_and, not_le] at hnot
      have hk1 : k = 0 ∨ k = 1 := by omega
      rcases hk1 with rfl | rfl <;> simp [w]
  have hE_bound : ∀ n : ℕ, 2 ≤ n →
      |E n| ≤ C0 * Real.sqrt (n : ℝ) * (Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 2 := by
    intro n hn
    change |psi n - (n : ℝ) / (Nat.totient q : ℝ)| ≤ _
    rw [hpsi_eq n]
    exact hAP q a n (by omega) hcop hn
  let Kq : ℝ := 2 * (Real.log (2 * (q : ℝ))) ^ 2 + 128
  have hKq : 0 < Kq := by positivity
  let Klog : ℝ := 1 / Real.log 2 + 1 / (Real.log 2) ^ 2
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hKlog : 0 < Klog := by positivity
  have hs54 : Summable (fun n : ℕ => ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  let T54 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹
  have hT54 : 0 ≤ T54 := tsum_nonneg fun n => by positivity
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  let C : ℝ := 1 + (1 / (Nat.totient q : ℝ)) * (f 2 + |Real.log (Real.log (2 : ℝ))| + f 2) +
    C0 * Kq / Real.log 2 + C0 * Kq * Klog * T54
  have hC : 0 < C := by
    have hf2 : 0 ≤ f 2 := f_nonneg (by omega)
    have : 0 ≤ (1 / (Nat.totient q : ℝ)) * (f 2 + |Real.log (Real.log (2 : ℝ))| + f 2) := by
      positivity
    have : 0 ≤ C0 * Kq / Real.log 2 := by positivity
    have : 0 ≤ C0 * Kq * Klog * T54 := by positivity
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro N hN
  have hN2 : 2 ≤ N := by omega
  have hEn_rpow : ∀ n : ℕ, 2 ≤ n → |E n| ≤ C0 * Kq * (n : ℝ) ^ (3 / 4 : ℝ) := by
    intro n hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hsqrt : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hmul_rp : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add (by exact_mod_cast (show 0 < n by omega))]
      norm_num
    have h1 := hE_bound n hn
    have h2 := log_two_q_n_sq_le q n hq hn
    calc
      |E n| ≤ C0 * Real.sqrt (n : ℝ) * (Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 2 := h1
      _ ≤ C0 * Real.sqrt (n : ℝ) * (Kq * (n : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C0 * Kq * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by rw [hsqrt]; ring
      _ = C0 * Kq * (n : ℝ) ^ (3 / 4 : ℝ) := by rw [hmul_rp]
  have hprime_split :
      (Finset.sum (@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.mod p q = Nat.mod a q)
          inst (Finset.Icc 2 N)) (fun p : ℕ => (1 : ℝ) / (p : ℝ))) =
        ∑ n ∈ (Finset.Icc 2 N).filter Nat.Prime, w n * f n := by
    have h1 : ∑ n ∈ (Finset.Icc 2 N).filter Nat.Prime, w n * f n =
        ∑ p ∈ ((Finset.Icc 2 N).filter Nat.Prime).filter (fun p => Nat.mod p q = Nat.mod a q),
          ArithmeticFunction.vonMangoldt p * f p := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp [w]
      split_ifs <;> ring
    rw [h1, Finset.filter_filter]
    refine Finset.sum_congr (by ext p; simp only [Finset.mem_filter]) fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    have hpr : Nat.Prime p := hp.2.1
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
    have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos hp1).ne'
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
    unfold f
    field_simp [hlogp]
  have hW_sub_P :
      |(Finset.sum (@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.mod p q = Nat.mod a q)
          inst (Finset.Icc 2 N)) (fun p : ℕ => (1 : ℝ) / (p : ℝ))) -
        ∑ n ∈ Finset.Icc 2 N, w n * f n| ≤ 1 := by
    rw [hprime_split]
    have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 N) Nat.Prime
      (fun n => w n * f n)).symm
    have hdiff : (∑ n ∈ (Finset.Icc 2 N).filter Nat.Prime, w n * f n) -
        ∑ n ∈ Finset.Icc 2 N, w n * f n =
        -(∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ Nat.Prime n), w n * f n) := by
      linarith
    rw [hdiff, abs_neg]
    have hnn : 0 ≤ ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ Nat.Prime n), w n * f n := by
      apply Finset.sum_nonneg
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hwn : 0 ≤ w n := by
        dsimp [w]
        split_ifs
        · exact ArithmeticFunction.vonMangoldt_nonneg
        · exact le_rfl
      exact mul_nonneg hwn (f_nonneg hn2)
    rw [abs_of_nonneg hnn]
    calc
      ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ Nat.Prime n), w n * f n
          ≤ ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ Nat.Prime n),
              ArithmeticFunction.vonMangoldt n * f n := by
        apply Finset.sum_le_sum
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        apply mul_le_mul_of_nonneg_right _ (f_nonneg hn2)
        dsimp [w]
        split_ifs
        · exact le_rfl
        · exact ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ 1 := nonprime_vonMangoldt_f_sum_le N hN2
  have habel : ∑ n ∈ Finset.Icc 2 N, w n * f n =
      (1 / (Nat.totient q : ℝ)) * (f 2 + ∑ n ∈ Finset.Icc 2 N, f n) +
        (E N * f N + ∑ n ∈ Finset.Icc 2 (N - 1), E n * (f n - f (n + 1))) := by
    have ha := abel_Icc_two w f N hN2
    have hpsi_decomp : ∀ n : ℕ, (∑ k ∈ Finset.Icc 2 n, w k) =
        (n : ℝ) / (Nat.totient q : ℝ) + E n := fun n => by dsimp [E, psi]; ring
    rw [hpsi_decomp N] at ha
    have hsum_split :
        ∑ n ∈ Finset.Icc 2 (N - 1), (∑ k ∈ Finset.Icc 2 n, w k) * (f n - f (n + 1)) =
          (1 / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 2 (N - 1), (n : ℝ) * (f n - f (n + 1))) +
            ∑ n ∈ Finset.Icc 2 (N - 1), E n * (f n - f (n + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hpsi_decomp n]
      ring
    rw [hsum_split] at ha
    have hnat := abel_nat_Icc_two f N hN2
    calc
      ∑ n ∈ Finset.Icc 2 N, w n * f n
          = ((N : ℝ) / (Nat.totient q : ℝ) + E N) * f N +
              ((1 / (Nat.totient q : ℝ)) *
                (∑ n ∈ Finset.Icc 2 (N - 1), (n : ℝ) * (f n - f (n + 1))) +
                ∑ n ∈ Finset.Icc 2 (N - 1), E n * (f n - f (n + 1))) := ha
      _ = (1 / (Nat.totient q : ℝ)) *
            ((N : ℝ) * f N + ∑ n ∈ Finset.Icc 2 (N - 1), (n : ℝ) * (f n - f (n + 1))) +
            (E N * f N + ∑ n ∈ Finset.Icc 2 (N - 1), E n * (f n - f (n + 1))) := by ring
      _ = (1 / (Nat.totient q : ℝ)) * (f 2 + ∑ n ∈ Finset.Icc 2 N, f n) +
            (E N * f N + ∑ n ∈ Finset.Icc 2 (N - 1), E n * (f n - f (n + 1))) := by rw [hnat]
  have hENfN : |E N * f N| ≤ C0 * Kq / Real.log 2 := by
    rw [abs_mul, abs_of_nonneg (f_nonneg hN2)]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hlogN : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN2r
    have hrp1 : (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) := by
      calc
        (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    have hfN_le : f N ≤ 1 / ((N : ℝ) * Real.log 2) := by
      unfold f
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_left hlogN (by positivity)
    calc
      |E N| * f N ≤ (C0 * Kq * (N : ℝ) ^ (3 / 4 : ℝ)) * (1 / ((N : ℝ) * Real.log 2)) :=
        mul_le_mul (hEn_rpow N hN2) hfN_le (f_nonneg hN2) (by positivity)
      _ ≤ (C0 * Kq * (N : ℝ)) * (1 / ((N : ℝ) * Real.log 2)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hrp1 (by positivity)
      _ = C0 * Kq / Real.log 2 := by
        have hN0 : (N : ℝ) ≠ 0 := by positivity
        field_simp [hN0]
  have hEsum : |∑ n ∈ Finset.Icc 2 (N - 1), E n * (f n - f (n + 1))| ≤
      C0 * Kq * Klog * T54 := by
    calc
      |∑ n ∈ Finset.Icc 2 (N - 1), E n * (f n - f (n + 1))|
          ≤ ∑ n ∈ Finset.Icc 2 (N - 1), |E n * (f n - f (n + 1))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 2 (N - 1), (C0 * Kq * Klog) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
        apply Finset.sum_le_sum
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hfb := f_sub_succ_bounds n hn2
        rw [abs_mul, abs_of_nonneg hfb.1]
        have hrp_eq : (n : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ) ^ 2 = ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
          have hadd : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) = (n : ℝ) ^ 2 := by
            rw [← Real.rpow_add hn0]
            norm_num
          have hp54 : (n : ℝ) ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
          have hn2ne : (n : ℝ) ^ 2 ≠ 0 := by positivity
          rw [div_eq_iff hn2ne]
          calc
            (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) := by
              rw [mul_inv_cancel₀ hp54, mul_one]
            _ = ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ * ((n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ)) := by ring
            _ = ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ * (n : ℝ) ^ 2 := by rw [hadd]
        calc
          |E n| * (f n - f (n + 1))
              ≤ (C0 * Kq * (n : ℝ) ^ (3 / 4 : ℝ)) * (Klog / (n : ℝ) ^ 2) :=
            mul_le_mul (hEn_rpow n hn2) hfb.2 hfb.1 (by positivity)
          _ = (C0 * Kq * Klog) * ((n : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ) ^ 2) := by ring
          _ = (C0 * Kq * Klog) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by rw [hrp_eq]
      _ = (C0 * Kq * Klog) * ∑ n ∈ Finset.Icc 2 (N - 1), ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
        rw [← Finset.mul_sum]
      _ ≤ (C0 * Kq * Klog) * T54 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hs54.sum_le_tsum (Finset.Icc 2 (N - 1)) (fun n _ => by positivity)
  have hmain : |(1 / (Nat.totient q : ℝ)) * (f 2 + ∑ n ∈ Finset.Icc 2 N, f n) -
      (1 / (Nat.totient q : ℝ)) * Real.log (Real.log (N : ℝ))| ≤
      (1 / (Nat.totient q : ℝ)) * (f 2 + |Real.log (Real.log (2 : ℝ))| + f 2) := by
    have hfac : (1 / (Nat.totient q : ℝ)) * (f 2 + ∑ n ∈ Finset.Icc 2 N, f n) -
        (1 / (Nat.totient q : ℝ)) * Real.log (Real.log (N : ℝ)) =
        (1 / (Nat.totient q : ℝ)) * (f 2 + ((∑ n ∈ Finset.Icc 2 N, f n) - Real.log (Real.log (N : ℝ)))) := by
      ring
    rw [hfac, abs_mul, abs_of_pos (one_div_pos.mpr hphi_pos)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      |f 2 + ((∑ n ∈ Finset.Icc 2 N, f n) - Real.log (Real.log (N : ℝ)))|
          ≤ |f 2| + |(∑ n ∈ Finset.Icc 2 N, f n) - Real.log (Real.log (N : ℝ))| := abs_add_le _ _
      _ ≤ f 2 + (|Real.log (Real.log (2 : ℝ))| + f 2) := by
        rw [abs_of_nonneg (f_nonneg (by omega))]
        linarith [sum_f_sub_log_log_abs_le N hN]
      _ = f 2 + |Real.log (Real.log (2 : ℝ))| + f 2 := by ring
  let P := Finset.sum (@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.mod p q = Nat.mod a q)
      inst (Finset.Icc 2 N)) (fun p : ℕ => (1 : ℝ) / (p : ℝ))
  let W := ∑ n ∈ Finset.Icc 2 N, w n * f n
  let Mterm := (1 / (Nat.totient q : ℝ)) * (f 2 + ∑ n ∈ Finset.Icc 2 N, f n)
  let Lterm := (1 / (Nat.totient q : ℝ)) * Real.log (Real.log (N : ℝ))
  have hdecomp : P - Lterm =
      (P - W) + (Mterm - Lterm) + E N * f N +
        ∑ n ∈ Finset.Icc 2 (N - 1), E n * (f n - f (n + 1)) := by
    dsimp [P, W, Mterm, Lterm]
    linarith [habel]
  change |P - Lterm| ≤ C
  rw [hdecomp]
  calc
    |(P - W) + (Mterm - Lterm) + E N * f N +
        ∑ n ∈ Finset.Icc 2 (N - 1), E n * (f n - f (n + 1))|
        ≤ |(P - W) + (Mterm - Lterm) + E N * f N| +
            |∑ n ∈ Finset.Icc 2 (N - 1), E n * (f n - f (n + 1))| := abs_add_le _ _
    _ ≤ (|(P - W) + (Mterm - Lterm)| + |E N * f N|) +
          |∑ n ∈ Finset.Icc 2 (N - 1), E n * (f n - f (n + 1))| := by
        linarith [abs_add_le ((P - W) + (Mterm - Lterm)) (E N * f N)]
    _ ≤ ((|P - W| + |Mterm - Lterm|) + |E N * f N|) +
          |∑ n ∈ Finset.Icc 2 (N - 1), E n * (f n - f (n + 1))| := by
        linarith [abs_add_le (P - W) (Mterm - Lterm)]
    _ ≤ C := by
        dsimp [C]
        linarith [hW_sub_P, hmain, hENfN, hEsum]

private lemma infinitely_many_primes_of_mertens (q a : ℕ) (hq : 1 ≤ q)
    (inst : DecidablePred (fun p : ℕ => Nat.Prime p ∧ Nat.mod p q = Nat.mod a q))
    (hbound : ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 3 ≤ N →
        |(Finset.sum (@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.mod p q = Nat.mod a q)
            inst (Finset.Icc 2 N)) (fun p : ℕ => (1 : ℝ) / (p : ℝ))) -
          ((1 : ℝ) / (Nat.totient q : ℝ)) * Real.log (Real.log (N : ℝ))| ≤ C) :
    ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ Nat.Prime p ∧ Nat.mod p q = Nat.mod a q := by
  rcases hbound with ⟨C, _, hC⟩
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  intro M
  by_contra hnone
  push Not at hnone
  let S0 : ℝ := Finset.sum (@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.mod p q = Nat.mod a q)
      inst (Finset.Icc 2 M)) (fun p : ℕ => (1 : ℝ) / (p : ℝ))
  let B : ℝ := (Nat.totient q : ℝ) * (S0 + C) + 1
  let N : ℕ := max 3 (Nat.ceil (Real.exp (Real.exp B)))
  have hN3 : 3 ≤ N := le_max_left _ _
  have hN_ge : Real.exp (Real.exp B) ≤ (N : ℝ) := by
    have h1 : (Nat.ceil (Real.exp (Real.exp B)) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_max_right 3 (Nat.ceil (Real.exp (Real.exp B)))
    exact (Nat.le_ceil _).trans h1
  have hlog1 : Real.exp B ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hN_ge
    rwa [Real.log_exp] at this
  have hlog2 : B ≤ Real.log (Real.log (N : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos _) hlog1
    rwa [Real.log_exp] at this
  have hsub : @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.mod p q = Nat.mod a q)
        inst (Finset.Icc 2 N) ⊆
      @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.mod p q = Nat.mod a q)
        inst (Finset.Icc 2 M) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
    by_contra hgt
    exact hnone p (by omega) hp.2.1 hp.2.2
  have hSN_le : Finset.sum (@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.mod p q = Nat.mod a q)
      inst (Finset.Icc 2 N)) (fun p : ℕ => (1 : ℝ) / (p : ℝ)) ≤ S0 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p _ _
    positivity
  have hlow := (abs_le.mp (hC N hN3)).1
  have hll : ((1 : ℝ) / (Nat.totient q : ℝ)) * B ≤
      ((1 : ℝ) / (Nat.totient q : ℝ)) * Real.log (Real.log (N : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog2 (by positivity)
  have hBsim : ((1 : ℝ) / (Nat.totient q : ℝ)) * B = S0 + C + 1 / (Nat.totient q : ℝ) := by
    dsimp [B]
    field_simp [hphi_pos.ne']
  have hinv_pos : (0 : ℝ) < 1 / (Nat.totient q : ℝ) := one_div_pos.mpr hphi_pos
  linarith

theorem main (inst : ∀ q a : ℕ, DecidablePred (fun p : ℕ => Nat.Prime p ∧ Nat.mod p q = Nat.mod a q)) :
    ∀ q a : ℕ, 1 ≤ q → Nat.Coprime a q →
      (∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ Nat.Prime p ∧ Nat.mod p q = Nat.mod a q) ∧
      (∃ C : ℝ, 0 < C ∧
        ∀ N : ℕ, 3 ≤ N →
          |(Finset.sum (@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.mod p q = Nat.mod a q)
              (inst q a) (Finset.Icc 2 N)) (fun p : ℕ => (1 : ℝ) / (p : ℝ))) -
            ((1 : ℝ) / (Nat.totient q : ℝ)) * Real.log (Real.log (N : ℝ))| ≤ C) := by
  intro q a hq hcop
  have hbound := prime_ap_bound_main q a hq hcop (inst q a)
  exact ⟨infinitely_many_primes_of_mertens q a hq (inst q a) hbound, hbound⟩

end

end Conjectures.Goldbach.Dirichlet1837Aux

theorem Conjectures.Goldbach.Dirichlet1837PrimesInApReciprocalDivergence : (letI := Classical.propDecidable;
∀ q a : ℕ, 1 ≤ q → Nat.Coprime a q →
  (∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ Nat.Prime p ∧ p % q = a % q) ∧
  (∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 3 ≤ N →
      |(Finset.sum ((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ p % q = a % q))
          (fun p : ℕ => (1 : ℝ) / (p : ℝ))) -
        ((1 : ℝ) / (Nat.totient q : ℝ)) * Real.log (Real.log (N : ℝ))| ≤ C)) := by
  exact Conjectures.Goldbach.Dirichlet1837Aux.main _
