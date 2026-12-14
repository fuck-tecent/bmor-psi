import Mathlib
import Conjectures.Goldbach.Tao2016LogAveragedTwoPointChowla.Entropy

/-!
# Logarithmic Probability Measure on `[1, N]`

Provides the quantitative logarithmic-average estimates needed for Tao (2016):
- Harmonic sum `logH N` and normalized weights `logW N n = n⁻¹ / logH N`,
- Shift invariance `log_shift_diff` with error `3 * r / logH N`,
- Modulus of continuity of Shannon entropy (`abs_negMulLog_sub_le`),
- Shift stability of `rvEnt` and `rvMutInfo` as `N → ∞`,
- CRT near-uniformity of `(n % p)_{p ∈ P}` as `N → ∞`,
- Prime dilation identity `log_prime_dilation`.
-/

namespace Tao2016Chowla

open scoped BigOperators
open Finset Real

noncomputable section

def logH (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹

def logW (N n : ℕ) : ℝ := (n : ℝ)⁻¹ / logH N

lemma logH_pos {N : ℕ} (hN : 1 ≤ N) : 0 < logH N := by
  unfold logH
  refine Finset.sum_pos (fun n hn => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  exact inv_pos.mpr (by exact_mod_cast (by omega : 0 < n))

lemma logH_ge_log_succ {N : ℕ} (hN : 1 ≤ N) : Real.log ((N + 1 : ℕ) : ℝ) ≤ logH N := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
    · have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      simpa [logH] using h2
    · have hih := ih hkpos
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hst : Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤
          ((k + 1 : ℕ) : ℝ)⁻¹ := by
        rw [← Real.log_div hk2_pos.ne' hk1_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk2_pos hk1_pos)
        have h2 : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp [hk1_pos.ne']; ring
        linarith
      have hlogH_step : logH (k + 1) = logH k + ((k + 1 : ℕ) : ℝ)⁻¹ := by
        unfold logH
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp)]
        ring
      linarith

lemma logH_ge_log {N : ℕ} (hN : 1 ≤ N) : Real.log (N : ℝ) ≤ logH N := by
  have h1 := logH_ge_log_succ hN
  have h2 : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast (by omega : N ≤ N + 1))
  linarith

lemma logH_le_log_add_one {N : ℕ} (hN : 1 ≤ N) : logH N ≤ Real.log (N : ℝ) + 1 := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
    · simp [logH]
    · have hih := ih hkpos
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
        have h2 : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp [hk1_pos.ne']; ring
        linarith
      have hlogH_step : logH (k + 1) = logH k + ((k + 1 : ℕ) : ℝ)⁻¹ := by
        unfold logH
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp)]
        ring
      linarith

lemma logW_nonneg (N n : ℕ) (hN : 1 ≤ N) : 0 ≤ logW N n :=
  div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (logH_pos hN).le

lemma sum_logW {N : ℕ} (hN : 1 ≤ N) : ∑ n ∈ Finset.Icc 1 N, logW N n = 1 := by
  unfold logW
  rw [← Finset.sum_div]
  exact div_self (logH_pos hN).ne'

/-- Exact telescoping identity `∑_{k ∈ Icc 1 N} 1 / (k * (k + 1)) = 1 - 1 / (N + 1)`. -/
private lemma sum_inv_mul_succ_eq (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ((k : ℝ) + 1))⁻¹ = 1 - ((N + 1 : ℕ) : ℝ)⁻¹ := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp), ih]
    have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [h1, h2]
    ring

private lemma sum_inv_mul_succ_le_one (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ((k : ℝ) + 1))⁻¹ ≤ 1 := by
  rw [sum_inv_mul_succ_eq N]
  linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (N + 1))]

/-- Shift invariance of logarithmic averages: for any bounded `f : ℕ → ℝ` (`|f n| ≤ 1`)
and shift `r : ℕ`, `|𝔼[f(X + r)] - 𝔼[f(X)]| ≤ 3 * r / logH N`. -/
lemma log_shift_diff {N r : ℕ} (hN : 1 ≤ N) (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) :
    |∑ n ∈ Finset.Icc 1 N, logW N n * f (n + r) -
      ∑ n ∈ Finset.Icc 1 N, logW N n * f n| ≤
      (3 * (r : ℝ)) / logH N := by
  have hHpos : 0 < logH N := logH_pos hN
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp
  -- Bound the unnormalized sum difference by `3 * r`
  suffices hraw :
      |∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * f (n + r) -
        ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * f n| ≤ 3 * (r : ℝ) by
    have heq :
        ∑ n ∈ Finset.Icc 1 N, logW N n * f (n + r) - ∑ n ∈ Finset.Icc 1 N, logW N n * f n =
          (∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * f (n + r) -
            ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * f n) / logH N := by
      unfold logW
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, sub_div]
    rw [heq, abs_div, abs_of_pos hHpos]
    exact div_le_div_of_nonneg_right hraw hHpos.le
  by_cases hNr : N ≤ r
  · have hb : ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
        |∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * g n| ≤ (r : ℝ) := by
      intro g hg
      calc
        |∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * g n|
          ≤ ∑ n ∈ Finset.Icc 1 N, |(n : ℝ)⁻¹ * g n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
            have hinv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
            nlinarith [hinv, hg n, abs_nonneg (g n)]
        _ = (N : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; simp
        _ ≤ (r : ℝ) := by exact_mod_cast hNr
    have h1 := hb (fun n => f (n + r)) (fun n => hf (n + r))
    have h2 := hb f hf
    have htri := abs_sub (∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * f (n + r))
      (∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * f n)
    linarith [Nat.cast_nonneg (α := ℝ) r]
  · have hrlt : r < N := Nat.lt_of_not_ge hNr
    have hsplit1 :
        ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * f (n + r) =
          (∑ k ∈ Finset.Icc 1 (N - r), (k : ℝ)⁻¹ * f (k + r)) +
          ∑ k ∈ Finset.Icc (N - r + 1) N, (k : ℝ)⁻¹ * f (k + r) := by
      have hu : Finset.Icc 1 N = Finset.Icc 1 (N - r) ∪ Finset.Icc (N - r + 1) N := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hd : Disjoint (Finset.Icc 1 (N - r)) (Finset.Icc (N - r + 1) N) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hu, Finset.sum_union hd]
    have hsplit2 :
        ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * f n =
          (∑ n ∈ Finset.Icc 1 r, (n : ℝ)⁻¹ * f n) +
          ∑ k ∈ Finset.Icc 1 (N - r), ((k + r : ℕ) : ℝ)⁻¹ * f (k + r) := by
      have hu : Finset.Icc 1 N = Finset.Icc 1 r ∪ Finset.Icc (r + 1) N := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hd : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) N) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hu, Finset.sum_union hd]
      congr 1
      symm
      refine Finset.sum_nbij (fun k => k + r) ?_ ?_ ?_ ?_
      · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k1 _ k2 _ heq; dsimp only at heq; omega
      · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
        exact ⟨m - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro k _; rfl
    rw [hsplit1, hsplit2]
    have hrew :
        ((∑ k ∈ Finset.Icc 1 (N - r), (k : ℝ)⁻¹ * f (k + r)) +
          ∑ k ∈ Finset.Icc (N - r + 1) N, (k : ℝ)⁻¹ * f (k + r)) -
        ((∑ n ∈ Finset.Icc 1 r, (n : ℝ)⁻¹ * f n) +
          ∑ k ∈ Finset.Icc 1 (N - r), ((k + r : ℕ) : ℝ)⁻¹ * f (k + r)) =
        (∑ k ∈ Finset.Icc 1 (N - r), ((k : ℝ)⁻¹ - ((k + r : ℕ) : ℝ)⁻¹) * f (k + r)) +
        (∑ k ∈ Finset.Icc (N - r + 1) N, (k : ℝ)⁻¹ * f (k + r)) -
        (∑ n ∈ Finset.Icc 1 r, (n : ℝ)⁻¹ * f n) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
    rw [hrew]
    have hmid :
        |∑ k ∈ Finset.Icc 1 (N - r), ((k : ℝ)⁻¹ - ((k + r : ℕ) : ℝ)⁻¹) * f (k + r)| ≤ (r : ℝ) := by
      calc
        |∑ k ∈ Finset.Icc 1 (N - r), ((k : ℝ)⁻¹ - ((k + r : ℕ) : ℝ)⁻¹) * f (k + r)|
          ≤ ∑ k ∈ Finset.Icc 1 (N - r), |((k : ℝ)⁻¹ - ((k + r : ℕ) : ℝ)⁻¹) * f (k + r)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 (N - r), (r : ℝ) * ((k : ℝ) * ((k : ℝ) + 1))⁻¹ := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            have hkr_pos : (0 : ℝ) < ((k + r : ℕ) : ℝ) := by positivity
            have hsub_eq : (k : ℝ)⁻¹ - ((k + r : ℕ) : ℝ)⁻¹ =
                (r : ℝ) / ((k : ℝ) * ((k + r : ℕ) : ℝ)) := by
              push_cast; field_simp [hk_pos.ne', hkr_pos.ne']; ring
            have hsub_nn : 0 ≤ (k : ℝ)⁻¹ - ((k + r : ℕ) : ℝ)⁻¹ := by
              rw [hsub_eq]; positivity
            rw [abs_mul, abs_of_nonneg hsub_nn]
            have hle1 : ((k : ℝ)⁻¹ - ((k + r : ℕ) : ℝ)⁻¹) * |f (k + r)| ≤
                (k : ℝ)⁻¹ - ((k + r : ℕ) : ℝ)⁻¹ := by
              nlinarith [hsub_nn, hf (k + r), abs_nonneg (f (k + r))]
            refine hle1.trans ?_
            rw [hsub_eq, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r)
            have hge : (k : ℝ) + 1 ≤ ((k + r : ℕ) : ℝ) := by
              push_cast; linarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hrpos]
            exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hge hk_pos.le)
        _ = (r : ℝ) * ∑ k ∈ Finset.Icc 1 (N - r), ((k : ℝ) * ((k : ℝ) + 1))⁻¹ := by
            rw [Finset.mul_sum]
        _ ≤ (r : ℝ) * 1 := mul_le_mul_of_nonneg_left (sum_inv_mul_succ_le_one (N - r)) (Nat.cast_nonneg r)
        _ = (r : ℝ) := mul_one _
    have hend1 : |∑ k ∈ Finset.Icc (N - r + 1) N, (k : ℝ)⁻¹ * f (k + r)| ≤ (r : ℝ) := by
      calc
        |∑ k ∈ Finset.Icc (N - r + 1) N, (k : ℝ)⁻¹ * f (k + r)|
          ≤ ∑ k ∈ Finset.Icc (N - r + 1) N, |(k : ℝ)⁻¹ * f (k + r)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Icc (N - r + 1) N, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
              exact_mod_cast (show 1 ≤ k by have := (Finset.mem_Icc.mp hk).1; omega)
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
            nlinarith [inv_le_one_of_one_le₀ hk1, hf (k + r), abs_nonneg (f (k + r))]
        _ = ((Finset.Icc (N - r + 1) N).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = (r : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : N + 1 - (N - r + 1) = r)
    have hend2 : |∑ n ∈ Finset.Icc 1 r, (n : ℝ)⁻¹ * f n| ≤ (r : ℝ) := by
      calc
        |∑ n ∈ Finset.Icc 1 r, (n : ℝ)⁻¹ * f n|
          ≤ ∑ n ∈ Finset.Icc 1 r, |(n : ℝ)⁻¹ * f n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 r, (1 : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
            nlinarith [inv_le_one_of_one_le₀ hn1, hf n, abs_nonneg (f n)]
        _ = (r : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; simp
    have htri1 := abs_sub
      ((∑ k ∈ Finset.Icc 1 (N - r), ((k : ℝ)⁻¹ - ((k + r : ℕ) : ℝ)⁻¹) * f (k + r)) +
        ∑ k ∈ Finset.Icc (N - r + 1) N, (k : ℝ)⁻¹ * f (k + r))
      (∑ n ∈ Finset.Icc 1 r, (n : ℝ)⁻¹ * f n)
    have htri2 := abs_add_le
      (∑ k ∈ Finset.Icc 1 (N - r), ((k : ℝ)⁻¹ - ((k + r : ℕ) : ℝ)⁻¹) * f (k + r))
      (∑ k ∈ Finset.Icc (N - r + 1) N, (k : ℝ)⁻¹ * f (k + r))
    linarith

/-! ### Modulus of continuity of Shannon entropy -/

/-- Elementary 6-line modulus of continuity: for `x, y ∈ [0, 1]`,
`|(-x log x) - (-y log y)| ≤ 2 * sqrt |x - y|`. -/
lemma abs_negMulLog_sub_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |(-x * Real.log x) - (-y * Real.log y)| ≤ 2 * Real.sqrt |x - y| := by
  suffices hord : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      |(-b * Real.log b) - (-a * Real.log a)| ≤ 2 * Real.sqrt (b - a) by
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm (-x * Real.log x), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hord x y hx0 hxy hy1
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hord y x hy0 hyx hx1
  intro a b ha hab hb1
  set d := b - a with hd_def
  rcases eq_or_lt_of_le (sub_nonneg.mpr hab) with hd0 | hdpos
  · have heq : b = a := by linarith
    subst heq; simp
  have hd1 : d ≤ 1 := by linarith
  have hlogd : -d * Real.log d ≤ 2 * Real.sqrt d := by
    have hinv_pos : 0 < (Real.sqrt d)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hdpos)
    have h1 := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv, Real.log_sqrt hdpos.le] at h1
    have h2 : -Real.log d ≤ 2 / Real.sqrt d := by
      rw [div_eq_mul_inv]; linarith
    have hmul := mul_le_mul_of_nonneg_left h2 hdpos.le
    have hsimp : d * (2 / Real.sqrt d) = 2 * Real.sqrt d := by
      have hspos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
      have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hdpos.le
      field_simp [hspos.ne']; nlinarith only [hsq]
    linarith
  have hd_le_sqrt : d ≤ 2 * Real.sqrt d := by
    have h1 : d ≤ Real.sqrt d := by
      rw [Real.le_sqrt hdpos.le hdpos.le]; nlinarith only [hdpos, hd1]
    linarith [Real.sqrt_nonneg d]
  have hup : (-b * Real.log b) - (-a * Real.log a) ≤ 2 * Real.sqrt d := by
    rcases eq_or_lt_of_le ha with rfl | hapos
    · simp only [neg_zero, zero_mul, sub_zero]
      have : b = d := by dsimp [d]; ring
      rw [this]; exact hlogd
    · have hbpos : 0 < b := lt_of_lt_of_le hapos hab
      have hba : Real.log a ≤ Real.log b := Real.log_le_log hapos hab
      have hbd : Real.log d ≤ Real.log b := Real.log_le_log hdpos (by linarith)
      have hsub : -b * Real.log b ≤ -a * Real.log a + -d * Real.log d := by
        have hb_eq : b = a + d := by dsimp [d]; ring
        have h1 := mul_le_mul_of_nonneg_left hba hapos.le
        have h2 := mul_le_mul_of_nonneg_left hbd hdpos.le
        have h3 : -b * Real.log b = -a * Real.log b + -d * Real.log b := by
          rw [hb_eq]; ring
        linarith
      linarith
  have hlo : (-a * Real.log a) - (-b * Real.log b) ≤ 2 * Real.sqrt d := by
    rcases eq_or_lt_of_le ha with rfl | hapos
    · simp only [neg_zero, zero_mul, zero_sub]
      have hlogb : Real.log b ≤ 0 := Real.log_nonpos (by linarith) hb1
      have : b * Real.log b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hlogb
      linarith [Real.sqrt_nonneg d]
    · have hbpos : 0 < b := lt_of_lt_of_le hapos hab
      have hlogb : Real.log b ≤ 0 := Real.log_nonpos hbpos.le hb1
      have h1 := Real.log_le_sub_one_of_pos (div_pos hbpos hapos)
      rw [Real.log_div hbpos.ne' hapos.ne'] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 hapos.le
      have hcancel : a * (b / a - 1) = d := by dsimp [d]; field_simp [hapos.ne']
      rw [hcancel] at hmul
      have h2 : d * Real.log b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hdpos.le hlogb
      have hb_eq : b = a + d := by dsimp [d]; ring
      have h3 : (-a * Real.log a) - (-b * Real.log b) =
          a * (Real.log b - Real.log a) + d * Real.log b := by
        rw [hb_eq]; ring
      linarith
  exact abs_le.mpr ⟨by linarith, hup⟩

lemma abs_shannonEnt_sub_le {α : Type*} [Fintype α] (p q : α → ℝ) {η : ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1)
    (hdiff : ∀ a, |p a - q a| ≤ η) :
    |shannonEnt Finset.univ p - shannonEnt Finset.univ q| ≤
      2 * (Fintype.card α : ℝ) * Real.sqrt η := by
  have hrew : shannonEnt Finset.univ p - shannonEnt Finset.univ q =
      ∑ a : α, ((-p a * Real.log (p a)) - (-q a * Real.log (q a))) := by
    unfold shannonEnt
    simp only [neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hrew]
  calc
    |∑ a : α, ((-p a * Real.log (p a)) - (-q a * Real.log (q a)))|
      ≤ ∑ a : α, |(-p a * Real.log (p a)) - (-q a * Real.log (q a))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : α, (2 * Real.sqrt η) := by
        refine Finset.sum_le_sum fun a _ => ?_
        calc
          |(-p a * Real.log (p a)) - (-q a * Real.log (q a))|
            ≤ 2 * Real.sqrt |p a - q a| := abs_negMulLog_sub_le (hp0 a) (hp1 a) (hq0 a) (hq1 a)
          _ ≤ 2 * Real.sqrt η := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hdiff a)) (by norm_num)
    _ = 2 * (Fintype.card α : ℝ) * Real.sqrt η := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma rvEnt_shift_diff {α : Type*} [Fintype α] [DecidableEq α] {N r : ℕ} (hN : 1 ≤ N)
    (Y : ℕ → α) :
    |rvEnt (Finset.Icc 1 N) (logW N) (fun n => Y (n + r)) -
      rvEnt (Finset.Icc 1 N) (logW N) Y| ≤
      2 * (Fintype.card α : ℝ) * Real.sqrt (3 * (r : ℝ) / logH N) := by
  have hw := fun n (_ : n ∈ Finset.Icc 1 N) => logW_nonneg N n hN
  have hs := sum_logW hN
  refine abs_shannonEnt_sub_le _ _
    (fun a => push_nonneg _ _ hw _ a) (fun a => push_le_one _ _ hw hs _ a)
    (fun a => push_nonneg _ _ hw _ a) (fun a => push_le_one _ _ hw hs _ a) ?_
  intro a
  have h1 : push (Finset.Icc 1 N) (logW N) (fun n => Y (n + r)) a =
      ∑ n ∈ Finset.Icc 1 N, logW N n * (if Y (n + r) = a then (1 : ℝ) else 0) := by
    unfold push; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
  have h2 : push (Finset.Icc 1 N) (logW N) Y a =
      ∑ n ∈ Finset.Icc 1 N, logW N n * (if Y n = a then (1 : ℝ) else 0) := by
    unfold push; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
  rw [h1, h2]
  exact log_shift_diff hN (fun n => if Y n = a then (1 : ℝ) else 0)
    (fun n => by split_ifs <;> norm_num)

/-! ### Residue-class uniformity and CRT entropy deficit -/

/-- Near-uniformity of `n % M` under the logarithmic measure on `[1, N]`. -/
lemma push_mod_near_unif {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (r : Fin M) :
    |push (Finset.Icc 1 N) (logW N) (fun n => ⟨n % M, Nat.mod_lt n (by omega)⟩) r -
      (M : ℝ)⁻¹| ≤ (Real.log (M : ℝ) + 2) / logH N := by
  have hHpos : 0 < logH N := logH_pos hN
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  let r0 : ℕ := if r.1 = 0 then M else r.1
  have hr0_lo : 1 ≤ r0 := by dsimp [r0]; split_ifs <;> omega
  have hr0_hi : r0 ≤ M := by dsimp [r0]; split_ifs <;> omega
  have hfilt_eq :
      (Finset.Icc 1 N).filter (fun n => (⟨n % M, Nat.mod_lt n (by omega)⟩ : Fin M) = r) =
        (Finset.Icc 1 N).filter (fun n => n % M = r.1) := by
    ext n; simp [Fin.ext_iff]
  have hpush_eq :
      push (Finset.Icc 1 N) (logW N) (fun n => ⟨n % M, Nat.mod_lt n (by omega)⟩) r =
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % M = r.1), (n : ℝ)⁻¹) / logH N := by
    unfold push logW
    rw [hfilt_eq, ← Finset.sum_div]
  rw [hpush_eq]
  suffices hraw :
      |(∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % M = r.1), (n : ℝ)⁻¹) -
        (M : ℝ)⁻¹ * logH N| ≤ Real.log (M : ℝ) + 2 by
    have heq :
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % M = r.1), (n : ℝ)⁻¹) / logH N - (M : ℝ)⁻¹ =
          ((∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % M = r.1), (n : ℝ)⁻¹) -
            (M : ℝ)⁻¹ * logH N) / logH N := by
      field_simp [hHpos.ne']
    rw [heq, abs_div, abs_of_pos hHpos]
    exact div_le_div_of_nonneg_right hraw hHpos.le
  -- Parameterize `n ∈ Icc 1 N` with `n % M = r.1` as `n = r0 + j * M`
  by_cases hNr0 : N < r0
  · have hemp : (Finset.Icc 1 N).filter (fun n => n % M = r.1) = ∅ := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      intro hI hmod
      have hge : r0 ≤ n := by
        dsimp [r0]; split_ifs with h0
        · have hdvd : M ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
          exact Nat.le_of_dvd (by omega) hdvd
        · have := Nat.mod_le n M; omega
      omega
    rw [hemp, Finset.sum_empty, zero_sub, abs_neg, abs_of_pos (mul_pos (inv_pos.mpr hMpos) hHpos)]
    have hlogN : logH N ≤ Real.log (M : ℝ) + 1 :=
      (logH_le_log_add_one hN).trans (by
        have hNM : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show N ≤ M by omega)
        linarith [Real.log_le_log (by exact_mod_cast hN) hNM])
    have hinv1 : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hMge1
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hMge1
    nlinarith only [hlogN, hinv1, hlogM_nn, hHpos]
  · have hr0N : r0 ≤ N := Nat.le_of_not_lt hNr0
    let K : ℕ := (N - r0) / M
    have hbij :
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % M = r.1), (n : ℝ)⁻¹ =
          ∑ j ∈ Finset.range (K + 1), ((r0 + j * M : ℕ) : ℝ)⁻¹ := by
      symm
      refine Finset.sum_nbij (fun j => r0 + j * M) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' : j ≤ K := by have := Finset.mem_range.mp hj; omega
        have hjM : j * M ≤ N - r0 :=
          (Nat.mul_le_mul_right M hj').trans (Nat.div_mul_le_self (N - r0) M)
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [Nat.add_mul_mod_self_right]
        dsimp [r0]; split_ifs with h0
        · rw [Nat.mod_self, h0]
        · exact Nat.mod_eq_of_lt r.2
      · intro j1 _ j2 _ heq
        dsimp only at heq
        have : j1 * M = j2 * M := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < M) this
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hI, hmod⟩
        rcases Finset.mem_Icc.mp hI with ⟨hn1, hnN⟩
        have hge : r0 ≤ n := by
          dsimp [r0]; split_ifs with h0
          · exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
          · have := Nat.mod_le n M; omega
        have hdvd : M ∣ (n - r0) := by
          have h1 : r0 % M = r.1 := by
            dsimp [r0]; split_ifs with h0
            · rw [Nat.mod_self, h0]
            · exact Nat.mod_eq_of_lt r.2
          have h2 : n = M * (n / M) + n % M := (Nat.div_add_mod n M).symm
          have h3 : r0 = M * (r0 / M) + r0 % M := (Nat.div_add_mod r0 M).symm
          refine ⟨n / M - r0 / M, ?_⟩
          have hdiv : r0 / M ≤ n / M := Nat.div_le_div_right hge
          rw [Nat.mul_sub_left_distrib]
          omega
        rcases hdvd with ⟨j, hj⟩
        have hj' : j * M = n - r0 := by linarith [hj, Nat.mul_comm M j]
        refine ⟨j, Finset.mem_range.mpr ?_, by dsimp only; omega⟩
        have hjK : j ≤ K := by
          dsimp [K]
          rw [Nat.le_div_iff_mul_le (by omega : 0 < M)]
          omega
        omega
      · intro j _; rfl
    rw [hbij]
    -- Upper bound: j=0 gives ≤ 1, j=1..K gives ≤ (1/M) * logH K ≤ (1/M) * logH N
    have hup :
        ∑ j ∈ Finset.range (K + 1), ((r0 + j * M : ℕ) : ℝ)⁻¹ ≤
          (M : ℝ)⁻¹ * logH N + (Real.log (M : ℝ) + 2) := by
      rw [Finset.sum_range_succ']
      have h0_le : ((r0 + 0 * M : ℕ) : ℝ)⁻¹ ≤ 1 := by
        simp only [zero_mul, add_zero]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast hr0_lo)
      have hrest : ∑ j ∈ Finset.range K, ((r0 + (j + 1) * M : ℕ) : ℝ)⁻¹ ≤
          (M : ℝ)⁻¹ * logH N := by
        have hKN : K ≤ N := (Nat.div_le_self (N - r0) M).trans (Nat.sub_le N r0)
        calc
          ∑ j ∈ Finset.range K, ((r0 + (j + 1) * M : ℕ) : ℝ)⁻¹
            ≤ ∑ j ∈ Finset.range K, ((M : ℝ)⁻¹ * ((j + 1 : ℕ) : ℝ)⁻¹) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [← mul_inv]
              refine inv_anti₀ (by positivity) ?_
              have : (j + 1) * M ≤ r0 + (j + 1) * M := Nat.le_add_left _ _
              have : ((M : ℝ) * ((j + 1 : ℕ) : ℝ)) ≤ ((r0 + (j + 1) * M : ℕ) : ℝ) := by
                push_cast; linarith [show (0 : ℝ) ≤ (r0 : ℝ) by positivity]
              exact this
          _ = (M : ℝ)⁻¹ * ∑ j ∈ Finset.range K, ((j + 1 : ℕ) : ℝ)⁻¹ := by rw [Finset.mul_sum]
          _ = (M : ℝ)⁻¹ * logH K := by
              congr 1; unfold logH
              refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_
              · intro j hj; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
              · intro j1 _ j2 _ heq; dsimp only at heq; omega
              · intro n hn; rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
                exact ⟨n - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
              · intro j _; rfl
          _ ≤ (M : ℝ)⁻¹ * logH N := by
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hMpos.le)
              unfold logH
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (fun n hn => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
                  (Finset.mem_Icc.mp hn).2.trans hKN⟩)
                (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n))
      linarith [Real.log_nonneg hMge1]
    -- Lower bound: r0 + j*M ≤ (j + 1)*M, so sum ≥ (1/M) * logH (K + 1) ≥ (1/M) * log((K+2)) ≥ (1/M)*(log N - log M)
    have hlo :
        (M : ℝ)⁻¹ * logH N - (Real.log (M : ℝ) + 2) ≤
          ∑ j ∈ Finset.range (K + 1), ((r0 + j * M : ℕ) : ℝ)⁻¹ := by
      have hterm : ∑ j ∈ Finset.range (K + 1), ((r0 + j * M : ℕ) : ℝ)⁻¹ ≥
          (M : ℝ)⁻¹ * logH (K + 1) := by
        calc
          ∑ j ∈ Finset.range (K + 1), ((r0 + j * M : ℕ) : ℝ)⁻¹
            ≥ ∑ j ∈ Finset.range (K + 1), ((M : ℝ)⁻¹ * ((j + 1 : ℕ) : ℝ)⁻¹) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [← mul_inv]
              refine inv_anti₀ (by positivity) ?_
              have hle : r0 + j * M ≤ M * (j + 1) := by nlinarith only [hr0_hi]
              exact_mod_cast hle
          _ = (M : ℝ)⁻¹ * ∑ j ∈ Finset.range (K + 1), ((j + 1 : ℕ) : ℝ)⁻¹ := by
              rw [Finset.mul_sum]
          _ = (M : ℝ)⁻¹ * logH (K + 1) := by
              congr 1; unfold logH
              refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_
              · intro j hj; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
              · intro j1 _ j2 _ heq; dsimp only at heq; omega
              · intro n hn; rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
                exact ⟨n - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
              · intro j _; rfl
      have hN_le_KM : (N : ℝ) ≤ (M : ℝ) * ((K + 2 : ℕ) : ℝ) := by
        have h1 : N - r0 < (K + 1) * M := by
          dsimp [K]
          have := Nat.lt_div_mul_add (a := N - r0) (by omega : 0 < M)
          nlinarith
        have hsubN : N = (N - r0) + r0 := (Nat.sub_add_cancel hr0N).symm
        have h2 : N ≤ M * (K + 2) := by nlinarith only [h1, hr0_hi, hsubN]
        exact_mod_cast h2
      have hlog_cmp : Real.log (N : ℝ) - Real.log (M : ℝ) ≤ logH (K + 1) := by
        have h1 := logH_ge_log_succ (Nat.succ_pos K)
        have h2 : Real.log (N : ℝ) ≤ Real.log (M : ℝ) + Real.log ((K + 2 : ℕ) : ℝ) := by
          rw [← Real.log_mul hMpos.ne' (by positivity)]
          exact Real.log_le_log (by exact_mod_cast hN) hN_le_KM
        linarith
      have hlogH_up := logH_le_log_add_one hN
      have hinv1 : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hMge1
      have hinv_nn : 0 ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr hMpos.le
      have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hMge1
      have hdiff : (M : ℝ)⁻¹ * (logH N - logH (K + 1)) ≤ Real.log (M : ℝ) + 2 := by
        have h1 : logH N - logH (K + 1) ≤ Real.log (M : ℝ) + 1 := by linarith
        have h2 : (M : ℝ)⁻¹ * (logH N - logH (K + 1)) ≤ (M : ℝ)⁻¹ * (Real.log (M : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left h1 hinv_nn
        have h3 : (M : ℝ)⁻¹ * (Real.log (M : ℝ) + 1) ≤ 1 * (Real.log (M : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hinv1 (by linarith)
        linarith
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Entropy deficit of `n % M` under the logarithmic measure on `[1, N]`. -/
lemma log_mod_ent_deficit {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    Real.log (M : ℝ) -
      rvEnt (Finset.Icc 1 N) (logW N) (fun n => (⟨n % M, Nat.mod_lt n (by omega)⟩ : Fin M)) ≤
      2 * (M : ℝ) * Real.sqrt ((Real.log (M : ℝ) + 2) / logH N) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hw := fun n (_ : n ∈ Finset.Icc 1 N) => logW_nonneg N n hN
  have hs := sum_logW hN
  let u : Fin M → ℝ := fun _ => (M : ℝ)⁻¹
  have hu_ent : shannonEnt Finset.univ u = Real.log (M : ℝ) := by
    unfold shannonEnt u
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.log_inv]
    field_simp [hMpos.ne']
  have hdiff := abs_shannonEnt_sub_le u
    (push (Finset.Icc 1 N) (logW N) (fun n => (⟨n % M, Nat.mod_lt n (by omega)⟩ : Fin M)))
    (fun _ => inv_nonneg.mpr hMpos.le)
    (fun _ => inv_le_one_of_one_le₀ (by exact_mod_cast hM))
    (fun r => push_nonneg _ _ hw _ r)
    (fun r => push_le_one _ _ hw hs _ r)
    (fun r => by
      rw [abs_sub_comm]
      exact push_mod_near_unif hM hN r)
  rw [hu_ent, Fintype.card_fin] at hdiff
  exact (le_abs_self _).trans hdiff

/-- CRT bijection between `Fin (∏ p ∈ P, p)` and `∀ p : ↥P, Fin p.1` for a finset of primes `P`. -/
lemma rvEnt_primes_mod_eq_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (Ω : Finset ℕ) (w : ℕ → ℝ) :
    let M := ∏ p ∈ P, p
    have hM : 0 < M := Finset.prod_pos fun p hp => (hP p hp).pos
    rvEnt Ω w (fun n (p : ↥P) => (⟨n % p.1, Nat.mod_lt n (hP p.1 p.2).pos⟩ : Fin p.1)) =
      rvEnt Ω w (fun n => (⟨n % M, Nat.mod_lt n hM⟩ : Fin M)) := by
  intro M hM
  let f : Fin M → (∀ p : ↥P, Fin p.1) := fun x p =>
    ⟨x.1 % p.1, Nat.mod_lt x.1 (hP p.1 p.2).pos⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hdiv : ∀ p ∈ P, p ∣ Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) := by
      intro p hp
      have hp_eq : x.1 % p = y.1 % p := congrArg Fin.val (congrFun hxy ⟨p, hp⟩)
      have hmod : (x.1 : ℤ) ≡ (y.1 : ℤ) [ZMOD (p : ℤ)] := by
        rw [Int.ModEq]; exact_mod_cast hp_eq
      exact Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp hmod.symm)
    have hMdiv : M ∣ Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) :=
      Finset.prod_primes_dvd (Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ))) (fun p hp => (hP p hp).prime) hdiv
    have hlt : Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) < M := by
      have hx := x.2; have hy := y.2; omega
    have h0 : Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) = 0 := Nat.eq_zero_of_dvd_of_lt hMdiv hlt
    exact Fin.ext (by omega)
  have hcard : Fintype.card (Fin M) = Fintype.card (∀ p : ↥P, Fin p.1) := by
    simp only [Fintype.card_fin, Fintype.card_pi]
    exact (Finset.prod_attach P (fun p => p)).symm
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩
  let e : Fin M ≃ (∀ p : ↥P, Fin p.1) := Equiv.ofBijective f hbij
  have hcomp :
      (fun n (p : ↥P) => (⟨n % p.1, Nat.mod_lt n (hP p.1 p.2).pos⟩ : Fin p.1)) =
      (fun n => e ⟨n % M, Nat.mod_lt n hM⟩) := by
    funext n p
    apply Fin.ext
    change n % p.1 = (n % M) % p.1
    exact (Nat.mod_mod_of_dvd n (Finset.dvd_prod_of_mem id p.2)).symm
  rw [hcomp]
  exact rvEnt_eq_of_equiv Ω w _ e

/-- Prime dilation identity for logarithmic averages on `[1, N]`. -/
lemma log_prime_dilation {p N : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N) (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) :
    |∑ n ∈ Finset.Icc 1 N, logW N n * f n -
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n), logW N n * (p : ℝ) * f (n / p)| ≤
      (Real.log (p : ℝ) + 2) / logH N := by
  have hHpos : 0 < logH N := logH_pos hN
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hbij :
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n), logW N n * (p : ℝ) * f (n / p) =
        ∑ k ∈ Finset.Icc 1 (N / p), logW N k * f k := by
    symm
    refine Finset.sum_nbij (fun k => p * k) ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, ⟨k, rfl⟩⟩
      exact (Nat.mul_le_mul_left p h2).trans (Nat.mul_div_le N p)
    · intro k1 _ k2 _ heq; dsimp only at heq
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) heq
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hI, ⟨k, rfl⟩⟩
      rcases Finset.mem_Icc.mp hI with ⟨h1, h2⟩
      refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0
        have : k = 0 := by omega
        subst this; simp at h1
      · exact (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by linarith)
    · intro k _
      rw [Nat.mul_div_cancel_left k (by omega : 0 < p)]
      unfold logW
      push_cast
      field_simp [hp_pos.ne', hHpos.ne']
  rw [hbij]
  have hdiv_le : N / p ≤ N := Nat.div_le_self N p
  have hIcc_union : Finset.Icc 1 N = Finset.Icc 1 (N / p) ∪ Finset.Ioc (N / p) N := by
    generalize hm : N / p = m at hdiv_le ⊢
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    omega
  have hIcc_disj : Disjoint (Finset.Icc 1 (N / p)) (Finset.Ioc (N / p) N) := by
    set m := N / p
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hdiff_eq :
      ∑ n ∈ Finset.Icc 1 N, logW N n * f n - ∑ k ∈ Finset.Icc 1 (N / p), logW N k * f k =
        ∑ n ∈ Finset.Ioc (N / p) N, logW N n * f n := by
    rw [hIcc_union, Finset.sum_union hIcc_disj, add_sub_cancel_left]
  rw [hdiff_eq]
  calc
    |∑ n ∈ Finset.Ioc (N / p) N, logW N n * f n|
      ≤ ∑ n ∈ Finset.Ioc (N / p) N, |logW N n * f n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Ioc (N / p) N, logW N n := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hwnn : 0 ≤ logW N n := logW_nonneg N n hN
        rw [abs_mul, abs_of_nonneg hwnn]
        nlinarith [hwnn, hf n, abs_nonneg (f n)]
    _ = (logH N - logH (N / p)) / logH N := by
        unfold logW logH
        rw [← Finset.sum_div]
        congr 1
        rw [hIcc_union, Finset.sum_union hIcc_disj, add_sub_cancel_left]
    _ ≤ (Real.log (p : ℝ) + 2) / logH N := by
        refine div_le_div_of_nonneg_right ?_ hHpos.le
        have hup := logH_le_log_add_one hN
        rcases Nat.eq_zero_or_pos (N / p) with h0 | hpos
        · have hNlt : N < p := (Nat.div_eq_zero_iff.mp h0).resolve_left (by omega)
          have hlog : Real.log (N : ℝ) ≤ Real.log (p : ℝ) :=
            Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hNlt.le)
          have hlogH0 : logH (N / p) = 0 := by
            rw [h0]; simp [logH]
          rw [hlogH0, sub_zero]
          linarith
        · have hlo := logH_ge_log_succ hpos
          have hNle : (N : ℝ) ≤ (p : ℝ) * ((N / p + 1 : ℕ) : ℝ) := by
            have := Nat.lt_div_mul_add (a := N) (by omega : 0 < p)
            have h1 : N ≤ p * (N / p + 1) := by nlinarith
            exact_mod_cast h1
          have hlog : Real.log (N : ℝ) ≤ Real.log (p : ℝ) + Real.log ((N / p + 1 : ℕ) : ℝ) := by
            rw [← Real.log_mul hp_pos.ne' (by positivity)]
            exact Real.log_le_log (by exact_mod_cast hN) hNle
          linarith

end

end Tao2016Chowla
