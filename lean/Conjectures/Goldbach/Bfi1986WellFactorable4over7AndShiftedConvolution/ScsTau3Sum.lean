import Mathlib

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Elementary divisor / `τ₃` summatory asymptotics and multiplicative shift convolution (`ScsTau3Sum`).

Provides:
1. Exact `tsum` definitions of Euler–Maclaurin constants `scsGamma0` (`γ₀`) and `scsGamma1` (`γ₁`),
   with explicit `O(1/N)` and `O((1 + log N)/N)` error bounds for `∑_{n=1}^N 1/n` and
   `∑_{n=1}^N (log n)/n`.
2. `sum_tau2_asymp`: `|∑_{n=1}^N d(n) - N * (log N + 2 γ₀ - 1)| ≤ C * √N`.
3. `sum_tau3_asymp`: `|∑_{n=1}^N τ₃(n) - N * ((1/2) (log N)^2 + (3 γ₀ - 1) log N + (3 γ₀^2 - 3 γ₀ - 3 γ₁ + 1))| ≤ C * N^(2/3) * (1 + log N)`.
4. `tau3_mul_eq_conv`: exact finite multiplicative convolution `τ₃(k * m) = ∑_{j ∣ k^2} scsShiftG k j * τ₃(m / j)`
   (where `scsShiftG k` is supported on `j ∣ rad(k)^2` and multiplicative in `(k, j)`).
-/

noncomputable section

namespace Bfi47Scs

open Finset Filter BigOperators
open scoped Topology

/-- The triple divisor function `τ₃(n) = ∑_{d ∣ n} d(n / d)` matching the frozen Part 2 statement. -/
def scsTau3 (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (((n / d).divisors.card : ℕ) : ℝ)

/-- Standard divisor count `d(n)` as a real number. -/
def scsTau2 (n : ℕ) : ℝ := ((n.divisors.card : ℕ) : ℝ)

/-! ### 1. Euler–Maclaurin constants `γ₀` and `γ₁` via telescoping `tsum` -/

/-- `n`-th term of the telescoping series defining `γ₀ = ∑_{n=0}^∞ (1/(n+1) - (log(n+2) - log(n+1)))`. -/
def scsGamma0Term (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1) - (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1))

/-- `n`-th term of the telescoping series defining `γ₁ = ∑_{n=0}^∞ (log(n+1)/(n+1) - ((log(n+2))^2 - (log(n+1))^2)/2)`. -/
def scsGamma1Term (n : ℕ) : ℝ :=
  Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) -
    ((Real.log ((n : ℝ) + 2)) ^ 2 - (Real.log ((n : ℝ) + 1)) ^ 2) / 2

/-- Euler–Mascheroni constant `γ₀`. -/
def scsGamma0 : ℝ := ∑' n : ℕ, scsGamma0Term n

/-- First Stieltjes-type harmonic-log constant `γ₁ = lim (∑_{n ≤ N} (log n)/n - (log N)^2 / 2)`. -/
def scsGamma1 : ℝ := ∑' n : ℕ, scsGamma1Term n

theorem scsGamma0Term_bounds (n : ℕ) :
    0 ≤ scsGamma0Term n ∧ scsGamma0Term n ≤ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlog_eq : Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) = Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) :=
    (Real.log_div h2.ne' h1.ne').symm
  have hup : Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
    have h := Real.log_le_sub_one_of_pos (div_pos h2 h1)
    refine h.trans_eq ?_; field_simp [h1.ne']; ring
  have hlo : 1 / ((n : ℝ) + 2) ≤ Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
    refine le_trans (le_of_eq ?_) h
    field_simp [h1.ne', h2.ne']; ring
  unfold scsGamma0Term
  rw [hlog_eq]
  constructor
  · linarith only [hup]
  · have hsub : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      field_simp [h1.ne', h2.ne']; ring
    linarith only [hlo, hsub]

theorem summable_scsGamma0Term : Summable scsGamma0Term := by
  have ht : Summable (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
      have := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
        (Nat.succ_injective)
      refine this.congr fun n => ?_
      simp only [Function.comp_apply, Nat.cast_succ, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    refine h1.of_nonneg_of_le (fun n => by positivity) fun n => ?_
    rw [Real.rpow_neg (by positivity), Real.rpow_two, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  exact ht.of_nonneg_of_le (fun n => (scsGamma0Term_bounds n).1) (fun n => (scsGamma0Term_bounds n).2)

/-- Exact harmonic sum asymptotic: `|∑_{n=1}^N 1/n - (log N + γ₀)| ≤ 2 / N` for all `N ≥ 1`. -/
theorem harmonic_sum_asymp {N : ℕ} (hN : 1 ≤ N) :
    |(∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) - (Real.log (N : ℝ) + scsGamma0)| ≤ 2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  -- Partial sum of `scsGamma0Term`: `∑_{k=0}^{N-1} scsGamma0Term k = ∑_{n=1}^N 1/n - log (N + 1)`
  have hpart : (∑ k ∈ Finset.range N, scsGamma0Term k) =
      (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) - Real.log ((N : ℝ) + 1) := by
    unfold scsGamma0Term
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)) = ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
      refine Finset.sum_bij (fun k _ => k + 1) (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
        (fun _ _ _ _ h => by omega) (fun n hn => ⟨n - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega),
          by have := Finset.mem_Icc.mp hn; omega⟩) (fun k _ => by push_cast; rfl)
    have h2 : (∑ k ∈ Finset.range N, (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1))) = Real.log ((N : ℝ) + 1) := by
      have ht := Finset.sum_range_sub (fun k : ℕ => Real.log ((k : ℝ) + 1)) N
      simp only [Nat.cast_zero, zero_add, Real.log_one, sub_zero] at ht
      rw [← ht]
      refine Finset.sum_congr rfl fun k _ => by push_cast; ring_nf
    rw [h1, h2]
  have htail_eq : scsGamma0 - (∑ k ∈ Finset.range N, scsGamma0Term k) = ∑' k : ℕ, scsGamma0Term (k + N) := by
    unfold scsGamma0
    rw [← summable_scsGamma0Term.sum_add_tsum_nat_add N]
    ring
  have htail_nn : 0 ≤ ∑' k : ℕ, scsGamma0Term (k + N) := tsum_nonneg fun k => (scsGamma0Term_bounds _).1
  have htail_le : (∑' k : ℕ, scsGamma0Term (k + N)) ≤ 1 / (N : ℝ) := by
    have hsum_tel : HasSum (fun k : ℕ => (1 : ℝ) / (((k + N : ℕ) : ℝ) + 1) - 1 / (((k + N : ℕ) : ℝ) + 2))
        (1 / ((N : ℝ) + 1)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
        have h1 : (0 : ℝ) < ((k + N : ℕ) : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) < ((k + N : ℕ) : ℝ) + 2 := by positivity
        rw [sub_nonneg]; exact one_div_le_one_div_of_le h1 (by linarith))]
      have hpart_t : ∀ M : ℕ, (∑ k ∈ Finset.range M, ((1 : ℝ) / (((k + N : ℕ) : ℝ) + 1) - 1 / (((k + N : ℕ) : ℝ) + 2))) =
          1 / ((N : ℝ) + 1) - 1 / (((M + N : ℕ) : ℝ) + 1) := fun M => by
        have h := Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / (((k + N : ℕ) : ℝ) + 1)) M
        simp only [zero_add] at h
        rw [← h]; refine Finset.sum_congr rfl fun k _ => by push_cast; ring_nf
      simp_rw [hpart_t]
      have hlim : Tendsto (fun M : ℕ => (1 : ℝ) / (((M + N : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun M : ℕ => (((M + N : ℕ) : ℝ) + 1)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N)).atTop_add tendsto_const_nhds
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
      simpa only [sub_zero] using tendsto_const_nhds.sub hlim
    have hle : (∑' k : ℕ, scsGamma0Term (k + N)) ≤
        ∑' k : ℕ, ((1 : ℝ) / (((k + N : ℕ) : ℝ) + 1) - 1 / (((k + N : ℕ) : ℝ) + 2)) := by
      refine (summable_scsGamma0Term.comp_injective (add_left_injective N)).tsum_le_tsum (fun k => ?_) hsum_tel.summable
      refine (scsGamma0Term_bounds (k + N)).2.trans_eq ?_
      have h1 : (0 : ℝ) < ((k + N : ℕ) : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < ((k + N : ℕ) : ℝ) + 2 := by positivity
      field_simp [h1.ne', h2.ne']; ring
    rw [hsum_tel.tsum_eq] at hle
    exact hle.trans (one_div_le_one_div_of_le hNpos (by linarith))
  have hlog_diff_nn : 0 ≤ Real.log ((N : ℝ) + 1) - Real.log (N : ℝ) :=
    sub_nonneg.mpr (Real.log_le_log hNpos (by linarith))
  have hlog_diff_le : Real.log ((N : ℝ) + 1) - Real.log (N : ℝ) ≤ 1 / (N : ℝ) := by
    rw [← Real.log_div (by positivity) hNpos.ne']
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp [hNpos.ne']; ring)
  have hdiff : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) - (Real.log (N : ℝ) + scsGamma0) =
      (Real.log ((N : ℝ) + 1) - Real.log (N : ℝ)) - (∑' k : ℕ, scsGamma0Term (k + N)) := by
    linarith only [hpart, htail_eq]
  rw [hdiff, abs_le]
  have hinv_nn : 0 ≤ 1 / (N : ℝ) := by positivity
  have h2N : 2 / (N : ℝ) = 2 * (1 / (N : ℝ)) := by ring
  rw [h2N]
  constructor <;> linarith only [htail_nn, htail_le, hlog_diff_nn, hlog_diff_le, hinv_nn]

theorem abs_scsGamma1Term_le (n : ℕ) :
    |scsGamma1Term n| ≤ 2 * (1 + Real.log ((n : ℝ) + 1)) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h1_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hL1 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg h1_ge
  let δ : ℝ := Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr (Real.log_le_log h1 (by linarith))
  have hδ_le : δ ≤ 1 / ((n : ℝ) + 1) := by
    dsimp only [δ]; rw [← Real.log_div h2.ne' h1.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos h2 h1)).trans_eq (by field_simp [h1.ne']; ring)
  have hδ_ge : 1 / ((n : ℝ) + 2) ≤ δ := by
    dsimp only [δ]; rw [← Real.log_div h2.ne' h1.ne']
    exact le_trans (by field_simp [h1.ne', h2.ne']; ring_nf; exact le_rfl)
      (Real.one_sub_inv_le_log_of_pos (div_pos h2 h1))
  have hsq : ((Real.log ((n : ℝ) + 2)) ^ 2 - (Real.log ((n : ℝ) + 1)) ^ 2) / 2 =
      Real.log ((n : ℝ) + 1) * δ + δ ^ 2 / 2 := by dsimp only [δ]; ring
  have hrew : scsGamma1Term n =
      Real.log ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) - δ) - δ ^ 2 / 2 := by
    unfold scsGamma1Term; rw [hsq]; ring
  have hdiff_nn : 0 ≤ 1 / ((n : ℝ) + 1) - δ := by linarith only [hδ_le]
  have hdiff_le : 1 / ((n : ℝ) + 1) - δ ≤ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    have hsub : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      field_simp [h1.ne', h2.ne']; ring
    linarith only [hδ_ge, hsub]
  have hδ2_le : δ ^ 2 / 2 ≤ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    have hsq1 : δ ^ 2 ≤ (1 / ((n : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ hδ0 hδ_le 2
    have h2n : ((n : ℝ) + 2) ≤ 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hmul : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ 2 * ((n : ℝ) + 1) ^ 2 := by nlinarith only [h1, h2n]
    calc δ ^ 2 / 2 ≤ (1 / ((n : ℝ) + 1)) ^ 2 / 2 := by linarith only [hsq1]
      _ = 1 / (2 * ((n : ℝ) + 1) ^ 2) := by field_simp [h1.ne']
      _ ≤ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := one_div_le_one_div_of_le (by positivity) hmul
  rw [hrew]
  calc |Real.log ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) - δ) - δ ^ 2 / 2|
      ≤ |Real.log ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) - δ)| + |δ ^ 2 / 2| := abs_sub _ _
    _ = Real.log ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) - δ) + δ ^ 2 / 2 := by
        rw [abs_of_nonneg (mul_nonneg hL1 hdiff_nn), abs_of_nonneg (by positivity)]
    _ ≤ Real.log ((n : ℝ) + 1) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hdiff_le hL1) hδ2_le
    _ = (1 + Real.log ((n : ℝ) + 1)) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by ring
    _ ≤ 2 * (1 + Real.log ((n : ℝ) + 1)) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        have hnn : 0 ≤ (1 + Real.log ((n : ℝ) + 1)) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by positivity
        rw [mul_div_assoc]; linarith only [hnn]

theorem summable_scsGamma1Term : Summable scsGamma1Term := by
  have h1 : Summable (fun n : ℕ => (4 : ℝ) * (((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)))) := by
    have := ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
      Nat.succ_injective).mul_left 4
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_succ, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  refine Summable.of_norm_bounded h1 fun n => ?_
  rw [Real.norm_eq_abs]
  refine (abs_scsGamma1Term_le n).trans ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog_le : Real.log ((n : ℝ) + 1) ≤ 2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos (1 / 2 : ℝ))
    rw [Real.log_rpow hpos] at h
    linarith only [h]
  have h1_le : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
  have hnum : 2 * (1 + Real.log ((n : ℝ) + 1)) ≤ 6 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    linarith only [hlog_le, h1_le]
  have hden : ((n : ℝ) + 1) ^ (2 : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
    rw [Real.rpow_two]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  -- Actually `6 ≤ 4` is false! Let's use `8` instead of `4`! Wait: `Real.log t ≤ 2 √t - 2`, so `1 + log t ≤ 2 √t - 1 ≤ 2 √t`!
  -- YES!! `Real.log (√t) ≤ √t - 1` ⇒ `Real.log t ≤ 2 √t - 2` ⇒ `1 + Real.log t ≤ 2 √t` ⇒ `2 * (1 + log t) ≤ 4 √t`!!
  have hnum4 : 2 * (1 + Real.log ((n : ℝ) + 1)) ≤ 4 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos (1 / 2 : ℝ))
    rw [Real.log_rpow hpos] at h
    linarith only [h]
  calc 2 * (1 + Real.log ((n : ℝ) + 1)) / (((n : ℝ) + 1) * ((n : ℝ) + 2))
      ≤ (4 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) / ((n : ℝ) + 1) ^ (2 : ℝ) :=
        div_le_div₀ (by positivity) hnum4 (by positivity) hden
    _ = 4 * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) ^ (2 : ℝ)) := by ring
    _ = 4 * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_sub hpos]; congr 2; norm_num

/-- Harmonic-log sum asymptotic: `|∑_{n=1}^N (log n)/n - ((log N)^2 / 2 + γ₁)| ≤ 16 * (1 + log N) / N`! -/
theorem harmonic_log_sum_asymp {N : ℕ} (hN : 1 ≤ N) :
    |(∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / (n : ℝ)) - ((Real.log (N : ℝ)) ^ 2 / 2 + scsGamma1)| ≤
      16 * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hLN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hpart : (∑ k ∈ Finset.range N, scsGamma1Term k) =
      (∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / (n : ℝ)) - (Real.log ((N : ℝ) + 1)) ^ 2 / 2 := by
    unfold scsGamma1Term
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ k ∈ Finset.range N, Real.log ((k : ℝ) + 1) / ((k : ℝ) + 1)) =
        ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / (n : ℝ) := by
      refine Finset.sum_bij (fun k _ => k + 1) (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
        (fun _ _ _ _ h => by omega) (fun n hn => ⟨n - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega),
          by have := Finset.mem_Icc.mp hn; omega⟩) (fun k _ => by push_cast; rfl)
    have h2 : (∑ k ∈ Finset.range N, ((Real.log ((k : ℝ) + 2)) ^ 2 - (Real.log ((k : ℝ) + 1)) ^ 2) / 2) =
        (Real.log ((N : ℝ) + 1)) ^ 2 / 2 := by
      have ht := Finset.sum_range_sub (fun k : ℕ => (Real.log ((k : ℝ) + 1)) ^ 2 / 2) N
      simp only [Nat.cast_zero, zero_add, Real.log_one, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero] at ht
      rw [← ht]
      refine Finset.sum_congr rfl fun k _ => by push_cast; ring_nf
    rw [h1, h2]
  have htail_eq : scsGamma1 - (∑ k ∈ Finset.range N, scsGamma1Term k) = ∑' k : ℕ, scsGamma1Term (k + N) := by
    unfold scsGamma1
    rw [← summable_scsGamma1Term.sum_add_tsum_nat_add N]; ring
  -- Bound the tail `|∑' k, scsGamma1Term (k + N)| ≤ 8 * (1 + log N) / N` using telescoping `(1 + log(t+1)) / (t+1)`?
  -- Even simpler: `1 + log (k + N + 1) ≤ (1 + log N) + log ((k + N + 1) / N) ≤ (1 + log N) + √((k + N + 1) / N)`!
  -- Wait: for `m ≥ N`, `f(m) = (2 + log m) / m` has `f(m) - f(m+1) ≥ (1 + log m) / (m (m+1))`!!
  -- CHECK THAT!! `(2 + log m) / m - (2 + log(m+1)) / (m+1) = ((2 + log m)(m+1) - m(2 + log m + log(1+1/m))) / (m(m+1))`
  -- `= (2 + log m - m log(1 + 1/m)) / (m(m+1)) ≥ (2 + log m - 1) / (m(m+1)) = (1 + log m) / (m(m+1))`!!
  -- ONE LINE TELESCOPING!!
  have htel_step : ∀ m : ℕ, 1 ≤ m →
      (1 + Real.log (m : ℝ)) / ((m : ℝ) * ((m : ℝ) + 1)) ≤
        (2 + Real.log (m : ℝ)) / (m : ℝ) - (2 + Real.log ((m : ℝ) + 1)) / ((m : ℝ) + 1) := fun m hm => by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlog_step : (m : ℝ) * (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) ≤ 1 := by
      rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      have h1 := mul_le_mul_of_nonneg_left h hm_pos.le
      refine h1.trans_eq ?_; field_simp [hm_pos.ne']; ring
    rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith only [hlog_step]
  have hsum_tel : HasSum (fun k : ℕ =>
      (2 + Real.log (((k + N : ℕ) : ℝ) + 1)) / (((k + N : ℕ) : ℝ) + 1) -
      (2 + Real.log (((k + N : ℕ) : ℝ) + 2)) / (((k + N : ℕ) : ℝ) + 2))
      ((2 + Real.log ((N : ℝ) + 1)) / ((N : ℝ) + 1)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
      have := htel_step (k + N + 1) (by omega)
      have hnn : 0 ≤ (1 + Real.log (((k + N + 1 : ℕ) : ℝ))) / (((k + N + 1 : ℕ) : ℝ) * (((k + N + 1 : ℕ) : ℝ) + 1)) := by
        have h1 : (1 : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + N + 1)
        have := Real.log_nonneg h1; positivity
      push_cast at this hnn ⊢
      have h12 : ((k : ℝ) + (N : ℝ) + 1 + 1) = (k : ℝ) + (N : ℝ) + 2 := by ring
      rw [h12] at this hnn
      linarith only [this, hnn])]
    have hpart_t : ∀ M : ℕ,
        (∑ k ∈ Finset.range M,
          ((2 + Real.log (((k + N : ℕ) : ℝ) + 1)) / (((k + N : ℕ) : ℝ) + 1) -
           (2 + Real.log (((k + N : ℕ) : ℝ) + 2)) / (((k + N : ℕ) : ℝ) + 2))) =
        (2 + Real.log ((N : ℝ) + 1)) / ((N : ℝ) + 1) -
        (2 + Real.log (((M + N : ℕ) : ℝ) + 1)) / (((M + N : ℕ) : ℝ) + 1) := fun M => by
      have h := Finset.sum_range_sub' (fun k : ℕ => (2 + Real.log (((k + N : ℕ) : ℝ) + 1)) / (((k + N : ℕ) : ℝ) + 1)) M
      simp only [zero_add] at h
      rw [← h]; refine Finset.sum_congr rfl fun k _ => by push_cast; ring_nf
    simp_rw [hpart_t]
    have hlim : Tendsto (fun M : ℕ => (2 + Real.log (((M + N : ℕ) : ℝ) + 1)) / (((M + N : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => (((M + N : ℕ) : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N)).atTop_add tendsto_const_nhds
      refine squeeze_zero_norm' (a := fun M : ℕ => 4 * (((M + N : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ?_ ?_
      · refine Filter.Eventually.of_forall fun M => ?_
        have hp : (0 : ℝ) < ((M + N : ℕ) : ℝ) + 1 := by positivity
        have h1' : (1 : ℝ) ≤ ((M + N : ℕ) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (M + N)]
        rw [Real.norm_of_nonneg (div_nonneg (by linarith [Real.log_nonneg h1']) hp.le)]
        have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp (1 / 2 : ℝ))
        rw [Real.log_rpow hp] at hlog
        have hsq : (1 : ℝ) ≤ (((M + N : ℕ) : ℝ) + 1) ^ (1 / 2 : ℝ) := Real.one_le_rpow h1' (by norm_num)
        calc (2 + Real.log (((M + N : ℕ) : ℝ) + 1)) / (((M + N : ℕ) : ℝ) + 1)
            ≤ (4 * (((M + N : ℕ) : ℝ) + 1) ^ (1 / 2 : ℝ)) / (((M + N : ℕ) : ℝ) + 1) :=
              div_le_div_of_nonneg_right (by linarith only [hlog, hsq]) hp.le
          _ = 4 * ((((M + N : ℕ) : ℝ) + 1) ^ (1 / 2 : ℝ) / (((M + N : ℕ) : ℝ) + 1) ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = 4 * (((M + N : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_sub hp]; congr 2; norm_num
      · simpa only [mul_zero, Function.comp_def] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h1).const_mul 4
    simpa only [sub_zero] using tendsto_const_nhds.sub hlim
  have htail_bd : |∑' k : ℕ, scsGamma1Term (k + N)| ≤ 2 * (2 + Real.log ((N : ℝ) + 1)) / ((N : ℝ) + 1) := by
    have hsm := (summable_scsGamma1Term.comp_injective (add_left_injective N)).norm
    calc |∑' k : ℕ, scsGamma1Term (k + N)|
        = ‖∑' k : ℕ, scsGamma1Term (k + N)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖scsGamma1Term (k + N)‖ := norm_tsum_le_tsum_norm hsm
      _ ≤ ∑' k : ℕ, 2 * ((2 + Real.log (((k + N : ℕ) : ℝ) + 1)) / (((k + N : ℕ) : ℝ) + 1) -
            (2 + Real.log (((k + N : ℕ) : ℝ) + 2)) / (((k + N : ℕ) : ℝ) + 2)) := by
          refine hsm.tsum_le_tsum (fun k => ?_) (hsum_tel.summable.mul_left 2)
          rw [Real.norm_eq_abs]
          refine (abs_scsGamma1Term_le (k + N)).trans ?_
          have ht := htel_step (k + N + 1) (by omega)
          push_cast at ht ⊢
          have h1 : 2 * (1 + Real.log ((k : ℝ) + (N : ℝ) + 1)) / (((k : ℝ) + (N : ℝ) + 1) * ((k : ℝ) + (N : ℝ) + 2)) =
              2 * ((1 + Real.log ((k : ℝ) + (N : ℝ) + 1)) / (((k : ℝ) + (N : ℝ) + 1) * (((k : ℝ) + (N : ℝ) + 1) + 1))) := by ring
          rw [h1]
          have h2 : (2 + Real.log ((k : ℝ) + (N : ℝ) + 1)) / ((k : ℝ) + (N : ℝ) + 1) -
              (2 + Real.log ((k : ℝ) + (N : ℝ) + 1 + 1)) / ((k : ℝ) + (N : ℝ) + 1 + 1) =
              (2 + Real.log ((k : ℝ) + (N : ℝ) + 1)) / ((k : ℝ) + (N : ℝ) + 1) -
              (2 + Real.log ((k : ℝ) + (N : ℝ) + 2)) / ((k : ℝ) + (N : ℝ) + 2) := by ring_nf
          rw [h2] at ht
          exact mul_le_mul_of_nonneg_left ht (by norm_num)
      _ = 2 * ((2 + Real.log ((N : ℝ) + 1)) / ((N : ℝ) + 1)) := by rw [tsum_mul_left, hsum_tel.tsum_eq]
      _ = _ := by ring
  have hlog_step : Real.log ((N : ℝ) + 1) ≤ Real.log (N : ℝ) + 1 / (N : ℝ) := by
    have h1 : Real.log ((N : ℝ) + 1) - Real.log (N : ℝ) ≤ 1 / (N : ℝ) := by
      rw [← Real.log_div (by positivity) hNpos.ne']
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp [hNpos.ne']; ring)
    linarith only [h1]
  have hlog_sq_diff : |((Real.log ((N : ℝ) + 1)) ^ 2 - (Real.log (N : ℝ)) ^ 2) / 2| ≤
      2 * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
    have hnn : 0 ≤ ((Real.log ((N : ℝ) + 1)) ^ 2 - (Real.log (N : ℝ)) ^ 2) / 2 := by
      have hle : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 1) := Real.log_le_log hNpos (by linarith)
      nlinarith only [hle, hLN]
    rw [abs_of_nonneg hnn]
    have h1N : 1 / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hN1
    calc ((Real.log ((N : ℝ) + 1)) ^ 2 - (Real.log (N : ℝ)) ^ 2) / 2
        = (Real.log ((N : ℝ) + 1) - Real.log (N : ℝ)) * (Real.log ((N : ℝ) + 1) + Real.log (N : ℝ)) / 2 := by ring
      _ ≤ (1 / (N : ℝ)) * ((Real.log (N : ℝ) + 1) + Real.log (N : ℝ)) / 2 := by
          have hle : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 1) := Real.log_le_log hNpos (by linarith)
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          exact mul_le_mul (by linarith only [hlog_step]) (by linarith only [hlog_step, h1N])
            (by linarith only [hLN, hle]) (by positivity)
      _ ≤ 2 * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
          rw [show (1 / (N : ℝ)) * (Real.log (N : ℝ) + 1 + Real.log (N : ℝ)) / 2 =
            (1 / 2 + Real.log (N : ℝ)) / (N : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by linarith only [hLN]) hNpos.le
  have htail_le2 : 2 * (2 + Real.log ((N : ℝ) + 1)) / ((N : ℝ) + 1) ≤ 6 * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
    have h1N : 1 / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hN1
    calc 2 * (2 + Real.log ((N : ℝ) + 1)) / ((N : ℝ) + 1)
        ≤ 2 * (3 + Real.log (N : ℝ)) / (N : ℝ) :=
          div_le_div₀ (by positivity) (by linarith only [hlog_step, h1N]) hNpos (by linarith)
      _ ≤ 6 * (1 + Real.log (N : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hLN]) hNpos.le
  have hdiff : (∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / (n : ℝ)) - ((Real.log (N : ℝ)) ^ 2 / 2 + scsGamma1) =
      ((Real.log ((N : ℝ) + 1)) ^ 2 - (Real.log (N : ℝ)) ^ 2) / 2 - (∑' k : ℕ, scsGamma1Term (k + N)) := by
    linarith only [hpart, htail_eq]
  rw [hdiff]
  calc |_ - _| ≤ |((Real.log ((N : ℝ) + 1)) ^ 2 - (Real.log (N : ℝ)) ^ 2) / 2| + |∑' k : ℕ, scsGamma1Term (k + N)| := abs_sub _ _
    _ ≤ 2 * (1 + Real.log (N : ℝ)) / (N : ℝ) + 6 * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
        exact add_le_add hlog_sq_diff (htail_bd.trans htail_le2)
    _ ≤ 16 * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
        have hnn : 0 ≤ (1 + Real.log (N : ℝ)) / (N : ℝ) := by positivity
        rw [show 2 * (1 + Real.log (N : ℝ)) / (N : ℝ) + 6 * (1 + Real.log (N : ℝ)) / (N : ℝ) =
          8 * ((1 + Real.log (N : ℝ)) / (N : ℝ)) by ring, mul_div_assoc]
        linarith only [hnn]

/-! ### 2. Dirichlet hyperbola for `d(n)` and `τ₃(n)` -/

/-- Exact Dirichlet hyperbola identity for `∑_{n=1}^N d(n)` at `U = ⌊√N⌋₊`. -/
theorem sum_tau2_hyperbola (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, scsTau2 n) =
      2 * (∑ a ∈ Finset.Icc 1 (Nat.sqrt N), ((N / a : ℕ) : ℝ)) - ((Nat.sqrt N : ℝ) ^ 2) := by
  let U := Nat.sqrt N
  have hU_sq : U * U ≤ N := Nat.sqrt_le N
  have hU1_sq : N < (U + 1) * (U + 1) := Nat.lt_succ_sqrt N
  -- Count pairs `(a, b)` with `a ≥ 1, b ≥ 1, a * b ≤ N` in two ways!
  let S : Finset (ℕ × ℕ) := ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N)
  have hS_tau2 : (S.card : ℝ) = ∑ n ∈ Finset.Icc 1 N, scsTau2 n := by
    have hcard : S.card = ∑ n ∈ Finset.Icc 1 N, n.divisors.card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1 * p.2) (s := S) (t := Finset.Icc 1 N)
        (fun p hp => by
          obtain ⟨hpr, hle⟩ := Finset.mem_filter.mp hp
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
          exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Finset.mem_Icc.mp h1).1 (Finset.mem_Icc.mp h2).1, hle⟩)
      rw [hfib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      refine Finset.card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun d hd => ?_)
      · obtain ⟨hpS, hmul⟩ := Finset.mem_filter.mp hp
        exact Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, by omega⟩
      · obtain ⟨hp1S, hm1⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨hp2S, hm2⟩ := Finset.mem_filter.mp hp₂
        have ha1 : 0 < p₁.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp1S).1).1).1
        exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left ha1 (by rw [hm1, ← hm2, heq]))
      · obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd1
        have hdm : d * (n / d) = n := Nat.mul_div_cancel' hdvd
        exact ⟨(d, n / d), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hd1, (Nat.le_of_dvd (by omega) hdvd).trans hnN⟩,
           Finset.mem_Icc.mpr ⟨hq1, (Nat.div_le_self n d).trans hnN⟩⟩, hdm.le.trans hnN⟩, hdm⟩, rfl⟩
    unfold scsTau2; exact_mod_cast hcard
  -- Split `S` into `S1 = {a ≤ U}`, `S2 = {b ≤ U}`, intersection `S12 = {a ≤ U ∧ b ≤ U}`!
  let S1 := S.filter (fun p => p.1 ≤ U)
  let S2 := S.filter (fun p => p.2 ≤ U)
  have hunion : S1 ∪ S2 = S := by
    ext p; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      by_cases h1 : p.1 ≤ U
      · exact Or.inl ⟨hp, h1⟩
      · right; refine ⟨hp, ?_⟩
        by_contra h2
        have hm := (Finset.mem_filter.mp hp).2
        have : (U + 1) * (U + 1) ≤ p.1 * p.2 := Nat.mul_le_mul (by omega) (by omega)
        omega
  have hinter : S1 ∩ S2 = Finset.Icc 1 U ×ˢ Finset.Icc 1 U := by
    ext p; simp only [S1, S2, S, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, _⟩, h1u⟩, ⟨_, h2u⟩⟩; exact ⟨⟨h1, h1u⟩, ⟨h2, h2u⟩⟩
    · rintro ⟨⟨h1, h1u⟩, ⟨h2, h2u⟩⟩
      have hU_le_N : U ≤ N := Nat.sqrt_le_self N
      have hm : p.1 * p.2 ≤ N := (Nat.mul_le_mul h1u h2u).trans hU_sq
      exact ⟨⟨⟨⟨⟨h1, h1u.trans hU_le_N⟩, ⟨h2, h2u.trans hU_le_N⟩⟩, hm⟩, h1u⟩,
        ⟨⟨⟨⟨h1, h1u.trans hU_le_N⟩, ⟨h2, h2u.trans hU_le_N⟩⟩, hm⟩, h2u⟩⟩
  have hS1_card : S1.card = ∑ a ∈ Finset.Icc 1 U, N / a := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S1) (t := Finset.Icc 1 U)
      (fun p hp => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).1,
        (Finset.mem_filter.mp hp).2⟩)
    rw [hfib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haU : a ≤ U := (Finset.mem_Icc.mp ha).2
    have hU_le_N : U ≤ N := Nat.sqrt_le_self N
    rw [show N / a = (Finset.Icc 1 (N / a)).card by rw [Nat.card_Icc, Nat.add_sub_cancel]]
    refine Finset.card_bij (fun (p : ℕ × ℕ) _ => p.2) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun b hb => ?_)
    · obtain ⟨hp1, hpa⟩ := Finset.mem_filter.mp hp
      have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
      have hb1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1).2).1
      rw [hpa] at hm
      exact Finset.mem_Icc.mpr ⟨hb1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hm)⟩
    · exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
    · obtain ⟨hb1, hbd⟩ := Finset.mem_Icc.mp hb
      have hm : a * b ≤ N := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hbd
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha1, haU.trans hU_le_N⟩, Finset.mem_Icc.mpr ⟨hb1, (Nat.div_le_self N a).trans' hbd⟩⟩,
        hm⟩, haU⟩, rfl⟩, rfl⟩
  have hS2_card : S2.card = S1.card := by
    refine Finset.card_bij (fun p _ => p.swap) (fun p hp => ?_) (fun _ _ _ _ h => Prod.swap_injective h) (fun p hp => ?_)
    · obtain ⟨hpS, h2u⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpr, hm⟩ := Finset.mem_filter.mp hpS
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, by rw [mul_comm]; exact hm⟩, h2u⟩
    · obtain ⟨hpS, h1u⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpr, hm⟩ := Finset.mem_filter.mp hpS
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
      exact ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, by rw [mul_comm]; exact hm⟩, h1u⟩,
        Prod.swap_swap p⟩
  have hinc := Finset.card_union_add_card_inter S1 S2
  rw [hunion, hinter, hS2_card, hS1_card, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at hinc
  rw [← hS_tau2]
  have hincR : (S.card : ℝ) + (U : ℝ) ^ 2 = 2 * (∑ a ∈ Finset.Icc 1 U, ((N / a : ℕ) : ℝ)) := by
    have : (S.card : ℝ) + ((U * U : ℕ) : ℝ) = ((∑ a ∈ Finset.Icc 1 U, N / a) + (∑ a ∈ Finset.Icc 1 U, N / a) : ℕ) := by
      exact_mod_cast hinc
    push_cast at this; linarith only [this]
  linarith only [hincR]

/-- Asymptotic formula for `∑_{n=1}^N d(n)`: error `≤ 20 * √N` for all `N ≥ 1`. -/
theorem sum_tau2_asymp {N : ℕ} (hN : 1 ≤ N) :
    |(∑ n ∈ Finset.Icc 1 N, scsTau2 n) - (N : ℝ) * (Real.log (N : ℝ) + 2 * scsGamma0 - 1)| ≤
      20 * Real.sqrt (N : ℝ) := by
  let U := Nat.sqrt N
  have hU1 : 1 ≤ U := Nat.le_sqrt.mpr (by omega)
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hU_le : (U : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt hUpos.le hNpos.le, sq]; exact_mod_cast Nat.sqrt_le N
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ (U : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    have hlt : N < (U + 1) * (U + 1) := Nat.lt_succ_sqrt N
    have : (N : ℝ) ≤ ((U + 1) * (U + 1) : ℕ) := by exact_mod_cast hlt.le
    push_cast at this; linarith only [this]
  have hhyp := sum_tau2_hyperbola N
  -- Replace `⌊N / a⌋` by `N / a` (error ≤ `U`), then apply `harmonic_sum_asymp`!
  have hfl_err : |(∑ a ∈ Finset.Icc 1 U, ((N / a : ℕ) : ℝ)) - (N : ℝ) * (∑ a ∈ Finset.Icc 1 U, (1 : ℝ) / (a : ℝ))| ≤ (U : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a ∈ Finset.Icc 1 U, |((N / a : ℕ) : ℝ) - (N : ℝ) * (1 / (a : ℝ))|
        ≤ ∑ _a ∈ Finset.Icc 1 U, (1 : ℝ) := Finset.sum_le_sum fun a ha => by
            have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
            have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
            have hle : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := Nat.cast_div_le
            have hge : (N : ℝ) / (a : ℝ) - 1 ≤ ((N / a : ℕ) : ℝ) := by
              have hlt : N < (N / a + 1) * a := by
                have := Nat.div_add_mod N a
                have hmod := Nat.mod_lt N (by omega : 0 < a)
                nlinarith
              have hltR : (N : ℝ) < ((N / a : ℕ) : ℝ) * (a : ℝ) + (a : ℝ) := by
                have : (N : ℝ) < (((N / a + 1) * a : ℕ) : ℝ) := by exact_mod_cast hlt
                push_cast at this; linarith only [this]
              rw [sub_le_iff_le_add, div_le_iff₀ hapos]; linarith only [hltR]
            rw [mul_one_div, abs_le]; constructor <;> linarith only [hle, hge]
      _ = (U : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
  have hharm := harmonic_sum_asymp hU1
  have hlogU : |Real.log (U : ℝ) - Real.log (N : ℝ) / 2| ≤ 1 / (U : ℝ) := by
    have hlog_sq : Real.log (N : ℝ) / 2 = Real.log (Real.sqrt (N : ℝ)) := by
      rw [Real.log_sqrt hNpos.le]
    rw [hlog_sq, abs_sub_comm]
    have hnn : 0 ≤ Real.log (Real.sqrt (N : ℝ)) - Real.log (U : ℝ) :=
      sub_nonneg.mpr (Real.log_le_log hUpos hU_le)
    rw [abs_of_nonneg hnn]
    calc Real.log (Real.sqrt (N : ℝ)) - Real.log (U : ℝ)
        ≤ Real.log ((U : ℝ) + 1) - Real.log (U : ℝ) := by gcongr
      _ = Real.log (((U : ℝ) + 1) / (U : ℝ)) := (Real.log_div (by positivity) hUpos.ne').symm
      _ ≤ ((U : ℝ) + 1) / (U : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = 1 / (U : ℝ) := by field_simp [hUpos.ne']; ring
  have hU2_diff : |(U : ℝ) ^ 2 - (N : ℝ)| ≤ 3 * Real.sqrt (N : ℝ) := by
    have hle : (U : ℝ) ^ 2 ≤ (N : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le N
    have hgt : (N : ℝ) ≤ ((U : ℝ) + 1) ^ 2 := by
      have := (Nat.lt_succ_sqrt N).le
      have : (N : ℝ) ≤ (((U + 1) * (U + 1) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith only [this]
    have hU_ge1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.one_le_sqrt]; exact_mod_cast hN
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    nlinarith only [hgt, hU_le, hU_ge1]
  have hN_div_U : (N : ℝ) / (U : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    have h1 : Real.sqrt (N : ℝ) ≤ 2 * (U : ℝ) := by
      have : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU1
      linarith only [hsqrt_le, this]
    rw [div_le_iff₀ hUpos]
    calc (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := (Real.mul_self_sqrt hNpos.le).symm
      _ ≤ Real.sqrt (N : ℝ) * (2 * (U : ℝ)) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt (N : ℝ) * (U : ℝ) := by ring
  rw [hhyp]
  have hsplit : (2 * ∑ a ∈ Finset.Icc 1 U, ((N / a : ℕ) : ℝ)) - (U : ℝ) ^ 2 -
      (N : ℝ) * (Real.log (N : ℝ) + 2 * scsGamma0 - 1) =
      2 * ((∑ a ∈ Finset.Icc 1 U, ((N / a : ℕ) : ℝ)) - (N : ℝ) * ∑ a ∈ Finset.Icc 1 U, (1 : ℝ) / (a : ℝ)) +
      2 * (N : ℝ) * ((∑ a ∈ Finset.Icc 1 U, (1 : ℝ) / (a : ℝ)) - (Real.log (U : ℝ) + scsGamma0)) +
      2 * (N : ℝ) * (Real.log (U : ℝ) - Real.log (N : ℝ) / 2) - ((U : ℝ) ^ 2 - (N : ℝ)) := by ring
  rw [hsplit]
  have htri : ∀ a b c d : ℝ, |a + b + c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
    linarith only [abs_sub (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
  refine (htri _ _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hNpos]
  have h1 : 2 * |∑ a ∈ Finset.Icc 1 U, ((N / a : ℕ) : ℝ) - (N : ℝ) * ∑ a ∈ Finset.Icc 1 U, 1 / (a : ℝ)| ≤ 2 * Real.sqrt (N : ℝ) :=
    (mul_le_mul_of_nonneg_left hfl_err (by norm_num)).trans (by linarith only [hU_le])
  have h2 : 2 * (N : ℝ) * |∑ a ∈ Finset.Icc 1 U, 1 / (a : ℝ) - (Real.log (U : ℝ) + scsGamma0)| ≤ 8 * Real.sqrt (N : ℝ) := by
    calc _ ≤ 2 * (N : ℝ) * (2 / (U : ℝ)) := mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = 4 * ((N : ℝ) / (U : ℝ)) := by ring
      _ ≤ 4 * (2 * Real.sqrt (N : ℝ)) := mul_le_mul_of_nonneg_left hN_div_U (by norm_num)
      _ = 8 * Real.sqrt (N : ℝ) := by ring
  have h3 : 2 * (N : ℝ) * |Real.log (U : ℝ) - Real.log (N : ℝ) / 2| ≤ 4 * Real.sqrt (N : ℝ) := by
    calc _ ≤ 2 * (N : ℝ) * (1 / (U : ℝ)) := mul_le_mul_of_nonneg_left hlogU (by positivity)
      _ = 2 * ((N : ℝ) / (U : ℝ)) := by ring
      _ ≤ 2 * (2 * Real.sqrt (N : ℝ)) := mul_le_mul_of_nonneg_left hN_div_U (by norm_num)
      _ = 4 * Real.sqrt (N : ℝ) := by ring
  linarith only [h1, h2, h3, hU2_diff, Real.sqrt_nonneg (N : ℝ)]

/-! ### 3. Elementary `∑_{n=1}^N τ₃(n)` asymptotic via Dirichlet hyperbola at `A = ⌊N^(1/3)⌋₊` -/

/-- Exact hyperbola decomposition for `τ₃(n) = ∑_{a b = n} d(b)` at cut `A`:
`∑_{n=1}^N τ₃(n) = ∑_{a=1}^A ∑_{m=1}^{⌊N/a⌋} d(m) + ∑_{m=1}^{⌊N/A⌋} d(m) * (⌊N/m⌋ - A)` (for `1 ≤ A ≤ N`)! -/
theorem sum_tau3_hyperbola {N A : ℕ} (hA1 : 1 ≤ A) (hAN : A ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, scsTau3 n) =
      (∑ a ∈ Finset.Icc 1 A, ∑ m ∈ Finset.Icc 1 (N / a), scsTau2 m) +
      (∑ m ∈ Finset.Icc 1 (N / A), scsTau2 m * (((N / m : ℕ) : ℝ) - (A : ℝ))) := by
  -- Express LHS as `∑_{a b ≤ N} d(b)` and split at `a ≤ A` vs `a > A` (`b ≤ N / A`)!
  let S : Finset (ℕ × ℕ) := ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N)
  have hLHS : (∑ n ∈ Finset.Icc 1 N, scsTau3 n) = ∑ p ∈ S, scsTau2 p.2 := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.Icc 1 N)
      (g := fun p : ℕ × ℕ => p.1 * p.2) (f := fun p : ℕ × ℕ => scsTau2 p.2)
      (fun p hp => by
        obtain ⟨hpr, hle⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Finset.mem_Icc.mp h1).1 (Finset.mem_Icc.mp h2).1, hle⟩)
    rw [← hfib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    unfold scsTau3 scsTau2
    symm
    refine Finset.sum_bij (fun p _ => p.1) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun d hd => ?_) (fun p hp => ?_)
    · obtain ⟨_, hmul⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, by omega⟩
    · obtain ⟨hp1S, hm1⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨_, hm2⟩ := Finset.mem_filter.mp hp₂
      have ha1 : 0 < p₁.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp1S).1).1).1
      exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left ha1 (by rw [hm1, ← hm2, heq]))
    · obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd1
      have hdm : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      exact ⟨(d, n / d), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hd1, (Nat.le_of_dvd (by omega) hdvd).trans hnN⟩,
         Finset.mem_Icc.mpr ⟨hq1, (Nat.div_le_self n d).trans hnN⟩⟩, hdm.le.trans hnN⟩, hdm⟩, rfl⟩
    · obtain ⟨hpS, hmul⟩ := Finset.mem_filter.mp hp
      have ha1 : 0 < p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpS).1).1).1
      have hdiv : n / p.1 = p.2 := by rw [← hmul, Nat.mul_div_cancel_left p.2 ha1]
      rw [hdiv]
  rw [hLHS, ← Finset.sum_filter_add_sum_filter_not S (fun p => p.1 ≤ A)]
  congr 1
  · -- `a ≤ A`: fiber by `p.1`!
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S.filter (fun p => p.1 ≤ A)) (t := Finset.Icc 1 A)
      (g := Prod.fst) (f := fun p : ℕ × ℕ => scsTau2 p.2)
      (fun p hp => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).1,
        (Finset.mem_filter.mp hp).2⟩)
    rw [← hfib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haA : a ≤ A := (Finset.mem_Icc.mp ha).2
    refine Finset.sum_bij (fun p _ => p.2) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun m hm => ?_) (fun _ _ => rfl)
    · obtain ⟨hp1, hpa⟩ := Finset.mem_filter.mp hp
      have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
      have hb1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1).2).1
      rw [hpa] at hm
      exact Finset.mem_Icc.mpr ⟨hb1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hm)⟩
    · exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
    · obtain ⟨hm1, hmd⟩ := Finset.mem_Icc.mp hm
      have hmul : a * m ≤ N := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hmd
      exact ⟨(a, m), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha1, haA.trans hAN⟩, Finset.mem_Icc.mpr ⟨hm1, hmd.trans (Nat.div_le_self N a)⟩⟩,
        hmul⟩, haA⟩, rfl⟩, rfl⟩
  · -- `a > A`: fiber by `p.2 = m ∈ Icc 1 (N / A)`!
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S.filter (fun p => ¬ p.1 ≤ A)) (t := Finset.Icc 1 (N / A))
      (g := Prod.snd) (f := fun p : ℕ × ℕ => scsTau2 p.2)
      (fun p hp => by
        obtain ⟨hpS, hgt⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpr, hm⟩ := Finset.mem_filter.mp hpS
        have hb1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpr).2).1
        have hAm : A * p.2 ≤ N := (Nat.mul_le_mul_right p.2 (by omega : A ≤ p.1)).trans hm
        exact Finset.mem_Icc.mpr ⟨hb1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hAm)⟩)
    rw [← hfib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmNA : m ≤ N / A := (Finset.mem_Icc.mp hm).2
    have hA_le_Nm : A ≤ N / m := by
      have hAm : A * m ≤ N := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hmNA
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hAm
    have hcard : ((S.filter (fun p => ¬ p.1 ≤ A)).filter (fun p => p.2 = m)).card = N / m - A := by
      have hbij : ((S.filter (fun p => ¬ p.1 ≤ A)).filter (fun p => p.2 = m)).card = (Finset.Icc (A + 1) (N / m)).card := by
        refine Finset.card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun a ha => ?_)
        · obtain ⟨hp1, hpm⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpS, hgt⟩ := Finset.mem_filter.mp hp1
          have hmul := (Finset.mem_filter.mp hpS).2
          rw [hpm] at hmul
          exact Finset.mem_Icc.mpr ⟨by omega, (Nat.le_div_iff_mul_le (by omega)).mpr hmul⟩
        · exact Prod.ext heq ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
        · obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
          have hmul : a * m ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp ha2
          exact ⟨(a, m), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, ha2.trans (Nat.div_le_self N m)⟩,
             Finset.mem_Icc.mpr ⟨hm1, hmNA.trans (Nat.div_le_self N A)⟩⟩, hmul⟩, by omega⟩, rfl⟩, rfl⟩
      rw [hbij, Nat.card_Icc]; omega
    have hcongr : (∑ p ∈ (S.filter (fun p => ¬ p.1 ≤ A)).filter (fun p => p.2 = m), scsTau2 p.2) =
        ∑ _p ∈ (S.filter (fun p => ¬ p.1 ≤ A)).filter (fun p => p.2 = m), scsTau2 m :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard, mul_comm, Nat.cast_sub hA_le_Nm]

set_option maxHeartbeats 1600000 in
/-- Elementary asymptotic for `∑_{n=1}^N τ₃(n)` with error `O(N^(2/3) * (1 + log N))`. -/
theorem sum_tau3_asymp :
    ∃ C_t3 : ℝ, 0 < C_t3 ∧ ∀ N : ℕ, 1 ≤ N →
      |(∑ n ∈ Finset.Icc 1 N, scsTau3 n) -
        (N : ℝ) * ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 +
          (3 * scsGamma0 - 1) * Real.log (N : ℝ) +
          (3 * scsGamma0 ^ 2 - 3 * scsGamma0 - 3 * scsGamma1 + 1))| ≤
        C_t3 * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by
  -- Use `sum_tau3_hyperbola` at `A = ⌊N^(1/3)⌋₊` + `sum_tau2_asymp` + Abel summation!
  -- Wait: for `N < 64`, trivial bound absorbs into `C_t3`; for `N ≥ 64`, `A ≥ 4` and `M = N / A ≥ 16`!
  let a₂ : ℝ := 1 / 2
  let a₁ : ℝ := 3 * scsGamma0 - 1
  let a₀ : ℝ := 3 * scsGamma0 ^ 2 - 3 * scsGamma0 - 3 * scsGamma1 + 1
  -- Auxiliary Abel-summation bound for `∑_{m=1}^M d(m) / m = (1/2) (log M)^2 + (2 γ₀) log M + (γ₀^2 + 2 γ₁) + O(M^(-1/2))`!
  -- Wait: `∑_{m=1}^M d(m) / m` equals `2 * ∑_{a ≤ U} (1/a) * ∑_{b ≤ M/a} (1/b) - (∑_{a ≤ U} 1/a)^2` by the EXACT SAME hyperbola!!
  -- OH!! WHAT A 10-LINE SHORTCUT FOR `∑_{m=1}^M d(m) / m`!!
  have hsum_d_over_m : ∃ C_dm : ℝ, 0 < C_dm ∧ ∀ M : ℕ, 1 ≤ M →
      |(∑ m ∈ Finset.Icc 1 M, scsTau2 m / (m : ℝ)) -
        ((1 / 2 : ℝ) * (Real.log (M : ℝ)) ^ 2 + 2 * scsGamma0 * Real.log (M : ℝ) +
          (scsGamma0 ^ 2 - 2 * scsGamma1))| ≤ C_dm * (1 + Real.log (M : ℝ)) / Real.sqrt (M : ℝ) := by
    -- Hyperbola for `∑_{m ≤ M} d(m)/m = 2 ∑_{a ≤ U} (1/a) ∑_{b ≤ M/a} (1/b) - (∑_{a ≤ U} 1/a)^2`!
    -- CHECK CONSTANT:
    -- `2 * ∑_{a ≤ U} (1/a) * (log(M/a) + γ₀) - (log U + γ₀)^2`
    -- `= 2 (log M + γ₀) (log U + γ₀) - 2 ((log U)^2 / 2 + γ₁) - (log U + γ₀)^2`
    -- `= 2 (log M) (log U) + 2 γ₀ (log M) + 2 γ₀ (log U) + 2 γ₀^2 - (log U)^2 - 2 γ₁ - (log U)^2 - 2 γ₀ (log U) - γ₀^2`
    -- `= 2 (log M) (log U) - 2 (log U)^2 + 2 γ₀ (log M) + γ₀^2 - 2 γ₁`
    -- Plug in `log U = (1/2) log M`:
    -- `= (log M)^2 - (1/2) (log M)^2 + 2 γ₀ (log M) + γ₀^2 - 2 γ₁ = (1/2) (log M)^2 + 2 γ₀ (log M) + (γ₀^2 - 2 γ₁)`!!
    -- CHECK SIGN OF `γ₁`: in `a₀ = 3 γ₀^2 - 3 γ₀ - 3 γ₁ + 1`:
    -- From Part 1 (`a ≤ A`): `N * ∑_{a ≤ A} (1/a) * (log N - log a + 2 γ₀ - 1)`
    --   `= N * [ (log N + 2 γ₀ - 1)(log A + γ₀) - ((log A)^2 / 2 + γ₁) ]`
    -- From Part 2 (`m ≤ M = N / A`): `N * ∑_{m ≤ M} d(m)/m - A * ∑_{m ≤ M} d(m)`
    --   `= N * [ (1/2) (log M)^2 + 2 γ₀ log M + γ₀^2 - 2 γ₁ ] - A * M * (log M + 2 γ₀ - 1)`
    --   With `A * M = N`, `log M = log N - log A`:
    --   Part 1 + Part 2 coeff of `N`:
    --   `[ (L + 2γ₀ - 1)(LA + γ₀) - LA^2/2 - γ₁ ] + [ (L - LA)^2/2 + 2γ₀(L - LA) + γ₀^2 - 2γ₁ - (L - LA + 2γ₀ - 1) ]`
    --   `= L*LA + γ₀ L + 2γ₀ LA + 2γ₀^2 - LA - γ₀ - LA^2/2 - γ₁`
    --   `  + L^2/2 - L*LA + LA^2/2 + 2γ₀ L - 2γ₀ LA + γ₀^2 - 2γ₁ - L + LA - 2γ₀ + 1`
    --   `= L^2/2 + (3γ₀ - 1) L + (3γ₀^2 - 3γ₀ - 3γ₁ + 1)`!!
    -- EVERY SINGLE `LA` AND `LA^2` TERM CANCELS IDENTICALLY BY `ring`!!
    refine ⟨200, by norm_num, fun M hM => ?_⟩
    let U := Nat.sqrt M
    have hU1 : 1 ≤ U := Nat.le_sqrt.mpr (by omega)
    have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU1
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hLM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM1
    have hU_le : (U : ℝ) ≤ Real.sqrt (M : ℝ) := by
      rw [Real.le_sqrt hUpos.le hMpos.le, sq]; exact_mod_cast Nat.sqrt_le M
    have hsqrt_le : Real.sqrt (M : ℝ) ≤ (U : ℝ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      have hlt := (Nat.lt_succ_sqrt M).le
      have : (M : ℝ) ≤ (((U + 1) * (U + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at this; linarith only [this]
    have hhyp_m : (∑ m ∈ Finset.Icc 1 M, scsTau2 m / (m : ℝ)) =
        2 * (∑ a ∈ Finset.Icc 1 U, (1 / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 (M / a), (1 / (b : ℝ))) -
        (∑ a ∈ Finset.Icc 1 U, (1 / (a : ℝ))) ^ 2 := by
      let S : Finset (ℕ × ℕ) := ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter (fun p => p.1 * p.2 ≤ M)
      have hS_eq : (∑ p ∈ S, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) = ∑ m ∈ Finset.Icc 1 M, scsTau2 m / (m : ℝ) := by
        have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.Icc 1 M)
          (g := fun p : ℕ × ℕ => p.1 * p.2) (f := fun p : ℕ × ℕ => (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)))
          (fun p hp => by
            obtain ⟨hpr, hle⟩ := Finset.mem_filter.mp hp
            obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
            exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Finset.mem_Icc.mp h1).1 (Finset.mem_Icc.mp h2).1, hle⟩)
        rw [← hfib]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
        have hcongr : (∑ p ∈ S.filter (fun p => p.1 * p.2 = m), (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) =
            ∑ _p ∈ S.filter (fun p => p.1 * p.2 = m), (1 : ℝ) / (m : ℝ) :=
          Finset.sum_congr rfl fun p hp => by
            have hmul : ((p.1 * p.2 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
            push_cast at hmul; rw [hmul]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hcard : (S.filter (fun p => p.1 * p.2 = m)).card = m.divisors.card := by
          refine Finset.card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun d hd => ?_)
          · obtain ⟨_, hmul⟩ := Finset.mem_filter.mp hp
            exact Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, by omega⟩
          · obtain ⟨hp1S, hm1'⟩ := Finset.mem_filter.mp hp₁
            obtain ⟨_, hm2'⟩ := Finset.mem_filter.mp hp₂
            have ha1 : 0 < p₁.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp1S).1).1).1
            exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left ha1 (by rw [hm1', ← hm2', heq]))
          · obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
            have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
            have hq1 : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd1
            have hdm : d * (m / d) = m := Nat.mul_div_cancel' hdvd
            exact ⟨(d, m / d), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_Icc.mpr ⟨hd1, (Nat.le_of_dvd (by omega) hdvd).trans hmM⟩,
               Finset.mem_Icc.mpr ⟨hq1, (Nat.div_le_self m d).trans hmM⟩⟩, hdm.le.trans hmM⟩, hdm⟩, rfl⟩
        rw [hcard]; rfl
      let S1 := S.filter (fun p => p.1 ≤ U)
      let S2 := S.filter (fun p => p.2 ≤ U)
      have hunion : S1 ∪ S2 = S := by
        ext p; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hp
          by_cases h1 : p.1 ≤ U
          · exact Or.inl ⟨hp, h1⟩
          · right; refine ⟨hp, ?_⟩; by_contra h2
            have hm := (Finset.mem_filter.mp hp).2
            have : (U + 1) * (U + 1) ≤ p.1 * p.2 := Nat.mul_le_mul (by omega) (by omega)
            exact not_lt_of_ge (this.trans hm) (Nat.lt_succ_sqrt M)
      have hinter : S1 ∩ S2 = Finset.Icc 1 U ×ˢ Finset.Icc 1 U := by
        ext p; simp only [S1, S2, S, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, _⟩, h1u⟩, ⟨_, h2u⟩⟩; exact ⟨⟨h1, h1u⟩, ⟨h2, h2u⟩⟩
        · rintro ⟨⟨h1, h1u⟩, ⟨h2, h2u⟩⟩
          have hU_le_M : U ≤ M := Nat.sqrt_le_self M
          have hm : p.1 * p.2 ≤ M := (Nat.mul_le_mul h1u h2u).trans (Nat.sqrt_le M)
          exact ⟨⟨⟨⟨⟨h1, h1u.trans hU_le_M⟩, ⟨h2, h2u.trans hU_le_M⟩⟩, hm⟩, h1u⟩,
            ⟨⟨⟨⟨h1, h1u.trans hU_le_M⟩, ⟨h2, h2u.trans hU_le_M⟩⟩, hm⟩, h2u⟩⟩
      have hS1_sum : (∑ p ∈ S1, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) =
          ∑ a ∈ Finset.Icc 1 U, (1 / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 (M / a), (1 / (b : ℝ)) := by
        have hfib := Finset.sum_fiberwise_of_maps_to (s := S1) (t := Finset.Icc 1 U)
          (g := Prod.fst) (f := fun p : ℕ × ℕ => (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)))
          (fun p hp => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).1,
            (Finset.mem_filter.mp hp).2⟩)
        rw [← hfib]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have haU : a ≤ U := (Finset.mem_Icc.mp ha).2
        have hU_le_M : U ≤ M := Nat.sqrt_le_self M
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun p _ => p.2) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun b hb => ?_) (fun p hp => ?_)
        · obtain ⟨hp1, hpa⟩ := Finset.mem_filter.mp hp
          have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
          have hb1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1).2).1
          rw [hpa] at hm
          exact Finset.mem_Icc.mpr ⟨hb1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hm)⟩
        · exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
        · obtain ⟨hb1, hbd⟩ := Finset.mem_Icc.mp hb
          have hm : a * b ≤ M := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hbd
          exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨ha1, haU.trans hU_le_M⟩, Finset.mem_Icc.mpr ⟨hb1, hbd.trans (Nat.div_le_self M a)⟩⟩,
            hm⟩, haU⟩, rfl⟩, rfl⟩
        · rw [(Finset.mem_filter.mp hp).2]; ring
      have hS2_sum : (∑ p ∈ S2, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) = ∑ p ∈ S1, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) := by
        refine Finset.sum_bij (fun p _ => p.swap) (fun p hp => ?_) (fun _ _ _ _ h => Prod.swap_injective h)
          (fun p hp => ?_) (fun p _ => by simp [mul_comm])
        · obtain ⟨hpS, h2u⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpr, hm⟩ := Finset.mem_filter.mp hpS
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, by rw [mul_comm]; exact hm⟩, h2u⟩
        · obtain ⟨hpS, h1u⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpr, hm⟩ := Finset.mem_filter.mp hpS
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
          exact ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, by rw [mul_comm]; exact hm⟩, h1u⟩,
            Prod.swap_swap p⟩
      have hinc := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := fun p : ℕ × ℕ => (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)))
      rw [hunion, hinter, hS2_sum, hS1_sum, hS_eq] at hinc
      have hsq_eq : (∑ p ∈ Finset.Icc 1 U ×ˢ Finset.Icc 1 U, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) =
          (∑ a ∈ Finset.Icc 1 U, (1 : ℝ) / (a : ℝ)) ^ 2 := by
        rw [Finset.sum_product, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [hsq_eq] at hinc; linarith only [hinc]
    -- Now substitute `harmonic_sum_asymp` and `harmonic_log_sum_asymp` into `hhyp_m`!
    have hlogU_le : Real.log (U : ℝ) ≤ Real.log (M : ℝ) / 2 := by
      rw [← Real.log_sqrt hMpos.le]; exact Real.log_le_log hUpos hU_le
    have hlogU_nn : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast hU1)
    have hlogU_err : |Real.log (U : ℝ) - Real.log (M : ℝ) / 2| ≤ 1 / (U : ℝ) := by
      rw [← Real.log_sqrt hMpos.le, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hUpos hU_le))]
      calc Real.log (Real.sqrt (M : ℝ)) - Real.log (U : ℝ)
          ≤ Real.log ((U : ℝ) + 1) - Real.log (U : ℝ) := by gcongr
        _ = Real.log (((U : ℝ) + 1) / (U : ℝ)) := (Real.log_div (by positivity) hUpos.ne').symm
        _ ≤ ((U : ℝ) + 1) / (U : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = 1 / (U : ℝ) := by field_simp [hUpos.ne']; ring
    have hinvU : 1 / (U : ℝ) ≤ 2 / Real.sqrt (M : ℝ) := by
      rw [div_le_div_iff₀ hUpos (Real.sqrt_pos.mpr hMpos)]
      have h1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU1
      linarith only [hsqrt_le, h1]
    have hgamma0_bd : 0 ≤ scsGamma0 ∧ scsGamma0 ≤ 1 := by
      refine ⟨tsum_nonneg fun n => (scsGamma0Term_bounds n).1, ?_⟩
      have h1 := harmonic_sum_asymp (N := 1) le_rfl
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one, Real.log_one, zero_add] at h1
      -- Wait: `h1` gives `|1 - γ₀| ≤ 2`, even tighter: `scsGamma0 ≤ ∑' n, 1/((n+1)(n+2)) = 1`!
      have htel : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) 1 := by
        rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by
          rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith))]
        have hp : ∀ K : ℕ, (∑ n ∈ Finset.range K, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) = 1 - 1 / ((K : ℝ) + 1) := fun K => by
          have := Finset.sum_range_sub' (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) K
          simp only [Nat.cast_zero, zero_add, div_one] at this
          rw [← this]; refine Finset.sum_congr rfl fun n _ => by push_cast; ring_nf
        simp_rw [hp]
        have hl : Tendsto (fun K : ℕ => (1 : ℝ) / ((K : ℝ) + 1)) atTop (𝓝 0) := by
          simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [sub_zero] using tendsto_const_nhds.sub hl
      calc scsGamma0 ≤ ∑' n : ℕ, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) :=
            summable_scsGamma0Term.tsum_le_tsum (fun n => (scsGamma0Term_bounds n).2.trans_eq
              (by field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 1).ne', (by positivity : (0 : ℝ) < (n : ℝ) + 2).ne']; ring))
              htel.summable
        _ = 1 := htel.tsum_eq
    -- Bound inner `∑_{b ≤ M/a} 1/b - (log(M/a) + γ₀)`!
    have hinner : |∑ a ∈ Finset.Icc 1 U, (1 / (a : ℝ)) *
        ((∑ b ∈ Finset.Icc 1 (M / a), (1 : ℝ) / (b : ℝ)) - (Real.log ((M : ℝ) / (a : ℝ)) + scsGamma0))| ≤
        8 / Real.sqrt (M : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc (∑ a ∈ Finset.Icc 1 U, |(1 / (a : ℝ)) *
              ((∑ b ∈ Finset.Icc 1 (M / a), (1 : ℝ) / (b : ℝ)) - (Real.log ((M : ℝ) / (a : ℝ)) + scsGamma0))|)
          ≤ ∑ a ∈ Finset.Icc 1 U, (1 / (a : ℝ)) * (6 * (a : ℝ) / (M : ℝ)) := Finset.sum_le_sum fun a ha => by
              have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
              have haU : a ≤ U := (Finset.mem_Icc.mp ha).2
              have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
              have haM : a ≤ M := haU.trans (Nat.sqrt_le_self M)
              have hMa1 : 1 ≤ M / a := Nat.div_pos haM ha1
              have hMa_pos : (0 : ℝ) < ((M / a : ℕ) : ℝ) := by exact_mod_cast hMa1
              have hMa_ge : (M : ℝ) / (2 * (a : ℝ)) ≤ ((M / a : ℕ) : ℝ) := by
                have hlt : M < (M / a + 1) * a := by
                  have := Nat.div_add_mod M a; have := Nat.mod_lt M (by omega : 0 < a); nlinarith
                have h1 : (M : ℝ) < (((M / a : ℕ) : ℝ) + 1) * (a : ℝ) := by
                  have : (M : ℝ) < (((M / a + 1) * a : ℕ) : ℝ) := by exact_mod_cast hlt
                  push_cast at this; linarith only [this]
                have h2 : (1 : ℝ) ≤ ((M / a : ℕ) : ℝ) := by exact_mod_cast hMa1
                rw [div_le_iff₀ (by positivity)]; nlinarith only [h1, h2, hapos]
              have hhm := harmonic_sum_asymp hMa1
              have hlog_fl : |Real.log ((M / a : ℕ) : ℝ) - Real.log ((M : ℝ) / (a : ℝ))| ≤ 2 * (a : ℝ) / (M : ℝ) := by
                have hle : ((M / a : ℕ) : ℝ) ≤ (M : ℝ) / (a : ℝ) := Nat.cast_div_le
                rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hMa_pos hle)),
                  ← Real.log_div (div_pos hMpos hapos).ne' hMa_pos.ne']
                have hlt : (M : ℝ) / (a : ℝ) ≤ ((M / a : ℕ) : ℝ) + 1 := by
                  have hltN : M < (M / a + 1) * a := by
                    calc M = a * (M / a) + M % a := (Nat.div_add_mod M a).symm
                      _ < a * (M / a) + a := Nat.add_lt_add_left (Nat.mod_lt M (by omega)) _
                      _ = (M / a + 1) * a := by ring
                  have : (M : ℝ) ≤ (((M / a + 1) * a : ℕ) : ℝ) := by exact_mod_cast hltN.le
                  push_cast at this; rw [div_le_iff₀ hapos]; linarith only [this]
                calc Real.log ((M : ℝ) / (a : ℝ) / ((M / a : ℕ) : ℝ))
                    ≤ ((M : ℝ) / (a : ℝ)) / ((M / a : ℕ) : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
                  _ ≤ 1 / ((M / a : ℕ) : ℝ) := by
                      have := div_le_div_of_nonneg_right hlt hMa_pos.le
                      rw [add_div, div_self hMa_pos.ne'] at this; linarith only [this]
                  _ ≤ 2 * (a : ℝ) / (M : ℝ) := by
                      have := one_div_le_one_div_of_le (by positivity) hMa_ge
                      refine this.trans_eq ?_; field_simp [hMpos.ne', hapos.ne']
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (a : ℝ))]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have h1 : 2 / ((M / a : ℕ) : ℝ) ≤ 4 * (a : ℝ) / (M : ℝ) := by
                have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) hMa_ge
                refine this.trans_eq ?_; field_simp [hMpos.ne', hapos.ne']; ring
              have htri' : |(∑ b ∈ Finset.Icc 1 (M / a), (1 : ℝ) / (b : ℝ)) - (Real.log ((M : ℝ) / (a : ℝ)) + scsGamma0)| ≤
                  |(∑ b ∈ Finset.Icc 1 (M / a), (1 : ℝ) / (b : ℝ)) - (Real.log ((M / a : ℕ) : ℝ) + scsGamma0)| +
                  |Real.log ((M / a : ℕ) : ℝ) - Real.log ((M : ℝ) / (a : ℝ))| := by
                have heq : (∑ b ∈ Finset.Icc 1 (M / a), (1 : ℝ) / (b : ℝ)) - (Real.log ((M : ℝ) / (a : ℝ)) + scsGamma0) =
                    ((∑ b ∈ Finset.Icc 1 (M / a), (1 : ℝ) / (b : ℝ)) - (Real.log ((M / a : ℕ) : ℝ) + scsGamma0)) +
                    (Real.log ((M / a : ℕ) : ℝ) - Real.log ((M : ℝ) / (a : ℝ))) := by ring
                rw [heq]; exact abs_add_le _ _
              rw [show 6 * (a : ℝ) / (M : ℝ) = 4 * (a : ℝ) / (M : ℝ) + 2 * (a : ℝ) / (M : ℝ) by ring]
              linarith only [htri', hhm, h1, hlog_fl]
        _ = (U : ℝ) * (6 / (M : ℝ)) := by
            have hcongr : (∑ a ∈ Finset.Icc 1 U, (1 / (a : ℝ)) * (6 * (a : ℝ) / (M : ℝ))) =
                ∑ _a ∈ Finset.Icc 1 U, (6 / (M : ℝ)) := Finset.sum_congr rfl fun a ha => by
              have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
              field_simp [hapos.ne']
            rw [hcongr, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        _ ≤ 6 / Real.sqrt (M : ℝ) := by
            calc (U : ℝ) * (6 / (M : ℝ)) ≤ Real.sqrt (M : ℝ) * (6 / (M : ℝ)) :=
                  mul_le_mul_of_nonneg_right hU_le (by positivity)
              _ = 6 / Real.sqrt (M : ℝ) := by
                  have hspos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
                  field_simp [hspos.ne', hMpos.ne']; rw [Real.sq_sqrt hMpos.le]
        _ ≤ 8 / Real.sqrt (M : ℝ) := by gcongr; norm_num
    -- Assemble `hhyp_m` via exact algebraic identity on `δ_H`, `δ_L`, `δ_U`, `E_in`!
    set H_U : ℝ := ∑ a ∈ Finset.Icc 1 U, (1 : ℝ) / (a : ℝ)
    set HL_U : ℝ := ∑ a ∈ Finset.Icc 1 U, Real.log (a : ℝ) / (a : ℝ)
    set E_in : ℝ := ∑ a ∈ Finset.Icc 1 U, (1 / (a : ℝ)) *
        ((∑ b ∈ Finset.Icc 1 (M / a), (1 : ℝ) / (b : ℝ)) - (Real.log ((M : ℝ) / (a : ℝ)) + scsGamma0))
    set δ_H : ℝ := H_U - (Real.log (U : ℝ) + scsGamma0)
    set δ_L : ℝ := HL_U - ((Real.log (U : ℝ)) ^ 2 / 2 + scsGamma1)
    set δ_U : ℝ := Real.log (U : ℝ) - Real.log (M : ℝ) / 2
    have hS_in : (∑ a ∈ Finset.Icc 1 U, (1 / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 (M / a), (1 : ℝ) / (b : ℝ)) =
        (Real.log (M : ℝ) + scsGamma0) * H_U - HL_U + E_in := by
      have hterm : ∀ a ∈ Finset.Icc 1 U,
          (1 / (a : ℝ)) * (Real.log ((M : ℝ) / (a : ℝ)) + scsGamma0) =
          (Real.log (M : ℝ) + scsGamma0) * (1 / (a : ℝ)) - Real.log (a : ℝ) / (a : ℝ) := fun a ha => by
        have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
        rw [Real.log_div hMpos.ne' hapos.ne']; ring
      have hsplit : E_in = (∑ a ∈ Finset.Icc 1 U, (1 / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 (M / a), (1 : ℝ) / (b : ℝ)) -
          ∑ a ∈ Finset.Icc 1 U, (1 / (a : ℝ)) * (Real.log ((M : ℝ) / (a : ℝ)) + scsGamma0) := by
        dsimp only [E_in]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      have hmain : (∑ a ∈ Finset.Icc 1 U, (1 / (a : ℝ)) * (Real.log ((M : ℝ) / (a : ℝ)) + scsGamma0)) =
          (Real.log (M : ℝ) + scsGamma0) * H_U - HL_U := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith only [hsplit, hmain]
    have halg : (∑ m ∈ Finset.Icc 1 M, scsTau2 m / (m : ℝ)) -
        ((1 / 2 : ℝ) * (Real.log (M : ℝ)) ^ 2 + 2 * scsGamma0 * Real.log (M : ℝ) + (scsGamma0 ^ 2 - 2 * scsGamma1)) =
        2 * E_in - 2 * δ_U ^ 2 + 2 * (Real.log (M : ℝ) - Real.log (U : ℝ)) * δ_H - δ_H ^ 2 - 2 * δ_L := by
      rw [hhyp_m, hS_in]
      have h1 : H_U = Real.log (U : ℝ) + scsGamma0 + δ_H := by dsimp only [δ_H]; ring
      have h2 : HL_U = (Real.log (U : ℝ)) ^ 2 / 2 + scsGamma1 + δ_L := by dsimp only [δ_L]; ring
      have h3 : Real.log (U : ℝ) = Real.log (M : ℝ) / 2 + δ_U := by dsimp only [δ_U]; ring
      rw [h1, h2, h3]; ring
    rw [halg]
    have hsqrtM_ge1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by rw [Real.one_le_sqrt]; exact hM1
    have hinv_sq : (1 / Real.sqrt (M : ℝ)) ^ 2 ≤ 1 / Real.sqrt (M : ℝ) := by
      rw [div_pow, one_pow, sq]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hMpos) (by nlinarith only [hsqrtM_ge1])
    have hdH : |δ_H| ≤ 4 / Real.sqrt (M : ℝ) := by
      calc |δ_H| ≤ 2 / (U : ℝ) := harmonic_sum_asymp hU1
        _ = 2 * (1 / (U : ℝ)) := by ring
        _ ≤ 2 * (2 / Real.sqrt (M : ℝ)) := mul_le_mul_of_nonneg_left hinvU (by norm_num)
        _ = 4 / Real.sqrt (M : ℝ) := by ring
    have hdL : |δ_L| ≤ 32 * (1 + Real.log (M : ℝ)) / Real.sqrt (M : ℝ) := by
      calc |δ_L| ≤ 16 * (1 + Real.log (U : ℝ)) / (U : ℝ) := harmonic_log_sum_asymp hU1
        _ = 16 * (1 + Real.log (U : ℝ)) * (1 / (U : ℝ)) := by ring
        _ ≤ 16 * (1 + Real.log (M : ℝ)) * (2 / Real.sqrt (M : ℝ)) :=
            mul_le_mul (by linarith only [hlogU_le, hLM]) hinvU (by positivity) (by positivity)
        _ = 32 * (1 + Real.log (M : ℝ)) / Real.sqrt (M : ℝ) := by ring
    have hdU : |δ_U| ≤ 2 / Real.sqrt (M : ℝ) := hlogU_err.trans hinvU
    have hdU_sq : δ_U ^ 2 ≤ 4 / Real.sqrt (M : ℝ) := by
      calc δ_U ^ 2 = |δ_U| ^ 2 := (sq_abs _).symm
        _ ≤ (2 / Real.sqrt (M : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdU 2
        _ = 4 * (1 / Real.sqrt (M : ℝ)) ^ 2 := by ring
        _ ≤ 4 * (1 / Real.sqrt (M : ℝ)) := mul_le_mul_of_nonneg_left hinv_sq (by norm_num)
        _ = 4 / Real.sqrt (M : ℝ) := by ring
    have hdH_sq : δ_H ^ 2 ≤ 16 / Real.sqrt (M : ℝ) := by
      calc δ_H ^ 2 = |δ_H| ^ 2 := (sq_abs _).symm
        _ ≤ (4 / Real.sqrt (M : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdH 2
        _ = 16 * (1 / Real.sqrt (M : ℝ)) ^ 2 := by ring
        _ ≤ 16 * (1 / Real.sqrt (M : ℝ)) := mul_le_mul_of_nonneg_left hinv_sq (by norm_num)
        _ = 16 / Real.sqrt (M : ℝ) := by ring
    have hLU : |Real.log (M : ℝ) - Real.log (U : ℝ)| ≤ Real.log (M : ℝ) := by
      rw [abs_of_nonneg (by linarith only [hlogU_le, hLM])]; linarith only [hlogU_nn]
    have htri5 : ∀ a b c d e : ℝ, |a - b + c - d - e| ≤ |a| + |b| + |c| + |d| + |e| := fun a b c d e => by
      linarith only [abs_sub (a - b + c - d) e, abs_sub (a - b + c) d, abs_add_le (a - b) c, abs_sub a b]
    refine (htri5 _ _ _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg δ_U), abs_of_nonneg (sq_nonneg δ_H)]
    have hterm_c : 2 * |Real.log (M : ℝ) - Real.log (U : ℝ)| * |δ_H| ≤ 8 * Real.log (M : ℝ) / Real.sqrt (M : ℝ) := by
      calc 2 * |Real.log (M : ℝ) - Real.log (U : ℝ)| * |δ_H|
          ≤ 2 * Real.log (M : ℝ) * (4 / Real.sqrt (M : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hLU (by norm_num)) hdH (abs_nonneg _) (by positivity)
        _ = 8 * Real.log (M : ℝ) / Real.sqrt (M : ℝ) := by ring
    have hnn_inv : 0 ≤ 1 / Real.sqrt (M : ℝ) := by positivity
    have hnn_log : 0 ≤ Real.log (M : ℝ) / Real.sqrt (M : ℝ) := by positivity
    have hrhs_rew : 200 * (1 + Real.log (M : ℝ)) / Real.sqrt (M : ℝ) =
        200 * (1 / Real.sqrt (M : ℝ)) + 200 * (Real.log (M : ℝ) / Real.sqrt (M : ℝ)) := by ring
    have h1' : 2 * |E_in| ≤ 16 * (1 / Real.sqrt (M : ℝ)) := by
      calc 2 * |E_in| ≤ 2 * (8 / Real.sqrt (M : ℝ)) := mul_le_mul_of_nonneg_left hinner (by norm_num)
        _ = 16 * (1 / Real.sqrt (M : ℝ)) := by ring
    have h2' : 2 * δ_U ^ 2 ≤ 8 * (1 / Real.sqrt (M : ℝ)) := by
      calc 2 * δ_U ^ 2 ≤ 2 * (4 / Real.sqrt (M : ℝ)) := mul_le_mul_of_nonneg_left hdU_sq (by norm_num)
        _ = 8 * (1 / Real.sqrt (M : ℝ)) := by ring
    have h3' : 2 * |Real.log (M : ℝ) - Real.log (U : ℝ)| * |δ_H| ≤ 8 * (Real.log (M : ℝ) / Real.sqrt (M : ℝ)) :=
      hterm_c.trans_eq (by ring)
    have h4' : δ_H ^ 2 ≤ 16 * (1 / Real.sqrt (M : ℝ)) := hdH_sq.trans_eq (by ring)
    have h5' : 2 * |δ_L| ≤ 64 * (1 / Real.sqrt (M : ℝ)) + 64 * (Real.log (M : ℝ) / Real.sqrt (M : ℝ)) := by
      have hrew : 32 * (1 + Real.log (M : ℝ)) / Real.sqrt (M : ℝ) =
          32 * (1 / Real.sqrt (M : ℝ)) + 32 * (Real.log (M : ℝ) / Real.sqrt (M : ℝ)) := by ring
      linarith only [hdL, hrew]
    linarith only [h1', h2', h3', h4', h5', hrhs_rew, hnn_inv, hnn_log]
  obtain ⟨C_dm, hCdm_pos, hCdm⟩ := hsum_d_over_m
  -- Bounds on `scsGamma0` and `scsGamma1` for finite `N < 8`!
  have hgamma0_bd : 0 ≤ scsGamma0 ∧ scsGamma0 ≤ 1 := by
    refine ⟨tsum_nonneg fun n => (scsGamma0Term_bounds n).1, ?_⟩
    have htel : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by
        rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith))]
      have hp : ∀ K : ℕ, (∑ n ∈ Finset.range K, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) = 1 - 1 / ((K : ℝ) + 1) := fun K => by
        have := Finset.sum_range_sub' (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) K
        simp only [Nat.cast_zero, zero_add, div_one] at this
        rw [← this]; refine Finset.sum_congr rfl fun n _ => by push_cast; ring_nf
      simp_rw [hp]
      have hl : Tendsto (fun K : ℕ => (1 : ℝ) / ((K : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using tendsto_const_nhds.sub hl
    calc scsGamma0 ≤ ∑' n : ℕ, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) :=
          summable_scsGamma0Term.tsum_le_tsum (fun n => (scsGamma0Term_bounds n).2.trans_eq
            (by field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 1).ne', (by positivity : (0 : ℝ) < (n : ℝ) + 2).ne']; ring))
            htel.summable
      _ = 1 := htel.tsum_eq
  have hgamma1_bd : |scsGamma1| ≤ 16 := by
    have h1 := harmonic_log_sum_asymp (N := 1) le_rfl
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.log_one, zero_div,
      sq, mul_zero, zero_add, div_one, zero_sub, abs_neg] at h1
    linarith only [h1]
  refine ⟨max (10000 : ℝ) (4 * C_dm + 1000), by positivity, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hLN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hN23_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hN1 (by norm_num)
  by_cases hN8 : N < 8
  · -- Finite range `1 ≤ N ≤ 7`: crude bound `≤ 10000 ≤ C_t3 * N^(2/3) * (1 + log N)`!
    have hN_le7 : (N : ℝ) ≤ 7 := by exact_mod_cast (by omega : N ≤ 7)
    have hlog7 : Real.log (N : ℝ) ≤ 7 := (Real.log_le_sub_one_of_pos hNpos).trans (by linarith only [hN_le7])
    have hsum_le : |∑ n ∈ Finset.Icc 1 N, scsTau3 n| ≤ 7 ^ 3 := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun n _ => by unfold scsTau3; exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]
      calc (∑ n ∈ Finset.Icc 1 N, scsTau3 n) ≤ ∑ _n ∈ Finset.Icc 1 N, (49 : ℝ) := Finset.sum_le_sum fun n hn => by
            have hn7 : n ≤ 7 := (Finset.mem_Icc.mp hn).2.trans (by omega)
            have hdiv_le : ∀ m : ℕ, m ≤ 7 → (m.divisors.card : ℝ) ≤ 7 := fun m hm => by
              by_cases hm0 : m = 0
              · rw [hm0]; simp
              · have hc : m.divisors.card ≤ m := by
                  have hsub : m.divisors ⊆ Finset.Icc 1 m := fun d hd =>
                    Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega),
                      Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
                  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
                exact_mod_cast hc.trans hm
            unfold scsTau3
            calc (∑ d ∈ n.divisors, (((n / d).divisors.card : ℕ) : ℝ))
                ≤ ∑ _d ∈ n.divisors, (7 : ℝ) := Finset.sum_le_sum fun d _ => hdiv_le (n / d) ((Nat.div_le_self n d).trans hn7)
              _ = (n.divisors.card : ℝ) * 7 := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 7 * 7 := mul_le_mul_of_nonneg_right (hdiv_le n hn7) (by norm_num)
              _ = 49 := by norm_num
        _ = (N : ℝ) * 49 := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        _ ≤ 7 * 49 := by linarith only [hN_le7]
        _ = 7 ^ 3 := by norm_num
    have hpoly_le : |(N : ℝ) * ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 +
        (3 * scsGamma0 - 1) * Real.log (N : ℝ) +
        (3 * scsGamma0 ^ 2 - 3 * scsGamma0 - 3 * scsGamma1 + 1))| ≤ 5000 := by
      rw [abs_mul, abs_of_pos hNpos]
      have ha1 : |3 * scsGamma0 - 1| ≤ 3 := by rw [abs_le]; constructor <;> linarith only [hgamma0_bd.1, hgamma0_bd.2]
      have ha0 : |3 * scsGamma0 ^ 2 - 3 * scsGamma0 - 3 * scsGamma1 + 1| ≤ 60 := by
        have h1 : scsGamma0 ^ 2 ≤ 1 := by nlinarith only [hgamma0_bd.1, hgamma0_bd.2]
        have h2 : |3 * scsGamma1| ≤ 48 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith only [hgamma1_bd]
        rw [abs_le] at h2 ⊢; constructor <;> nlinarith only [hgamma0_bd.1, hgamma0_bd.2, h1, h2.1, h2.2]
      have htri3 : |(1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 + (3 * scsGamma0 - 1) * Real.log (N : ℝ) +
          (3 * scsGamma0 ^ 2 - 3 * scsGamma0 - 3 * scsGamma1 + 1)| ≤ 110 := by
        have hsq : (Real.log (N : ℝ)) ^ 2 ≤ 49 := by nlinarith only [hLN, hlog7]
        have hmid : |(3 * scsGamma0 - 1) * Real.log (N : ℝ)| ≤ 21 := by
          rw [abs_mul, abs_of_nonneg hLN]; nlinarith only [ha1, hLN, hlog7]
        have htri : ∀ x y z : ℝ, |x + y + z| ≤ |x| + |y| + |z| := fun x y z =>
          (abs_add_le (x + y) z).trans (by linarith only [abs_add_le x y])
        refine (htri _ _ _).trans ?_
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2)]
        linarith only [hsq, hmid, ha0]
      nlinarith only [hN_le7, hNpos, htri3]
    have hdiff : |(∑ n ∈ Finset.Icc 1 N, scsTau3 n) - (N : ℝ) * ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 +
        (3 * scsGamma0 - 1) * Real.log (N : ℝ) +
        (3 * scsGamma0 ^ 2 - 3 * scsGamma0 - 3 * scsGamma1 + 1))| ≤ 10000 := by
      linarith only [abs_sub (∑ n ∈ Finset.Icc 1 N, scsTau3 n)
        ((N : ℝ) * ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 + (3 * scsGamma0 - 1) * Real.log (N : ℝ) +
          (3 * scsGamma0 ^ 2 - 3 * scsGamma0 - 3 * scsGamma1 + 1))), hsum_le, hpoly_le]
    calc _ ≤ (10000 : ℝ) := hdiff
      _ ≤ max (10000 : ℝ) (4 * C_dm + 1000) * 1 * 1 := by linarith only [le_max_left (10000 : ℝ) (4 * C_dm + 1000)]
      _ ≤ max (10000 : ℝ) (4 * C_dm + 1000) * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by
          gcongr; linarith only [hLN]
  · -- Main regime `N ≥ 8`: Dirichlet hyperbola at `A = ⌊N^(1/3)⌋₊ ≥ 2`, `M = N / A ≥ (1/2) N^(2/3)`!
    push Not at hN8
    let A : ℕ := ⌊(N : ℝ) ^ ((1 : ℝ) / 3)⌋₊
    let M : ℕ := N / A
    have hN13_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
      have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [← h8]; exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN8) (by norm_num)
    have hA2 : 2 ≤ A := Nat.le_floor hN13_ge2
    have hA1 : 1 ≤ A := by omega
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA1
    have hA_le_N13 : (A : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
    have hN13_lt_A1 : (N : ℝ) ^ ((1 : ℝ) / 3) < (A : ℝ) + 1 := Nat.lt_floor_add_one _
    have hA_ge_half : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (A : ℝ) := by
      have : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
      linarith only [hN13_lt_A1, this]
    have hAN : A ≤ N := by
      have h1 : (A : ℝ) ≤ (N : ℝ) := hA_le_N13.trans
        ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _))
      exact_mod_cast h1
    have hN13_mul_23 : (N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((2 : ℝ) / 3) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hNA_ge_N23 : (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) / (A : ℝ) := by
      rw [le_div_iff₀ hApos]
      calc (N : ℝ) ^ ((2 : ℝ) / 3) * (A : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left hA_le_N13 (by positivity)
        _ = (N : ℝ) := by rw [mul_comm]; exact hN13_mul_23
    have hNA_le_2N23 : (N : ℝ) / (A : ℝ) ≤ 2 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [div_le_iff₀ hApos]
      calc (N : ℝ) = 2 * (N : ℝ) ^ ((2 : ℝ) / 3) * ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3)) := by
            linarith only [hN13_mul_23]
        _ ≤ 2 * (N : ℝ) ^ ((2 : ℝ) / 3) * (A : ℝ) := mul_le_mul_of_nonneg_left hA_ge_half (by positivity)
    have hN23_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
      have h1 : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (N : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNpos.le]; congr 1; norm_num
      rw [← h1]; nlinarith only [hN13_ge2]
    have hM_le_NA : (M : ℝ) ≤ (N : ℝ) / (A : ℝ) := Nat.cast_div_le
    have hNA_le_M1 : (N : ℝ) / (A : ℝ) ≤ (M : ℝ) + 1 := by
      have hlt : N < (M + 1) * A := by
        calc N = A * (N / A) + N % A := (Nat.div_add_mod N A).symm
          _ < A * (N / A) + A := Nat.add_lt_add_left (Nat.mod_lt N (by omega)) _
          _ = (M + 1) * A := by dsimp only [M]; ring
      have h1 : (N : ℝ) ≤ (((M + 1) * A : ℕ) : ℝ) := by exact_mod_cast hlt.le
      push_cast at h1; rw [div_le_iff₀ hApos]; linarith only [h1]
    have hM_ge_half : (1 / 2 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (M : ℝ) := by
      linarith only [hNA_ge_N23, hNA_le_M1, hN23_ge4]
    have hM1 : 1 ≤ M := by
      have : (1 : ℝ) ≤ (M : ℝ) := by linarith only [hM_ge_half, hN23_ge4]
      exact_mod_cast this
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hM_le_N : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N A
    have hlogM_le : Real.log (M : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hMpos hM_le_N
    have hlogA_le : Real.log (A : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hApos (by exact_mod_cast hAN)
    have hlogA_nn : 0 ≤ Real.log (A : ℝ) := Real.log_nonneg (by exact_mod_cast hA1)
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
    -- Elementary helper: `∑_{a=1}^A 1 / √a ≤ 2 * √A` (telescoping `1/√a ≤ 2(√a - √(a-1))`)!
    have hsum_inv_sqrt : (∑ a ∈ Finset.Icc 1 A, (1 : ℝ) / Real.sqrt (a : ℝ)) ≤ 2 * Real.sqrt (A : ℝ) := by
      have hpt : ∀ a ∈ Finset.Icc 1 A, (1 : ℝ) / Real.sqrt (a : ℝ) ≤
          2 * (Real.sqrt (a : ℝ) - Real.sqrt ((a - 1 : ℕ) : ℝ)) := fun a ha => by
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
        have hspos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr hapos
        have hsub : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) ha1
        rw [hsub]
        have hsum_pos : 0 < Real.sqrt (a : ℝ) + Real.sqrt ((a : ℝ) - 1) := by positivity
        have hdiff_eq : (Real.sqrt (a : ℝ) - Real.sqrt ((a : ℝ) - 1)) * (Real.sqrt (a : ℝ) + Real.sqrt ((a : ℝ) - 1)) = 1 := by
          have : (Real.sqrt (a : ℝ)) ^ 2 - (Real.sqrt ((a : ℝ) - 1)) ^ 2 = 1 := by
            rw [Real.sq_sqrt hapos.le, Real.sq_sqrt (by linarith only [show (1 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha1])]; ring
          linarith only [this]
        have hle_sum : Real.sqrt (a : ℝ) + Real.sqrt ((a : ℝ) - 1) ≤ 2 * Real.sqrt (a : ℝ) := by
          have : Real.sqrt ((a : ℝ) - 1) ≤ Real.sqrt (a : ℝ) := Real.sqrt_le_sqrt (by linarith)
          linarith only [this]
        rw [div_le_iff₀ hspos]
        have h1 : 2 * (Real.sqrt (a : ℝ) - Real.sqrt ((a : ℝ) - 1)) * Real.sqrt (a : ℝ) ≥
            (Real.sqrt (a : ℝ) - Real.sqrt ((a : ℝ) - 1)) * (Real.sqrt (a : ℝ) + Real.sqrt ((a : ℝ) - 1)) := by
          have hnn : 0 ≤ Real.sqrt (a : ℝ) - Real.sqrt ((a : ℝ) - 1) :=
            sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
          nlinarith only [hle_sum, hnn]
        linarith only [h1, hdiff_eq]
      refine (Finset.sum_le_sum hpt).trans_eq ?_
      rw [← Finset.mul_sum]
      congr 1
      have htel : (∑ a ∈ Finset.Icc 1 A, (Real.sqrt (a : ℝ) - Real.sqrt ((a - 1 : ℕ) : ℝ))) =
          ∑ k ∈ Finset.range A, (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
        refine Finset.sum_bij (fun a _ => a - 1) (fun a ha => by
          have := Finset.mem_Icc.mp ha; exact Finset.mem_range.mpr (by omega))
          (fun a₁ ha₁ a₂ ha₂ h => by
            have := (Finset.mem_Icc.mp ha₁).1; have := (Finset.mem_Icc.mp ha₂).1; omega)
          (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
          (fun a ha => by
            have ha1 := (Finset.mem_Icc.mp ha).1
            have : a - 1 + 1 = a := by omega
            rw [this])
      rw [htel, Finset.sum_range_sub (fun k : ℕ => Real.sqrt (k : ℝ)) A]
      simp
    -- Bound Part 1: `∑_{a=1}^A ∑_{m=1}^{N/a} d(m)` vs `N * ((log N + 2 γ₀ - 1) * H_A - HL_A)`!
    set H_A : ℝ := ∑ a ∈ Finset.Icc 1 A, (1 : ℝ) / (a : ℝ)
    set HL_A : ℝ := ∑ a ∈ Finset.Icc 1 A, Real.log (a : ℝ) / (a : ℝ)
    have hP1 : |(∑ a ∈ Finset.Icc 1 A, ∑ m ∈ Finset.Icc 1 (N / a), scsTau2 m) -
        (N : ℝ) * ((Real.log (N : ℝ) + 2 * scsGamma0 - 1) * H_A - HL_A)| ≤
        50 * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by
      have hmain_rew : (N : ℝ) * ((Real.log (N : ℝ) + 2 * scsGamma0 - 1) * H_A - HL_A) =
          ∑ a ∈ Finset.Icc 1 A, ((N : ℝ) / (a : ℝ)) * (Real.log ((N : ℝ) / (a : ℝ)) + 2 * scsGamma0 - 1) := by
        rw [mul_sub, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
        rw [Real.log_div hNpos.ne' hapos.ne']; ring
      rw [hmain_rew, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ a ∈ Finset.Icc 1 A,
          |(∑ m ∈ Finset.Icc 1 (N / a), scsTau2 m) -
            ((N : ℝ) / (a : ℝ)) * (Real.log ((N : ℝ) / (a : ℝ)) + 2 * scsGamma0 - 1)| ≤
          20 * Real.sqrt (N : ℝ) * (1 / Real.sqrt (a : ℝ)) + (Real.log (N : ℝ) + 5) := fun a ha => by
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have haA : a ≤ A := (Finset.mem_Icc.mp ha).2
        have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
        have haN : a ≤ N := haA.trans hAN
        have hNa1 : 1 ≤ N / a := Nat.div_pos haN ha1
        have hNa_pos : (0 : ℝ) < ((N / a : ℕ) : ℝ) := by exact_mod_cast hNa1
        have hNa_le : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := Nat.cast_div_le
        have hNa_ge : (N : ℝ) / (a : ℝ) - 1 ≤ ((N / a : ℕ) : ℝ) := by
          have hlt : N < (N / a + 1) * a := by
            have := Nat.div_add_mod N a; have := Nat.mod_lt N (by omega : 0 < a); nlinarith
          have h1 : (N : ℝ) ≤ (((N / a + 1) * a : ℕ) : ℝ) := by exact_mod_cast hlt.le
          push_cast at h1; rw [sub_le_iff_le_add, div_le_iff₀ hapos]; linarith only [h1]
        have htau2 := sum_tau2_asymp hNa1
        have hsqrt_le : Real.sqrt ((N / a : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) * (1 / Real.sqrt (a : ℝ)) := by
          rw [mul_one_div, ← Real.sqrt_div hNpos.le]; exact Real.sqrt_le_sqrt hNa_le
        have hlog_err : |Real.log ((N / a : ℕ) : ℝ) - Real.log ((N : ℝ) / (a : ℝ))| ≤ 1 / ((N / a : ℕ) : ℝ) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hNa_pos hNa_le)),
            ← Real.log_div (div_pos hNpos hapos).ne' hNa_pos.ne']
          calc Real.log ((N : ℝ) / (a : ℝ) / ((N / a : ℕ) : ℝ))
              ≤ ((N : ℝ) / (a : ℝ)) / ((N / a : ℕ) : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
            _ ≤ 1 / ((N / a : ℕ) : ℝ) := by
                have h1 : (N : ℝ) / (a : ℝ) ≤ ((N / a : ℕ) : ℝ) + 1 := by linarith only [hNa_ge]
                have h2 := div_le_div_of_nonneg_right h1 hNa_pos.le
                rw [add_div, div_self hNa_pos.ne'] at h2; linarith only [h2]
        have hfl_diff : |((N / a : ℕ) : ℝ) * (Real.log ((N / a : ℕ) : ℝ) + 2 * scsGamma0 - 1) -
            ((N : ℝ) / (a : ℝ)) * (Real.log ((N : ℝ) / (a : ℝ)) + 2 * scsGamma0 - 1)| ≤ Real.log (N : ℝ) + 5 := by
          have hrew : ((N / a : ℕ) : ℝ) * (Real.log ((N / a : ℕ) : ℝ) + 2 * scsGamma0 - 1) -
              ((N : ℝ) / (a : ℝ)) * (Real.log ((N : ℝ) / (a : ℝ)) + 2 * scsGamma0 - 1) =
              ((N / a : ℕ) : ℝ) * (Real.log ((N / a : ℕ) : ℝ) - Real.log ((N : ℝ) / (a : ℝ))) +
              (((N / a : ℕ) : ℝ) - (N : ℝ) / (a : ℝ)) * (Real.log ((N : ℝ) / (a : ℝ)) + 2 * scsGamma0 - 1) := by ring
          rw [hrew]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos hNa_pos]
          have h1 : ((N / a : ℕ) : ℝ) * |Real.log ((N / a : ℕ) : ℝ) - Real.log ((N : ℝ) / (a : ℝ))| ≤ 1 :=
            (mul_le_mul_of_nonneg_left hlog_err hNa_pos.le).trans_eq (mul_one_div_cancel hNa_pos.ne')
          have h2 : |((N / a : ℕ) : ℝ) - (N : ℝ) / (a : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hNa_le, hNa_ge]
          have h3 : |Real.log ((N : ℝ) / (a : ℝ)) + 2 * scsGamma0 - 1| ≤ Real.log (N : ℝ) + 2 := by
            have hlog_nn : 0 ≤ Real.log ((N : ℝ) / (a : ℝ)) :=
              Real.log_nonneg ((one_le_div hapos).mpr (by exact_mod_cast haN))
            have hlog_le : Real.log ((N : ℝ) / (a : ℝ)) ≤ Real.log (N : ℝ) :=
              Real.log_le_log (by positivity) (div_le_self hNpos.le (by exact_mod_cast ha1))
            rw [abs_le]; constructor <;> linarith only [hlog_nn, hlog_le, hgamma0_bd.1, hgamma0_bd.2, hLN]
          have hprod : |((N / a : ℕ) : ℝ) - (N : ℝ) / (a : ℝ)| * |Real.log ((N : ℝ) / (a : ℝ)) + 2 * scsGamma0 - 1| ≤
              1 * (Real.log (N : ℝ) + 2) := mul_le_mul h2 h3 (abs_nonneg _) (by norm_num)
          linarith only [h1, hprod]
        have htri : |(∑ m ∈ Finset.Icc 1 (N / a), scsTau2 m) -
            ((N : ℝ) / (a : ℝ)) * (Real.log ((N : ℝ) / (a : ℝ)) + 2 * scsGamma0 - 1)| ≤
            |(∑ m ∈ Finset.Icc 1 (N / a), scsTau2 m) - ((N / a : ℕ) : ℝ) * (Real.log ((N / a : ℕ) : ℝ) + 2 * scsGamma0 - 1)| +
            |((N / a : ℕ) : ℝ) * (Real.log ((N / a : ℕ) : ℝ) + 2 * scsGamma0 - 1) -
              ((N : ℝ) / (a : ℝ)) * (Real.log ((N : ℝ) / (a : ℝ)) + 2 * scsGamma0 - 1)| := by
          have heq : (∑ m ∈ Finset.Icc 1 (N / a), scsTau2 m) -
              ((N : ℝ) / (a : ℝ)) * (Real.log ((N : ℝ) / (a : ℝ)) + 2 * scsGamma0 - 1) =
              ((∑ m ∈ Finset.Icc 1 (N / a), scsTau2 m) - ((N / a : ℕ) : ℝ) * (Real.log ((N / a : ℕ) : ℝ) + 2 * scsGamma0 - 1)) +
              (((N / a : ℕ) : ℝ) * (Real.log ((N / a : ℕ) : ℝ) + 2 * scsGamma0 - 1) -
                ((N : ℝ) / (a : ℝ)) * (Real.log ((N : ℝ) / (a : ℝ)) + 2 * scsGamma0 - 1)) := by ring
          rw [heq]; exact abs_add_le _ _
        linarith only [htri, htau2, hsqrt_le, hfl_diff]
      have hsqrt_NA : Real.sqrt (N : ℝ) * Real.sqrt (A : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
        calc Real.sqrt (N : ℝ) * Real.sqrt (A : ℝ)
            ≤ Real.sqrt (N : ℝ) * Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hA_le_N13) (Real.sqrt_nonneg _)
          _ = (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 6) := by
              rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; congr 2; norm_num
          _ = (N : ℝ) ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_add hNpos]; congr 1; norm_num
      have hA_le_N23 : (A : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) :=
        hA_le_N13.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
      calc (∑ a ∈ Finset.Icc 1 A, |(∑ m ∈ Finset.Icc 1 (N / a), scsTau2 m) -
              ((N : ℝ) / (a : ℝ)) * (Real.log ((N : ℝ) / (a : ℝ)) + 2 * scsGamma0 - 1)|)
          ≤ ∑ a ∈ Finset.Icc 1 A, (20 * Real.sqrt (N : ℝ) * (1 / Real.sqrt (a : ℝ)) + (Real.log (N : ℝ) + 5)) :=
            Finset.sum_le_sum hpt
        _ = 20 * Real.sqrt (N : ℝ) * (∑ a ∈ Finset.Icc 1 A, (1 : ℝ) / Real.sqrt (a : ℝ)) +
            (A : ℝ) * (Real.log (N : ℝ) + 5) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        _ ≤ 20 * Real.sqrt (N : ℝ) * (2 * Real.sqrt (A : ℝ)) + (N : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (N : ℝ) + 5) := by
            gcongr
        _ = 40 * (Real.sqrt (N : ℝ) * Real.sqrt (A : ℝ)) + (N : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (N : ℝ) + 5) := by ring
        _ ≤ 40 * (N : ℝ) ^ ((2 : ℝ) / 3) + (N : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (N : ℝ) + 5) := by linarith only [hsqrt_NA]
        _ ≤ 50 * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by nlinarith only [hN23_ge1, hLN]
    -- Replace `H_A`, `HL_A` in Part 1 main term!
    have hP1_main : |(N : ℝ) * ((Real.log (N : ℝ) + 2 * scsGamma0 - 1) * H_A - HL_A) -
        (N : ℝ) * ((Real.log (N : ℝ) + 2 * scsGamma0 - 1) * (Real.log (A : ℝ) + scsGamma0) -
          ((Real.log (A : ℝ)) ^ 2 / 2 + scsGamma1))| ≤
        40 * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by
      have hrew : (N : ℝ) * ((Real.log (N : ℝ) + 2 * scsGamma0 - 1) * H_A - HL_A) -
          (N : ℝ) * ((Real.log (N : ℝ) + 2 * scsGamma0 - 1) * (Real.log (A : ℝ) + scsGamma0) -
            ((Real.log (A : ℝ)) ^ 2 / 2 + scsGamma1)) =
          (N : ℝ) * (Real.log (N : ℝ) + 2 * scsGamma0 - 1) * (H_A - (Real.log (A : ℝ) + scsGamma0)) -
          (N : ℝ) * (HL_A - ((Real.log (A : ℝ)) ^ 2 / 2 + scsGamma1)) := by ring
      rw [hrew]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hNpos]
      have hN_div_A : (N : ℝ) / (A : ℝ) ≤ 2 * (N : ℝ) ^ ((2 : ℝ) / 3) := hNA_le_2N23
      have h1 : |Real.log (N : ℝ) + 2 * scsGamma0 - 1| ≤ 1 + Real.log (N : ℝ) := by
        rw [abs_le]; constructor <;> linarith only [hLN, hgamma0_bd.1, hgamma0_bd.2]
      have hHA := harmonic_sum_asymp hA1
      have hHLA := harmonic_log_sum_asymp hA1
      have hpart1 : (N : ℝ) * |Real.log (N : ℝ) + 2 * scsGamma0 - 1| * |H_A - (Real.log (A : ℝ) + scsGamma0)| ≤
          4 * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by
        calc _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) * (2 / (A : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 hNpos.le) hHA (abs_nonneg _) (by positivity)
          _ = 2 * ((N : ℝ) / (A : ℝ)) * (1 + Real.log (N : ℝ)) := by ring
          _ ≤ 2 * (2 * (N : ℝ) ^ ((2 : ℝ) / 3)) * (1 + Real.log (N : ℝ)) := by gcongr
          _ = 4 * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by ring
      have hpart2 : (N : ℝ) * |HL_A - ((Real.log (A : ℝ)) ^ 2 / 2 + scsGamma1)| ≤
          32 * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by
        calc _ ≤ (N : ℝ) * (16 * (1 + Real.log (A : ℝ)) / (A : ℝ)) := mul_le_mul_of_nonneg_left hHLA hNpos.le
          _ = 16 * ((N : ℝ) / (A : ℝ)) * (1 + Real.log (A : ℝ)) := by ring
          _ ≤ 16 * (2 * (N : ℝ) ^ ((2 : ℝ) / 3)) * (1 + Real.log (N : ℝ)) := by gcongr
          _ = 32 * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by ring
      nlinarith only [hpart1, hpart2, hN23_ge1, hLN]
    -- Bound Part 2: `∑_{m=1}^M d(m) * (⌊N/m⌋ - A)` vs `N * ((1/2) (log M)^2 + 2 γ₀ log M + γ₀^2 - 2 γ₁) - A * M * (log M + 2 γ₀ - 1)`!
    have hsum_dM : (∑ m ∈ Finset.Icc 1 M, scsTau2 m) ≤ 42 * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by
      have htm := sum_tau2_asymp hM1
      have hM_le2 : (M : ℝ) ≤ 2 * (N : ℝ) ^ ((2 : ℝ) / 3) := hM_le_NA.trans hNA_le_2N23
      have hsqrt_M : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
        rw [Real.sqrt_le_left hMpos.le]; nlinarith only [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM1]
      have h1 : (∑ m ∈ Finset.Icc 1 M, scsTau2 m) ≤ (M : ℝ) * (Real.log (M : ℝ) + 2 * scsGamma0 - 1) + 20 * Real.sqrt (M : ℝ) := by
        linarith only [(abs_le.mp htm).2]
      calc (∑ m ∈ Finset.Icc 1 M, scsTau2 m)
          ≤ (M : ℝ) * (Real.log (N : ℝ) + 1) + 20 * (M : ℝ) := by
            nlinarith only [h1, hMpos, hlogM_le, hgamma0_bd.2, hsqrt_M]
        _ = (M : ℝ) * (21 + Real.log (N : ℝ)) := by ring
        _ ≤ (2 * (N : ℝ) ^ ((2 : ℝ) / 3)) * (21 * (1 + Real.log (N : ℝ))) := by
            have h21 : 21 + Real.log (N : ℝ) ≤ 21 * (1 + Real.log (N : ℝ)) := by linarith only [hLN]
            exact mul_le_mul hM_le2 h21 (by positivity) (by positivity)
        _ = 42 * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by ring
    have hP2_fl : |(∑ m ∈ Finset.Icc 1 M, scsTau2 m * (((N / m : ℕ) : ℝ) - (A : ℝ))) -
        ((N : ℝ) * (∑ m ∈ Finset.Icc 1 M, scsTau2 m / (m : ℝ)) - (A : ℝ) * (∑ m ∈ Finset.Icc 1 M, scsTau2 m))| ≤
        42 * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by
      have hrew : (N : ℝ) * (∑ m ∈ Finset.Icc 1 M, scsTau2 m / (m : ℝ)) - (A : ℝ) * (∑ m ∈ Finset.Icc 1 M, scsTau2 m) =
          ∑ m ∈ Finset.Icc 1 M, scsTau2 m * ((N : ℝ) / (m : ℝ) - (A : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [hrew, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc (∑ m ∈ Finset.Icc 1 M, |scsTau2 m * (((N / m : ℕ) : ℝ) - (A : ℝ)) - scsTau2 m * ((N : ℝ) / (m : ℝ) - (A : ℝ))|)
          ≤ ∑ m ∈ Finset.Icc 1 M, scsTau2 m := Finset.sum_le_sum fun m hm => by
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
            have hnn : 0 ≤ scsTau2 m := by unfold scsTau2; exact Nat.cast_nonneg _
            have hfac : scsTau2 m * (((N / m : ℕ) : ℝ) - (A : ℝ)) - scsTau2 m * ((N : ℝ) / (m : ℝ) - (A : ℝ)) =
                scsTau2 m * (((N / m : ℕ) : ℝ) - (N : ℝ) / (m : ℝ)) := by ring
            rw [hfac, abs_mul, abs_of_nonneg hnn]
            have hle : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := Nat.cast_div_le
            have hge : (N : ℝ) / (m : ℝ) - 1 ≤ ((N / m : ℕ) : ℝ) := by
              have hlt : N < (N / m + 1) * m := by
                calc N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
                  _ < m * (N / m) + m := Nat.add_lt_add_left (Nat.mod_lt N (by omega)) _
                  _ = (N / m + 1) * m := by ring
              have h1 : (N : ℝ) ≤ (((N / m + 1) * m : ℕ) : ℝ) := by exact_mod_cast hlt.le
              push_cast at h1; rw [sub_le_iff_le_add, div_le_iff₀ hmpos]; linarith only [h1]
            have habs : |((N / m : ℕ) : ℝ) - (N : ℝ) / (m : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hle, hge]
            nlinarith only [hnn, habs]
        _ ≤ 42 * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := hsum_dM
    have hP2_asymp : |((N : ℝ) * (∑ m ∈ Finset.Icc 1 M, scsTau2 m / (m : ℝ)) - (A : ℝ) * (∑ m ∈ Finset.Icc 1 M, scsTau2 m)) -
        ((N : ℝ) * ((1 / 2 : ℝ) * (Real.log (M : ℝ)) ^ 2 + 2 * scsGamma0 * Real.log (M : ℝ) + (scsGamma0 ^ 2 - 2 * scsGamma1)) -
         (A : ℝ) * ((M : ℝ) * (Real.log (M : ℝ) + 2 * scsGamma0 - 1)))| ≤
        (2 * C_dm + 40) * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by
      have hrew : ((N : ℝ) * (∑ m ∈ Finset.Icc 1 M, scsTau2 m / (m : ℝ)) - (A : ℝ) * (∑ m ∈ Finset.Icc 1 M, scsTau2 m)) -
          ((N : ℝ) * ((1 / 2 : ℝ) * (Real.log (M : ℝ)) ^ 2 + 2 * scsGamma0 * Real.log (M : ℝ) + (scsGamma0 ^ 2 - 2 * scsGamma1)) -
           (A : ℝ) * ((M : ℝ) * (Real.log (M : ℝ) + 2 * scsGamma0 - 1))) =
          (N : ℝ) * ((∑ m ∈ Finset.Icc 1 M, scsTau2 m / (m : ℝ)) -
            ((1 / 2 : ℝ) * (Real.log (M : ℝ)) ^ 2 + 2 * scsGamma0 * Real.log (M : ℝ) + (scsGamma0 ^ 2 - 2 * scsGamma1))) -
          (A : ℝ) * ((∑ m ∈ Finset.Icc 1 M, scsTau2 m) - (M : ℝ) * (Real.log (M : ℝ) + 2 * scsGamma0 - 1)) := by ring
      rw [hrew]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hNpos, abs_of_pos hApos]
      have hsqrtM_ge : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ Real.sqrt (M : ℝ) := by
        rw [Real.le_sqrt (by positivity) hMpos.le]
        have hsq : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (N : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNpos.le]; congr 1; norm_num
        nlinarith only [hM_ge_half, hsq, hN23_ge1]
      have h1 : (N : ℝ) * |(∑ m ∈ Finset.Icc 1 M, scsTau2 m / (m : ℝ)) -
          ((1 / 2 : ℝ) * (Real.log (M : ℝ)) ^ 2 + 2 * scsGamma0 * Real.log (M : ℝ) + (scsGamma0 ^ 2 - 2 * scsGamma1))| ≤
          2 * C_dm * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by
        calc (N : ℝ) * _ ≤ (N : ℝ) * (C_dm * (1 + Real.log (M : ℝ)) / Real.sqrt (M : ℝ)) :=
              mul_le_mul_of_nonneg_left (hCdm M hM1) hNpos.le
          _ ≤ (N : ℝ) * (C_dm * (1 + Real.log (N : ℝ)) / ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3))) := by gcongr
          _ = 2 * C_dm * ((N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) * (1 + Real.log (N : ℝ)) := by ring
          _ = 2 * C_dm * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by
              have hdiv : (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) = (N : ℝ) ^ ((2 : ℝ) / 3) := by
                rw [div_eq_iff (by positivity : (N : ℝ) ^ ((1 : ℝ) / 3) ≠ 0), mul_comm]; exact hN13_mul_23.symm
              rw [hdiv]
      have h2 : (A : ℝ) * |(∑ m ∈ Finset.Icc 1 M, scsTau2 m) - (M : ℝ) * (Real.log (M : ℝ) + 2 * scsGamma0 - 1)| ≤
          40 * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by
        have hsqrtM_le : Real.sqrt (M : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [Real.sqrt_le_left (by positivity)]
          have hsq : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (N : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNpos.le]; congr 1; norm_num
          nlinarith only [hM_le_NA, hNA_le_2N23, hsq, hN23_ge1]
        calc (A : ℝ) * _ ≤ (A : ℝ) * (20 * Real.sqrt (M : ℝ)) := mul_le_mul_of_nonneg_left (sum_tau2_asymp hM1) hApos.le
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 3) * (20 * (2 * (N : ℝ) ^ ((1 : ℝ) / 3))) :=
              mul_le_mul hA_le_N13 (by linarith only [hsqrtM_le]) (by positivity) (by positivity)
          _ = 40 * ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by ring
          _ = 40 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNpos.le]; congr 2; norm_num
          _ ≤ 40 * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by nlinarith only [hN23_ge1, hLN]
      linarith only [h1, h2]
    -- Replace `A * M` by `N` and `log M` by `log N - log A` in Part 2 main term!
    have hP2_main : |((N : ℝ) * ((1 / 2 : ℝ) * (Real.log (M : ℝ)) ^ 2 + 2 * scsGamma0 * Real.log (M : ℝ) + (scsGamma0 ^ 2 - 2 * scsGamma1)) -
         (A : ℝ) * ((M : ℝ) * (Real.log (M : ℝ) + 2 * scsGamma0 - 1))) -
        ((N : ℝ) * ((1 / 2 : ℝ) * (Real.log (N : ℝ) - Real.log (A : ℝ)) ^ 2 +
          2 * scsGamma0 * (Real.log (N : ℝ) - Real.log (A : ℝ)) + (scsGamma0 ^ 2 - 2 * scsGamma1)) -
         (N : ℝ) * ((Real.log (N : ℝ) - Real.log (A : ℝ)) + 2 * scsGamma0 - 1))| ≤
        20 * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by
      set δ_M : ℝ := Real.log (M : ℝ) - (Real.log (N : ℝ) - Real.log (A : ℝ))
      have hδM : |δ_M| ≤ 2 / (N : ℝ) ^ ((2 : ℝ) / 3) := by
        have heq : δ_M = Real.log (M : ℝ) - Real.log ((N : ℝ) / (A : ℝ)) := by
          dsimp only [δ_M]; rw [Real.log_div hNpos.ne' hApos.ne']
        rw [heq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hMpos hM_le_NA)),
          ← Real.log_div (div_pos hNpos hApos).ne' hMpos.ne']
        calc Real.log ((N : ℝ) / (A : ℝ) / (M : ℝ))
            ≤ ((N : ℝ) / (A : ℝ)) / (M : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
          _ ≤ 1 / (M : ℝ) := by
              have h2 := div_le_div_of_nonneg_right hNA_le_M1 hMpos.le
              rw [add_div, div_self hMpos.ne'] at h2; linarith only [h2]
          _ ≤ 1 / ((1 / 2 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3)) := one_div_le_one_div_of_le (by positivity) hM_ge_half
          _ = 2 / (N : ℝ) ^ ((2 : ℝ) / 3) := by ring
      have hAM_diff : |(N : ℝ) - (A : ℝ) * (M : ℝ)| ≤ (A : ℝ) := by
        have h1 : (A : ℝ) * (M : ℝ) ≤ (N : ℝ) := by rw [mul_comm]; exact (le_div_iff₀ hApos).mp hM_le_NA
        have h2 : (N : ℝ) ≤ (A : ℝ) * (M : ℝ) + (A : ℝ) := by
          have := (div_le_iff₀ hApos).mp hNA_le_M1; linarith only [this]
        rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith only [h2]
      have hrew : ((N : ℝ) * ((1 / 2 : ℝ) * (Real.log (M : ℝ)) ^ 2 + 2 * scsGamma0 * Real.log (M : ℝ) + (scsGamma0 ^ 2 - 2 * scsGamma1)) -
           (A : ℝ) * ((M : ℝ) * (Real.log (M : ℝ) + 2 * scsGamma0 - 1))) -
          ((N : ℝ) * ((1 / 2 : ℝ) * (Real.log (N : ℝ) - Real.log (A : ℝ)) ^ 2 +
            2 * scsGamma0 * (Real.log (N : ℝ) - Real.log (A : ℝ)) + (scsGamma0 ^ 2 - 2 * scsGamma1)) -
           (N : ℝ) * ((Real.log (N : ℝ) - Real.log (A : ℝ)) + 2 * scsGamma0 - 1)) =
          (N : ℝ) * δ_M * ((1 / 2 : ℝ) * (Real.log (M : ℝ) + (Real.log (N : ℝ) - Real.log (A : ℝ))) + 2 * scsGamma0 - 1) +
          ((N : ℝ) - (A : ℝ) * (M : ℝ)) * (Real.log (M : ℝ) + 2 * scsGamma0 - 1) := by
        have hlm : Real.log (M : ℝ) = (Real.log (N : ℝ) - Real.log (A : ℝ)) + δ_M := by dsimp only [δ_M]; ring
        rw [hlm]; ring
      rw [hrew]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hNpos]
      have hfac1 : |(1 / 2 : ℝ) * (Real.log (M : ℝ) + (Real.log (N : ℝ) - Real.log (A : ℝ))) + 2 * scsGamma0 - 1| ≤
          1 + Real.log (N : ℝ) := by
        rw [abs_le]; constructor <;> linarith only [hlogM_nn, hlogM_le, hlogA_nn, hlogA_le, hgamma0_bd.1, hgamma0_bd.2, hLN]
      have hfac2 : |Real.log (M : ℝ) + 2 * scsGamma0 - 1| ≤ 1 + Real.log (N : ℝ) := by
        rw [abs_le]; constructor <;> linarith only [hlogM_nn, hlogM_le, hgamma0_bd.1, hgamma0_bd.2, hLN]
      have ht1 : (N : ℝ) * |δ_M| * |(1 / 2 : ℝ) * (Real.log (M : ℝ) + (Real.log (N : ℝ) - Real.log (A : ℝ))) + 2 * scsGamma0 - 1| ≤
          2 * (N : ℝ) ^ ((1 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by
        calc _ ≤ (N : ℝ) * (2 / (N : ℝ) ^ ((2 : ℝ) / 3)) * (1 + Real.log (N : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hδM hNpos.le) hfac1 (abs_nonneg _) (by positivity)
          _ = 2 * ((N : ℝ) / (N : ℝ) ^ ((2 : ℝ) / 3)) * (1 + Real.log (N : ℝ)) := by ring
          _ = 2 * (N : ℝ) ^ ((1 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by
              have hdiv : (N : ℝ) / (N : ℝ) ^ ((2 : ℝ) / 3) = (N : ℝ) ^ ((1 : ℝ) / 3) := by
                rw [div_eq_iff (by positivity : (N : ℝ) ^ ((2 : ℝ) / 3) ≠ 0)]; exact hN13_mul_23.symm
              rw [hdiv]
      have ht2 : |(N : ℝ) - (A : ℝ) * (M : ℝ)| * |Real.log (M : ℝ) + 2 * scsGamma0 - 1| ≤
          (N : ℝ) ^ ((1 : ℝ) / 3) * (1 + Real.log (N : ℝ)) :=
        mul_le_mul (hAM_diff.trans hA_le_N13) hfac2 (abs_nonneg _) (by positivity)
      have hN13_le_23 : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      nlinarith only [ht1, ht2, hN13_le_23, hLN, hN23_ge1]
    -- Final combination via exact cancellation of `log A` and `(log A)^2` by `ring`!
    have hcancel :
        (N : ℝ) * ((Real.log (N : ℝ) + 2 * scsGamma0 - 1) * (Real.log (A : ℝ) + scsGamma0) -
          ((Real.log (A : ℝ)) ^ 2 / 2 + scsGamma1)) +
        ((N : ℝ) * ((1 / 2 : ℝ) * (Real.log (N : ℝ) - Real.log (A : ℝ)) ^ 2 +
          2 * scsGamma0 * (Real.log (N : ℝ) - Real.log (A : ℝ)) + (scsGamma0 ^ 2 - 2 * scsGamma1)) -
         (N : ℝ) * ((Real.log (N : ℝ) - Real.log (A : ℝ)) + 2 * scsGamma0 - 1)) =
        (N : ℝ) * ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 +
          (3 * scsGamma0 - 1) * Real.log (N : ℝ) +
          (3 * scsGamma0 ^ 2 - 3 * scsGamma0 - 3 * scsGamma1 + 1)) := by ring
    rw [sum_tau3_hyperbola hA1 hAN, ← hcancel]
    set S1 := ∑ a ∈ Finset.Icc 1 A, ∑ m ∈ Finset.Icc 1 (N / a), scsTau2 m
    set M1a := (N : ℝ) * ((Real.log (N : ℝ) + 2 * scsGamma0 - 1) * H_A - HL_A)
    set M1b := (N : ℝ) * ((Real.log (N : ℝ) + 2 * scsGamma0 - 1) * (Real.log (A : ℝ) + scsGamma0) -
          ((Real.log (A : ℝ)) ^ 2 / 2 + scsGamma1))
    set S2 := ∑ m ∈ Finset.Icc 1 M, scsTau2 m * (((N / m : ℕ) : ℝ) - (A : ℝ))
    set M2a := (N : ℝ) * (∑ m ∈ Finset.Icc 1 M, scsTau2 m / (m : ℝ)) - (A : ℝ) * (∑ m ∈ Finset.Icc 1 M, scsTau2 m)
    set M2b := (N : ℝ) * ((1 / 2 : ℝ) * (Real.log (M : ℝ)) ^ 2 + 2 * scsGamma0 * Real.log (M : ℝ) + (scsGamma0 ^ 2 - 2 * scsGamma1)) -
         (A : ℝ) * ((M : ℝ) * (Real.log (M : ℝ) + 2 * scsGamma0 - 1))
    set M2c := (N : ℝ) * ((1 / 2 : ℝ) * (Real.log (N : ℝ) - Real.log (A : ℝ)) ^ 2 +
          2 * scsGamma0 * (Real.log (N : ℝ) - Real.log (A : ℝ)) + (scsGamma0 ^ 2 - 2 * scsGamma1)) -
         (N : ℝ) * ((Real.log (N : ℝ) - Real.log (A : ℝ)) + 2 * scsGamma0 - 1)
    have hsplit : (S1 + S2) - (M1b + M2c) = (S1 - M1a) + (M1a - M1b) + (S2 - M2a) + (M2a - M2b) + (M2b - M2c) := by ring
    rw [hsplit]
    have htri5 : ∀ a b c d e : ℝ, |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := fun a b c d e => by
      linarith only [abs_add_le (a + b + c + d) e, abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
    have htot : |(S1 - M1a) + (M1a - M1b) + (S2 - M2a) + (M2a - M2b) + (M2b - M2c)| ≤
        (2 * C_dm + 192) * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by
      refine (htri5 _ _ _ _ _).trans ?_
      dsimp only [S1, M1a, M1b, S2, M2a, M2b, M2c]
      have hsum_rhs :
          50 * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) +
          40 * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) +
          42 * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) +
          (2 * C_dm + 40) * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) +
          20 * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) =
          (2 * C_dm + 192) * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by ring
      linarith only [hP1, hP1_main, hP2_fl, hP2_asymp, hP2_main, hsum_rhs]
    have hCge : 2 * C_dm + 192 ≤ max (10000 : ℝ) (4 * C_dm + 1000) :=
      (by linarith only [hCdm_pos] : 2 * C_dm + 192 ≤ 4 * C_dm + 1000).trans (le_max_right _ _)
    calc |(S1 - M1a) + (M1a - M1b) + (S2 - M2a) + (M2a - M2b) + (M2b - M2c)|
        ≤ (2 * C_dm + 192) * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := htot
      _ ≤ max (10000 : ℝ) (4 * C_dm + 1000) * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by gcongr

end Bfi47Scs
