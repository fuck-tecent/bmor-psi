import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleSquareCore
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleTailCount
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleTruncate
import Mathlib.Data.Nat.Log

namespace LiouvilleCorrelation
open Polynomial Finset LiouvilleTail LiouvilleSquare

variable {K : Type*} [Field K] [Fintype K]

/-- A test-weighted correlation on the coefficient vectors of monic polynomials. -/
noncomputable def weightedSum {L n : ℕ} (h : Fin L → K[X]) (w : (Fin n → K) → ℝ)
    (f : K[X] → ℤ) : ℝ :=
  ∑ c, w c * ∏ i, (f (P n c + h i) : ℝ)

private theorem root_bad_shift_bound {n B : ℕ} (h : K[X]) (hh : h.natDegree < n) :
    (∑ c : Fin n → K, if (root (P n c + h)).natDegree ≤ B then (0:ℝ) else 1) /
      (Fintype.card K : ℝ)^n ≤ (Fintype.card K : ℝ)⁻¹ ^ B / ((Fintype.card K : ℝ)-1) := by
  classical
  let s := univ.filter (fun c : Fin n → K => B < (root (P n c + h)).natDegree)
  have he : (∑ c : Fin n → K, if (root (P n c + h)).natDegree ≤ B then (0:ℝ) else 1) =
      (s.card : ℝ) := by
    rw [show (s.card : ℝ) = ∑ c : Fin n → K, if B < (root (P n c + h)).natDegree then 1 else 0
      from natCast_card_filter _ _]
    apply sum_congr rfl
    intro c _
    by_cases hx : (root (P n c + h)).natDegree ≤ B
    · simp [hx, not_lt.mpr hx]
    · simp [hx, lt_of_not_ge hx]
  rw [he]
  apply bad_shift s h hh
  intro c hc
  have hmon := (P_add_monic_degree n c h hh).1
  exact ⟨root (P n c + h), root_monic hmon, (mem_filter.mp hc).2, root_sq_dvd hmon⟩

/-- Uniform in bounded weights, the error of truncation is bounded by the sum of the
densities of the large-square events of the individual translates. -/
theorem truncation_bound {L n : ℕ} (h : Fin L → K[X]) (hh : ∀ i, (h i).natDegree < n)
    (B : ℕ) (w : (Fin n → K) → ℝ) (hw : ∀ c, |w c| ≤ 1) :
    |weightedSum h w lambda - weightedSum h w (truncated B)| / (Fintype.card K : ℝ)^n ≤
      (L:ℝ) * ((Fintype.card K : ℝ)⁻¹ ^ B / ((Fintype.card K : ℝ)-1)) := by
  classical
  let f (c : Fin n → K) (i : Fin L) : ℝ := lambda (P n c + h i)
  let small (c : Fin n → K) (i : Fin L) := (root (P n c + h i)).natDegree ≤ B
  have hf (c : Fin n → K) (i : Fin L) : |f c i| ≤ 1 := by
    dsimp [f]; exact_mod_cast abs_lambda_le_one (P n c + h i)
  have hcut := LiouvilleReduction.sum_cut_bound f small w hw hf
  have he (c : Fin n → K) (i : Fin L) : (truncated B (P n c + h i) : ℝ) =
      if small c i then f c i else 0 := by
    by_cases hx : small c i
    · simp only [hx, ↓reduceIte, truncated_eq_lambda hx]; rfl
    · simp only [hx, ↓reduceIte, truncated_eq_zero (lt_of_not_ge hx), Int.cast_zero]
  have hfull : |weightedSum h w lambda - weightedSum h w (truncated B)| ≤
      ∑ i, ∑ c, (if small c i then (0:ℝ) else 1) := by
    simpa only [weightedSum, he, f] using hcut
  apply (div_le_div_of_nonneg_right hfull (by positivity)).trans
  rw [sum_div]
  calc
    _ ≤ ∑ _i : Fin L, (Fintype.card K : ℝ)⁻¹ ^ B / ((Fintype.card K : ℝ)-1) :=
      sum_le_sum fun i _ => root_bad_shift_bound (h i) (hh i)
    _ = _ := by simp

/-- Twice the ceiling of the base-two logarithm gives an error at most `L/n²`. -/
theorem truncation_clog {L n : ℕ} (hn : 0 < n) (h : Fin L → K[X])
    (hh : ∀ i, (h i).natDegree < n) (w : (Fin n → K) → ℝ) (hw : ∀ c, |w c| ≤ 1) :
    |weightedSum h w lambda - weightedSum h w (truncated (2 * Nat.clog 2 n))| /
      (Fintype.card K : ℝ)^n ≤ (L:ℝ)/(n:ℝ)^2 := by
  let q : ℝ := Fintype.card K
  have hq : 2 ≤ q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card (α := K)
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q-1 := by linarith
  let j := Nat.clog 2 n
  have hnj : (n:ℝ) ≤ (2:ℝ)^j := by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) n
  have hpow : (n:ℝ)^2 ≤ q^(2*j) := by
    rw [Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hnj.trans (pow_le_pow_left₀ (by norm_num) hq j)) 2
  have hden : (n:ℝ)^2 ≤ q^(2*j)*(q-1) :=
    hpow.trans (le_mul_of_one_le_right (pow_nonneg hq0.le _) hq1)
  have hs : q⁻¹ ^ (2*j) / (q-1) ≤ 1/(n:ℝ)^2 := by
    rw [inv_pow, ← one_div, div_div]
    apply one_div_le_one_div_of_le (by positivity) hden
  exact (truncation_bound h hh (2*j) w hw).trans ((mul_le_mul_of_nonneg_left hs
    (Nat.cast_nonneg L)).trans_eq (by ring))

end LiouvilleCorrelation
