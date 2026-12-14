import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

theorem Conjectures.Goldbach.ExploreExceptionalSetDyadicToCumulativeTransfer : (letI := Classical.propDecidable;
∀ (K : ℕ) (C δ : ℝ) (E_dyad : ℕ → ℝ),
  1 ≤ K → 0 ≤ C → 0 < δ → δ < 1 →
  (∀ k ∈ Finset.Icc 1 K, 0 ≤ E_dyad k ∧ E_dyad k ≤ C * (((2 ^ k : ℕ) : ℝ) ^ δ)) →
  (∑ k ∈ Finset.Icc 1 K, E_dyad k) ≤
    (C / (1 - (2 : ℝ) ^ (-δ))) * (((2 ^ K : ℕ) : ℝ) ^ δ)) := by
  classical
  intro K C δ E hK hC hδ hδ1 hE
  let r : ℝ := (2 : ℝ) ^ δ
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hδ
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hp (k : ℕ) : (((2 ^ k : ℕ) : ℝ) ^ δ) = r ^ k := by
    dsimp [r]
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    norm_num
  have hs (n : ℕ) :
      (r - 1) * (∑ k ∈ Finset.Icc 1 n, C * r ^ k) =
        C * (r ^ (n + 1) - r) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      rw [mul_add, ih, pow_succ (r) (n + 1)]
      ring
  have hbound : (∑ k ∈ Finset.Icc 1 K, E k) ≤
      ∑ k ∈ Finset.Icc 1 K, C * r ^ k := by
    apply Finset.sum_le_sum
    intro k hk
    simpa only [hp k] using (hE k hk).2
  have hsum : (∑ k ∈ Finset.Icc 1 K, C * r ^ k) ≤
      C * r ^ (K + 1) / (r - 1) := by
    apply (le_div_iff₀ (sub_pos.mpr hr)).2
    have hh := hs K
    have hCr : 0 ≤ C * r := mul_nonneg hC hr0.le
    nlinarith
  have hq : (2 : ℝ) ^ (-δ) = r⁻¹ := by
    exact Real.rpow_neg (by norm_num) δ
  rw [hp K, hq]
  apply hbound.trans
  convert hsum using 1 <;> field_simp <;> ring
