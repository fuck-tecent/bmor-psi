import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.Defs

/-
Candidate port from goldbach-frontier b9a1090c996159da138958e0939535a836e49d63.
Original authors and contributors; Apache-2.0. Exact inputs and source removals are bound in the adjacent manifest.
Isolated static candidate: no compilation or formal verification has been run.
-/


/-!
# Goldbach.ModelCount, part 1: counting

Correlations of the model `Λ*(m) = ∑_{d ∣ m, d ≤ Q0} w_d` are expanded into weighted counts of
integers in an interval satisfying two congruence conditions, and those counts are evaluated up
to a bounded error.  The outcome is that the three correlation sums (Goldbach count, shifted
pair count, mean square) equal `T · sing Q0 a + O((Q0·Wm)²)`, where `sing` is a quadratic form
in the weights (the truncated singular series, evaluated in part 2).
-/

namespace Goldbach.ModelCount

open Finset

/-! ## Residue classes in an interval -/

/-- A residue class modulo `L` has `(B - A)/L + θ`, `|θ| ≤ 1`, elements in `(A, B]`. -/
lemma gterm_nonneg (d1 d2 a : ℕ) : 0 ≤ gterm d1 d2 a := by
  unfold gterm
  split_ifs <;> positivity

lemma gterm_le_one (d1 d2 a : ℕ) (h1 : 0 < d1) (h2 : 0 < d2) : gterm d1 d2 a ≤ 1 := by
  unfold gterm
  have hpos : (0 : ℝ) < (d1 : ℝ) * d2 := by positivity
  rw [div_le_one hpos]
  split_ifs
  · have : Nat.gcd d1 d2 ≤ d1 * d2 :=
      (Nat.gcd_le_left d2 h1).trans (Nat.le_mul_of_pos_right d1 h2)
    exact_mod_cast this
  · exact hpos.le

lemma sum_count_bound (N n d1 d2 : ℕ) (hn1 : 1 ≤ n) (hnN : n ≤ N) (h1 : 0 < d1) (h2 : 0 < d2) :
    |((#(((Icc 1 N).filter (fun m => m < n ∧ n - m ≤ N)).filter
          (fun m => d1 ∣ m ∧ d2 ∣ n - m)) : ℕ) : ℝ)
      - (n : ℝ) * gterm d1 d2 n| ≤ 2 := by
  have hset : ((Icc 1 N).filter (fun m => m < n ∧ n - m ≤ N)).filter
        (fun m => d1 ∣ m ∧ d2 ∣ n - m)
      = {x ∈ Ioc 0 (n - 1) | x ≡ 0 [MOD d1] ∧ x ≡ n [MOD d2]} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hm1, _⟩, hmn, _⟩, hd1, hd2⟩
      exact ⟨⟨by omega, by omega⟩, Nat.modEq_zero_iff_dvd.mpr hd1,
        (Nat.modEq_iff_dvd' hmn.le).mpr hd2⟩
    · rintro ⟨⟨hm0, hmn⟩, hd1, hd2⟩
      have hmn' : m ≤ n := by omega
      exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, Nat.modEq_zero_iff_dvd.mp hd1,
        (Nat.modEq_iff_dvd' hmn').mp hd2⟩
  rw [hset]
  have hb := card_pair_bound 0 (n - 1) d1 d2 n h1 h2 (Nat.zero_le _)
  have hG0 := gterm_nonneg d1 d2 n
  have hG1 := gterm_le_one d1 d2 n h1 h2
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
  rw [hcast, Nat.cast_zero, sub_zero] at hb
  rw [abs_le] at hb ⊢
  constructor <;> nlinarith [hb.1, hb.2]

/-- Shifted pair count: `m ∈ [1, N-h]`, `d₁ ∣ m`, `d₂ ∣ m + h`. -/
lemma l2_count_bound (N d1 d2 : ℕ) (h1 : 0 < d1) (h2 : 0 < d2) :
    |((#((Icc 1 N).filter (fun m => d1 ∣ m ∧ d2 ∣ m)) : ℕ) : ℝ)
      - (N : ℝ) * gterm d1 d2 0| ≤ 1 := by
  have hset : (Icc 1 N).filter (fun m => d1 ∣ m ∧ d2 ∣ m)
      = {x ∈ Ioc 0 N | x ≡ 0 [MOD d1] ∧ x ≡ 0 [MOD d2]} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.modEq_zero_iff_dvd]
    constructor
    · rintro ⟨⟨hm1, hmN⟩, hd⟩
      exact ⟨⟨by omega, hmN⟩, hd⟩
    · rintro ⟨⟨hm0, hmN⟩, hd⟩
      exact ⟨⟨by omega, hmN⟩, hd⟩
  rw [hset]
  have hb := card_pair_bound 0 N d1 d2 0 h1 h2 (Nat.zero_le _)
  rw [Nat.cast_zero, sub_zero] at hb
  exact hb

/-! ## Expansion of correlations -/

/-- A correlation of two divisor sums is a weighted count. -/
lemma model_norm_sq (Q0 m : ℕ) : ‖model Q0 m‖ ^ 2 = modelR Q0 m * modelR Q0 m := by
  unfold model
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two]

/-- The model's Goldbach count is `n · sing Q0 n + O((Q0 Wm)²)`. -/
theorem addCount_model_approx (Q0 N n : ℕ) (Wm : ℝ) (hW : ∀ d, |modelWeight Q0 d| ≤ Wm)
    (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    |(addCount (model Q0) (model Q0) N n).re - (n : ℝ) * sing Q0 n|
      ≤ 2 * ((Q0 : ℝ) * Wm) ^ 2 := by
  have hexp : (addCount (model Q0) (model Q0) N n).re =
      ∑ d1 ∈ Icc 1 Q0, ∑ d2 ∈ Icc 1 Q0, modelWeight Q0 d1 * modelWeight Q0 d2 *
        ((#(((Icc 1 N).filter (fun m => m < n ∧ n - m ≤ N)).filter
          (fun m => d1 ∣ m ∧ d2 ∣ n - m)) : ℕ) : ℝ) := by
    rw [addCount_model_re]
    exact pair_expand _ (Icc 1 Q0) (fun m => m) (fun m => n - m) (modelWeight Q0)
  rw [hexp]
  unfold sing
  refine (quad_error (Icc 1 Q0) (modelWeight Q0)
    (fun d1 d2 => ((#(((Icc 1 N).filter (fun m => m < n ∧ n - m ≤ N)).filter
          (fun m => d1 ∣ m ∧ d2 ∣ n - m)) : ℕ) : ℝ))
    (fun d1 d2 => gterm d1 d2 n) (n : ℝ) 2 ?_).trans ?_
  · intro d1 hd1 d2 hd2
    exact sum_count_bound N n d1 d2 hn1 hnN (Finset.mem_Icc.mp hd1).1 (Finset.mem_Icc.mp hd2).1
  · exact mul_le_mul_of_nonneg_left (sq_sum_abs_weight_le Q0 Wm hW) (by norm_num)

/-- The model's shifted pair count is `(N - h) · sing Q0 h + O((Q0 Wm)²)`. -/
theorem model_l2_approx (Q0 N : ℕ) (Wm : ℝ) (hW : ∀ d, |modelWeight Q0 d| ≤ Wm) :
    |∑ m ∈ Icc 1 N, ‖model Q0 m‖ ^ 2 - (N : ℝ) * sing Q0 0| ≤ 1 * ((Q0 : ℝ) * Wm) ^ 2 := by
  have hexp : ∑ m ∈ Icc 1 N, ‖model Q0 m‖ ^ 2 =
      ∑ d1 ∈ Icc 1 Q0, ∑ d2 ∈ Icc 1 Q0, modelWeight Q0 d1 * modelWeight Q0 d2 *
        ((#((Icc 1 N).filter (fun m => d1 ∣ m ∧ d2 ∣ m)) : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl fun m _ => model_norm_sq Q0 m]
    exact pair_expand _ (Icc 1 Q0) (fun m => m) (fun m => m) (modelWeight Q0)
  rw [hexp]
  unfold sing
  refine (quad_error (Icc 1 Q0) (modelWeight Q0)
    (fun d1 d2 => ((#((Icc 1 N).filter (fun m => d1 ∣ m ∧ d2 ∣ m)) : ℕ) : ℝ))
    (fun d1 d2 => gterm d1 d2 0) (N : ℝ) 1 ?_).trans ?_
  · intro d1 hd1 d2 hd2
    exact l2_count_bound N d1 d2 (Finset.mem_Icc.mp hd1).1 (Finset.mem_Icc.mp hd2).1
  · exact mul_le_mul_of_nonneg_left (sq_sum_abs_weight_le Q0 Wm hW) (by norm_num)

end Goldbach.ModelCount
