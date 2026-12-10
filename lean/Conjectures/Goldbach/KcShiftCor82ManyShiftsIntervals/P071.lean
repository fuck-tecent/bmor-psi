import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P055

/- Original component Conjectures.Goldbach.KcOmegaSatheTarget.TIMain.EulerId.
Source SHA256 d2090073cea04704aea67511787ee43d0c8f62a3a247020f94054604929f89fa; Git blob e96df94515066ad436bbe364c4ee762d2c7f0e35.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# `V · E = S(N; m) + O(…)`: the local factors of the main term (KOTM)
-/

namespace KcSatheTarget
namespace TIM

noncomputable section

open Finset Filter
open scoped BigOperators Classical Topology

/-- the factors of `C₂` -/
def tC (n : ℕ) : ℝ := if Nat.Prime n ∧ 2 < n then 1 - 1 / ((n:ℝ) - 1) ^ 2 else 1

lemma C2_eq_tprod : C2 = ∏' n, tC n := rfl

lemma tC_bounds (n : ℕ) : 0 ≤ tC n ∧ tC n ≤ 1 := by
  unfold tC
  split_ifs with h
  · have h3 : (3:ℝ) ≤ n := by exact_mod_cast h.2
    have h4 : (4:ℝ) ≤ ((n:ℝ) - 1) ^ 2 := by nlinarith
    have h5 : 1 / ((n:ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    have h6 : 0 ≤ 1 / ((n:ℝ) - 1) ^ 2 := by positivity
    constructor <;> linarith
  · norm_num

lemma one_sub_tC_le (n : ℕ) (hn : 3 ≤ n) :
    1 - tC n ≤ 1 / ((n:ℝ) - 2) - 1 / ((n:ℝ) - 1) := by
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have e : 1 / ((n:ℝ) - 2) - 1 / ((n:ℝ) - 1) = 1 / (((n:ℝ) - 2) * ((n:ℝ) - 1)) := by
    rw [div_sub_div _ _ (by linarith) (by linarith)]; congr 1; ring
  rw [e]
  unfold tC
  split_ifs
  · have : 1 / ((n:ℝ) - 1) ^ 2 ≤ 1 / (((n:ℝ) - 2) * ((n:ℝ) - 1)) :=
      one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    linarith
  · simp only [sub_self]
    have : (0:ℝ) < ((n:ℝ) - 2) * ((n:ℝ) - 1) := by nlinarith
    positivity

lemma tC_multipliable : Multipliable tC := by
  have hf : Summable (fun n : ℕ => tC n - 1) := by
    refine Summable.of_norm_bounded ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 4)
      (fun n => ?_)
    unfold tC
    split_ifs with h
    · have h3 : (3:ℝ) ≤ n := by exact_mod_cast h.2
      rw [show 1 - 1 / ((n:ℝ) - 1) ^ 2 - 1 = -(1 / ((n:ℝ) - 1) ^ 2) by ring, norm_neg,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [show (4:ℝ) * ((n:ℝ) ^ 2)⁻¹ = 1 / ((n:ℝ) ^ 2 / 4) by field_simp]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    · simp only [sub_self, norm_zero]; positivity
  have := Real.multipliable_one_add_of_summable hf
  simpa using this

/-- truncated products of `C₂` beyond `Z` -/
lemma trunc_tC (Z : ℕ) (hZ : 3 ≤ Z) (n : ℕ) (hn : Z + 1 ≤ n) :
    (∏ k ∈ range (Z + 1), tC k) * (1 - 1 / ((Z:ℝ) - 1) + 1 / ((n:ℝ) - 2)) ≤
      ∏ k ∈ range n, tC k ∧ ∏ k ∈ range n, tC k ≤ ∏ k ∈ range (Z + 1), tC k := by
  set C := ∏ k ∈ range (Z + 1), tC k
  have hC0 : 0 ≤ C := prod_nonneg fun k _ => (tC_bounds k).1
  have hZ3 : (3:ℝ) ≤ Z := by exact_mod_cast hZ
  induction n, hn using Nat.le_induction with
  | base =>
    push_cast
    constructor
    · apply le_of_eq; rw [show (Z:ℝ) + 1 - 2 = Z - 1 by ring]; ring
    · exact le_rfl
  | succ n hn ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [prod_range_succ]
    have hn3 : 3 ≤ n := by omega
    have hn' : (Z:ℝ) + 1 ≤ n := by exact_mod_cast hn
    have ht := tC_bounds n
    have hd := one_sub_tC_le n hn3
    have hPn0 : 0 ≤ ∏ k ∈ range n, tC k := prod_nonneg fun k _ => (tC_bounds k).1
    have ha1 : 1 / ((n:ℝ) - 2) ≤ 1 / ((Z:ℝ) - 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have ha2 : 1 / ((Z:ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have ha3 : 0 ≤ 1 / ((n:ℝ) - 2) := by
      have : (0:ℝ) < (n:ℝ) - 2 := by linarith
      positivity
    set a := 1 - 1 / ((Z:ℝ) - 1) + 1 / ((n:ℝ) - 2)
    have ha0 : 0 ≤ a := by linarith
    have ha1' : a ≤ 1 := by linarith
    constructor
    · push_cast
      have e : (n:ℝ) + 1 - 2 = (n:ℝ) - 1 := by ring
      rw [e]
      calc C * (1 - 1 / ((Z:ℝ) - 1) + 1 / ((n:ℝ) - 1)) ≤ C * (a * tC n) := by
            apply mul_le_mul_of_nonneg_left _ hC0
            nlinarith
        _ = (C * a) * tC n := by ring
        _ ≤ (∏ k ∈ range n, tC k) * tC n := mul_le_mul_of_nonneg_right ih1 ht.1
    · calc (∏ k ∈ range n, tC k) * tC n ≤ (∏ k ∈ range n, tC k) * 1 :=
            mul_le_mul_of_nonneg_left ht.2 hPn0
        _ ≤ C := by linarith

lemma C2_bounds (Z : ℕ) (hZ : 3 ≤ Z) :
    (∏ k ∈ range (Z + 1), tC k) * (1 - 1 / ((Z:ℝ) - 1)) ≤ C2 ∧ C2 ≤ ∏ k ∈ range (Z + 1), tC k := by
  have ht := tC_multipliable.hasProd.tendsto_prod_nat
  rw [← C2_eq_tprod] at ht
  have hev : ∀ᶠ n in atTop, Z + 1 ≤ n := eventually_ge_atTop _
  have hC0 : 0 ≤ ∏ k ∈ range (Z + 1), tC k := prod_nonneg fun k _ => (tC_bounds k).1
  constructor
  · refine ge_of_tendsto ht (hev.mono fun n hn => ?_)
    have h := (trunc_tC Z hZ n hn).1
    have : 0 ≤ 1 / ((n:ℝ) - 2) := by
      have : (Z:ℝ) + 1 ≤ n := by exact_mod_cast hn
      have h3 : (3:ℝ) ≤ Z := by exact_mod_cast hZ
      have : (0:ℝ) < (n:ℝ) - 2 := by linarith
      positivity
    nlinarith
  · exact le_of_tendsto ht (hev.mono fun n hn => (trunc_tC Z hZ n hn).2)

end

end TIM
end KcSatheTarget

end SourcePart001

