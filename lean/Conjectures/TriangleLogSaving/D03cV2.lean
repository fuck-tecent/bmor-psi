import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Filter
open Finset
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem Conjectures.TriangleLogSaving.D03cV2 : (∀ (f : ℕ → ℝ) (φ : ℝ → ℝ) (C0 : ℝ),
  (∀ n : ℕ, 0 ≤ f n) →
  0 < C0 →
  (∀ order : ℕ, ContDiff ℝ order φ) →
  (∀ x : ℝ, 0 ≤ φ x ∧ φ x ≤ 1) →
  (∀ x : ℝ, (5 / 4 : ℝ) ≤ x → x ≤ (7 / 4 : ℝ) → φ x = 1) →
  (∀ x : ℝ, x < 1 ∨ 2 < x → φ x = 0) →
  (∀ Y : ℝ, 2 ≤ Y →
    (∑' n : ℕ,
      φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
        f (n + 1) / ((n + 1 : ℕ) : ℝ)) ≤ C0 * Real.log Y) →
  (∀ lam : ℝ, 0 < lam →
    ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      (∑ n ∈ (Finset.Icc 2 X).filter (fun n => lam < f n),
        (1 : ℝ) / (n : ℝ)) / Real.log (X : ℝ) ≤ 10 * C0 / lam) ∧
  (∀ ω : ℕ → ℝ, Filter.Tendsto ω Filter.atTop Filter.atTop →
    Filter.Tendsto
      (fun X : ℕ =>
        (∑ n ∈ (Finset.Icc 2 X).filter (fun n => ω n < f n),
          (1 : ℝ) / (n : ℝ)) / Real.log (X : ℝ))
      Filter.atTop (nhds 0))) := by
  classical
  intro f φ C0 hf hC _ hφ hplate hzero havg
  let a : ℕ → ℝ := fun n => f n / (n : ℝ)
  have ha (n : ℕ) : 0 ≤ a n := div_nonneg (hf n) (Nat.cast_nonneg _)
  have block (Y : ℝ) (hY : 2 ≤ Y) (S : Finset ℕ)
      (hS : ∀ n ∈ S, 2 ≤ n ∧ 5 / 4 ≤ Real.log (n : ℝ) / Real.log Y ∧
        Real.log (n : ℝ) / Real.log Y ≤ 7 / 4) :
      ∑ n ∈ S, a n ≤ C0 * Real.log Y := by
    let g : ℕ → ℝ := fun i =>
      φ (Real.log ((i+1 : ℕ) : ℝ) / Real.log Y) * f (i+1) / ((i+1 : ℕ) : ℝ)
    obtain ⟨M, hM⟩ := exists_nat_gt (Y^2)
    have hg : Summable g := by
      apply summable_of_ne_finset_zero (s := range M)
      intro i hi
      have hl : 2 < Real.log ((i+1 : ℕ) : ℝ) / Real.log Y := by
        apply (lt_div_iff₀ (Real.log_pos (by linarith : 1 < Y))).2
        have hx : Y^2 < ((i+1 : ℕ) : ℝ) := by
          apply lt_of_lt_of_le hM
          exact_mod_cast (show M ≤ i + 1 by simp only [mem_range] at hi; omega)
        have hu := Real.log_lt_log (by nlinarith : 0 < Y^2) hx
        rw [Real.log_pow, Nat.cast_ofNat] at hu
        exact hu
      dsimp [g]
      rw [hzero _ (Or.inr hl), zero_mul, zero_div]
    calc
      ∑ n ∈ S, a n = ∑ i ∈ S.image (fun n => n - 1), g i := by
        rw [sum_image]
        · apply sum_congr rfl
          intro n hn
          obtain ⟨hn2, h1, h2⟩ := hS n hn
          dsimp [g, a]
          rw [Nat.sub_add_cancel (by omega : 1 ≤ n), hplate _ h1 h2, one_mul]
        · intro i hi j hj he
          have hi' := (hS i hi).1
          have hj' := (hS j hj).1
          dsimp at he
          omega
      _ ≤ ∑' i, g i := hg.sum_le_tsum _ fun i _ =>
        div_nonneg (mul_nonneg (hφ _).1 (hf _)) (Nat.cast_nonneg _)
      _ ≤ _ := havg Y hY
  let B := ∑ n ∈ Icc 2 3, a n
  have mass (X : ℕ) : ∑ n ∈ Icc 2 X, a n ≤ B + 4 * C0 * Real.log X := by
    induction X using Nat.strong_induction_on with
    | ind X ih =>
      by_cases hX : X ≤ 3
      · apply le_trans (b := B)
        · exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hX) (fun n _ _ => ha n)
        · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))
      have hx4 : (2:ℝ)^2 ≤ X := by norm_num; exact_mod_cast (show 4 ≤ X by omega)
      have hx : 0 < (X : ℝ) := by linarith
      have hx1 : 0 < Real.log X := Real.log_pos (by linarith)
      let Y := Real.exp (2 / 3 * Real.log X)
      let Z := ⌊Real.exp (5 / 6 * Real.log X)⌋₊
      have hY : 2 ≤ Y := by
        have ht := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) hx4
        rw [Real.log_pow, Nat.cast_ofNat] at ht
        exact (Real.log_le_log_iff (by norm_num) (Real.exp_pos _)).mp
          (by rw [Real.log_exp]; linarith)
      have hZ : Z < X := by
        apply (Nat.floor_lt (Real.exp_pos _).le).mpr
        exact (Real.log_lt_log_iff (Real.exp_pos _) hx).mp (by rw [Real.log_exp]; linarith)
      have lZ : Real.log (Z : ℝ) ≤ 5 / 6 * Real.log X := by
        by_cases hz : Z = 0
        · rw [hz, Nat.cast_zero, Real.log_zero]; positivity
        have h : 0 < (Z : ℝ) := by positivity
        have hl := Real.log_le_log h (Nat.floor_le (Real.exp_pos _).le)
        rwa [Real.log_exp] at hl
      have hu := block Y hY (Icc 2 X \ Icc 2 Z) (by
        intro n hn
        simp only [Finset.mem_sdiff, mem_Icc] at hn
        have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have hnZ : Z < n := by omega
        have hl := Real.log_lt_log (Real.exp_pos _) ((Nat.floor_lt (Real.exp_pos _).le).mp hnZ)
        rw [Real.log_exp] at hl
        have hh := Real.log_le_log hn0 (show (n:ℝ) ≤ X by exact_mod_cast hn.1.2)
        have hy : 0 < Real.log Y := Real.log_pos (by linarith)
        refine ⟨hn.1.1, (le_div_iff₀ hy).2 ?_, (div_le_iff₀ hy).2 ?_⟩ <;>
          dsimp [Y] <;> rw [Real.log_exp] <;> linarith)
      dsimp [Y] at hu
      rw [Real.log_exp] at hu
      rw [← sum_sdiff (Icc_subset_Icc (le_refl 2) hZ.le)]
      linarith [ih Z hZ, mul_le_mul_of_nonneg_left lZ hC.le]
  have main (w : ℕ → ℝ) (l : ℝ) (hl : 0 < l)
      (hw : ∀ᶠ n in atTop, l ≤ w n) :
      ∀ᶠ X : ℕ in atTop,
        (∑ n ∈ (Icc 2 X).filter (fun n => w n < f n), (1 : ℝ) / n) /
          Real.log X ≤ 10 * C0 / l := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hw
    let u := fun n : ℕ => (1 : ℝ) / n
    let D := ∑ n ∈ Icc 2 N, l * u n
    have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hlog.eventually_ge_atTop ((D+B)/C0), hlog.eventually_gt_atTop 0] with X hX hp
    let S := (Icc 2 X).filter (fun n => w n < f n)
    have h1 : (∑ n ∈ S, u n) * l ≤ D + (∑ n ∈ Icc 2 X, a n) := by
      rw [mul_comm, Finset.mul_sum, ← sum_sdiff (show S ∩ Icc 2 N ⊆ S from inter_subset_left)]
      rw [add_comm]
      apply add_le_add
      · exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun n _ _ =>
          mul_nonneg hl.le (div_nonneg zero_le_one (Nat.cast_nonneg _)))
      · apply le_trans (b := ∑ n ∈ S \ (S ∩ Icc 2 N), a n)
        · apply sum_le_sum
          intro n hn
          obtain ⟨hs, hns⟩ := Finset.mem_sdiff.mp hn
          obtain ⟨hm, ht⟩ := mem_filter.mp hs
          have hnn : N ≤ n := by
            by_contra! h
            exact hns (mem_inter.mpr ⟨hs, mem_Icc.mpr ⟨(mem_Icc.mp hm).1, h.le⟩⟩)
          dsimp [u, a]
          rw [← mul_div_assoc, mul_one]
          exact div_le_div_of_nonneg_right ((hN n hnn).trans ht.le) (Nat.cast_nonneg _)
        · exact sum_le_sum_of_subset_of_nonneg
            (fun _ h => (mem_filter.mp (Finset.mem_sdiff.mp h).1).1) (fun n _ _ => ha n)
    apply (div_le_div_iff₀ hp hl).2
    change (∑ n ∈ S, u n) * l ≤ _
    linarith [mass X, (div_le_iff₀ hC).mp hX, mul_pos hC hp]
  constructor
  · intro l hl
    exact eventually_atTop.mp (main (fun _ => l) l hl (Eventually.of_forall fun _ => le_rfl))
  · intro ω hω
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let l := 10 * C0 / ε + 1
    have hl : 0 < l := by dsimp [l]; positivity
    have hlt : 10 * C0 / l < ε := by
      apply (div_lt_iff₀ hl).mpr
      dsimp [l]
      rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one]
      linarith
    filter_upwards [main ω l hl (hω.eventually_ge_atTop l)] with X hX
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
      (sum_nonneg fun n _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
      (Real.log_natCast_nonneg X))]
    exact hX.trans_lt hlt

