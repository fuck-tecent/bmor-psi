import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

open Finset Filter Real Topology

set_option maxHeartbeats 1600000 in
theorem Conjectures.TriangleLogSaving.D03c : (∀ (f : ℕ → ℝ) (φ : ℝ → ℝ) (C0 : ℝ),
  (∀ n : ℕ, 0 ≤ f n) →
  0 < C0 →
  ContDiff ℝ ⊤ φ →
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
  intro f φ C hf hc _ hp hflat hout hwin
  let P := fun X : ℕ => ∑ n ∈ Icc 2 X, f n / (n : ℝ)
  have fn (n : ℕ) : 0 ≤ f n / (n : ℝ) := div_nonneg (hf n) (by positivity)
  have moment (X : ℕ) : P X ≤ P 4 + 2 * C * log X := by
    induction X using Nat.strong_induction_on with
    | ind X ih =>
      by_cases hX : X ≤ 4
      · have small : P X ≤ P 4 :=
          sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hX) (fun i _ _ => fn i)
        have lx : 0 ≤ log X := by
          cases X with
          | zero => simp
          | succ x => exact log_nonneg (by simp)
        exact small.trans (le_add_of_nonneg_right (by positivity))
      have x4 : (2 : ℝ) ^ 2 ≤ X := by norm_num; exact_mod_cast (show 4 ≤ X by omega)
      have x0 : 0 < (X : ℝ) := by linarith
      have lx : 0 < log X := log_pos (by linarith)
      let Y := exp (4 / 7 * log X)
      have ly : log Y = 4 / 7 * log X := log_exp _
      have lyp : 0 < log Y := by rw [ly]; positivity
      have y2 : 2 ≤ Y := by
        have hh := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2) x4
        rw [log_pow, Nat.cast_ofNat] at hh
        show 2 ≤ exp _
        exact (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mp (by linarith)
      let m := ⌊exp (5 / 7 * log X)⌋₊
      have mx : m < X := by
        dsimp only [m]
        rw [Nat.floor_lt (by positivity)]
        calc
          _ < exp (log X) := Real.exp_lt_exp.mpr (by linarith)
          _ = _ := exp_log x0
      have m1 : 1 ≤ m := (Nat.one_le_floor_iff _).mpr (Real.one_le_exp (by positivity))
      have lm : log m ≤ 5 / 7 * log X := (Real.log_le_iff_le_exp
        (by exact_mod_cast (show 0 < m from m1))).mpr (Nat.floor_le (by positivity))
      let w := fun n : ℕ => φ (log n / log Y) * f n / (n : ℝ)
      have wn (n : ℕ) : 0 ≤ w n :=
        div_nonneg (mul_nonneg (hp _).1 (hf n)) (by positivity)
      have sw : Summable w := by
        obtain ⟨B, hB⟩ := exists_nat_gt (exp (2 * log Y))
        apply summable_of_ne_finset_zero (s := range B)
        intro n hn
        have he : exp (2 * log Y) < n := hB.trans_le (by exact_mod_cast
          (show B ≤ n by simpa using hn))
        have hn0 : 0 < (n : ℝ) := (exp_pos _).trans he
        have h2 : 2 < log n / log Y := by
          rw [lt_div_iff₀ lyp]
          exact (Real.exp_lt_exp.mp (by rwa [exp_log hn0]))
        simp [w, hout _ (Or.inr h2)]
      have ws : (∑' n, w n) ≤ C * log Y := by
        rw [sw.tsum_eq_zero_add, show w 0 = 0 by simp [w], zero_add]
        exact hwin Y y2
      have split : P X ≤ P m + C * log Y := by
        calc
          _ ≤ ∑ n ∈ Icc 2 X, ((if n ≤ m then f n / (n : ℝ) else 0) + w n) := by
            apply sum_le_sum
            intro n hn
            by_cases h : n ≤ m
            · rw [ite_eq_left h]
              exact le_add_of_nonneg_right (wn n)
            have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
            have l1 : 5 / 7 * log X < log n := by
              apply Real.exp_lt_exp.mp
              rw [exp_log hn0]
              exact Nat.lt_of_floor_lt (lt_of_not_ge h)
            have l2 := log_le_log hn0 (show (n : ℝ) ≤ X by exact_mod_cast (mem_Icc.mp hn).2)
            have hφ := hflat (log n / log Y) ((le_div_iff₀ lyp).mpr (by linarith))
              ((div_le_iff₀ lyp).mpr (by linarith))
            simp [w, h, hφ]
          _ ≤ _ := by
            rw [sum_add_distrib, ← sum_filter]
            exact add_le_add (sum_le_sum_of_subset_of_nonneg
              (fun n hn => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩)
              (fun i _ _ => fn i)) ((sw.sum_le_tsum _ (fun i _ => wn i)).trans ws)
      linarith only [split, ih m mx, mul_le_mul_of_nonneg_left lm hc.le,
        congrArg (fun t => C * t) ly]
  have logs : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have bound (ω : ℕ → ℝ) (lam : ℝ) (hl : 0 < lam) (hw : ∀ᶠ n in atTop, lam ≤ ω n) :
      ∀ᶠ X : ℕ in atTop, (∑ n ∈ (Icc 2 X).filter (fun n => ω n < f n), 1 / (n : ℝ)) /
        log X ≤ 10 * C / lam := by
    obtain ⟨T, ht⟩ := eventually_atTop.mp hw
    filter_upwards [logs.eventually (eventually_gt_atTop 0),
      logs.eventually (eventually_ge_atTop (((T : ℝ) * lam + P 4) / C))] with X hpos hlarge
    let s := (Icc 2 X).filter (fun n => ω n < f n)
    have hb : (∑ n ∈ s, 1 / (n : ℝ)) * lam ≤ (T : ℝ) * lam + P X := by
      rw [sum_mul]
      calc
        _ ≤ ∑ n ∈ s, ((if n < T then lam else 0) + f n / (n : ℝ)) := by
          apply sum_le_sum
          intro n hn
          have h1 : (1 : ℝ) ≤ n := by
            exact_mod_cast le_trans (by decide : 1 ≤ 2) (mem_Icc.mp (mem_filter.mp hn).1).1
          have h0 : 0 < (n : ℝ) := by linarith
          rw [mul_comm, mul_one_div]
          by_cases h : n < T
          · rw [ite_eq_left h]
            exact (div_le_self hl.le h1).trans (le_add_of_nonneg_right (fn n))
          · rw [ite_eq_right h, zero_add]
            exact div_le_div_of_nonneg_right
              ((ht n (le_of_not_gt h)).trans (mem_filter.mp hn).2.le) h0.le
        _ ≤ _ := by
          rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
          have hcard : (s.filter (fun n => n < T)).card ≤ T := by
            apply le_trans _ (card_range T).le
            exact card_le_card (fun n hn => mem_range.mpr (mem_filter.mp hn).2)
          exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hl.le)
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => fn n))
    rw [div_le_div_iff₀ hpos hl]
    have hbig := (div_le_iff₀ hc).mp hlarge
    linarith only [hb, moment X, hbig, mul_pos hc hpos]
  constructor
  · intro lam hl
    exact eventually_atTop.mp (bound (fun _ => lam) lam hl (Eventually.of_forall (fun _ => le_rfl)))
  intro ω hw
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let lam := 20 * C / ε
  have hl : 0 < lam := by dsimp [lam]; positivity
  have lt : 10 * C / lam < ε := by
    rw [div_lt_iff₀ hl]
    dsimp [lam]
    field_simp
    linarith
  filter_upwards [bound ω lam hl (hw.eventually (eventually_ge_atTop lam)),
    logs.eventually (eventually_gt_atTop 0)] with X hb hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sum_nonneg fun _ _ => by positivity) hx.le)]
  exact hb.trans_lt lt
