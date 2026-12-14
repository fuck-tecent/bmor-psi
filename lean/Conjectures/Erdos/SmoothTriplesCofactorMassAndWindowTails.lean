import Mathlib
import Conjectures.Erdos.SmoothTriplesCofactorEulerProduct
import Conjectures.Erdos.SmoothTriplesRankinDivisorTail

namespace SmoothTriplesCofactorMassProof

open Finset Filter
open scoped BigOperators

/-! ### 1. Elementary numeric, log, exp, and geometric series bounds -/

private lemma one_sub_ge_exp_neg_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have h1 : 1 + 2 * x + 2 * x ^ 2 ≤ Real.exp (2 * x) := by
    have hs := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * x) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  have h2 : 1 ≤ (1 - x) * (1 + 2 * x + 2 * x ^ 2) := by
    have hsq : 2 * x ^ 2 ≤ 1 / 2 := by nlinarith
    have h3 : (1 - x) * (1 + 2 * x + 2 * x ^ 2) - 1 = x * (1 - 2 * x ^ 2) := by ring
    nlinarith
  have h3 : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(2 * x))).le
  rw [one_mul, mul_assoc, ← Real.exp_add] at h4
  simpa using h4

private lemma hlog_100_19 :
    (19 / 100 : ℝ) * (1 + Real.log ((100 : ℝ) / 19)) ≤ 253 / 500 := by
  have hlog : Real.log ((100 : ℝ) / 19) ≤ 158 / 95 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 158 / 95) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  linarith

private lemma hlog_11_5 :
    (11 / 5 : ℝ) * (1 - Real.log ((11 : ℝ) / 5)) ≤ 253 / 500 := by
  have hlog : (77 : ℝ) / 100 ≤ Real.log ((11 : ℝ) / 5) := by
    have h := Real.sum_range_le_log_div (x := (3 : ℝ) / 8) (by norm_num) (by norm_num) 2
    have h1 : (1 + (3 : ℝ) / 8) / (1 - (3 : ℝ) / 8) = 11 / 5 := by norm_num
    rw [h1] at h
    norm_num [Finset.sum_range_succ] at h
    linarith
  linarith

private lemma hlog_25_17 :
    (17 / 2500 : ℝ) * (1 + Real.log ((25 : ℝ) / 17)) ≤ 943 / 100000 := by
  have hlog : Real.log ((25 : ℝ) / 17) ≤ 263 / 680 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 263 / 680) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  linarith

private lemma hlog_34_25 :
    (17 / 1250 : ℝ) * (1 - Real.log ((34 : ℝ) / 25)) ≤ 943 / 100000 := by
  have hlog : (417 : ℝ) / 1360 ≤ Real.log ((34 : ℝ) / 25) := by
    have h := Real.sum_range_le_log_div (x := (9 : ℝ) / 59) (by norm_num) (by norm_num) 2
    have h1 : (1 + (9 : ℝ) / 59) / (1 - (9 : ℝ) / 59) = 34 / 25 := by norm_num
    rw [h1] at h
    norm_num [Finset.sum_range_succ] at h
    linarith
  linarith

private lemma log_three_halves_ge : (1 : ℝ) / 3 ≤ Real.log ((3 : ℝ) / 2) := by
  have h := Real.sum_range_le_log_div (x := (1 : ℝ) / 5) (by norm_num) (by norm_num) 2
  have h1 : (1 + (1 : ℝ) / 5) / (1 - (1 : ℝ) / 5) = 3 / 2 := by norm_num
  rw [h1] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

private lemma log_two_le_seven_tenths : Real.log 2 ≤ 7 / 10 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at hs
  linarith

private lemma sum_inv_mul_sub_one_eq {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ k ∈ Finset.Icc a b, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) =
      1 / ((a : ℝ) - 1) - 1 / (b : ℝ) := by
  induction b with
  | zero => omega
  | succ n ih =>
    by_cases h : a = n + 1
    · rw [← h]
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have ha1 : (a : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
        linarith
      have ha0 : (a : ℝ) ≠ 0 := by
        have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
        linarith
      field_simp [ha0, ha1]
      ring
    · have han : a ≤ n := by omega
      have hIcc : Finset.Icc a (n + 1) = insert (n + 1) (Finset.Icc a n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : n + 1 ∉ Finset.Icc a n := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnot, ih han]
      have hn0 : (n : ℝ) ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (ha.trans han)
        linarith
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hsub : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
      rw [hsub]
      field_simp [hn0, hn1]
      push_cast
      ring

private lemma sum_inv_mul_sub_one_le (a b : ℕ) (ha : 2 ≤ a) :
    (∑ k ∈ Finset.Icc a b, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) ≤ 1 / ((a : ℝ) - 1) := by
  by_cases hab : a ≤ b
  · rw [sum_inv_mul_sub_one_eq ha hab]
    have hb : 0 ≤ (1 : ℝ) / (b : ℝ) := by positivity
    linarith
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty]
    have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    positivity

private lemma geom_inv_range_le {l : ℕ} (hl : 2 ≤ l) (M : ℕ) :
    (∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (l : ℝ) ^ e) ≤ (l : ℝ) / ((l : ℝ) - 1) := by
  have hlR : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < (l : ℝ) := by linarith
  have h1 : (1 : ℝ) / (l : ℝ) ≠ 1 := by
    intro h
    have : (1 : ℝ) = (l : ℝ) := (div_eq_one_iff_eq hl0.ne').mp h
    linarith
  have hrew : (∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (l : ℝ) ^ e) =
      ∑ e ∈ Finset.range (M + 1), ((1 : ℝ) / (l : ℝ)) ^ e := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [one_div, one_div, inv_pow]
  rw [hrew, geom_sum_eq h1]
  have hden : 0 < 1 - (1 : ℝ) / (l : ℝ) := by
    have : (1 : ℝ) / (l : ℝ) < 1 := (div_lt_one hl0).mpr (by linarith)
    linarith
  have hnum : (1 : ℝ) - ((1 : ℝ) / (l : ℝ)) ^ (M + 1) ≤ 1 := by
    have : 0 ≤ ((1 : ℝ) / (l : ℝ)) ^ (M + 1) := by positivity
    linarith
  have hfrac : (((1 : ℝ) / (l : ℝ)) ^ (M + 1) - 1) / ((1 : ℝ) / (l : ℝ) - 1) =
      (1 - ((1 : ℝ) / (l : ℝ)) ^ (M + 1)) / (1 - (1 : ℝ) / (l : ℝ)) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [hfrac]
  calc
    (1 - ((1 : ℝ) / (l : ℝ)) ^ (M + 1)) / (1 - (1 : ℝ) / (l : ℝ))
        ≤ 1 / (1 - (1 : ℝ) / (l : ℝ)) := div_le_div_of_nonneg_right hnum hden.le
    _ = (l : ℝ) / ((l : ℝ) - 1) := by
        have hsub : (l : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hl0.ne', hsub]

private lemma geom_inv_Icc_le {l : ℕ} (hl : 2 ≤ l) (M : ℕ) :
    (∑ e ∈ Finset.Icc 1 M, (1 : ℝ) / (l : ℝ) ^ e) ≤ 1 / ((l : ℝ) - 1) := by
  have hlR : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hsub : (l : ℝ) - 1 ≠ 0 := by linarith
  have hpart : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext e
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot : 0 ∉ Finset.Icc 1 M := by simp
  have hsum := geom_inv_range_le hl M
  rw [hpart, Finset.sum_insert hnot] at hsum
  simp only [pow_zero, div_one] at hsum
  have hrew : (l : ℝ) / ((l : ℝ) - 1) - 1 = 1 / ((l : ℝ) - 1) := by
    field_simp [hsub]
    ring
  linarith

private lemma nat_div_ge_real_sub_one (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) - 1 ≤ ((a / b : ℕ) : ℝ) := by
  have hlt : a < b * (a / b + 1) := Nat.lt_mul_div_succ a hb
  have hltR : (a : ℝ) < (b : ℝ) * (((a / b : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hdiv : (a : ℝ) / (b : ℝ) < ((a / b : ℕ) : ℝ) + 1 := (div_lt_iff₀ hbR).mpr (by linarith)
  linarith

/-! ### 2. Chernoff Poisson tail bound -/

private lemma chernoff_tail_bound {M : ℕ} {f : ℕ → ℝ} {A V W T K r l u : ℝ}
    (hA : 0 ≤ A) (hV : 0 ≤ V) (hT : 0 < T) (hW : W = Real.log T) (hVW : V ≤ W + K)
    (hr : 0 < r) (hl0 : 0 < l) (hlr : l < r) (hru : r < u)
    (hf0 : ∀ j, 0 ≤ f j) (hf : ∀ j, f j ≤ A * V ^ j / (j.factorial : ℝ)) :
    (∑ j ∈ (Finset.range (M + 1)).filter (fun j : ℕ => (j : ℝ) ≤ l * W ∨ u * W ≤ (j : ℝ)),
      r ^ j * f j) ≤
      A * Real.exp (l * K) * T ^ (l * (1 + Real.log (r / l))) +
      A * Real.exp (u * K) * T ^ (u * (1 - Real.log (u / r))) := by
  classical
  let R := Finset.range (M + 1)
  let F1 := R.filter (fun j : ℕ => (j : ℝ) ≤ l * W)
  let F2 := R.filter (fun j : ℕ => u * W ≤ (j : ℝ))
  have hsub : R.filter (fun j : ℕ => (j : ℝ) ≤ l * W ∨ u * W ≤ (j : ℝ)) ⊆ F1 ∪ F2 := by
    intro j hj
    rcases (Finset.mem_filter.mp hj) with ⟨hjR, h1 | h2⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjR, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjR, h2⟩)
  have hsplit :
      (∑ j ∈ R.filter (fun j : ℕ => (j : ℝ) ≤ l * W ∨ u * W ≤ (j : ℝ)), r ^ j * f j) ≤
      (∑ j ∈ F1, r ^ j * f j) + (∑ j ∈ F2, r ^ j * f j) := by
    calc
      _ ≤ ∑ j ∈ F1 ∪ F2, r ^ j * f j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => mul_nonneg (pow_nonneg hr.le _) (hf0 j))
      _ ≤ (∑ j ∈ F1, r ^ j * f j) + (∑ j ∈ F2, r ^ j * f j) := by
        have huni := Finset.sum_union_inter (s₁ := F1) (s₂ := F2) (f := fun j => r ^ j * f j)
        have hinter : 0 ≤ ∑ j ∈ F1 ∩ F2, r ^ j * f j :=
          Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hr.le _) (hf0 j)
        linarith
  have hlower :
      (∑ j ∈ F1, r ^ j * f j) ≤ A * Real.exp (l * K) * T ^ (l * (1 + Real.log (r / l))) := by
    let lam : ℝ := l / r
    have hlam0 : 0 < lam := div_pos hl0 hr
    have hlam1 : lam < 1 := (div_lt_one hr).mpr hlr
    have hloglam : Real.log lam < 0 := Real.log_neg hlam0 hlam1
    have hterm : ∀ j ∈ F1, r ^ j * f j ≤
        A * Real.exp (-(l * W * Real.log lam)) * ((lam * r * V) ^ j / (j.factorial : ℝ)) := by
      intro j hj
      have hjle : (j : ℝ) ≤ l * W := (Finset.mem_filter.mp hj).2
      have h1 : 1 ≤ Real.exp (-(l * W * Real.log lam)) * lam ^ j := by
        have hexp : lam ^ j = Real.exp ((j : ℝ) * Real.log lam) := by
          rw [Real.exp_nat_mul, Real.exp_log hlam0]
        rw [hexp, ← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      have h2 : r ^ j * f j ≤ A * ((r * V) ^ j / (j.factorial : ℝ)) := by
        have := mul_le_mul_of_nonneg_left (hf j) (pow_nonneg hr.le j)
        calc
          r ^ j * f j ≤ r ^ j * (A * V ^ j / (j.factorial : ℝ)) := this
          _ = A * ((r * V) ^ j / (j.factorial : ℝ)) := by rw [mul_pow]; ring
      calc
        r ^ j * f j = (r ^ j * f j) * 1 := (mul_one _).symm
        _ ≤ (A * ((r * V) ^ j / (j.factorial : ℝ))) *
            (Real.exp (-(l * W * Real.log lam)) * lam ^ j) :=
          mul_le_mul h2 h1 zero_le_one (by positivity)
        _ = A * Real.exp (-(l * W * Real.log lam)) * ((lam * r * V) ^ j / (j.factorial : ℝ)) := by
          rw [mul_pow, mul_pow]; ring
    have hsum1 : (∑ j ∈ F1, r ^ j * f j) ≤
        A * Real.exp (-(l * W * Real.log lam)) * Real.exp (lam * r * V) := by
      calc
        (∑ j ∈ F1, r ^ j * f j)
            ≤ ∑ j ∈ F1, A * Real.exp (-(l * W * Real.log lam)) *
                ((lam * r * V) ^ j / (j.factorial : ℝ)) := Finset.sum_le_sum hterm
        _ = A * Real.exp (-(l * W * Real.log lam)) *
              ∑ j ∈ F1, (lam * r * V) ^ j / (j.factorial : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ A * Real.exp (-(l * W * Real.log lam)) *
              ∑ j ∈ R, (lam * r * V) ^ j / (j.factorial : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ ≤ A * Real.exp (-(l * W * Real.log lam)) * Real.exp (lam * r * V) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.sum_le_exp_of_nonneg (by positivity) (M + 1)
    have hlr_eq : lam * r = l := div_mul_cancel₀ l hr.ne'
    have hlog_inv : -Real.log lam = Real.log (r / l) := by
      dsimp [lam]
      rw [← Real.log_inv, inv_div]
    calc
      (∑ j ∈ F1, r ^ j * f j)
          ≤ A * Real.exp (-(l * W * Real.log lam)) * Real.exp (lam * r * V) := hsum1
      _ = A * Real.exp (l * V + l * W * Real.log (r / l)) := by
          rw [mul_assoc, ← Real.exp_add, hlr_eq]
          congr 2
          rw [← hlog_inv]; ring
      _ ≤ A * Real.exp (l * (W + K) + l * W * Real.log (r / l)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
          nlinarith
      _ = A * Real.exp (l * K) * T ^ (l * (1 + Real.log (r / l))) := by
          rw [Real.rpow_def_of_pos hT, ← hW, mul_assoc A, ← Real.exp_add]
          congr 2
          ring
  have hupper :
      (∑ j ∈ F2, r ^ j * f j) ≤ A * Real.exp (u * K) * T ^ (u * (1 - Real.log (u / r))) := by
    let mu : ℝ := u / r
    have hmu1 : 1 < mu := (one_lt_div hr).mpr hru
    have hmu0 : 0 < mu := zero_lt_one.trans hmu1
    have hlogmu : 0 < Real.log mu := Real.log_pos hmu1
    have hterm : ∀ j ∈ F2, r ^ j * f j ≤
        A * Real.exp (-(u * W * Real.log mu)) * ((mu * r * V) ^ j / (j.factorial : ℝ)) := by
      intro j hj
      have hjge : u * W ≤ (j : ℝ) := (Finset.mem_filter.mp hj).2
      have h1 : 1 ≤ Real.exp (-(u * W * Real.log mu)) * mu ^ j := by
        have hexp : mu ^ j = Real.exp ((j : ℝ) * Real.log mu) := by
          rw [Real.exp_nat_mul, Real.exp_log hmu0]
        rw [hexp, ← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      have h2 : r ^ j * f j ≤ A * ((r * V) ^ j / (j.factorial : ℝ)) := by
        have := mul_le_mul_of_nonneg_left (hf j) (pow_nonneg hr.le j)
        calc
          r ^ j * f j ≤ r ^ j * (A * V ^ j / (j.factorial : ℝ)) := this
          _ = A * ((r * V) ^ j / (j.factorial : ℝ)) := by rw [mul_pow]; ring
      calc
        r ^ j * f j = (r ^ j * f j) * 1 := (mul_one _).symm
        _ ≤ (A * ((r * V) ^ j / (j.factorial : ℝ))) *
            (Real.exp (-(u * W * Real.log mu)) * mu ^ j) :=
          mul_le_mul h2 h1 zero_le_one (by positivity)
        _ = A * Real.exp (-(u * W * Real.log mu)) * ((mu * r * V) ^ j / (j.factorial : ℝ)) := by
          rw [mul_pow, mul_pow]; ring
    have hsum2 : (∑ j ∈ F2, r ^ j * f j) ≤
        A * Real.exp (-(u * W * Real.log mu)) * Real.exp (mu * r * V) := by
      calc
        (∑ j ∈ F2, r ^ j * f j)
            ≤ ∑ j ∈ F2, A * Real.exp (-(u * W * Real.log mu)) *
                ((mu * r * V) ^ j / (j.factorial : ℝ)) := Finset.sum_le_sum hterm
        _ = A * Real.exp (-(u * W * Real.log mu)) *
              ∑ j ∈ F2, (mu * r * V) ^ j / (j.factorial : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ A * Real.exp (-(u * W * Real.log mu)) *
              ∑ j ∈ R, (mu * r * V) ^ j / (j.factorial : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ ≤ A * Real.exp (-(u * W * Real.log mu)) * Real.exp (mu * r * V) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.sum_le_exp_of_nonneg (by positivity) (M + 1)
    have hur_eq : mu * r = u := div_mul_cancel₀ u hr.ne'
    have hu0 : 0 < u := hr.trans hru
    calc
      (∑ j ∈ F2, r ^ j * f j)
          ≤ A * Real.exp (-(u * W * Real.log mu)) * Real.exp (mu * r * V) := hsum2
      _ = A * Real.exp (u * V - u * W * Real.log (u / r)) := by
          rw [mul_assoc, ← Real.exp_add, hur_eq]
          congr 2
          dsimp [mu]; ring
      _ ≤ A * Real.exp (u * (W + K) - u * W * Real.log (u / r)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
          nlinarith
      _ = A * Real.exp (u * K) * T ^ (u * (1 - Real.log (u / r))) := by
          rw [Real.rpow_def_of_pos hT, ← hW, mul_assoc A, ← Real.exp_add]
          congr 2
          ring
  exact hsplit.trans (add_le_add hlower hupper)

/-! ### 3. Elementary symmetric sum upper & collision lower bounds -/

private def esym (Z : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ Z.powersetCard k, ∏ l ∈ S, w l

private lemma esym_zero (Z : Finset ℕ) (w : ℕ → ℝ) : esym Z w 0 = 1 := by
  simp [esym]

private lemma esym_one (Z : Finset ℕ) (w : ℕ → ℝ) : esym Z w 1 = ∑ x ∈ Z, w x := by
  simp [esym, Finset.powersetCard_one]

private lemma esym_nonneg (Z : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ x ∈ Z, 0 ≤ w x) (k : ℕ) :
    0 ≤ esym Z w k :=
  Finset.sum_nonneg fun _ hS => Finset.prod_nonneg fun x hx =>
    hw x ((Finset.mem_powersetCard.mp hS).1 hx)

private lemma esym_step_eq (Z : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * esym Z w (k + 1) =
      ∑ x ∈ Z, w x * ∑ T ∈ (Z.powersetCard k).filter (fun T => x ∉ T), ∏ l ∈ T, w l := by
  classical
  have hlhs : ((k + 1 : ℕ) : ℝ) * esym Z w (k + 1) =
      ∑ S ∈ Z.powersetCard (k + 1), ∑ x ∈ S, w x * ∏ l ∈ S.erase x, w l := by
    unfold esym
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hcard : S.card = k + 1 := (Finset.mem_powersetCard.mp hS).2
    have hconst : ∑ x ∈ S, w x * ∏ l ∈ S.erase x, w l = ∑ _x ∈ S, ∏ l ∈ S, w l :=
      Finset.sum_congr rfl fun x hx => Finset.mul_prod_erase S w hx
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hlhs]
  have h1 : (∑ S ∈ Z.powersetCard (k + 1), ∑ x ∈ S, w x * ∏ l ∈ S.erase x, w l) =
      ∑ p ∈ (Z.powersetCard (k + 1)).sigma (fun S => S),
        w p.2 * ∏ l ∈ p.1.erase p.2, w l :=
    (Finset.sum_sigma (Z.powersetCard (k + 1)) (fun S => S)
      (fun p => w p.2 * ∏ l ∈ p.1.erase p.2, w l)).symm
  have h2 : (∑ x ∈ Z, w x * ∑ T ∈ (Z.powersetCard k).filter (fun T => x ∉ T), ∏ l ∈ T, w l) =
      ∑ q ∈ Z.sigma (fun x => (Z.powersetCard k).filter (fun T => x ∉ T)),
        w q.1 * ∏ l ∈ q.2, w l := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
  rw [h1, h2]
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1.erase p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hS, hxS⟩
    rcases Finset.mem_powersetCard.mp hS with ⟨hSZ, hcard⟩
    refine Finset.mem_sigma.mpr ⟨hSZ hxS, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · exact (Finset.erase_subset _ _).trans hSZ
    · rw [Finset.card_erase_of_mem hxS, hcard]; omega
    · exact Finset.notMem_erase _ _
  · intro p1 hp1 p2 hp2 heq
    rcases p1 with ⟨S1, x1⟩
    rcases p2 with ⟨S2, x2⟩
    rcases Finset.mem_sigma.mp hp1 with ⟨_, hx1⟩
    rcases Finset.mem_sigma.mp hp2 with ⟨_, hx2⟩
    have hx : x1 = x2 := congrArg Sigma.fst heq
    subst hx
    have hT : S1.erase x1 = S2.erase x1 := by simpa using heq
    have hS : S1 = S2 := by
      dsimp at hx1 hx2
      rw [← Finset.insert_erase hx1, hT, Finset.insert_erase hx2]
    subst hS
    rfl
  · intro q hq
    rcases q with ⟨x, T⟩
    rcases Finset.mem_sigma.mp hq with ⟨hxZ, hT⟩
    rcases Finset.mem_filter.mp hT with ⟨hTZ, hxnotT⟩
    rcases Finset.mem_powersetCard.mp hTZ with ⟨hTsub, hTcard⟩
    refine ⟨⟨insert x T, x⟩, ?_, ?_⟩
    · refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self x T⟩
      · exact Finset.insert_subset_iff.mpr ⟨hxZ, hTsub⟩
      · rw [Finset.card_insert_of_notMem hxnotT, hTcard]
    · simp [Finset.erase_insert hxnotT]
  · intro p _
    rfl

private lemma esym_upper_step (Z : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ x ∈ Z, 0 ≤ w x) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * esym Z w (k + 1) ≤ (∑ x ∈ Z, w x) * esym Z w k := by
  rw [esym_step_eq]
  calc
    ∑ x ∈ Z, w x * ∑ T ∈ (Z.powersetCard k).filter (fun T => x ∉ T), ∏ l ∈ T, w l
        ≤ ∑ x ∈ Z, w x * esym Z w k := by
          refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hw x hx)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun T hT _ => Finset.prod_nonneg fun l hl => hw l ((Finset.mem_powersetCard.mp hT).1 hl)
    _ = (∑ x ∈ Z, w x) * esym Z w k := (Finset.sum_mul _ _ _).symm

private lemma factorial_mul_esym_le (Z : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ x ∈ Z, 0 ≤ w x) (k : ℕ) :
    (k.factorial : ℝ) * esym Z w k ≤ (∑ x ∈ Z, w x) ^ k := by
  induction k with
  | zero => simp [esym_zero]
  | succ n ih =>
    have hS1 : 0 ≤ ∑ x ∈ Z, w x := Finset.sum_nonneg hw
    rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, mul_left_comm]
    calc
      (n.factorial : ℝ) * (((n + 1 : ℕ) : ℝ) * esym Z w (n + 1))
          ≤ (n.factorial : ℝ) * ((∑ x ∈ Z, w x) * esym Z w n) :=
            mul_le_mul_of_nonneg_left (esym_upper_step Z w hw n) (Nat.cast_nonneg _)
      _ = (∑ x ∈ Z, w x) * ((n.factorial : ℝ) * esym Z w n) := by ring
      _ ≤ (∑ x ∈ Z, w x) * (∑ x ∈ Z, w x) ^ n := mul_le_mul_of_nonneg_left ih hS1
      _ = (∑ x ∈ Z, w x) ^ (n + 1) := by rw [pow_succ']

private lemma esym_collision_step (Z : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ x ∈ Z, 0 ≤ w x) (m : ℕ) :
    (∑ x ∈ Z, w x) * esym Z w (m + 1) - (∑ x ∈ Z, (w x) ^ 2) * esym Z w m ≤
      ((m + 2 : ℕ) : ℝ) * esym Z w (m + 2) := by
  classical
  rw [esym_step_eq]
  have hsplit : ∀ x ∈ Z,
      (∑ T ∈ (Z.powersetCard (m + 1)).filter (fun T => x ∉ T), ∏ l ∈ T, w l) =
      esym Z w (m + 1) - ∑ T ∈ (Z.powersetCard (m + 1)).filter (fun T => x ∈ T), ∏ l ∈ T, w l := by
    intro x _
    have hadd := Finset.sum_filter_add_sum_filter_not (Z.powersetCard (m + 1)) (fun T => x ∈ T)
      (fun T => ∏ l ∈ T, w l)
    unfold esym
    linarith
  have hexcl : ∀ x ∈ Z,
      (∑ T ∈ (Z.powersetCard (m + 1)).filter (fun T => x ∈ T), ∏ l ∈ T, w l) ≤
      w x * esym Z w m := by
    intro x hxZ
    have hbij : (∑ T ∈ (Z.powersetCard (m + 1)).filter (fun T => x ∈ T), ∏ l ∈ T, w l) =
        ∑ U ∈ (Z.powersetCard m).filter (fun U => x ∉ U), w x * ∏ l ∈ U, w l := by
      refine Finset.sum_bij (fun T _ => T.erase x) ?_ ?_ ?_ ?_
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTcard, hxT⟩
        rcases Finset.mem_powersetCard.mp hTcard with ⟨hTZ, hcard⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hTZ, ?_⟩,
          Finset.notMem_erase x T⟩
        rw [Finset.card_erase_of_mem hxT, hcard]; omega
      · intro T1 hT1 T2 hT2 heq
        have hx1 : x ∈ T1 := (Finset.mem_filter.mp hT1).2
        have hx2 : x ∈ T2 := (Finset.mem_filter.mp hT2).2
        rw [← Finset.insert_erase hx1, heq, Finset.insert_erase hx2]
      · intro U hU
        rcases Finset.mem_filter.mp hU with ⟨hUcard, hxnotU⟩
        rcases Finset.mem_powersetCard.mp hUcard with ⟨hUZ, hcard⟩
        refine ⟨insert x U, ?_, Finset.erase_insert hxnotU⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self x U⟩
        · exact Finset.insert_subset_iff.mpr ⟨hxZ, hUZ⟩
        · rw [Finset.card_insert_of_notMem hxnotU, hcard]
      · intro T hT
        exact (Finset.mul_prod_erase T w (Finset.mem_filter.mp hT).2).symm
    rw [hbij, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hw x hxZ)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun U hU _ => Finset.prod_nonneg fun l hl => hw l ((Finset.mem_powersetCard.mp hU).1 hl)
  have hsum :
      (∑ x ∈ Z, w x * (esym Z w (m + 1) - w x * esym Z w m)) ≤
      ∑ x ∈ Z, w x * ∑ T ∈ (Z.powersetCard (m + 1)).filter (fun T => x ∉ T), ∏ l ∈ T, w l := by
    refine Finset.sum_le_sum fun x hx => ?_
    rw [hsplit x hx]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hexcl x hx) _) (hw x hx)
  have hrew : (∑ x ∈ Z, w x * (esym Z w (m + 1) - w x * esym Z w m)) =
      (∑ x ∈ Z, w x) * esym Z w (m + 1) - (∑ x ∈ Z, (w x) ^ 2) * esym Z w m := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1
    have : ∀ x ∈ Z, w x * (w x * esym Z w m) = (w x) ^ 2 * esym Z w m := fun x _ => by ring
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
  linarith

private lemma factorial_mul_esym_ge (Z : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ x ∈ Z, 0 ≤ w x)
    (hS1 : 0 < ∑ x ∈ Z, w x) (k : ℕ) :
    (1 - ((k : ℝ) * ((k : ℝ) - 1) / 2) * ((∑ x ∈ Z, (w x) ^ 2) / (∑ x ∈ Z, w x) ^ 2)) *
      (∑ x ∈ Z, w x) ^ k ≤ (k.factorial : ℝ) * esym Z w k := by
  let S1 := ∑ x ∈ Z, w x
  let S2 := ∑ x ∈ Z, (w x) ^ 2
  have hS1_pos : 0 < S1 := hS1
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun x _ => sq_nonneg (w x)
  change (1 - ((k : ℝ) * ((k : ℝ) - 1) / 2) * (S2 / S1 ^ 2)) * S1 ^ k ≤ (k.factorial : ℝ) * esym Z w k
  induction k with
  | zero => simp [esym_zero]
  | succ n ih =>
    cases n with
    | zero => simp [esym_one, S1]
    | succ m =>
      have hstep := esym_collision_step Z w hw m
      have hup := factorial_mul_esym_le Z w hw m
      have hfact_nn : (0 : ℝ) ≤ ((m + 1).factorial : ℝ) := Nat.cast_nonneg _
      have h1 : ((m + 1).factorial : ℝ) * (S1 * esym Z w (m + 1) - S2 * esym Z w m) ≤
          ((m + 2).factorial : ℝ) * esym Z w (m + 2) := by
        have hm := mul_le_mul_of_nonneg_left hstep hfact_nn
        have hfac : ((m + 2).factorial : ℝ) = ((m + 1).factorial : ℝ) * ((m + 2 : ℕ) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
        rw [hfac, mul_assoc]
        exact hm
      have h2 : ((m + 1).factorial : ℝ) * (S2 * esym Z w m) ≤
          ((m + 1 : ℕ) : ℝ) * S2 * S1 ^ m := by
        have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        rw [hfac]
        calc
          ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) * (S2 * esym Z w m)
              = ((m + 1 : ℕ) : ℝ) * S2 * ((m.factorial : ℝ) * esym Z w m) := by ring
          _ ≤ ((m + 1 : ℕ) : ℝ) * S2 * S1 ^ m :=
              mul_le_mul_of_nonneg_left hup (mul_nonneg (Nat.cast_nonneg _) hS2_nn)
      have h3 : S1 * ((1 - (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2) * (S2 / S1 ^ 2)) *
          S1 ^ (m + 1)) - ((m + 1 : ℕ) : ℝ) * S2 * S1 ^ m ≤
          ((m + 2).factorial : ℝ) * esym Z w (m + 2) := by
        have h4 := mul_le_mul_of_nonneg_left ih hS1_pos.le
        have h5 : ((m + 1).factorial : ℝ) * (S1 * esym Z w (m + 1) - S2 * esym Z w m) =
            S1 * (((m + 1).factorial : ℝ) * esym Z w (m + 1)) -
            ((m + 1).factorial : ℝ) * (S2 * esym Z w m) := by ring
        linarith
      have halg : (1 - (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) / 2) * (S2 / S1 ^ 2)) *
          S1 ^ (m + 2) =
          S1 * ((1 - (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2) * (S2 / S1 ^ 2)) *
          S1 ^ (m + 1)) - ((m + 1 : ℕ) : ℝ) * S2 * S1 ^ m := by
        have hS1ne : S1 ≠ 0 := hS1_pos.ne'
        push_cast
        field_simp [hS1ne]
        ring
      linarith

/-! ### 4. Smooth/rough factorization and Euler product upper bounds -/

private lemma factorization_le_self {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    n.factorization p ≤ n := by
  have h1 : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
  have h2 : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
    Nat.pow_le_pow_left hp.two_le _
  have h3 : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd hn (Nat.ordProj_dvd n p)
  omega

private lemma sum_inv_fixed_primeFactors_le (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) (M : ℕ) :
    (∑ s ∈ (Finset.Icc 1 M).filter (fun s : ℕ => s.primeFactors = S), (1 : ℝ) / (s : ℝ)) ≤
      ∏ l ∈ S, (1 : ℝ) / ((l : ℝ) - 1) := by
  classical
  let F := (Finset.Icc 1 M).filter (fun s : ℕ => s.primeFactors = S)
  let B := S.pi (fun _ => Finset.Icc 1 M)
  let phi : ℕ → (l : ℕ) → l ∈ S → ℕ := fun s l _ => s.factorization l
  have hmem : ∀ s ∈ F, phi s ∈ B := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hsI, hsP⟩
    rcases Finset.mem_Icc.mp hsI with ⟨hs1, hsM⟩
    refine Finset.mem_pi.mpr fun l hl => Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · have hlpf : l ∈ s.primeFactors := hsP.symm ▸ hl
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization s ▸ hlpf))
    · exact (factorization_le_self (by omega) (hS l hl)).trans hsM
  have hinj : Set.InjOn phi (F : Set ℕ) := by
    intro s1 hs1 s2 hs2 heq
    have hs1_ne : s1 ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs1).1).1; omega
    have hs2_ne : s2 ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs2).1).1; omega
    have hP1 : s1.primeFactors = S := (Finset.mem_filter.mp hs1).2
    have hP2 : s2.primeFactors = S := (Finset.mem_filter.mp hs2).2
    have h1 := Nat.prod_factorization_pow_eq_self hs1_ne
    have h2 := Nat.prod_factorization_pow_eq_self hs2_ne
    rw [Finsupp.prod, Nat.support_factorization, hP1] at h1
    rw [Finsupp.prod, Nat.support_factorization, hP2] at h2
    rw [← h1, ← h2]
    refine Finset.prod_congr rfl fun l hl => ?_
    have hfl : phi s1 l hl = phi s2 l hl := by
      have := congrFun (congrFun heq l) hl
      exact this
    simp only [phi] at hfl
    rw [hfl]
  have hval : ∀ s ∈ F, (1 : ℝ) / (s : ℝ) =
      ∏ l ∈ S.attach, (1 : ℝ) / ((l.1 : ℝ) ^ (phi s l.1 l.2)) := by
    intro s hs
    have hs_ne : s ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1; omega
    have hP : s.primeFactors = S := (Finset.mem_filter.mp hs).2
    have hprod := Nat.prod_factorization_pow_eq_self hs_ne
    rw [Finsupp.prod, Nat.support_factorization, hP] at hprod
    conv_lhs => rw [← hprod]
    rw [Nat.cast_prod, ← Finset.prod_attach S]
    simp only [Nat.cast_pow, one_div, Finset.prod_inv_distrib, phi]
  calc
    (∑ s ∈ F, (1 : ℝ) / (s : ℝ))
        = ∑ s ∈ F, ∏ l ∈ S.attach, (1 : ℝ) / ((l.1 : ℝ) ^ (phi s l.1 l.2)) :=
          Finset.sum_congr rfl hval
    _ = ∑ f ∈ F.image phi, ∏ l ∈ S.attach, (1 : ℝ) / ((l.1 : ℝ) ^ (f l.1 l.2)) :=
          (Finset.sum_image (f := fun f : (l : ℕ) → l ∈ S → ℕ =>
            ∏ l ∈ S.attach, (1 : ℝ) / ((l.1 : ℝ) ^ (f l.1 l.2))) hinj).symm
    _ ≤ ∑ f ∈ B, ∏ l ∈ S.attach, (1 : ℝ) / ((l.1 : ℝ) ^ (f l.1 l.2)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
          intro f hf
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hf
          exact hmem s hs
    _ = ∏ l ∈ S, ∑ e ∈ Finset.Icc 1 M, (1 : ℝ) / ((l : ℝ) ^ e) := by
          exact (Finset.prod_sum S (fun _ => Finset.Icc 1 M)
            (fun l e => (1 : ℝ) / ((l : ℝ) ^ e))).symm
    _ ≤ ∏ l ∈ S, (1 : ℝ) / ((l : ℝ) - 1) := by
          refine Finset.prod_le_prod₀ (fun l _ => Finset.sum_nonneg fun _ _ => by positivity) ?_
          intro l hl
          exact geom_inv_Icc_le (hS l hl).two_le M

private lemma sum_inv_rough_le (Z : Finset ℕ) (hZ : ∀ l ∈ Z, l.Prime) (M : ℕ) :
    (∑ r ∈ (Finset.Icc 1 M).filter (fun r : ℕ => r.primeFactors ⊆ Z), (1 : ℝ) / (r : ℝ)) ≤
      Real.exp (∑ l ∈ Z, (1 : ℝ) / ((l : ℝ) - 1)) := by
  classical
  let F := (Finset.Icc 1 M).filter (fun r : ℕ => r.primeFactors ⊆ Z)
  let B := Z.pi (fun _ => Finset.range (M + 1))
  let phi : ℕ → (l : ℕ) → l ∈ Z → ℕ := fun r l _ => r.factorization l
  have hmem : ∀ r ∈ F, phi r ∈ B := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrI, _⟩
    rcases Finset.mem_Icc.mp hrI with ⟨hr1, hrM⟩
    refine Finset.mem_pi.mpr fun l hl => Finset.mem_range.mpr ?_
    have hle := (factorization_le_self (by omega) (hZ l hl)).trans hrM
    dsimp [phi]
    omega
  have hprod_Z : ∀ r ∈ F, ∏ l ∈ Z, l ^ (r.factorization l) = r := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrI, hrsub⟩
    have hr_ne : r ≠ 0 := by have := (Finset.mem_Icc.mp hrI).1; omega
    have h1 := Nat.prod_factorization_pow_eq_self hr_ne
    rw [Finsupp.prod, Nat.support_factorization] at h1
    conv_rhs => rw [← h1]
    refine (Finset.prod_subset (f := fun l : ℕ => l ^ (r.factorization l)) hrsub fun l _ hlnot => ?_).symm
    have hzero : r.factorization l = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [hzero, pow_zero]
  have hinj : Set.InjOn phi (F : Set ℕ) := by
    intro r1 hr1 r2 hr2 heq
    rw [← hprod_Z r1 hr1, ← hprod_Z r2 hr2]
    refine Finset.prod_congr rfl fun l hl => ?_
    have hfl := congrFun (congrFun heq l) hl
    simp only [phi] at hfl
    rw [hfl]
  have hval : ∀ r ∈ F, (1 : ℝ) / (r : ℝ) =
      ∏ l ∈ Z.attach, (1 : ℝ) / ((l.1 : ℝ) ^ (phi r l.1 l.2)) := by
    intro r hr
    conv_lhs => rw [← hprod_Z r hr]
    rw [Nat.cast_prod, ← Finset.prod_attach Z]
    simp only [Nat.cast_pow, one_div, Finset.prod_inv_distrib, phi]
  calc
    (∑ r ∈ F, (1 : ℝ) / (r : ℝ))
        = ∑ r ∈ F, ∏ l ∈ Z.attach, (1 : ℝ) / ((l.1 : ℝ) ^ (phi r l.1 l.2)) :=
          Finset.sum_congr rfl hval
    _ = ∑ f ∈ F.image phi, ∏ l ∈ Z.attach, (1 : ℝ) / ((l.1 : ℝ) ^ (f l.1 l.2)) :=
          (Finset.sum_image (f := fun f : (l : ℕ) → l ∈ Z → ℕ =>
            ∏ l ∈ Z.attach, (1 : ℝ) / ((l.1 : ℝ) ^ (f l.1 l.2))) hinj).symm
    _ ≤ ∑ f ∈ B, ∏ l ∈ Z.attach, (1 : ℝ) / ((l.1 : ℝ) ^ (f l.1 l.2)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
          intro f hf
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hf
          exact hmem r hr
    _ = ∏ l ∈ Z, ∑ e ∈ Finset.range (M + 1), (1 : ℝ) / ((l : ℝ) ^ e) := by
          exact (Finset.prod_sum Z (fun _ => Finset.range (M + 1))
            (fun l e => (1 : ℝ) / ((l : ℝ) ^ e))).symm
    _ ≤ ∏ l ∈ Z, Real.exp ((1 : ℝ) / ((l : ℝ) - 1)) := by
          refine Finset.prod_le_prod₀ (fun l _ => Finset.sum_nonneg fun _ _ => by positivity) ?_
          intro l hl
          have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (hZ l hl).two_le
          have hsub : (l : ℝ) - 1 ≠ 0 := by linarith
          have hrew : (l : ℝ) / ((l : ℝ) - 1) = (1 : ℝ) / ((l : ℝ) - 1) + 1 := by
            field_simp [hsub]; ring
          exact (geom_inv_range_le (hZ l hl).two_le M).trans (by rw [hrew]; exact Real.add_one_le_exp _)
    _ = Real.exp (∑ l ∈ Z, (1 : ℝ) / ((l : ℝ) - 1)) := (Real.exp_sum Z _).symm

/-! ### 5. Chebyshev prime count and Mertens prime-band bounds -/

private lemma chebyshev_large_prime_count {X : ℝ} {N : ℕ} {P : Finset ℕ}
    (hX : 1 < X) (hN : (N : ℝ) ≤ X)
    (hP : ∀ p ∈ P, p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ)) {m : ℕ} (hm : 0 < m) :
    (∑ p ∈ P, if m ≤ N / p then (1 : ℝ) else 0) ≤
      (2 * Real.log 4 * X / Real.log X) / (m : ℝ) := by
  classical
  have hlog : 0 < Real.log X := Real.log_pos hX
  let U := X / (m : ℝ)
  let S := P.filter (fun p => m ≤ N / p)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hsubset : S ⊆ Nat.primesLE ⌊U⌋₊ := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, hmp⟩
    have hpPr := hP p hpP
    have hmul : m * p ≤ N := (Nat.le_div_iff_mul_le hpPr.1.pos).mp hmp
    have hmulR : (m : ℝ) * (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmul
    refine Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hU).mpr ?_, hpPr.1⟩
    rw [le_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)]
    linarith
  have htheta : (S.card : ℝ) * (Real.log X / 2) ≤ Real.log 4 * U := by
    calc
      (S.card : ℝ) * (Real.log X / 2)
          = ∑ _p ∈ S, Real.log X / 2 := by simp
      _ ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpP := hP p (Finset.mem_filter.mp hp).1
            have hp2 : X < (p : ℝ) ^ 2 := by exact_mod_cast hpP.2
            have hv := Real.log_le_log (zero_lt_one.trans hX) hp2.le
            rw [Real.log_pow] at hv
            norm_num at hv
            linarith
      _ ≤ ∑ p ∈ Nat.primesLE ⌊U⌋₊, Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubset fun p hp _ =>
              Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
      _ = Chebyshev.theta U := (Chebyshev.theta_eq_sum_primesLE U).symm
      _ ≤ Real.log 4 * U := Chebyshev.theta_le_log4_mul_x hU
  rw [← Finset.sum_filter]
  change (∑ _p ∈ S, (1 : ℝ)) ≤ _
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  calc
    (S.card : ℝ) ≤ Real.log 4 * U / (Real.log X / 2) := (le_div_iff₀ (by positivity)).mpr htheta
    _ = (2 * Real.log 4 * X / Real.log X) / (m : ℝ) := by
          have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
          dsimp [U]
          field_simp [hmR, hlog.ne']

private lemma primes_Icc_eq_range (x : ℝ) :
    (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime = (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.two_le, h.1⟩, h.2⟩⟩

private lemma large_primes_band_sum_le {M C X : ℝ} (hC : 0 < C)
    (hm : ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p -
        (Real.log (Real.log x) + M)| ≤ C / Real.log x)
    (hX4 : 4 ≤ X) (hlogX : 10 * C ≤ Real.log X) :
    (∑ p ∈ (Finset.Icc 2 (⌊X⌋₊ - 1)).filter (fun p : ℕ => p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ)),
      (1 : ℝ) / (p : ℝ)) ≤ 1 := by
  classical
  have hXpos : 0 < X := by linarith
  have hsqrt2 : 2 ≤ Real.sqrt X := by
    rw [Real.le_sqrt (by norm_num) hXpos.le]; norm_num; linarith
  have hlog_pos : 0 < Real.log X := by
    have := Real.log_le_log (by norm_num) hX4
    have h4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  have hlog_sqrt : Real.log (Real.sqrt X) = Real.log X / 2 := Real.log_sqrt hXpos.le
  let PX := (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime
  let PS := (Finset.range (⌊Real.sqrt X⌋₊ + 1)).filter Nat.Prime
  let P := (Finset.Icc 2 (⌊X⌋₊ - 1)).filter (fun p : ℕ => p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ))
  have hsub1 : P ⊆ PX \ PS := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpI, hpPr, hpSq⟩
    rcases Finset.mem_Icc.mp hpI with ⟨_, hpN⟩
    have hpX : p ≤ ⌊X⌋₊ := by omega
    have hgt : Real.sqrt X < (p : ℝ) := by
      have hp2 : X < (p : ℝ) ^ 2 := by exact_mod_cast hpSq
      have hsq : Real.sqrt X < Real.sqrt ((p : ℝ) ^ 2) := Real.sqrt_lt_sqrt hXpos.le hp2
      rwa [Real.sqrt_sq (Nat.cast_nonneg p)] at hsq
    have hnot : ¬ p ≤ ⌊Real.sqrt X⌋₊ := by
      intro hle
      have hleR : (p : ℝ) ≤ Real.sqrt X := (Nat.cast_le.mpr hle).trans (Nat.floor_le (Real.sqrt_nonneg X))
      linarith
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpPr⟩,
      fun h => hnot (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp h).1))⟩
  have hPS_sub_PX : PS ⊆ PX := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpr, hpPr⟩
    have hle : Real.sqrt X ≤ X := by
      rw [Real.sqrt_le_left hXpos.le]; nlinarith
    have hfl : ⌊Real.sqrt X⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono hle
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hpr; omega), hpPr⟩
  have hdiff : (∑ p ∈ PX \ PS, (1 : ℝ) / (p : ℝ)) =
      (∑ p ∈ PX, (1 : ℝ) / (p : ℝ)) - (∑ p ∈ PS, (1 : ℝ) / (p : ℝ)) :=
    Finset.sum_sdiff_eq_sub hPS_sub_PX
  have hmX := (abs_le.mp (hm X (by linarith))).2
  have hmS := (abs_le.mp (hm (Real.sqrt X) hsqrt2)).1
  rw [hlog_sqrt] at hmS
  have hlogdiff : Real.log (Real.log X) - Real.log (Real.log X / 2) = Real.log 2 := by
    rw [← Real.log_div hlog_pos.ne' (by positivity)]
    congr 1
    field_simp [hlog_pos.ne']
  have hCbound : C / Real.log X + C / (Real.log X / 2) ≤ 3 / 10 := by
    have h1 : C / Real.log X + C / (Real.log X / 2) = 3 * C / Real.log X := by
      field_simp [hlog_pos.ne']; ring
    rw [h1, div_le_iff₀ hlog_pos]
    linarith
  calc
    (∑ p ∈ P, (1 : ℝ) / (p : ℝ))
        ≤ ∑ p ∈ PX \ PS, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => by positivity)
    _ = (∑ p ∈ PX, (1 : ℝ) / (p : ℝ)) - (∑ p ∈ PS, (1 : ℝ) / (p : ℝ)) := hdiff
    _ ≤ Real.log 2 + (C / Real.log X + C / (Real.log X / 2)) := by linarith [hmX, hmS, hlogdiff]
    _ ≤ 1 := by linarith [log_two_le_seven_tenths, hCbound]

private lemma rowMass_upper {M C X : ℝ} (hC : 0 < C)
    (hm : ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p -
        (Real.log (Real.log x) + M)| ≤ C / Real.log x)
    (hX4 : 4 ≤ X) (hlogX : 10 * C ≤ Real.log X) {d : ℕ} (hd : 0 < d) :
    (∑ p ∈ (Finset.Icc 2 (⌊X⌋₊ - 1)).filter (fun p : ℕ => p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ)),
      (( (⌊X⌋₊ - 1) / (p * d) : ℕ) : ℝ)) / X ≤ 1 / (d : ℝ) := by
  have hXpos : 0 < X := by linarith
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hNle : ((⌊X⌋₊ - 1 : ℕ) : ℝ) ≤ X := by
    have : ((⌊X⌋₊ - 1 : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast Nat.sub_le _ _
    exact this.trans (Nat.floor_le hXpos.le)
  have hband := large_primes_band_sum_le hC hm hX4 hlogX
  calc
    (∑ p ∈ (Finset.Icc 2 (⌊X⌋₊ - 1)).filter (fun p : ℕ => p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ)),
        (((⌊X⌋₊ - 1) / (p * d) : ℕ) : ℝ)) / X
        ≤ (∑ p ∈ (Finset.Icc 2 (⌊X⌋₊ - 1)).filter (fun p : ℕ => p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ)),
            X / ((p : ℝ) * (d : ℝ))) / X := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p hp => ?_) hXpos.le
          have hppos : (0 : ℝ) < (p : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos
          have hdiv : (((⌊X⌋₊ - 1) / (p * d) : ℕ) : ℝ) ≤ ((⌊X⌋₊ - 1 : ℕ) : ℝ) / ((p : ℝ) * (d : ℝ)) := by
            rw [le_div_iff₀ (mul_pos hppos hdR)]
            exact_mod_cast Nat.div_mul_le_self (⌊X⌋₊ - 1) (p * d)
          exact hdiv.trans (div_le_div_of_nonneg_right hNle (mul_pos hppos hdR).le)
    _ = (1 / (d : ℝ)) * (∑ p ∈ (Finset.Icc 2 (⌊X⌋₊ - 1)).filter
          (fun p : ℕ => p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ)), (1 : ℝ) / (p : ℝ)) := by
          have hterm : ∀ p : ℕ, X / ((p : ℝ) * (d : ℝ)) = (X / (d : ℝ)) * ((1 : ℝ) / (p : ℝ)) :=
            fun p => by ring
          simp_rw [hterm, ← Finset.mul_sum]
          field_simp [hXpos.ne', hdR.ne']
    _ ≤ (1 / (d : ℝ)) * 1 := mul_le_mul_of_nonneg_left hband (by positivity)
    _ = 1 / (d : ℝ) := mul_one _

private lemma rowMass_lower {M C X : ℝ} (hC : 0 < C)
    (hm : ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p -
        (Real.log (Real.log x) + M)| ≤ C / Real.log x)
    (hXbig : 8 ^ (8 : ℕ) ≤ X) (hlogX : 60 * C ≤ Real.log X)
    {d : ℕ} (hd : 0 < d) (hdle : (d : ℝ) ≤ X ^ ((1 : ℝ) / 8)) :
    (1 / 16 : ℝ) / (d : ℝ) ≤
      (∑ p ∈ (Finset.Icc 2 (⌊X⌋₊ - 1)).filter (fun p : ℕ => p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ)),
        (((⌊X⌋₊ - 1) / (p * d) : ℕ) : ℝ)) / X := by
  classical
  have hX16 : 16 ≤ X := by norm_num at hXbig; linarith
  have hXpos : 0 < X := by linarith
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlog_pos : 0 < Real.log X := Real.log_pos (by linarith)
  let x34 : ℝ := X ^ ((3 : ℝ) / 4)
  let x12 : ℝ := Real.sqrt X
  have hx12_eq : x12 = X ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow X
  have hx12_ge2 : 2 ≤ x12 := by
    rw [Real.le_sqrt (by norm_num) hXpos.le]; norm_num; linarith
  have hx34_ge2 : 2 ≤ x34 := by
    calc (2 : ℝ) ≤ X ^ ((1 : ℝ) / 2) := by rwa [← hx12_eq]
      _ ≤ X ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hx12_le_x34 : x12 ≤ x34 := by
    rw [hx12_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hx34_le_N : ⌊x34⌋₊ ≤ ⌊X⌋₊ - 1 := by
    have hx14 : 2 ≤ X ^ ((1 : ℝ) / 4) := by
      have h1 : (2 : ℝ) ^ (4 : ℕ) ≤ X := by norm_num; linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
      norm_num at h2
      exact h2
    have hx34_le : x34 + 1 ≤ X := by
      have hmul : x34 * X ^ ((1 : ℝ) / 4) = X := by
        dsimp [x34]
        rw [← Real.rpow_add hXpos]
        norm_num
      nlinarith [hx34_ge2]
    have hfl1 : ⌊x34⌋₊ + 1 ≤ ⌊X⌋₊ := by
      rw [← Nat.floor_add_one (by positivity : 0 ≤ x34)]
      exact Nat.floor_mono hx34_le
    omega
  let P34 := (Finset.range (⌊x34⌋₊ + 1)).filter Nat.Prime
  let P12 := (Finset.range (⌊x12⌋₊ + 1)).filter Nat.Prime
  let Q := P34 \ P12
  let P := (Finset.Icc 2 (⌊X⌋₊ - 1)).filter (fun p : ℕ => p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ))
  have hQsubP : Q ⊆ P := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hp34, hpnot12⟩
    rcases Finset.mem_filter.mp hp34 with ⟨hpr34, hpPr⟩
    have hp_le34 : p ≤ ⌊x34⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hpr34)
    have hp_gt12 : ⌊x12⌋₊ < p := by
      by_contra hle
      exact hpnot12 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpPr⟩)
    have hp_gtR : x12 < (p : ℝ) := (Nat.lt_floor_add_one x12).trans_le (by exact_mod_cast hp_gt12)
    have hpSq : X < ((p ^ 2 : ℕ) : ℝ) := by
      have h1 : x12 ^ 2 < (p : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg X]
      rw [Real.sq_sqrt hXpos.le] at h1
      exact_mod_cast h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpPr.two_le, hp_le34.trans hx34_le_N⟩, hpPr, hpSq⟩
  have hP12_sub_P34 : P12 ⊆ P34 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpr, hpPr⟩
    have hfl : ⌊x12⌋₊ ≤ ⌊x34⌋₊ := Nat.floor_mono hx12_le_x34
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hpr; omega), hpPr⟩
  have hQsum : (1 : ℝ) / 4 ≤ ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.sum_sdiff_eq_sub hP12_sub_P34]
    have hm34 := (abs_le.mp (hm x34 hx34_ge2)).1
    have hm12 := (abs_le.mp (hm x12 hx12_ge2)).2
    have hlog34 : Real.log x34 = (3 / 4 : ℝ) * Real.log X := by
      dsimp [x34]; rw [Real.log_rpow hXpos]
    have hlog12 : Real.log x12 = (1 / 2 : ℝ) * Real.log X := by
      dsimp [x12]; rw [Real.log_sqrt hXpos.le]; ring
    rw [hlog34] at hm34
    rw [hlog12] at hm12
    have hldiff : Real.log ((3 / 4 : ℝ) * Real.log X) - Real.log ((1 / 2 : ℝ) * Real.log X) =
        Real.log ((3 : ℝ) / 2) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp [hlog_pos.ne']
      ring
    have hCerr : C / ((3 / 4 : ℝ) * Real.log X) + C / ((1 / 2 : ℝ) * Real.log X) ≤ 1 / 12 := by
      have h1 : C / ((3 / 4 : ℝ) * Real.log X) + C / ((1 / 2 : ℝ) * Real.log X) =
          (10 / 3 : ℝ) * C / Real.log X := by
        field_simp [hlog_pos.ne']; ring
      rw [h1, div_le_iff₀ hlog_pos]
      linarith
    linarith [hm34, hm12, hldiff, hCerr, log_three_halves_ge]
  have hNge : X - 2 ≤ ((⌊X⌋₊ - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by linarith : (1 : ℝ) ≤ X)
    rw [Nat.cast_sub h1, Nat.cast_one]
    linarith [Nat.lt_floor_add_one X]
  have hXfrac : (3 : ℝ) / 4 ≤ (X - 2) / X := by
    rw [le_div_iff₀ hXpos]; linarith
  have hQcard : (Q.card : ℝ) / X ≤ (1 / 8 : ℝ) / (d : ℝ) := by
    have hcard : Q.card ≤ ⌊x34⌋₊ := by
      have hsub : Q ⊆ Finset.Icc 1 ⌊x34⌋₊ := by
        intro p hp
        rcases Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1 with ⟨hpr, hpPr⟩
        exact Finset.mem_Icc.mpr ⟨hpPr.one_le, Nat.lt_succ_iff.mp (Finset.mem_range.mp hpr)⟩
      calc Q.card ≤ (Finset.Icc 1 ⌊x34⌋₊).card := Finset.card_le_card hsub
        _ = ⌊x34⌋₊ := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hcardR : (Q.card : ℝ) ≤ x34 := (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
    have hX18 : (8 : ℝ) ≤ X ^ ((1 : ℝ) / 8) := by
      have h1 := Real.rpow_le_rpow (by positivity) hXbig (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      exact h1
    have hx34_pos : 0 < x34 := by positivity
    have hprod : x34 * (d : ℝ) * 8 ≤ X := by
      have h1 : x34 * X ^ ((1 : ℝ) / 8) * X ^ ((1 : ℝ) / 8) = X := by
        dsimp [x34]
        rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
        norm_num
      have h2 : x34 * (d : ℝ) ≤ x34 * X ^ ((1 : ℝ) / 8) :=
        mul_le_mul_of_nonneg_left hdle hx34_pos.le
      have h3 : (x34 * (d : ℝ)) * 8 ≤ (x34 * X ^ ((1 : ℝ) / 8)) * X ^ ((1 : ℝ) / 8) :=
        mul_le_mul h2 hX18 (by norm_num) (by positivity)
      linarith
    rw [div_le_div_iff₀ hXpos hdR]
    nlinarith [hcardR, hprod]
  have hsum_low :
      ((X - 2) / X) * (1 / (d : ℝ)) * (∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) - (Q.card : ℝ) / X ≤
      (∑ p ∈ Q, (((⌊X⌋₊ - 1) / (p * d) : ℕ) : ℝ)) / X := by
    have hpt : ∀ p ∈ Q, (X - 2) / ((p : ℝ) * (d : ℝ)) - 1 ≤ (((⌊X⌋₊ - 1) / (p * d) : ℕ) : ℝ) := by
      intro p hp
      have hpPr : p.Prime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      have hpd : 0 < p * d := Nat.mul_pos hpPr.pos hd
      have h1 := nat_div_ge_real_sub_one (⌊X⌋₊ - 1) (p * d) hpd
      rw [Nat.cast_mul] at h1
      have h2 : (X - 2) / ((p : ℝ) * (d : ℝ)) ≤ ((⌊X⌋₊ - 1 : ℕ) : ℝ) / ((p : ℝ) * (d : ℝ)) :=
        div_le_div_of_nonneg_right hNge (by positivity)
      linarith
    have hsumQ := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsumQ
    have hrew : (∑ p ∈ Q, (X - 2) / ((p : ℝ) * (d : ℝ))) =
        (X - 2) * (1 / (d : ℝ)) * (∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hrew] at hsumQ
    have hdiv := div_le_div_of_nonneg_right hsumQ hXpos.le
    rw [sub_div] at hdiv
    have hdiv2 : ((X - 2) * (1 / (d : ℝ)) * ∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) / X =
        ((X - 2) / X) * (1 / (d : ℝ)) * (∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) := by ring
    rwa [hdiv2] at hdiv
  have hQleP : (∑ p ∈ Q, (((⌊X⌋₊ - 1) / (p * d) : ℕ) : ℝ)) / X ≤
      (∑ p ∈ P, (((⌊X⌋₊ - 1) / (p * d) : ℕ) : ℝ)) / X :=
    div_le_div_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg hQsubP (fun _ _ _ => Nat.cast_nonneg _)) hXpos.le
  have hmain : (3 / 4 : ℝ) * (1 / (d : ℝ)) * (1 / 4 : ℝ) ≤
      ((X - 2) / X) * (1 / (d : ℝ)) * (∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) := by
    have h1 : (3 / 4 : ℝ) * (1 / (d : ℝ)) ≤ ((X - 2) / X) * (1 / (d : ℝ)) :=
      mul_le_mul_of_nonneg_right hXfrac (by positivity)
    exact mul_le_mul h1 hQsum (by norm_num) (by positivity)
  have hfinal : (1 / 16 : ℝ) / (d : ℝ) ≤ (3 / 4 : ℝ) * (1 / (d : ℝ)) * (1 / 4 : ℝ) - (1 / 8 : ℝ) / (d : ℝ) := by
    ring_nf; linarith
  linarith

/-! ### 6. Structural identities for `a`, `m`, and `lost` -/

private lemma primeFactors_filter_eq_inter {q : ℕ} {T : ℝ} :
    q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp T) =
      q.primeFactors ∩ (Finset.Icc 2 ⌊Real.exp T⌋₊).filter Nat.Prime := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc]
  constructor
  · rintro ⟨hlq, hle⟩
    have hlPr : l.Prime := Nat.prime_of_mem_primeFactors hlq
    exact ⟨hlq, ⟨hlPr.two_le, Nat.le_floor hle⟩, hlPr⟩
  · rintro ⟨hlq, ⟨_, hfl⟩, _⟩
    exact ⟨hlq, (Nat.cast_le.mpr hfl).trans (Nat.floor_le (Real.exp_pos T).le)⟩

private lemma prod_dvd_iff_subset_primeFactors {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime)
    {q : ℕ} (hq : q ≠ 0) :
    (∏ l ∈ S, l) ∣ q ↔ S ⊆ q.primeFactors := by
  constructor
  · intro hdvd l hl
    exact Nat.mem_primeFactors.mpr ⟨hS l hl, (Finset.dvd_prod_of_mem _ hl).trans hdvd, hq⟩
  · intro hsub
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.prod_insert hat]
      have haPr : a.Prime := hS a (Finset.mem_insert_self a t)
      have htPr : ∀ l ∈ t, l.Prime := fun l hl => hS l (Finset.mem_insert_of_mem hl)
      have ha_dvd : a ∣ q := Nat.dvd_of_mem_primeFactors (hsub (Finset.mem_insert_self a t))
      have ht_dvd : (∏ l ∈ t, l) ∣ q := ih htPr (fun l hl => hsub (Finset.mem_insert_of_mem hl))
      have hcop : a.Coprime (∏ l ∈ t, l) := by
        refine Nat.Coprime.prod_right fun l hl => ?_
        have hne : a ≠ l := fun h => hat (h ▸ hl)
        exact (Nat.coprime_primes haPr (htPr l hl)).mpr hne
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd ht_dvd

private lemma m_eq_sum_powersetCard {X T : ℝ} {N : ℕ} {P : Finset ℕ} (j : ℕ) :
    (∑ p ∈ P, ∑ q ∈ Finset.Icc 1 (N / p),
      (Nat.choose (q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp T)).card j : ℝ)) / X =
    ∑ S ∈ ((Finset.Icc 2 ⌊Real.exp T⌋₊).filter Nat.Prime).powersetCard j,
      (∑ p ∈ P, ((N / (p * ∏ l ∈ S, l) : ℕ) : ℝ)) / X := by
  classical
  let ZP := (Finset.Icc 2 ⌊Real.exp T⌋₊).filter Nat.Prime
  have hinner : ∀ p ∈ P,
      (∑ q ∈ Finset.Icc 1 (N / p),
        (Nat.choose (q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp T)).card j : ℝ)) =
      ∑ S ∈ ZP.powersetCard j, ((N / (p * ∏ l ∈ S, l) : ℕ) : ℝ) := by
    intro p hp
    have hq_step : ∀ q ∈ Finset.Icc 1 (N / p),
        (Nat.choose (q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp T)).card j : ℝ) =
        ∑ S ∈ ZP.powersetCard j, if (∏ l ∈ S, l) ∣ q then (1 : ℝ) else 0 := by
      intro q hq
      have hqne : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
      rw [primeFactors_filter_eq_inter]
      have hcard : (Nat.choose (q.primeFactors ∩ ZP).card j : ℝ) =
          (((q.primeFactors ∩ ZP).powersetCard j).card : ℝ) := by
        rw [Finset.card_powersetCard]
      rw [hcard]
      have hfil : (q.primeFactors ∩ ZP).powersetCard j =
          (ZP.powersetCard j).filter (fun S => (∏ l ∈ S, l) ∣ q) := by
        ext S
        simp only [Finset.mem_powersetCard, Finset.mem_filter]
        constructor
        · rintro ⟨hsub, hc⟩
          have hSZ : S ⊆ ZP := hsub.trans Finset.inter_subset_right
          have hSq : S ⊆ q.primeFactors := hsub.trans Finset.inter_subset_left
          have hSpr : ∀ l ∈ S, l.Prime := fun l hl => (Finset.mem_filter.mp (hSZ hl)).2
          exact ⟨⟨hSZ, hc⟩, (prod_dvd_iff_subset_primeFactors hSpr hqne).mpr hSq⟩
        · rintro ⟨⟨hSZ, hc⟩, hdvd⟩
          have hSpr : ∀ l ∈ S, l.Prime := fun l hl => (Finset.mem_filter.mp (hSZ hl)).2
          have hSq : S ⊆ q.primeFactors := (prod_dvd_iff_subset_primeFactors hSpr hqne).mp hdvd
          exact ⟨Finset.subset_inter hSq hSZ, hc⟩
      rw [hfil, ← Finset.sum_boole]
    rw [Finset.sum_congr rfl hq_step, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hI : Finset.Icc 1 (N / p) = Finset.Ioc 0 (N / p) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hI, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Nat.Ioc_filter_dvd_card_eq_div, Nat.div_div_eq_div_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.sum_div]

private lemma a_upper_bound {X T M C : ℝ} (hC : 0 < C)
    (hm : ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p -
        (Real.log (Real.log x) + M)| ≤ C / Real.log x)
    (hX4 : 4 ≤ X) (hT_le : Real.exp T ≤ X) (k : ℕ) :
    let N := ⌊X⌋₊ - 1
    let P := (Finset.Icc 2 N).filter (fun p : ℕ => p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ))
    let ZP := (Finset.Icc 2 ⌊Real.exp T⌋₊).filter Nat.Prime
    let V := ∑ l ∈ ZP, (1 : ℝ) / ((l : ℝ) - 1)
    let ω := fun q : ℕ => (q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp T)).card
    (∑ p ∈ P, ∑ q ∈ Finset.Icc 1 (N / p), if ω q = k then (1 : ℝ) else 0) / X ≤
      (2 * Real.log 4 * Real.exp (M + C + 1)) * Real.exp (-V) * V ^ k / (k.factorial : ℝ) := by
  classical
  dsimp only
  let N := ⌊X⌋₊ - 1
  let P := (Finset.Icc 2 N).filter (fun p : ℕ => p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ))
  let ZP := (Finset.Icc 2 ⌊Real.exp T⌋₊).filter Nat.Prime
  let V := ∑ l ∈ ZP, (1 : ℝ) / ((l : ℝ) - 1)
  let ω := fun q : ℕ => (q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp T)).card
  let BX := ⌊X⌋₊
  let Zall := (Finset.Icc 2 BX).filter Nat.Prime
  let Zbig := Zall \ ZP
  let Sk := (Finset.Icc 1 BX).filter (fun s : ℕ => s.primeFactors ⊆ ZP ∧ s.primeFactors.card = k)
  let Rset := (Finset.Icc 1 BX).filter (fun r : ℕ => r.primeFactors ⊆ Zbig)
  have hXpos : 0 < X := by linarith
  have hX1 : 1 < X := by linarith
  have hN_le_BX : N ≤ BX := Nat.sub_le _ _
  have hN_le_X : (N : ℝ) ≤ X := (Nat.cast_le.mpr hN_le_BX).trans (Nat.floor_le hXpos.le)
  have hZP_sub_Zall : ZP ⊆ Zall := by
    intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hlI, hlPr⟩
    rcases Finset.mem_Icc.mp hlI with ⟨hl2, hlT⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl2, hlT.trans (Nat.floor_mono hT_le)⟩, hlPr⟩
  -- Step 1: Factor every q with ω q = k into (s, r) ∈ Sk ×ˢ Rset with s * r = q
  have hfactor : ∀ p ∈ P,
      (∑ q ∈ Finset.Icc 1 (N / p), if ω q = k then (1 : ℝ) else 0) ≤
      ∑ sr ∈ Sk ×ˢ Rset, if sr.1 * sr.2 ≤ N / p then (1 : ℝ) else 0 := by
    intro p hp
    let Qk := (Finset.Icc 1 (N / p)).filter (fun q => ω q = k)
    let f : ℕ → ℕ × ℕ := fun q =>
      (∏ l ∈ q.primeFactors ∩ ZP, l ^ (q.factorization l),
       ∏ l ∈ q.primeFactors \ ZP, l ^ (q.factorization l))
    have hf_mul : ∀ q ∈ Qk, (f q).1 * (f q).2 = q := by
      intro q hq
      have hqne : q ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega
      have hprod := Nat.prod_factorization_pow_eq_self hqne
      rw [Finsupp.prod, Nat.support_factorization] at hprod
      dsimp [f]
      have hdisj : Disjoint (q.primeFactors ∩ ZP) (q.primeFactors \ ZP) :=
        Finset.disjoint_left.mpr fun l h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hunion : (q.primeFactors ∩ ZP) ∪ (q.primeFactors \ ZP) = q.primeFactors := by
        ext l; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← Finset.prod_union hdisj, hunion]
      exact hprod
    have hf_mem : ∀ q ∈ Qk, f q ∈ (Sk ×ˢ Rset).filter (fun sr => sr.1 * sr.2 ≤ N / p) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqI, hqω⟩
      rcases Finset.mem_Icc.mp hqI with ⟨hq1, hqNp⟩
      have hqne : q ≠ 0 := by omega
      have hqBX : q ≤ BX := hqNp.trans ((Nat.div_le_self N p).trans hN_le_BX)
      have hmul := hf_mul q hq
      have hs_pos : 0 < (f q).1 := by
        dsimp [f]
        exact Finset.prod_pos fun l hl => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hl).1).pos _
      have hr_pos : 0 < (f q).2 := by
        dsimp [f]
        exact Finset.prod_pos fun l hl => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hl).1).pos _
      have hs_le : (f q).1 ≤ BX := (Nat.le_mul_of_pos_right _ hr_pos).trans (hmul.le.trans hqBX)
      have hr_le : (f q).2 ≤ BX := (Nat.le_mul_of_pos_left _ hs_pos).trans (hmul.le.trans hqBX)
      have hpf_prod : ∀ A : Finset ℕ, A ⊆ q.primeFactors →
          (∏ l ∈ A, l ^ (q.factorization l)).primeFactors = A := by
        intro A hA
        have hne : ∏ l ∈ A, l ^ (q.factorization l) ≠ 0 :=
          (Finset.prod_pos fun l hl => pow_pos (Nat.prime_of_mem_primeFactors (hA hl)).pos _).ne'
        ext l
        constructor
        · intro hl
          rcases Nat.mem_primeFactors.mp hl with ⟨hlPr, hldvd, _⟩
          have hmemA : ∀ {B : Finset ℕ}, l ∣ ∏ m ∈ B, m ^ (q.factorization m) →
              ∃ m ∈ B, l ∣ m ^ (q.factorization m) := by
            intro B
            induction B using Finset.induction_on with
            | empty =>
              intro h
              have h1 := Nat.le_of_dvd one_pos h
              have h2 := hlPr.two_le
              omega
            | @insert a t hat ih =>
              rw [Finset.prod_insert hat]
              intro h
              rcases hlPr.dvd_mul.mp h with h1 | h2
              · exact ⟨a, Finset.mem_insert_self a t, h1⟩
              · obtain ⟨m, hm, hlm⟩ := ih h2
                exact ⟨m, Finset.mem_insert_of_mem hm, hlm⟩
          obtain ⟨m, hmA, hlm⟩ := hmemA hldvd
          have hmPr : m.Prime := Nat.prime_of_mem_primeFactors (hA hmA)
          have hlm' : l ∣ m := hlPr.dvd_of_dvd_pow hlm
          have hreq : l = m := (Nat.prime_dvd_prime_iff_eq hlPr hmPr).mp hlm'
          rwa [hreq]
        · intro hlA
          have hlq := hA hlA
          have hlPr : l.Prime := Nat.prime_of_mem_primeFactors hlq
          have hexp : 0 < q.factorization l :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hlq))
          have hdvd1 : l ∣ l ^ (q.factorization l) := dvd_pow_self l hexp.ne'
          have hdvd2 : l ^ (q.factorization l) ∣ ∏ m ∈ A, m ^ (q.factorization m) :=
            Finset.dvd_prod_of_mem _ hlA
          exact Nat.mem_primeFactors.mpr ⟨hlPr, hdvd1.trans hdvd2, hne⟩
      have hspf : (f q).1.primeFactors = q.primeFactors ∩ ZP := by
        dsimp [f]; exact hpf_prod _ Finset.inter_subset_left
      have hrpf : (f q).2.primeFactors = q.primeFactors \ ZP := by
        dsimp [f]; exact hpf_prod _ Finset.sdiff_subset
      have hscard : (f q).1.primeFactors.card = k := by
        rw [hspf, ← primeFactors_filter_eq_inter]
        exact hqω
      have hrsub : (f q).2.primeFactors ⊆ Zbig := by
        rw [hrpf]
        intro l hl
        rcases Finset.mem_sdiff.mp hl with ⟨hlq, hlnotZP⟩
        have hlPr : l.Prime := Nat.prime_of_mem_primeFactors hlq
        have hlle : l ≤ BX := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hlq)).trans hqBX
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlPr.two_le, hlle⟩, hlPr⟩, hlnotZP⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs_pos, hs_le⟩,
          hspf.symm ▸ Finset.inter_subset_right, hscard⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩, hrsub⟩
      · rw [hmul]; exact hqNp
    have hf_inj : Set.InjOn f (Qk : Set ℕ) := by
      intro q1 hq1 q2 hq2 heq
      rw [← hf_mul q1 hq1, ← hf_mul q2 hq2, heq]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card_of_injOn f (fun q hq => hf_mem q hq) hf_inj
  -- Step 2: Sum over p ∈ P and apply Chebyshev
  have hP_prop : ∀ p ∈ P, p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ) := fun p hp => (Finset.mem_filter.mp hp).2
  have hstep2 :
      (∑ p ∈ P, ∑ q ∈ Finset.Icc 1 (N / p), if ω q = k then (1 : ℝ) else 0) ≤
      (2 * Real.log 4 * X / Real.log X) *
        (∑ s ∈ Sk, (1 : ℝ) / (s : ℝ)) * (∑ r ∈ Rset, (1 : ℝ) / (r : ℝ)) := by
    calc
      (∑ p ∈ P, ∑ q ∈ Finset.Icc 1 (N / p), if ω q = k then (1 : ℝ) else 0)
          ≤ ∑ p ∈ P, ∑ sr ∈ Sk ×ˢ Rset, if sr.1 * sr.2 ≤ N / p then (1 : ℝ) else 0 :=
            Finset.sum_le_sum hfactor
      _ = ∑ sr ∈ Sk ×ˢ Rset, ∑ p ∈ P, if sr.1 * sr.2 ≤ N / p then (1 : ℝ) else 0 := Finset.sum_comm
      _ ≤ ∑ sr ∈ Sk ×ˢ Rset, (2 * Real.log 4 * X / Real.log X) / ((sr.1 * sr.2 : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun sr hsr => ?_
            rcases Finset.mem_product.mp hsr with ⟨hs, hr⟩
            have hs0 : 0 < sr.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
            have hr0 : 0 < sr.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
            exact chebyshev_large_prime_count hX1 hN_le_X hP_prop (Nat.mul_pos hs0 hr0)
      _ = (2 * Real.log 4 * X / Real.log X) *
            (∑ s ∈ Sk, (1 : ℝ) / (s : ℝ)) * (∑ r ∈ Rset, (1 : ℝ) / (r : ℝ)) := by
            rw [Finset.sum_product]
            simp_rw [Nat.cast_mul, show ∀ (a b c : ℝ), a / (b * c) = a * (1 / b) * (1 / c) by
              intro a b c; ring]
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  -- Step 3: Bound ∑_{s ∈ Sk} 1/s ≤ V^k / k!
  have hSk_bound : (∑ s ∈ Sk, (1 : ℝ) / (s : ℝ)) ≤ V ^ k / (k.factorial : ℝ) := by
    have hfib : (∑ s ∈ Sk, (1 : ℝ) / (s : ℝ)) =
        ∑ S ∈ ZP.powersetCard k,
          ∑ s ∈ Sk.filter (fun s => s.primeFactors = S), (1 : ℝ) / (s : ℝ) := by
      refine (Finset.sum_fiberwise_of_maps_to ?_ _).symm
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨_, hsub, hc⟩
      exact Finset.mem_powersetCard.mpr ⟨hsub, hc⟩
    rw [hfib]
    have h1 : (∑ S ∈ ZP.powersetCard k,
          ∑ s ∈ Sk.filter (fun s => s.primeFactors = S), (1 : ℝ) / (s : ℝ)) ≤
        esym ZP (fun l => (1 : ℝ) / ((l : ℝ) - 1)) k := by
      unfold esym
      refine Finset.sum_le_sum fun S hS => ?_
      have hSpr : ∀ l ∈ S, l.Prime := fun l hl =>
        (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hS).1 hl)).2
      have hsubF : Sk.filter (fun s => s.primeFactors = S) ⊆
          (Finset.Icc 1 BX).filter (fun s => s.primeFactors = S) := by
        intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hsSk, heq⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hsSk).1, heq⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsubF (fun _ _ _ => by positivity)).trans
        (sum_inv_fixed_primeFactors_le S hSpr BX)
    have hw_nn : ∀ l ∈ ZP, 0 ≤ (1 : ℝ) / ((l : ℝ) - 1) := by
      intro l hl
      have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hl).2.two_le
      exact div_nonneg zero_le_one (by linarith)
    have h2 := factorial_mul_esym_le ZP (fun l => (1 : ℝ) / ((l : ℝ) - 1)) hw_nn k
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    exact h1.trans ((le_div_iff₀' hfac_pos).mpr h2)
  -- Step 4: Bound ∑_{r ∈ Rset} 1/r ≤ exp(M + C + 1) * (log X) * exp(-V)
  have hRset_bound : (∑ r ∈ Rset, (1 : ℝ) / (r : ℝ)) ≤
      Real.exp (M + C + 1) * Real.log X * Real.exp (-V) := by
    have hZbig_pr : ∀ l ∈ Zbig, l.Prime := fun l hl =>
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hl).1).2
    have h1 := sum_inv_rough_le Zbig hZbig_pr BX
    have hsum_Zbig : (∑ l ∈ Zbig, (1 : ℝ) / ((l : ℝ) - 1)) =
        (∑ l ∈ Zall, (1 : ℝ) / ((l : ℝ) - 1)) - V := Finset.sum_sdiff_eq_sub hZP_sub_Zall
    have hsum_Zall : (∑ l ∈ Zall, (1 : ℝ) / ((l : ℝ) - 1)) ≤ Real.log (Real.log X) + M + C + 1 := by
      have hsplit : (∑ l ∈ Zall, (1 : ℝ) / ((l : ℝ) - 1)) =
          (∑ l ∈ Zall, (1 : ℝ) / (l : ℝ)) +
          (∑ l ∈ Zall, (1 : ℝ) / ((l : ℝ) * ((l : ℝ) - 1))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hl).2.two_le
        have hl0 : (l : ℝ) ≠ 0 := by linarith
        have hl1 : (l : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hl0, hl1]
        ring
      rw [hsplit]
      have hlogX1 : 1 ≤ Real.log X := by
        have h1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        have h2 := Real.log_le_log (Real.exp_pos 1) (h1.trans hX4)
        rwa [Real.log_exp] at h2
      have hmX := (abs_le.mp (hm X (by linarith))).2
      have hZall_eq : Zall = (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime := primes_Icc_eq_range X
      rw [← hZall_eq] at hmX
      have hCdiv : C / Real.log X ≤ C := by
        rw [div_le_iff₀ (by linarith : 0 < Real.log X)]
        nlinarith
      have htele : (∑ l ∈ Zall, (1 : ℝ) / ((l : ℝ) * ((l : ℝ) - 1))) ≤ 1 := by
        have hsub : Zall ⊆ Finset.Icc 2 BX := Finset.filter_subset _ _
        calc
          (∑ l ∈ Zall, (1 : ℝ) / ((l : ℝ) * ((l : ℝ) - 1)))
              ≤ ∑ l ∈ Finset.Icc 2 BX, (1 : ℝ) / ((l : ℝ) * ((l : ℝ) - 1)) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun l hl _ => ?_
                have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
                exact div_nonneg zero_le_one (by nlinarith)
          _ ≤ 1 / ((2 : ℝ) - 1) := sum_inv_mul_sub_one_le 2 BX (by norm_num)
          _ = 1 := by norm_num
      linarith
    have hlogXpos : 0 < Real.log X := Real.log_pos (by linarith)
    calc
      (∑ r ∈ Rset, (1 : ℝ) / (r : ℝ))
          ≤ Real.exp (∑ l ∈ Zbig, (1 : ℝ) / ((l : ℝ) - 1)) := h1
      _ = Real.exp ((∑ l ∈ Zall, (1 : ℝ) / ((l : ℝ) - 1)) - V) := by rw [hsum_Zbig]
      _ ≤ Real.exp (Real.log (Real.log X) + M + C + 1 - V) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (M + C + 1) * Real.log X * Real.exp (-V) := by
          have hexp_log : Real.exp (Real.log (Real.log X)) = Real.log X := Real.exp_log hlogXpos
          rw [show Real.log (Real.log X) + M + C + 1 - V =
                (M + C + 1) + Real.log (Real.log X) + (-V) by ring,
            Real.exp_add, Real.exp_add, hexp_log]
  -- Step 5: Combine
  have hlogXpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hdiv := div_le_div_of_nonneg_right hstep2 hXpos.le
  have hprod_le :
      (2 * Real.log 4 * X / Real.log X) * (∑ s ∈ Sk, (1 : ℝ) / (s : ℝ)) *
        (∑ r ∈ Rset, (1 : ℝ) / (r : ℝ)) ≤
      (2 * Real.log 4 * X / Real.log X) * (V ^ k / (k.factorial : ℝ)) *
        (Real.exp (M + C + 1) * Real.log X * Real.exp (-V)) := by
    have hcoef : 0 ≤ 2 * Real.log 4 * X / Real.log X := by
      have : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
      positivity
    have hSk_nn : 0 ≤ ∑ s ∈ Sk, (1 : ℝ) / (s : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    have hRs_nn : 0 ≤ ∑ r ∈ Rset, (1 : ℝ) / (r : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    have hV_nn : 0 ≤ V := Finset.sum_nonneg fun l hl => by
      have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hl).2.two_le
      exact div_nonneg zero_le_one (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hSk_bound hcoef) hRset_bound hRs_nn (by positivity)
  calc
    (∑ p ∈ P, ∑ q ∈ Finset.Icc 1 (N / p), if ω q = k then (1 : ℝ) else 0) / X
        ≤ ((2 * Real.log 4 * X / Real.log X) * (V ^ k / (k.factorial : ℝ)) *
            (Real.exp (M + C + 1) * Real.log X * Real.exp (-V))) / X :=
          hdiv.trans (div_le_div_of_nonneg_right hprod_le hXpos.le)
    _ = (2 * Real.log 4 * Real.exp (M + C + 1)) * Real.exp (-V) * V ^ k / (k.factorial : ℝ) := by
          field_simp [hXpos.ne', hlogXpos.ne']

end SmoothTriplesCofactorMassProof

open SmoothTriplesCofactorMassProof Filter
open scoped BigOperators

theorem Conjectures.Erdos.SmoothTriplesCofactorMassAndWindowTails : (by
  classical
  exact
    let N := fun X : ℝ => ⌊X⌋₊ - 1
    let P := fun X : ℝ => (Finset.Icc 2 (N X)).filter
      (fun p : ℕ => p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ))
    let R := fun X : ℝ => Real.log (Real.log X)
    let T := fun X : ℝ => R X / (20 * Real.log (R X))
    let W := fun X : ℝ => Real.log (T X)
    let ω := fun (X : ℝ) (q : ℕ) =>
      (q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp (T X))).card
    let V := fun X : ℝ =>
      ∑ l ∈ (Finset.Icc 2 ⌊Real.exp (T X)⌋₊).filter Nat.Prime, (1 : ℝ) / ((l : ℝ) - 1)
    let a := fun (X : ℝ) (k : ℕ) =>
      (∑ p ∈ P X, ∑ q ∈ Finset.Icc 1 (N X / p), if ω X q = k then (1 : ℝ) else 0) / X
    let m := fun (X : ℝ) (j : ℕ) =>
      (∑ p ∈ P X, ∑ q ∈ Finset.Icc 1 (N X / p), (Nat.choose (ω X q) j : ℝ)) / X
    let tail := fun (X r l u : ℝ) =>
      ∑ j ∈ (Finset.range (N X + 1)).filter (fun j : ℕ =>
        (j : ℝ) ≤ l * W X ∨ u * W X ≤ (j : ℝ)), r ^ j * m X j
    let Y := fun X : ℝ => Real.exp (3 * T X * W X / (5 * Real.log (W X)))
    let lost := fun X : ℝ =>
      (∑ p ∈ P X, ∑ d ∈ (Finset.Icc 1 (N X / p)).filter (fun d : ℕ =>
        Y X < (d : ℝ) ∧ Squarefree d ∧ ∀ l ∈ d.primeFactors, (l : ℝ) ≤ Real.exp (T X)),
        ((N X / (p * d) : ℕ) : ℝ)) / X
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
      (∀ k : ℕ, a X k ≤ C * Real.exp (-(V X)) * (V X) ^ k / (k.factorial : ℝ)) ∧
      (∀ j : ℕ, m X j ≤ C * (V X) ^ j / (j.factorial : ℝ)) ∧
      (∀ j : ℕ, (j : ℝ) ≤ 11 * W X / 5 → c * (V X) ^ j / (j.factorial : ℝ) ≤ m X j) ∧
      tail X 1 (19/100) (11/5) + lost X ≤ C * (T X) ^ ((253 : ℝ) / 500) ∧
      tail X (1/100) (17/2500) (17/1250) ≤ C * (T X) ^ ((943 : ℝ) / 100000)) := by
  classical
  obtain ⟨M, CM, hCM, hm⟩ := SmoothTriplesMertens.mertens_reciprocal_sum
  -- Constants
  let KV : ℝ := |M| + CM + 1
  let K0 : ℝ := 10
  let Kdiff : ℝ := K0 + 1
  let c0 : ℝ := (1 / 24 : ℝ) * Real.exp (-(5 * Kdiff))
  let C1 : ℝ := 2 * Real.log 4 * Real.exp (M + CM + 1)
  let C4 : ℝ := Real.exp ((19 / 100 : ℝ) * KV) + Real.exp ((11 / 5 : ℝ) * KV) + 1
  let C5 : ℝ := Real.exp ((17 / 2500 : ℝ) * KV) + Real.exp ((17 / 1250 : ℝ) * KV)
  let C0 : ℝ := max (max C1 1) (max C4 C5)
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hC1_pos : 0 < C1 := by
    have : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    dsimp [C1]; positivity
  have hC0 : 0 < C0 := lt_of_lt_of_le hC1_pos ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨c0, C0, hc0, hC0, ?_⟩
  -- Asymptotic growth of R(X), T(X), W(X)
  let R : ℝ → ℝ := fun X => Real.log (Real.log X)
  let T : ℝ → ℝ := fun X => R X / (20 * Real.log (R X))
  let W : ℝ → ℝ := fun X => Real.log (T X)
  have hR_top : Tendsto R atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hT_top : Tendsto T atTop atTop := by
    have hdiv : Tendsto (fun r : ℝ => r / (20 * Real.log r)) atTop atTop := by
      have hlo : (fun r : ℝ => Real.log r) =o[atTop] (fun r : ℝ => r) := Real.isLittleO_log_id_atTop
      rw [Filter.tendsto_atTop]
      intro B
      have hε : 0 < 1 / (20 * max B 1) := by positivity
      filter_upwards [hlo.bound hε, eventually_gt_atTop (1 : ℝ)] with r hr hr1
      have hlog_pos : 0 < Real.log r := Real.log_pos hr1
      have hlog_le : Real.log r ≤ (1 / (20 * max B 1)) * r := by
        simpa [Real.norm_eq_abs, abs_of_pos hlog_pos, abs_of_pos (zero_lt_one.trans hr1)] using hr
      have hB1 : B ≤ max B 1 := le_max_left _ _
      have hB1_pos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have h1 : 20 * Real.log r * max B 1 ≤ r := by
        have := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 20 * max B 1)
        have hmul : 20 * max B 1 * (1 / (20 * max B 1) * r) = r := by
          field_simp [hB1_pos.ne']
        linarith
      have h2 : max B 1 ≤ r / (20 * Real.log r) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      exact hB1.trans h2
    exact hdiv.comp hR_top
  have hW_top : Tendsto W atTop atTop := Real.tendsto_log_atTop.comp hT_top
  have hrankin := Conjectures.Erdos.SmoothTriplesRankinDivisorTail 1 (3 / 5) (1 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  have hT_rankin : ∀ᶠ X : ℝ in atTop, ∀ H : ℕ,
      let WX := Real.log (T X)
      let YX := Real.exp ((3 / 5 : ℝ) * T X * WX / Real.log WX)
      let I := (Finset.Icc 1 H).filter (fun d : ℕ =>
        YX < (d : ℝ) ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, (p : ℝ) ≤ Real.exp (T X))
      (∑ d ∈ I, (1 : ℝ) ^ d.primeFactors.card / (d : ℝ)) ≤
        (T X) ^ ((1 : ℝ) - 9 * (3 / 5 : ℝ) / 10 + 1 / 100) :=
    hT_top.eventually hrankin
  filter_upwards [
    eventually_ge_atTop (max ((8 : ℝ) ^ (8 : ℕ)) (Real.exp (60 * CM + 10))),
    hR_top.eventually (eventually_ge_atTop (Real.exp 1)),
    hT_top.eventually (eventually_ge_atTop (10 : ℝ)),
    hW_top.eventually (eventually_ge_atTop (max 20 (10 * (KV + Kdiff)))),
    hT_rankin
  ] with X hX_big hR_ge hT_ge hW_ge hrank_X
  have hX88 : (8 : ℝ) ^ (8 : ℕ) ≤ X := (le_max_left _ _).trans hX_big
  have hX_exp : Real.exp (60 * CM + 10) ≤ X := (le_max_right _ _).trans hX_big
  have hX4 : 4 ≤ X := by norm_num at hX88; linarith
  have hXpos : 0 < X := by linarith
  have hlogX_ge : 60 * CM + 10 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hX_exp
    rwa [Real.log_exp] at this
  have hlogX10 : 10 * CM ≤ Real.log X := by linarith
  have hlogX60 : 60 * CM ≤ Real.log X := by linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  have hRX_pos : 0 < R X := lt_of_lt_of_le (Real.exp_pos 1) hR_ge
  have hlogR_ge1 : 1 ≤ Real.log (R X) := by
    have := Real.log_le_log (Real.exp_pos 1) hR_ge
    rwa [Real.log_exp] at this
  have hTX_ge10 : 10 ≤ T X := hT_ge
  have hTX_pos : 0 < T X := by linarith
  have hTX_ge1 : 1 ≤ T X := by linarith
  have hWX_ge20 : 20 ≤ W X := (le_max_left _ _).trans hW_ge
  have hWX_geK : 10 * (KV + Kdiff) ≤ W X := (le_max_right _ _).trans hW_ge
  have hWX_pos : 0 < W X := by linarith
  have hTX_le_RX : T X ≤ R X := by
    dsimp [T]
    have hden : 1 ≤ 20 * Real.log (R X) := by linarith
    exact div_le_self hRX_pos.le hden
  have hexpT_ge2 : 2 ≤ Real.exp (T X) := by
    have := Real.add_one_le_exp (T X); linarith
  have hexpT_le_X : Real.exp (T X) ≤ X := by
    have h1 : T X ≤ Real.log X := by
      have hlogR_le : R X ≤ Real.log X := by
        dsimp [R]
        linarith [Real.log_le_sub_one_of_pos hlogX_pos]
      exact hTX_le_RX.trans hlogR_le
    calc Real.exp (T X) ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr h1
      _ = X := Real.exp_log hXpos
  let NX := ⌊X⌋₊ - 1
  let PX := (Finset.Icc 2 NX).filter (fun p : ℕ => p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ))
  let ZP := (Finset.Icc 2 ⌊Real.exp (T X)⌋₊).filter Nat.Prime
  let VX := ∑ l ∈ ZP, (1 : ℝ) / ((l : ℝ) - 1)
  let SX := ∑ l ∈ ZP, (1 : ℝ) / (l : ℝ)
  have hZP_eq : ZP = (Finset.range (⌊Real.exp (T X)⌋₊ + 1)).filter Nat.Prime :=
    primes_Icc_eq_range (Real.exp (T X))
  -- Compare SX, VX, and W X
  have hSX_mertens : |SX - (W X + M)| ≤ CM := by
    have hmT := hm (Real.exp (T X)) hexpT_ge2
    rw [Real.log_exp, ← hZP_eq] at hmT
    have hdiv : CM / T X ≤ CM := by
      rw [div_le_iff₀ hTX_pos]; nlinarith
    exact hmT.trans hdiv
  have hVX_ge_SX : SX ≤ VX := by
    refine Finset.sum_le_sum fun l hl => ?_
    have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hl).2.two_le
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hVX_le_SX1 : VX ≤ SX + 1 := by
    have hdiff : VX - SX = ∑ l ∈ ZP, (1 : ℝ) / ((l : ℝ) * ((l : ℝ) - 1)) := by
      dsimp [VX, SX]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hl).2.two_le
      have hl0 : (l : ℝ) ≠ 0 := by linarith
      have hl1 : (l : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hl0, hl1]
      ring
    have htele : (∑ l ∈ ZP, (1 : ℝ) / ((l : ℝ) * ((l : ℝ) - 1))) ≤ 1 := by
      have hsub : ZP ⊆ Finset.Icc 2 ⌊Real.exp (T X)⌋₊ := Finset.filter_subset _ _
      calc
        (∑ l ∈ ZP, (1 : ℝ) / ((l : ℝ) * ((l : ℝ) - 1)))
            ≤ ∑ l ∈ Finset.Icc 2 ⌊Real.exp (T X)⌋₊, (1 : ℝ) / ((l : ℝ) * ((l : ℝ) - 1)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun l hl _ => ?_
              have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
              exact div_nonneg zero_le_one (by nlinarith only [hl2])
        _ ≤ 1 / ((2 : ℝ) - 1) := sum_inv_mul_sub_one_le 2 ⌊Real.exp (T X)⌋₊ (by norm_num)
        _ = 1 := by norm_num
    linarith
  have hVX_le_W : VX ≤ W X + KV := by
    have h1 := (abs_le.mp hSX_mertens).2
    have hM : M ≤ |M| := le_abs_self M
    dsimp [KV]
    linarith
  have hVX_ge_W : W X - KV ≤ VX := by
    have h1 := (abs_le.mp hSX_mertens).1
    have hM : -|M| ≤ M := neg_abs_le M
    dsimp [KV]
    linarith
  have hKV_nn : 0 ≤ KV := by dsimp [KV]; positivity
  have hKdiff_nn : 0 ≤ Kdiff := by dsimp [Kdiff, K0]; norm_num
  have hVX_pos : 0 < VX := by linarith
  -- Goal 1: uniform Poisson domination for a X k
  have hgoal1 : ∀ k : ℕ,
      (∑ p ∈ PX, ∑ q ∈ Finset.Icc 1 (NX / p),
        if (q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp (T X))).card = k
        then (1 : ℝ) else 0) / X ≤
      C0 * Real.exp (-VX) * VX ^ k / (k.factorial : ℝ) := by
    intro k
    have h1 := a_upper_bound hCM hm hX4 hexpT_le_X k
    have hC1_le : C1 ≤ C0 := (le_max_left _ _).trans (le_max_left _ _)
    refine h1.trans ?_
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hVX_pos.le k)
    exact mul_le_mul_of_nonneg_right hC1_le (Real.exp_pos _).le
  -- Goal 2: upper bound on binomial moments m X j
  have hm_upper_1 : ∀ j : ℕ,
      (∑ p ∈ PX, ∑ q ∈ Finset.Icc 1 (NX / p),
        (Nat.choose (q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp (T X))).card j : ℝ)) / X ≤
      VX ^ j / (j.factorial : ℝ) := by
    intro j
    rw [m_eq_sum_powersetCard j]
    have h1 : (∑ S ∈ ZP.powersetCard j, (∑ p ∈ PX, ((NX / (p * ∏ l ∈ S, l) : ℕ) : ℝ)) / X) ≤
        esym ZP (fun l => (1 : ℝ) / (l : ℝ)) j := by
      unfold esym
      refine Finset.sum_le_sum fun S hS => ?_
      have hd_pos : 0 < ∏ l ∈ S, l :=
        Finset.prod_pos fun l hl => (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hS).1 hl)).2.pos
      have hrm := rowMass_upper hCM hm hX4 hlogX10 hd_pos
      refine hrm.trans_eq ?_
      rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
      simp only [one_div]
    have h2 : esym ZP (fun l => (1 : ℝ) / (l : ℝ)) j ≤ SX ^ j / (j.factorial : ℝ) := by
      have hw : ∀ l ∈ ZP, 0 ≤ (1 : ℝ) / (l : ℝ) := fun _ _ => by positivity
      have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
      exact (le_div_iff₀' hfac_pos).mpr (factorial_mul_esym_le ZP _ hw j)
    have hSX_nn : 0 ≤ SX := Finset.sum_nonneg fun _ _ => by positivity
    have h3 : SX ^ j / (j.factorial : ℝ) ≤ VX ^ j / (j.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hSX_nn hVX_ge_SX j) (Nat.cast_nonneg _)
    exact (h1.trans h2).trans h3
  have hgoal2 : ∀ j : ℕ,
      (∑ p ∈ PX, ∑ q ∈ Finset.Icc 1 (NX / p),
        (Nat.choose (q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp (T X))).card j : ℝ)) / X ≤
      C0 * VX ^ j / (j.factorial : ℝ) := by
    intro j
    have h1le : 1 ≤ C0 := (le_max_right _ _).trans (le_max_left _ _)
    refine (hm_upper_1 j).trans ?_
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc VX ^ j = 1 * VX ^ j := (one_mul _).symm
      _ ≤ C0 * VX ^ j := mul_le_mul_of_nonneg_right h1le (pow_nonneg hVX_pos.le j)
  -- Goal 3: lower bound on binomial moments m X j for j ≤ 11 * W X / 5
  have hgoal3 : ∀ j : ℕ, (j : ℝ) ≤ 11 * W X / 5 →
      c0 * VX ^ j / (j.factorial : ℝ) ≤
      (∑ p ∈ PX, ∑ q ∈ Finset.Icc 1 (NX / p),
        (Nat.choose (q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp (T X))).card j : ℝ)) / X := by
    intro j hj
    rw [m_eq_sum_powersetCard j]
    let ZP' := ZP.filter (fun l : ℕ => 10 ≤ l)
    let S1 := ∑ l ∈ ZP', (1 : ℝ) / (l : ℝ)
    let S2 := ∑ l ∈ ZP', ((1 : ℝ) / (l : ℝ)) ^ 2
    have hZP'_sub : ZP' ⊆ ZP := Finset.filter_subset _ _
    -- Compare VX - S1 ≤ Kdiff = 11
    have hV_sub_S1 : VX - S1 ≤ Kdiff := by
      have hS_sub_S1 : SX - S1 ≤ K0 := by
        have hdiff : SX - S1 = ∑ l ∈ ZP \ ZP', (1 : ℝ) / (l : ℝ) :=
          (Finset.sum_sdiff_eq_sub hZP'_sub).symm
        rw [hdiff]
        have hsub : ZP \ ZP' ⊆ Finset.Icc 1 10 := by
          intro l hl
          rcases Finset.mem_sdiff.mp hl with ⟨hlZP, hlnot⟩
          have hl1 : 1 ≤ l := (Finset.mem_filter.mp hlZP).2.one_le
          have hl10 : l < 10 := by
            by_contra hge
            exact hlnot (Finset.mem_filter.mpr ⟨hlZP, by omega⟩)
          exact Finset.mem_Icc.mpr ⟨hl1, by omega⟩
        calc
          (∑ l ∈ ZP \ ZP', (1 : ℝ) / (l : ℝ))
              ≤ ∑ l ∈ ZP \ ZP', (1 : ℝ) := by
                refine Finset.sum_le_sum fun l hl => ?_
                have hl1 : (1 : ℝ) ≤ (l : ℝ) := by
                  exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hl).1).2.one_le
                exact div_le_one_of_le₀ hl1 (by positivity)
          _ = ((ZP \ ZP').card : ℝ) := by simp
          _ ≤ ((Finset.Icc 1 10).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          _ = K0 := by dsimp [K0]; norm_num [Nat.card_Icc]
      dsimp [Kdiff]
      linarith [hVX_le_SX1]
    have hS1_ge : 9 * W X / 10 ≤ S1 := by
      have h1 : W X - KV - Kdiff ≤ S1 := by linarith [hVX_ge_W, hV_sub_S1]
      linarith [hWX_geK]
    have hS1_pos : 0 < S1 := by linarith
    have hS1_le_V : S1 ≤ VX := by
      have h1 : S1 ≤ SX := Finset.sum_le_sum_of_subset_of_nonneg hZP'_sub (fun _ _ _ => by positivity)
      exact h1.trans hVX_ge_SX
    -- Bound S2 ≤ 1/9
    have hS2_le : S2 ≤ 1 / 9 := by
      have hsub : ZP' ⊆ Finset.Icc 10 ⌊Real.exp (T X)⌋₊ := by
        intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hlZP, hl10⟩
        exact Finset.mem_Icc.mpr ⟨hl10, (Finset.mem_Icc.mp (Finset.mem_filter.mp hlZP).1).2⟩
      calc
        S2 ≤ ∑ l ∈ ZP', (1 : ℝ) / ((l : ℝ) * ((l : ℝ) - 1)) := by
              refine Finset.sum_le_sum fun l hl => ?_
              have hl10 : (10 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hl).2
              rw [one_div_pow]
              exact one_div_le_one_div_of_le (by nlinarith only [hl10]) (by nlinarith only [hl10])
        _ ≤ ∑ l ∈ Finset.Icc 10 ⌊Real.exp (T X)⌋₊, (1 : ℝ) / ((l : ℝ) * ((l : ℝ) - 1)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun l hl _ => ?_
              have hl10 : (10 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
              exact div_nonneg zero_le_one (by nlinarith only [hl10])
        _ ≤ 1 / ((10 : ℝ) - 1) := sum_inv_mul_sub_one_le 10 ⌊Real.exp (T X)⌋₊ (by norm_num)
        _ = 1 / 9 := by norm_num
    -- Collision bound: (2/3) * S1^j ≤ j! * esym ZP' (1/l) j
    have hcoll : (2 / 3 : ℝ) * S1 ^ j ≤ (j.factorial : ℝ) * esym ZP' (fun l => (1 : ℝ) / (l : ℝ)) j := by
      have hw : ∀ l ∈ ZP', 0 ≤ (1 : ℝ) / (l : ℝ) := fun _ _ => by positivity
      have hge := factorial_mul_esym_ge ZP' (fun l => (1 : ℝ) / (l : ℝ)) hw hS1_pos j
      have herr : ((j : ℝ) * ((j : ℝ) - 1) / 2) * (S2 / S1 ^ 2) ≤ 1 / 3 := by
        have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        have hj_sq : (j : ℝ) * ((j : ℝ) - 1) ≤ (11 * W X / 5) ^ 2 := by nlinarith only [hj, hj_nn, hWX_pos]
        have hS1_sq : (9 * W X / 10) ^ 2 ≤ S1 ^ 2 := by nlinarith only [hS1_ge, hWX_pos]
        have hS2_div : S2 / S1 ^ 2 ≤ (1 / 9 : ℝ) / (9 * W X / 10) ^ 2 :=
          div_le_div₀ (by norm_num) hS2_le (by positivity) hS1_sq
        have hprod : ((j : ℝ) * ((j : ℝ) - 1) / 2) * (S2 / S1 ^ 2) ≤
            ((11 * W X / 5) ^ 2 / 2) * ((1 / 9 : ℝ) / (9 * W X / 10) ^ 2) := by
          by_cases hj0 : j = 0
          · subst hj0; simp; positivity
          · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
            have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hS2div_nn : 0 ≤ S2 / S1 ^ 2 := div_nonneg hS2_nn (sq_nonneg S1)
            exact mul_le_mul (by linarith only [hj_sq]) hS2_div hS2div_nn (by positivity)
        have hval2 : ((11 * W X / 5) ^ 2 / 2) * ((1 / 9 : ℝ) / (9 * W X / 10) ^ 2) ≤ 1 / 3 := by
          have heq : ((11 * W X / 5) ^ 2 / 2) * ((1 / 9 : ℝ) / (9 * W X / 10) ^ 2) = 242 / 729 := by
            field_simp [hWX_pos.ne']
            ring
          rw [heq]; norm_num
        exact hprod.trans hval2
      have hcoef : (2 / 3 : ℝ) ≤ 1 - ((j : ℝ) * ((j : ℝ) - 1) / 2) * (S2 / S1 ^ 2) := by linarith only [herr]
      exact (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hS1_pos.le j)).trans hge
    -- Compare (S1 / VX)^j ≥ exp(-(5 * Kdiff))
    have hratio : Real.exp (-(5 * Kdiff)) * VX ^ j ≤ S1 ^ j := by
      let δ : ℝ := (VX - S1) / VX
      have hδ0 : 0 ≤ δ := div_nonneg (by linarith) hVX_pos.le
      have hδ1 : δ ≤ 1 / 2 := by
        dsimp [δ]
        rw [div_le_iff₀ hVX_pos]
        linarith [hV_sub_S1, hVX_ge_W, hWX_geK]
      have h1sub : 1 - δ = S1 / VX := by
        dsimp [δ]; field_simp [hVX_pos.ne']; ring
      have hstep := one_sub_ge_exp_neg_two hδ0 hδ1
      rw [h1sub] at hstep
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hstep j
      rw [← Real.exp_nat_mul, div_pow] at hpow
      have hjδ : (j : ℝ) * (2 * δ) ≤ 5 * Kdiff := by
        have hVX_ge : 9 * W X / 10 ≤ VX := hS1_ge.trans hS1_le_V
        have hδ_le : δ ≤ Kdiff / (9 * W X / 10) :=
          div_le_div₀ hKdiff_nn hV_sub_S1 (by positivity) hVX_ge
        have h1 : (j : ℝ) * (2 * δ) ≤ (11 * W X / 5) * (2 * (Kdiff / (9 * W X / 10))) := by
          refine mul_le_mul hj (by linarith only [hδ_le]) (by linarith only [hδ0]) (by positivity)
        have h2 : (11 * W X / 5) * (2 * (Kdiff / (9 * W X / 10))) = (44 / 9 : ℝ) * Kdiff := by
          field_simp [hWX_pos.ne']; ring
        linarith only [h1, h2, hKdiff_nn]
      have hexp_le : Real.exp (-(5 * Kdiff)) ≤ Real.exp ((j : ℝ) * -(2 * δ)) := by
        apply Real.exp_le_exp.mpr
        linarith [show (j : ℝ) * -(2 * δ) = -((j : ℝ) * (2 * δ)) by ring]
      have hmul := mul_le_mul_of_nonneg_right (hexp_le.trans hpow) (pow_nonneg hVX_pos.le j)
      rwa [div_mul_cancel₀ _ (pow_ne_zero j hVX_pos.ne')] at hmul
    -- Each divisor d = ∏_{l ∈ S} l for S ∈ ZP'.powersetCard j satisfies d ≤ X^(1/8)
    have hprod_le_X18 : ∀ S ∈ ZP'.powersetCard j, ((∏ l ∈ S, l : ℕ) : ℝ) ≤ X ^ ((1 : ℝ) / 8) := by
      intro S hS
      rcases Finset.mem_powersetCard.mp hS with ⟨hSZ, hScard⟩
      have h1 : ((∏ l ∈ S, l : ℕ) : ℝ) ≤ (Real.exp (T X)) ^ j := by
        rw [Nat.cast_prod]
        calc
          (∏ l ∈ S, (l : ℝ)) ≤ ∏ _l ∈ S, Real.exp (T X) := by
                refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun l hl => ?_
                have hlZP := hZP'_sub (hSZ hl)
                have hfl := (Finset.mem_Icc.mp (Finset.mem_filter.mp hlZP).1).2
                exact (Nat.cast_le.mpr hfl).trans (Nat.floor_le (Real.exp_pos _).le)
          _ = (Real.exp (T X)) ^ j := by rw [Finset.prod_const, hScard]
      have h2 : (Real.exp (T X)) ^ j = Real.exp ((j : ℝ) * T X) := by
        rw [← Real.exp_nat_mul]
      have h3 : (j : ℝ) * T X ≤ (1 / 8 : ℝ) * Real.log X := by
        have hW_le_logR : W X ≤ Real.log (R X) := Real.log_le_log hTX_pos hTX_le_RX
        have hWT : W X * T X ≤ R X / 20 := by
          dsimp [T]
          have h1' : W X * (R X / (20 * Real.log (R X))) ≤
              Real.log (R X) * (R X / (20 * Real.log (R X))) :=
            mul_le_mul_of_nonneg_right hW_le_logR (by positivity)
          have h2' : Real.log (R X) * (R X / (20 * Real.log (R X))) = R X / 20 := by
            have hlr : Real.log (R X) ≠ 0 := by linarith
            field_simp [hlr]
          linarith
        have hR_le_logX : R X ≤ Real.log X := by
          dsimp [R]; linarith only [Real.log_le_sub_one_of_pos hlogX_pos]
        have hjT : (j : ℝ) * T X ≤ (11 * W X / 5) * T X :=
          mul_le_mul_of_nonneg_right hj hTX_pos.le
        linarith only [hjT, hWT, hR_le_logX, hlogX_pos]
      rw [h2] at h1
      rw [Real.rpow_def_of_pos hXpos]
      exact h1.trans (Real.exp_le_exp.mpr (by linarith))
    -- Put together lower bound on m X j
    have hsub_pc : ZP'.powersetCard j ⊆ ZP.powersetCard j := Finset.powersetCard_mono hZP'_sub
    have hlow_sum : (1 / 16 : ℝ) * esym ZP' (fun l => (1 : ℝ) / (l : ℝ)) j ≤
        ∑ S ∈ ZP.powersetCard j, (∑ p ∈ PX, ((NX / (p * ∏ l ∈ S, l) : ℕ) : ℝ)) / X := by
      calc
        (1 / 16 : ℝ) * esym ZP' (fun l => (1 : ℝ) / (l : ℝ)) j
            = ∑ S ∈ ZP'.powersetCard j, (1 / 16 : ℝ) / ((∏ l ∈ S, l : ℕ) : ℝ) := by
              unfold esym
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S _ => ?_
              simp only [Nat.cast_prod, div_eq_mul_inv, one_mul, ← Finset.prod_inv_distrib]
        _ ≤ ∑ S ∈ ZP'.powersetCard j, (∑ p ∈ PX, ((NX / (p * ∏ l ∈ S, l) : ℕ) : ℝ)) / X := by
              refine Finset.sum_le_sum fun S hS => ?_
              have hd_pos : 0 < ∏ l ∈ S, l := Finset.prod_pos fun l hl =>
                (Finset.mem_filter.mp (hZP'_sub ((Finset.mem_powersetCard.mp hS).1 hl))).2.pos
              exact rowMass_lower hCM hm hX88 hlogX60 hd_pos (hprod_le_X18 S hS)
        _ ≤ ∑ S ∈ ZP.powersetCard j, (∑ p ∈ PX, ((NX / (p * ∏ l ∈ S, l) : ℕ) : ℝ)) / X :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_pc (fun _ _ _ => by positivity)
    have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hcomb : c0 * VX ^ j / (j.factorial : ℝ) ≤
        (1 / 16 : ℝ) * esym ZP' (fun l => (1 : ℝ) / (l : ℝ)) j := by
      rw [div_le_iff₀ hfac_pos]
      calc
        c0 * VX ^ j = (1 / 16 : ℝ) * ((2 / 3 : ℝ) * (Real.exp (-(5 * Kdiff)) * VX ^ j)) := by
              dsimp [c0]; ring
        _ ≤ (1 / 16 : ℝ) * ((2 / 3 : ℝ) * S1 ^ j) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio (by norm_num)) (by norm_num)
        _ ≤ (1 / 16 : ℝ) * ((j.factorial : ℝ) * esym ZP' (fun l => (1 : ℝ) / (l : ℝ)) j) :=
              mul_le_mul_of_nonneg_left hcoll (by norm_num)
        _ = (1 / 16 : ℝ) * esym ZP' (fun l => (1 : ℝ) / (l : ℝ)) j * (j.factorial : ℝ) := by ring
    exact hcomb.trans hlow_sum
  -- Goal 4: tail X 1 (19/100) (11/5) + lost X ≤ C0 * (T X)^(253/500)
  have hgoal4 :
      (∑ j ∈ (Finset.range (NX + 1)).filter (fun j : ℕ =>
          (j : ℝ) ≤ (19 / 100 : ℝ) * W X ∨ (11 / 5 : ℝ) * W X ≤ (j : ℝ)),
        (1 : ℝ) ^ j *
          ((∑ p ∈ PX, ∑ q ∈ Finset.Icc 1 (NX / p),
            (Nat.choose (q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp (T X))).card j : ℝ)) / X)) +
      (∑ p ∈ PX, ∑ d ∈ (Finset.Icc 1 (NX / p)).filter (fun d : ℕ =>
          Real.exp (3 * T X * W X / (5 * Real.log (W X))) < (d : ℝ) ∧ Squarefree d ∧
          ∀ l ∈ d.primeFactors, (l : ℝ) ≤ Real.exp (T X)),
        ((NX / (p * d) : ℕ) : ℝ)) / X ≤
      C0 * (T X) ^ ((253 : ℝ) / 500) := by
    have htail1 :
        (∑ j ∈ (Finset.range (NX + 1)).filter (fun j : ℕ =>
            (j : ℝ) ≤ (19 / 100 : ℝ) * W X ∨ (11 / 5 : ℝ) * W X ≤ (j : ℝ)),
          (1 : ℝ) ^ j *
            ((∑ p ∈ PX, ∑ q ∈ Finset.Icc 1 (NX / p),
              (Nat.choose (q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp (T X))).card j : ℝ)) / X)) ≤
        (Real.exp ((19 / 100 : ℝ) * KV) + Real.exp ((11 / 5 : ℝ) * KV)) * (T X) ^ ((253 : ℝ) / 500) := by
      have hch := chernoff_tail_bound (M := NX)
        (f := fun j => (∑ p ∈ PX, ∑ q ∈ Finset.Icc 1 (NX / p),
          (Nat.choose (q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp (T X))).card j : ℝ)) / X)
        (A := 1) (V := VX) (W := W X) (T := T X) (K := KV)
        (r := 1) (l := 19 / 100) (u := 11 / 5) zero_le_one hVX_pos.le hTX_pos rfl hVX_le_W
        zero_lt_one (by norm_num) (by norm_num) (by norm_num)
        (fun _ => by positivity) (fun j => by simpa using hm_upper_1 j)
      have h1 : (T X) ^ ((19 / 100 : ℝ) * (1 + Real.log ((1 : ℝ) / (19 / 100 : ℝ)))) ≤
          (T X) ^ ((253 : ℝ) / 500) := by
        refine Real.rpow_le_rpow_of_exponent_le hTX_ge1 ?_
        have hrew : (1 : ℝ) / (19 / 100 : ℝ) = (100 : ℝ) / 19 := by norm_num
        rw [hrew]; exact hlog_100_19
      have h2 : (T X) ^ ((11 / 5 : ℝ) * (1 - Real.log ((11 / 5 : ℝ) / 1))) ≤
          (T X) ^ ((253 : ℝ) / 500) := by
        refine Real.rpow_le_rpow_of_exponent_le hTX_ge1 ?_
        rw [div_one]; exact hlog_11_5
      have hsum : 1 * Real.exp ((19 / 100 : ℝ) * KV) *
            (T X) ^ ((19 / 100 : ℝ) * (1 + Real.log ((1 : ℝ) / (19 / 100 : ℝ)))) +
          1 * Real.exp ((11 / 5 : ℝ) * KV) *
            (T X) ^ ((11 / 5 : ℝ) * (1 - Real.log ((11 / 5 : ℝ) / 1))) ≤
          (Real.exp ((19 / 100 : ℝ) * KV) + Real.exp ((11 / 5 : ℝ) * KV)) *
            (T X) ^ ((253 : ℝ) / 500) := by
        have ha := mul_le_mul_of_nonneg_left h1 (Real.exp_pos ((19 / 100 : ℝ) * KV)).le
        have hb := mul_le_mul_of_nonneg_left h2 (Real.exp_pos ((11 / 5 : ℝ) * KV)).le
        linarith only [ha, hb]
      exact hch.trans hsum
    have hlost :
        (∑ p ∈ PX, ∑ d ∈ (Finset.Icc 1 (NX / p)).filter (fun d : ℕ =>
            Real.exp (3 * T X * W X / (5 * Real.log (W X))) < (d : ℝ) ∧ Squarefree d ∧
            ∀ l ∈ d.primeFactors, (l : ℝ) ≤ Real.exp (T X)),
          ((NX / (p * d) : ℕ) : ℝ)) / X ≤
        (T X) ^ ((253 : ℝ) / 500) := by
      let YX := Real.exp (3 * T X * W X / (5 * Real.log (W X)))
      let Iall := (Finset.Icc 1 NX).filter (fun d : ℕ =>
        YX < (d : ℝ) ∧ Squarefree d ∧ ∀ l ∈ d.primeFactors, (l : ℝ) ≤ Real.exp (T X))
      have hsub_p : ∀ p ∈ PX,
          (Finset.Icc 1 (NX / p)).filter (fun d : ℕ =>
            YX < (d : ℝ) ∧ Squarefree d ∧ ∀ l ∈ d.primeFactors, (l : ℝ) ≤ Real.exp (T X)) ⊆ Iall := by
        intro p _ d hd
        rcases Finset.mem_filter.mp hd with ⟨hdI, hcond⟩
        rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdp.trans (Nat.div_le_self NX p)⟩, hcond⟩
      have hstep :
          (∑ p ∈ PX, ∑ d ∈ (Finset.Icc 1 (NX / p)).filter (fun d : ℕ =>
              YX < (d : ℝ) ∧ Squarefree d ∧ ∀ l ∈ d.primeFactors, (l : ℝ) ≤ Real.exp (T X)),
            ((NX / (p * d) : ℕ) : ℝ)) / X ≤
          ∑ d ∈ Iall, (1 : ℝ) / (d : ℝ) := by
        calc
          _ ≤ (∑ p ∈ PX, ∑ d ∈ Iall, ((NX / (p * d) : ℕ) : ℝ)) / X := by
                refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p hp => ?_) hXpos.le
                exact Finset.sum_le_sum_of_subset_of_nonneg (hsub_p p hp) (fun _ _ _ => Nat.cast_nonneg _)
          _ = ∑ d ∈ Iall, (∑ p ∈ PX, ((NX / (p * d) : ℕ) : ℝ)) / X := by
                rw [Finset.sum_comm, Finset.sum_div]
          _ ≤ ∑ d ∈ Iall, (1 : ℝ) / (d : ℝ) := by
                refine Finset.sum_le_sum fun d hd => ?_
                have hd0 : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
                exact rowMass_upper hCM hm hX4 hlogX10 hd0
      have hrank := hrank_X NX
      dsimp only at hrank
      have hYeq : (3 / 5 : ℝ) * T X * W X / Real.log (W X) =
          3 * T X * W X / (5 * Real.log (W X)) := by ring
      have hIeq : Iall = (Finset.Icc 1 NX).filter (fun d : ℕ =>
          Real.exp ((3 / 5 : ℝ) * T X * W X / Real.log (W X)) < (d : ℝ) ∧
          Squarefree d ∧ ∀ p ∈ d.primeFactors, (p : ℝ) ≤ Real.exp (T X)) := by
        simp only [Iall, YX, hYeq]
      have hsum_eq : (∑ d ∈ Iall, (1 : ℝ) / (d : ℝ)) =
          ∑ d ∈ (Finset.Icc 1 NX).filter (fun d : ℕ =>
            Real.exp ((3 / 5 : ℝ) * T X * W X / Real.log (W X)) < (d : ℝ) ∧
            Squarefree d ∧ ∀ p ∈ d.primeFactors, (p : ℝ) ≤ Real.exp (T X)),
          (1 : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
        rw [hIeq]
        refine Finset.sum_congr rfl fun d _ => by rw [one_pow]
      have hexp_le : (T X) ^ ((1 : ℝ) - 9 * (3 / 5 : ℝ) / 10 + 1 / 100) ≤
          (T X) ^ ((253 : ℝ) / 500) :=
        Real.rpow_le_rpow_of_exponent_le hTX_ge1 (by norm_num)
      exact (hstep.trans (by rw [hsum_eq])).trans (hrank.trans hexp_le)
    have hC4_le : C4 ≤ C0 := (le_max_left _ _).trans (le_max_right _ _)
    have hsum4 : (Real.exp ((19 / 100 : ℝ) * KV) + Real.exp ((11 / 5 : ℝ) * KV)) *
          (T X) ^ ((253 : ℝ) / 500) + (T X) ^ ((253 : ℝ) / 500) =
        C4 * (T X) ^ ((253 : ℝ) / 500) := by dsimp [C4]; ring
    have hC4C0 : C4 * (T X) ^ ((253 : ℝ) / 500) ≤ C0 * (T X) ^ ((253 : ℝ) / 500) :=
      mul_le_mul_of_nonneg_right hC4_le (Real.rpow_nonneg hTX_pos.le _)
    linarith
  -- Goal 5: tail X (1/100) (17/2500) (17/1250) ≤ C0 * (T X)^(943/100000)
  have hgoal5 :
      (∑ j ∈ (Finset.range (NX + 1)).filter (fun j : ℕ =>
          (j : ℝ) ≤ (17 / 2500 : ℝ) * W X ∨ (17 / 1250 : ℝ) * W X ≤ (j : ℝ)),
        ((1 : ℝ) / 100) ^ j *
          ((∑ p ∈ PX, ∑ q ∈ Finset.Icc 1 (NX / p),
            (Nat.choose (q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp (T X))).card j : ℝ)) / X)) ≤
      C0 * (T X) ^ ((943 : ℝ) / 100000) := by
    have hch := chernoff_tail_bound (M := NX)
      (f := fun j => (∑ p ∈ PX, ∑ q ∈ Finset.Icc 1 (NX / p),
        (Nat.choose (q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp (T X))).card j : ℝ)) / X)
      (A := 1) (V := VX) (W := W X) (T := T X) (K := KV)
      (r := 1 / 100) (l := 17 / 2500) (u := 17 / 1250) zero_le_one hVX_pos.le hTX_pos rfl hVX_le_W
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => by positivity) (fun j => by simpa using hm_upper_1 j)
    have h1 : (T X) ^ ((17 / 2500 : ℝ) * (1 + Real.log ((1 / 100 : ℝ) / (17 / 2500 : ℝ)))) ≤
        (T X) ^ ((943 : ℝ) / 100000) := by
      refine Real.rpow_le_rpow_of_exponent_le hTX_ge1 ?_
      have hrew : (1 / 100 : ℝ) / (17 / 2500 : ℝ) = (25 : ℝ) / 17 := by norm_num
      rw [hrew]; exact hlog_25_17
    have h2 : (T X) ^ ((17 / 1250 : ℝ) * (1 - Real.log ((17 / 1250 : ℝ) / (1 / 100 : ℝ)))) ≤
        (T X) ^ ((943 : ℝ) / 100000) := by
      refine Real.rpow_le_rpow_of_exponent_le hTX_ge1 ?_
      have hrew : (17 / 1250 : ℝ) / (1 / 100 : ℝ) = (34 : ℝ) / 25 := by norm_num
      rw [hrew]; exact hlog_34_25
    have hC5_le : C5 ≤ C0 := (le_max_right _ _).trans (le_max_right _ _)
    have hsum5 :
        1 * Real.exp ((17 / 2500 : ℝ) * KV) *
          (T X) ^ ((17 / 2500 : ℝ) * (1 + Real.log ((1 / 100 : ℝ) / (17 / 2500 : ℝ)))) +
        1 * Real.exp ((17 / 1250 : ℝ) * KV) *
          (T X) ^ ((17 / 1250 : ℝ) * (1 - Real.log ((17 / 1250 : ℝ) / (1 / 100 : ℝ)))) ≤
        C0 * (T X) ^ ((943 : ℝ) / 100000) := by
      have ha := mul_le_mul_of_nonneg_left h1 (Real.exp_pos ((17 / 2500 : ℝ) * KV)).le
      have hb := mul_le_mul_of_nonneg_left h2 (Real.exp_pos ((17 / 1250 : ℝ) * KV)).le
      have hc : C5 * (T X) ^ ((943 : ℝ) / 100000) ≤ C0 * (T X) ^ ((943 : ℝ) / 100000) :=
        mul_le_mul_of_nonneg_right hC5_le (Real.rpow_nonneg hTX_pos.le _)
      dsimp [C5] at hc
      linarith only [ha, hb, hc]
    exact hch.trans hsum5
  exact ⟨hgoal1, hgoal2, hgoal3, hgoal4, hgoal5⟩

