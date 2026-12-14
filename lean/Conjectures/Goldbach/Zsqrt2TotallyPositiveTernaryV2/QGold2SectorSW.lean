import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.Zsqrt2TotallyPositiveTernaryV2.QGold2SiegelWalfisz1

/-!
# Hyperbolic Sector Siegel-Walfisz Theorem for `QGold`

Using `C^2` smooth angular bump functions built from `qStep`, Fourier expansion on
`AddCircle (1 : ℝ)`, and the Grössencharakter Siegel-Walfisz estimates from
`QGold2SiegelWalfisz1`, we prove:
1. `fourier_approx_of_c2_vanishing`: truncated Fourier series error `≤ 4 * B / M` for any
   `C^2` function on `[0, 1]` vanishing at endpoints with derivatives.
2. `qgold_primary_sector_sw`: uniform Siegel-Walfisz on primary sectors `0 ≤ α ≤ β ≤ 1`.
3. `qgold_sector_sw`: uniform Siegel-Walfisz on general hyperbolic sectors
   `qSector (X : ℝ) α β` for ALL `-1 ≤ α ≤ β ≤ 2`.
-/

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter Topology

/- Adapted for ℤ[√2] from AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5SectorSW
   by zc635, goldbach-proofs commit af7eef370. -/
namespace QGold2Mitsui

noncomputable section

/-! ### Section 1: 1D `C^2` Fourier Expansion on `[0, 1]` -/

/-- Tail bound `∑_{k > M} 1 / k^2 ≤ 1 / M` for `1 ≤ M`. -/
private lemma tsum_nat_inv_sq_tail_le {M : ℕ} (hM : 1 ≤ M) :
    ∑' k : ℕ, ((k + M + 1 : ℕ) : ℝ) ^ (-2 : ℝ) ≤ 1 / (M : ℝ) := by
  have hsumm : Summable (fun k : ℕ => ((k + M + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
    have h0 : Summable (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
        Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    exact (summable_nat_add_iff (M + 1)).mpr h0
  have htel : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k + M + 1 : ℕ) : ℝ) ^ (-2 : ℝ) ≤ 1 / (M : ℝ) := by
    intro N
    have hle : ∀ k : ℕ, ((k + M + 1 : ℕ) : ℝ) ^ (-2 : ℝ) ≤
        (1 : ℝ) / ((k + M : ℕ) : ℝ) - (1 : ℝ) / ((k + M + 1 : ℕ) : ℝ) := by
      intro k
      have hk1 : (0 : ℝ) < ((k + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + M)
      have hk2 : (0 : ℝ) < ((k + M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + M + 1)
      have hrpow : ((k + M + 1 : ℕ) : ℝ) ^ (-2 : ℝ) = 1 / (((k + M + 1 : ℕ) : ℝ) ^ 2) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk2.le, Real.rpow_natCast, one_div]
      rw [hrpow]
      have hdiff : (1 : ℝ) / ((k + M : ℕ) : ℝ) - (1 : ℝ) / ((k + M + 1 : ℕ) : ℝ) =
          1 / (((k + M : ℕ) : ℝ) * ((k + M + 1 : ℕ) : ℝ)) := by
        field_simp [hk1.ne', hk2.ne']
        push_cast; ring
      rw [hdiff]
      refine one_div_le_one_div_of_le (mul_pos hk1 hk2) ?_
      have hinc : ((k + M : ℕ) : ℝ) ≤ ((k + M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + M ≤ k + M + 1)
      nlinarith only [hinc, hk2]
    have htsum : ∑ k ∈ Finset.range N, ((1 : ℝ) / ((k + M : ℕ) : ℝ) - (1 : ℝ) / ((k + M + 1 : ℕ) : ℝ)) =
        (1 : ℝ) / (M : ℝ) - (1 : ℝ) / ((N + M : ℕ) : ℝ) := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have heq : n + M + 1 = n + 1 + M := by omega
        rw [heq]; ring
    have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) => hle k
    rw [htsum] at hsum_le
    have hnn : (0 : ℝ) ≤ 1 / ((N + M : ℕ) : ℝ) := by positivity
    linarith only [hsum_le, hnn]
  exact hsumm.tsum_le_of_sum_range_le htel

/-- Truncated Fourier approximation on `[0, 1)` for a `C^2` function vanishing with its
first derivative at `0` and `1`. -/
lemma fourier_approx_of_c2_vanishing {f f' f'' : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hd1 : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hd2 : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f' (f'' x) x)
    (hc'' : ContinuousOn f'' (Set.uIcc (0 : ℝ) 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hf'0 : f' 0 = 0) (hf'1 : f' 1 = 0)
    (hb'' : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f'' x‖ ≤ B) :
    let c : ℤ → ℂ := fun m => fourierCoeffOn (by norm_num : (0 : ℝ) < 1) f m
    (∀ m : ℤ, m ≠ 0 → ‖c m‖ ≤ B / ((m : ℝ) ^ 2)) ∧
    (∀ (M : ℕ), 1 ≤ M → ∀ x : ℝ, 0 ≤ x → x < 1 →
      ‖f x - ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          c (-m) * Complex.exp (-(((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I))‖ ≤
        4 * B / (M : ℝ)) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  have hc_f : ContinuousOn f (Set.Icc 0 1) := fun x hx =>
    (hd1 x (by rwa [Set.uIcc_of_le zero_le_one])).continuousAt.continuousWithinAt
  have hc_f' : ContinuousOn f' (Set.Icc 0 1) := fun x hx =>
    (hd2 x (by rwa [Set.uIcc_of_le zero_le_one])).continuousAt.continuousWithinAt
  have hint_f' : IntervalIntegrable f' volume 0 1 :=
    (hc_f'.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hint_f'' : IntervalIntegrable f'' volume 0 1 := hc''.intervalIntegrable
  let c : ℤ → ℂ := fun m => fourierCoeffOn h01 f m
  have hc_bnd : ∀ m : ℤ, m ≠ 0 → ‖c m‖ ≤ B / ((m : ℝ) ^ 2) := by
    intro m hm
    have h1 := fourierCoeffOn_of_hasDerivAt h01 hm hd1 hint_f'
    have h2 := fourierCoeffOn_of_hasDerivAt h01 hm hd2 hint_f''
    rw [hf1, hf0, sub_self, mul_zero, zero_sub] at h1
    rw [hf'1, hf'0, sub_self, mul_zero, zero_sub] at h2
    have hcm : c m = (1 / (-2 * Real.pi * I * (m : ℂ))) ^ 2 * fourierCoeffOn h01 f'' m := by
      dsimp only [c]
      rw [h1, h2]
      push_cast; ring
    have hf''_le : ‖fourierCoeffOn h01 f'' m‖ ≤ B := by
      rw [fourierCoeffOn_eq_integral]
      simp only [sub_zero, div_one, one_smul]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := B) (f := fun x : ℝ => fourier (-m) (x : AddCircle (1 - 0 : ℝ)) • f'' x) fun x hx => by
          rw [Set.uIoc_of_le zero_le_one] at hx
          rw [norm_smul, show ‖fourier (-m) (x : AddCircle (1 - 0 : ℝ))‖ = 1 from Circle.norm_coe _, one_mul]
          exact hb'' x ⟨hx.1.le, hx.2⟩
      simpa only [sub_zero, abs_one, mul_one] using hnorm
    rw [hcm, norm_mul, norm_pow, norm_div, norm_one]
    have hden : ‖(-2 : ℂ) * Real.pi * I * (m : ℂ)‖ = 2 * Real.pi * |(m : ℝ)| := by
      rw [norm_mul, norm_mul, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
        Complex.norm_intCast]
    rw [hden, div_pow, one_pow, mul_pow, mul_pow, sq_abs]
    have hpi2 : (1 : ℝ) ≤ (2 : ℝ) ^ 2 * Real.pi ^ 2 := by
      have hpi := Real.pi_gt_three; nlinarith only [hpi]
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by
      have : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
      positivity
    calc 1 / ((2 : ℝ) ^ 2 * Real.pi ^ 2 * (m : ℝ) ^ 2) * ‖fourierCoeffOn h01 f'' m‖
        ≤ 1 / ((2 : ℝ) ^ 2 * Real.pi ^ 2 * (m : ℝ) ^ 2) * B :=
          mul_le_mul_of_nonneg_left hf''_le (by positivity)
      _ ≤ 1 / (1 * (m : ℝ) ^ 2) * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hpi2, hm_pos])
      _ = B / (m : ℝ) ^ 2 := by ring
  refine ⟨hc_bnd, fun M hM x hx0 hx1 => ?_⟩
  let F : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 f, AddCircle.liftIco_zero_continuous (by rw [hf0, hf1]) hc_f⟩
  have hF_coeff : ∀ m : ℤ, fourierCoeff F m = c m := fun m => by
    have h := fourierCoeff_liftIco_eq (T := (1 : ℝ)) (a := (0 : ℝ)) f m
    simpa only [zero_add, F, c, ContinuousMap.coe_mk] using h
  have hF_summ_norm : Summable (fun m : ℤ => ‖fourierCoeff F m‖) := by
    have hnat : Summable (fun n : ℕ => B * (n : ℝ) ^ (-2 : ℝ)) := by
      have h0 : Summable (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
          Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      exact h0.mul_left B
    have hint_dom : Summable (fun m : ℤ => if m = 0 then ‖c 0‖ else B * |(m : ℝ)| ^ (-2 : ℝ)) := by
      rw [summable_int_iff_summable_nat_and_neg]
      constructor
      · refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
          (hnat.add (summable_of_ne_finset_zero (s := {0}) (f := fun n : ℕ => if n = 0 then ‖c 0‖ else 0)
            (fun n hn => by simp [Finset.mem_singleton.not.mp hn])))
        by_cases hn : n = 0
        · subst hn; simp
        · simp [hn]
      · refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
          (hnat.add (summable_of_ne_finset_zero (s := {0}) (f := fun n : ℕ => if n = 0 then ‖c 0‖ else 0)
            (fun n hn => by simp [Finset.mem_singleton.not.mp hn])))
        by_cases hn : n = 0
        · subst hn; simp
        · simp [hn]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hint_dom
    rw [hF_coeff m]
    by_cases hm : m = 0
    · simp [hm]
    · simp only [ite_eq_right hm]
      have hpos : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
      refine (hc_bnd m hm).trans_eq ?_
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
        Real.rpow_natCast, sq_abs, div_eq_mul_inv]
  have hF_summ : Summable (fourierCoeff F) := Summable.of_norm hF_summ_norm
  have hpt := has_pointwise_sum_fourier_series_of_summable hF_summ (x : AddCircle (1 : ℝ))
  have hFx : F (x : AddCircle (1 : ℝ)) = f x :=
    AddCircle.liftIco_coe_apply (by simp [hx0, hx1])
  rw [hFx] at hpt
  have hterm_eq : ∀ m : ℤ, fourierCoeff F (-m) • fourier (-m) (x : AddCircle (1 : ℝ)) =
      c (-m) * Complex.exp (-(((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)) := fun m => by
    rw [hF_coeff (-m), smul_eq_mul, fourier_coe_apply]
    congr 1; congr 1; push_cast; ring
  have hpt_neg : HasSum (fun m : ℤ =>
      c (-m) * Complex.exp (-(((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I))) (f x) := by
    have h1 := (Equiv.neg ℤ).hasSum_iff.mpr hpt
    refine h1.congr_fun fun m => ?_
    exact (hterm_eq m).symm
  have hsumm_neg : Summable (fun m : ℤ =>
      ‖c (-m) * Complex.exp (-(((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I))‖) := by
    have h1 := (Equiv.neg ℤ).summable_iff.mpr hF_summ_norm
    refine h1.congr fun m => ?_
    dsimp only [Function.comp_def, Equiv.neg_apply]
    rw [norm_mul, ← hF_coeff (-m),
      show -(((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I) =
        ((-(2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    rfl
  let S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hsub_tsum : f x - ∑ m ∈ S, c (-m) * Complex.exp (-(((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)) =
      ∑' m : ℤ, if m ∈ S then 0 else c (-m) * Complex.exp (-(((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)) := by
    have htot := hpt_neg.tsum_eq
    have hsumS : Summable (fun m : ℤ => if m ∈ S then
        c (-m) * Complex.exp (-(((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)) else 0) :=
      summable_of_ne_finset_zero (s := S) fun m hm => by simp [hm]
    have hrem : Summable (fun m : ℤ => if m ∈ S then (0 : ℂ) else
        c (-m) * Complex.exp (-(((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I))) := by
      refine Summable.of_norm_bounded hsumm_neg fun m => by split_ifs <;> simp
    have hadd := hsumS.tsum_add hrem
    have hcomb : (fun m : ℤ => (if m ∈ S then
        c (-m) * Complex.exp (-(((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)) else 0) +
        (if m ∈ S then 0 else c (-m) * Complex.exp (-(((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)))) =
        fun m => c (-m) * Complex.exp (-(((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)) := by
      ext m; by_cases hm : m ∈ S <;> simp [hm]
    have htsumS : ∑' m : ℤ, (if m ∈ S then
        c (-m) * Complex.exp (-(((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)) else 0) =
        ∑ m ∈ S, c (-m) * Complex.exp (-(((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)) := by
      rw [tsum_eq_sum (s := S) (fun m hm => by simp [hm])]
      exact Finset.sum_congr rfl fun m hm => by simp [hm]
    rw [hcomb, htot, htsumS] at hadd
    linear_combination hadd
  rw [hsub_tsum]
  have hrem_norm_summ : Summable (fun m : ℤ => ‖if m ∈ S then (0 : ℂ) else
      c (-m) * Complex.exp (-(((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => by split_ifs <;> simp) hsumm_neg
  have hnorm_le := norm_tsum_le_tsum_norm hrem_norm_summ
  -- Bound the tail ∑'_{m ∉ [-M, M]} ‖c(-m)‖ ≤ 2 * B * ∑'_k (k + M + 1)^(-2) ≤ 2 * B / M ≤ 4 * B / M
  have hdom_nat : Summable (fun n : ℕ => if n ≤ M then (0 : ℝ) else B * (n : ℝ) ^ (-2 : ℝ)) := by
    have h0 : Summable (fun n : ℕ => B * (n : ℝ) ^ (-2 : ℝ)) :=
      (by simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
        Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2) : Summable (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ))).mul_left B
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) h0
    split_ifs <;> [positivity; exact le_rfl]
  have hdom_int : Summable (fun m : ℤ => if m ∈ S then (0 : ℝ) else B * |(m : ℝ)| ^ (-2 : ℝ)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine hdom_nat.congr fun n => ?_
      dsimp only [S]
      by_cases hn : n ≤ M
      · have hmem : (n : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simp [hn, hmem]
      · have hmem : (n : ℤ) ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) := by simp [Finset.mem_Icc]; omega
        simp [hn, hmem]
    · refine hdom_nat.congr fun n => ?_
      dsimp only [S]
      by_cases hn : n ≤ M
      · have hmem : (-(n : ℤ)) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simp [hn, hmem]
      · have hmem : (-(n : ℤ)) ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) := by simp [Finset.mem_Icc]; omega
        simp [hn, hmem]
  have hpt_le : ∀ m : ℤ, ‖if m ∈ S then (0 : ℂ) else
      c (-m) * Complex.exp (-(((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I))‖ ≤
      if m ∈ S then (0 : ℝ) else B * |(m : ℝ)| ^ (-2 : ℝ) := by
    intro m
    by_cases hm : m ∈ S
    · simp [hm]
    · rw [ite_eq_right hm, ite_eq_right hm, norm_mul,
        show -(((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I) =
          ((-(2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      have hm0 : -m ≠ 0 := by
        intro h0; apply hm
        have : m = 0 := neg_eq_zero.mp h0
        subst this; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hpos : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (neg_ne_zero.mp hm0))
      refine (hc_bnd (-m) hm0).trans_eq ?_
      rw [Int.cast_neg, neg_sq, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hpos.le, Real.rpow_natCast, sq_abs, div_eq_mul_inv]
  have htsum_le : ∑' m : ℤ, ‖if m ∈ S then (0 : ℂ) else
        c (-m) * Complex.exp (-(((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I))‖ ≤
      ∑' m : ℤ, (if m ∈ S then (0 : ℝ) else B * |(m : ℝ)| ^ (-2 : ℝ)) :=
    hrem_norm_summ.tsum_le_tsum hpt_le hdom_int
  have hdom_eval : ∑' m : ℤ, (if m ∈ S then (0 : ℝ) else B * |(m : ℝ)| ^ (-2 : ℝ)) =
      2 * (B * ∑' k : ℕ, ((k + M + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
    rw [tsum_int_eq_zero_add_tsum_pnat hdom_int]
    have h0mem : (0 : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [ite_eq_left h0mem, zero_add]
    have hpos_eq : ∀ n : ℕ, (if ((n + 1 : ℕ) : ℤ) ∈ S then (0 : ℝ) else B * |(((n + 1 : ℕ) : ℤ) : ℝ)| ^ (-2 : ℝ)) =
        (if -((n + 1 : ℕ) : ℤ) ∈ S then (0 : ℝ) else B * |(-((n + 1 : ℕ) : ℤ) : ℝ)| ^ (-2 : ℝ)) := fun n => by
      have hiff : ((n + 1 : ℕ) : ℤ) ∈ S ↔ -((n + 1 : ℕ) : ℤ) ∈ S := by
        dsimp only [S]; simp only [Finset.mem_Icc]; omega
      by_cases h : ((n + 1 : ℕ) : ℤ) ∈ S
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h')), abs_neg]
    have hpos_summ : Summable (fun n : ℕ =>
        if ((n + 1 : ℕ) : ℤ) ∈ S then (0 : ℝ) else B * |(((n + 1 : ℕ) : ℤ) : ℝ)| ^ (-2 : ℝ)) := by
      have h1 : Summable (fun n : ℕ => if (n : ℤ) ∈ S then (0 : ℝ) else B * |((n : ℤ) : ℝ)| ^ (-2 : ℝ)) :=
        (summable_int_iff_summable_nat_and_neg.mp hdom_int).1
      exact (summable_nat_add_iff (f := fun n : ℕ => if (n : ℤ) ∈ S then (0 : ℝ) else B * |((n : ℤ) : ℝ)| ^ (-2 : ℝ)) 1).mpr h1
    have hpnat : ∀ g : ℕ+ → ℝ, ∑' n : ℕ+, g n = ∑' n : ℕ, g ⟨n + 1, Nat.succ_pos n⟩ := fun g =>
      ((Equiv.ofBijective (fun n : ℕ => (⟨n + 1, Nat.succ_pos n⟩ : ℕ+))
        ⟨fun _ _ h => by simpa [Subtype.ext_iff] using h,
         fun ⟨k, hk⟩ => ⟨k - 1, Subtype.ext (by dsimp only; omega)⟩⟩).tsum_eq g).symm
    rw [hpnat, hpnat]
    have hneg_congr : (∑' n : ℕ, if -(((n + 1 : ℕ) : ℤ)) ∈ S then (0 : ℝ) else B * |((-(((n + 1 : ℕ) : ℤ)) : ℤ) : ℝ)| ^ (-2 : ℝ)) =
        ∑' n : ℕ, if ((n + 1 : ℕ) : ℤ) ∈ S then (0 : ℝ) else B * |(((n + 1 : ℕ) : ℤ) : ℝ)| ^ (-2 : ℝ) := by
      refine tsum_congr fun n => ?_
      simpa only [Int.cast_neg] using (hpos_eq n).symm
    change (∑' n : ℕ, if ((n + 1 : ℕ) : ℤ) ∈ S then (0 : ℝ) else B * |(((n + 1 : ℕ) : ℤ) : ℝ)| ^ (-2 : ℝ)) +
        (∑' n : ℕ, if -(((n + 1 : ℕ) : ℤ)) ∈ S then (0 : ℝ) else B * |((-(((n + 1 : ℕ) : ℤ)) : ℤ) : ℝ)| ^ (-2 : ℝ)) = _
    rw [hneg_congr, ← two_mul]
    congr 1
    rw [← Summable.sum_add_tsum_nat_add M hpos_summ]
    have hhead : ∑ n ∈ Finset.range M,
        (if ((n + 1 : ℕ) : ℤ) ∈ S then (0 : ℝ) else B * |(((n + 1 : ℕ) : ℤ) : ℝ)| ^ (-2 : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hlt : n < M := Finset.mem_range.mp hn
      have hmem : ((n + 1 : ℕ) : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [ite_eq_left hmem]
    rw [hhead, zero_add, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hnot : ((k + M + 1 : ℕ) : ℤ) ∉ S := by
      dsimp only [S]; simp only [Finset.mem_Icc]; omega
    rw [ite_eq_right hnot]
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  have htail := tsum_nat_inv_sq_tail_le hM
  calc ‖∑' m : ℤ, if m ∈ S then 0 else c (-m) * Complex.exp (-(((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I))‖
      ≤ 2 * (B * ∑' k : ℕ, ((k + M + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := (hnorm_le.trans htsum_le).trans_eq hdom_eval
    _ ≤ 2 * (B * (1 / (M : ℝ))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail hB) (by norm_num)
    _ ≤ 4 * B / (M : ℝ) := by
        have hnn : 0 ≤ B / (M : ℝ) := by positivity
        linarith only [hnn, show 2 * (B * (1 / (M : ℝ))) = 2 * (B / (M : ℝ)) by ring,
          show 4 * B / (M : ℝ) = 4 * (B / (M : ℝ)) by ring]

/-! ### Section 2: Smooth Angular Bump `qBump` and Twisted Fourier Approximation -/

/-- Smooth `C^2` bump supported on `[a, b + δ]` and equal to `1` on `[a + δ, b]`. -/
def qBump (a b δ t : ℝ) : ℝ :=
  qStep ((t - a) / δ) * (1 - qStep ((t - b) / δ))

def qBumpD1 (a b δ t : ℝ) : ℝ :=
  (qStepD1 ((t - a) / δ) / δ) * (1 - qStep ((t - b) / δ)) -
    qStep ((t - a) / δ) * (qStepD1 ((t - b) / δ) / δ)

def qBumpD2 (a b δ t : ℝ) : ℝ :=
  (qStepD2 ((t - a) / δ) / δ ^ 2) * (1 - qStep ((t - b) / δ)) -
    2 * (qStepD1 ((t - a) / δ) / δ) * (qStepD1 ((t - b) / δ) / δ) -
    qStep ((t - a) / δ) * (qStepD2 ((t - b) / δ) / δ ^ 2)

lemma qBump_nonneg (a b δ t : ℝ) : 0 ≤ qBump a b δ t :=
  mul_nonneg (qStep_nonneg _) (sub_nonneg.mpr (qStep_le_one _))

lemma qBump_le_one (a b δ t : ℝ) : qBump a b δ t ≤ 1 := by
  have h1 := qStep_le_one ((t - a) / δ)
  have h2 := qStep_nonneg ((t - a) / δ)
  have h3 : 0 ≤ 1 - qStep ((t - b) / δ) := sub_nonneg.mpr (qStep_le_one _)
  have h4 : 1 - qStep ((t - b) / δ) ≤ 1 := by linarith only [qStep_nonneg ((t - b) / δ)]
  unfold qBump; nlinarith only [h1, h2, h3, h4]

lemma qBump_eq_zero_of_le {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a) : qBump a b δ t = 0 := by
  unfold qBump
  rw [qStep_of_le_zero (t := (t - a) / δ) (div_nonpos_of_nonpos_of_nonneg (by linarith only [ht]) hδ.le), zero_mul]

lemma qBump_eq_zero_of_ge {a b δ t : ℝ} (hδ : 0 < δ) (ht : b + δ ≤ t) : qBump a b δ t = 0 := by
  unfold qBump
  rw [qStep_of_one_le (t := (t - b) / δ) ((one_le_div hδ).mpr (by linarith only [ht])), sub_self, mul_zero]

lemma qBump_eq_one_of_mem {a b δ t : ℝ} (hδ : 0 < δ) (h1 : a + δ ≤ t) (h2 : t ≤ b) :
    qBump a b δ t = 1 := by
  unfold qBump
  rw [qStep_of_one_le (t := (t - a) / δ) ((one_le_div hδ).mpr (by linarith only [h1])),
    qStep_of_le_zero (t := (t - b) / δ) (div_nonpos_of_nonpos_of_nonneg (by linarith only [h2]) hδ.le)]
  norm_num

lemma hasDerivAt_qBump {a b δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (qBump a b δ) (qBumpD1 a b δ t) t := by
  have ha : HasDerivAt (fun x : ℝ => (x - a) / δ) (1 / δ) t := by
    simpa using ((hasDerivAt_id t).sub_const a).div_const δ
  have hb : HasDerivAt (fun x : ℝ => (x - b) / δ) (1 / δ) t := by
    simpa using ((hasDerivAt_id t).sub_const b).div_const δ
  have h1 : HasDerivAt (fun x : ℝ => qStep ((x - a) / δ)) (qStepD1 ((t - a) / δ) * (1 / δ)) t := by
    simpa only [Function.comp_def] using (hasDerivAt_qStep ((t - a) / δ)).comp t ha
  have h2 : HasDerivAt (fun x : ℝ => 1 - qStep ((x - b) / δ)) (-(qStepD1 ((t - b) / δ) * (1 / δ))) t := by
    have h2' : HasDerivAt (fun x : ℝ => qStep ((x - b) / δ)) (qStepD1 ((t - b) / δ) * (1 / δ)) t := by
      simpa only [Function.comp_def] using (hasDerivAt_qStep ((t - b) / δ)).comp t hb
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub h2'
  have hm := h1.fun_mul h2
  change HasDerivAt (qBump a b δ) _ t at hm
  convert hm using 1
  unfold qBumpD1; ring

set_option maxHeartbeats 600000 in
lemma hasDerivAt_qBumpD1 {a b δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (qBumpD1 a b δ) (qBumpD2 a b δ t) t := by
  have ha : HasDerivAt (fun x : ℝ => (x - a) / δ) (1 / δ) t := by
    simpa using ((hasDerivAt_id t).sub_const a).div_const δ
  have hb : HasDerivAt (fun x : ℝ => (x - b) / δ) (1 / δ) t := by
    simpa using ((hasDerivAt_id t).sub_const b).div_const δ
  have h1a : HasDerivAt (fun x : ℝ => qStepD1 ((x - a) / δ) / δ) (qStepD2 ((t - a) / δ) * (1 / δ) / δ) t := by
    have h : HasDerivAt (fun x : ℝ => qStepD1 ((x - a) / δ)) (qStepD2 ((t - a) / δ) * (1 / δ)) t := by
      simpa only [Function.comp_def] using (hasDerivAt_qStepD1 ((t - a) / δ)).comp t ha
    exact h.div_const δ
  have h1b : HasDerivAt (fun x : ℝ => 1 - qStep ((x - b) / δ)) (-(qStepD1 ((t - b) / δ) * (1 / δ))) t := by
    have h : HasDerivAt (fun x : ℝ => qStep ((x - b) / δ)) (qStepD1 ((t - b) / δ) * (1 / δ)) t := by
      simpa only [Function.comp_def] using (hasDerivAt_qStep ((t - b) / δ)).comp t hb
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub h
  have h2a : HasDerivAt (fun x : ℝ => qStep ((x - a) / δ)) (qStepD1 ((t - a) / δ) * (1 / δ)) t := by
    simpa only [Function.comp_def] using (hasDerivAt_qStep ((t - a) / δ)).comp t ha
  have h2b : HasDerivAt (fun x : ℝ => qStepD1 ((x - b) / δ) / δ) (qStepD2 ((t - b) / δ) * (1 / δ) / δ) t := by
    have h : HasDerivAt (fun x : ℝ => qStepD1 ((x - b) / δ)) (qStepD2 ((t - b) / δ) * (1 / δ)) t := by
      simpa only [Function.comp_def] using (hasDerivAt_qStepD1 ((t - b) / δ)).comp t hb
    exact h.div_const δ
  have hm := (h1a.fun_mul h1b).fun_sub (h2a.fun_mul h2b)
  change HasDerivAt (qBumpD1 a b δ) _ t at hm
  convert hm using 1
  unfold qBumpD2; field_simp [hδ.ne']; ring

lemma continuous_qBumpD2 (a b δ : ℝ) : Continuous (qBumpD2 a b δ) := by
  unfold qBumpD2
  have ha : Continuous (fun t : ℝ => (t - a) / δ) := (continuous_id.sub continuous_const).div_const δ
  have hb : Continuous (fun t : ℝ => (t - b) / δ) := (continuous_id.sub continuous_const).div_const δ
  have h1 : Continuous (fun t : ℝ => qStepD2 ((t - a) / δ) / δ ^ 2) := (continuous_qStepD2.comp ha).div_const _
  have h2 : Continuous (fun t : ℝ => 1 - qStep ((t - b) / δ)) := continuous_const.sub (continuous_qStep.comp hb)
  have h3 : Continuous (fun t : ℝ => qStepD1 ((t - a) / δ) / δ) := (continuous_qStepD1.comp ha).div_const _
  have h4 : Continuous (fun t : ℝ => qStepD1 ((t - b) / δ) / δ) := (continuous_qStepD1.comp hb).div_const _
  have h5 : Continuous (fun t : ℝ => qStep ((t - a) / δ)) := continuous_qStep.comp ha
  have h6 : Continuous (fun t : ℝ => qStepD2 ((t - b) / δ) / δ ^ 2) := (continuous_qStepD2.comp hb).div_const _
  fun_prop

lemma abs_qBumpD1_le {a b δ : ℝ} (hδ : 0 < δ) (t : ℝ) : |qBumpD1 a b δ t| ≤ 60 / δ := by
  unfold qBumpD1
  have h1 := abs_qStepD1_le ((t - a) / δ)
  have h2 := abs_qStepD1_le ((t - b) / δ)
  have h3 : |1 - qStep ((t - b) / δ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (qStep_le_one _))]
    linarith only [qStep_nonneg ((t - b) / δ)]
  have h4 : |qStep ((t - a) / δ)| ≤ 1 := by
    rw [abs_of_nonneg (qStep_nonneg _)]; exact qStep_le_one _
  calc |(qStepD1 ((t - a) / δ) / δ) * (1 - qStep ((t - b) / δ)) -
          qStep ((t - a) / δ) * (qStepD1 ((t - b) / δ) / δ)|
      ≤ |(qStepD1 ((t - a) / δ) / δ) * (1 - qStep ((t - b) / δ))| +
          |qStep ((t - a) / δ) * (qStepD1 ((t - b) / δ) / δ)| := abs_sub _ _
    _ = (|qStepD1 ((t - a) / δ)| / δ) * |1 - qStep ((t - b) / δ)| +
          |qStep ((t - a) / δ)| * (|qStepD1 ((t - b) / δ)| / δ) := by
          rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos hδ]
    _ ≤ (30 / δ) * 1 + 1 * (30 / δ) :=
          (add_le_add (mul_le_mul (div_le_div_of_nonneg_right h1 hδ.le) h3 (abs_nonneg _) (by positivity))
            (mul_le_mul h4 (div_le_div_of_nonneg_right h2 hδ.le) (by positivity) zero_le_one))
    _ = 60 / δ := by ring

lemma abs_qBumpD2_le {a b δ : ℝ} (hδ : 0 < δ) (t : ℝ) : |qBumpD2 a b δ t| ≤ 2000 / δ ^ 2 := by
  unfold qBumpD2
  have h1 := abs_qStepD2_le ((t - a) / δ)
  have h2 := abs_qStepD2_le ((t - b) / δ)
  have h3 := abs_qStepD1_le ((t - a) / δ)
  have h4 := abs_qStepD1_le ((t - b) / δ)
  have h5 : |1 - qStep ((t - b) / δ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (qStep_le_one _))]
    linarith only [qStep_nonneg ((t - b) / δ)]
  have h6 : |qStep ((t - a) / δ)| ≤ 1 := by
    rw [abs_of_nonneg (qStep_nonneg _)]; exact qStep_le_one _
  have ha : |(qStepD2 ((t - a) / δ) / δ ^ 2) * (1 - qStep ((t - b) / δ))| ≤ 60 / δ ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hδ)]
    exact (mul_le_mul (div_le_div_of_nonneg_right h1 (sq_nonneg δ)) h5 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hb : |2 * (qStepD1 ((t - a) / δ) / δ) * (qStepD1 ((t - b) / δ) / δ)| ≤ 1800 / δ ^ 2 := by
    rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos hδ, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h3' : 2 * (|qStepD1 ((t - a) / δ)| / δ) ≤ 60 / δ := by
      have := div_le_div_of_nonneg_right h3 hδ.le
      linarith only [this, show 2 * (30 / δ) = 60 / δ by ring]
    have h4' : |qStepD1 ((t - b) / δ)| / δ ≤ 30 / δ := div_le_div_of_nonneg_right h4 hδ.le
    calc 2 * (|qStepD1 ((t - a) / δ)| / δ) * (|qStepD1 ((t - b) / δ)| / δ)
        ≤ (60 / δ) * (30 / δ) := mul_le_mul h3' h4' (by positivity) (by positivity)
      _ = 1800 / δ ^ 2 := by ring
  have hc : |qStep ((t - a) / δ) * (qStepD2 ((t - b) / δ) / δ ^ 2)| ≤ 60 / δ ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hδ)]
    exact (mul_le_mul h6 (div_le_div_of_nonneg_right h2 (sq_nonneg δ)) (by positivity) zero_le_one).trans_eq (one_mul _)
  have htri1 := abs_sub ((qStepD2 ((t - a) / δ) / δ ^ 2) * (1 - qStep ((t - b) / δ)) -
      2 * (qStepD1 ((t - a) / δ) / δ) * (qStepD1 ((t - b) / δ) / δ))
    (qStep ((t - a) / δ) * (qStepD2 ((t - b) / δ) / δ ^ 2))
  have htri2 := abs_sub ((qStepD2 ((t - a) / δ) / δ ^ 2) * (1 - qStep ((t - b) / δ)))
    (2 * (qStepD1 ((t - a) / δ) / δ) * (qStepD1 ((t - b) / δ) / δ))
  have hnn : 0 ≤ (1 : ℝ) / δ ^ 2 := by positivity
  linarith only [htri1, htri2, ha, hb, hc, hnn,
    show 60 / δ ^ 2 + 1800 / δ ^ 2 + 60 / δ ^ 2 = 1920 * ((1 : ℝ) / δ ^ 2) by ring,
    show 2000 / δ ^ 2 = 2000 * ((1 : ℝ) / δ ^ 2) by ring]

/-- Twisted Fourier expansion for `qCharEval χ y * (qBump a b δ (theta y) : ℂ)` in terms of `psiChar χ m y`. -/
lemma qBump_psiChar_fourier_approx {d : QGold} (hd : d ≠ 0) (χ : QChar d)
    {a b δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ha : 0 < a) (hb : b + δ < 1) :
    let c : ℤ → ℂ := fun m => fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
      (fun t : ℝ => ((qBump a b δ t : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * charAngle χ * t : ℝ) : ℂ) * Complex.I)) m
    (∀ m : ℤ, ‖c m‖ ≤ 1) ∧
    (χ = 1 → c 0 = ((∫ t in (0 : ℝ)..1, qBump a b δ t : ℝ) : ℂ)) ∧
    (∀ (M : ℕ), 1 ≤ M → ∀ y : QGold, IsPrimary y →
      ‖qCharEval χ y * ((qBump a b δ (theta y) : ℝ) : ℂ) -
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c (-m) * psiChar χ m y‖ ≤
        16000 / (δ ^ 2 * (M : ℝ))) := by
  set γ : ℝ := charAngle χ
  have hγ0 : 0 ≤ γ := charAngle_nonneg χ
  have hγ1 : γ < 1 := charAngle_lt_one χ
  let f : ℝ → ℂ := fun t => ((qBump a b δ t : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * γ * t : ℝ) : ℂ) * Complex.I)
  let ω : ℂ := ((2 * Real.pi * γ : ℝ) : ℂ) * Complex.I
  let f' : ℝ → ℂ := fun t => (((qBumpD1 a b δ t : ℝ) : ℂ) + ω * ((qBump a b δ t : ℝ) : ℂ)) *
    Complex.exp (((2 * Real.pi * γ * t : ℝ) : ℂ) * Complex.I)
  let f'' : ℝ → ℂ := fun t => (((qBumpD2 a b δ t : ℝ) : ℂ) + 2 * ω * ((qBumpD1 a b δ t : ℝ) : ℂ) +
      ω ^ 2 * ((qBump a b δ t : ℝ) : ℂ)) *
    Complex.exp (((2 * Real.pi * γ * t : ℝ) : ℂ) * Complex.I)
  have hd_exp : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (((2 * Real.pi * γ * x : ℝ) : ℂ) * Complex.I))
      (ω * Complex.exp (((2 * Real.pi * γ * t : ℝ) : ℂ) * Complex.I)) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => ((2 * Real.pi * γ * x : ℝ) : ℂ) * Complex.I) ω t := by
      have hlin : HasDerivAt (fun x : ℝ => 2 * Real.pi * γ * x) (2 * Real.pi * γ) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * γ)
      exact hlin.ofReal_comp.mul_const Complex.I
    convert h1.cexp using 1; ring
  have hd1 : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t => by
    have h := ((hasDerivAt_qBump (a := a) (b := b) hδ0 t).ofReal_comp).fun_mul (hd_exp t)
    change HasDerivAt f _ t at h
    convert h using 1; dsimp only [f']; ring
  have hd2 : ∀ t : ℝ, HasDerivAt f' (f'' t) t := fun t => by
    have hA : HasDerivAt (fun x : ℝ => ((qBumpD1 a b δ x : ℝ) : ℂ) + ω * ((qBump a b δ x : ℝ) : ℂ))
        (((qBumpD2 a b δ t : ℝ) : ℂ) + ω * ((qBumpD1 a b δ t : ℝ) : ℂ)) t :=
      ((hasDerivAt_qBumpD1 (a := a) (b := b) hδ0 t).ofReal_comp).fun_add
        (((hasDerivAt_qBump (a := a) (b := b) hδ0 t).ofReal_comp).const_mul ω)
    have h := hA.fun_mul (hd_exp t)
    change HasDerivAt f' _ t at h
    convert h using 1; dsimp only [f'']; ring
  have hc'' : Continuous f'' := by
    have h1 : Continuous (fun t : ℝ => ((qBumpD2 a b δ t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_qBumpD2 a b δ)
    have h2 : Continuous (fun t : ℝ => ((qBumpD1 a b δ t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_qBumpD1 hδ0 t).continuousAt)
    have h3 : Continuous (fun t : ℝ => ((qBump a b δ t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_qBump hδ0 t).continuousAt)
    have h4 : Continuous (fun t : ℝ => Complex.exp (((2 * Real.pi * γ * t : ℝ) : ℂ) * Complex.I)) := by fun_prop
    dsimp only [f'']; fun_prop
  have hzero0 : qBump a b δ 0 = 0 ∧ qBumpD1 a b δ 0 = 0 := by
    have h1 : qBump a b δ 0 = 0 := qBump_eq_zero_of_le hδ0 ha.le
    have h2 : qBumpD1 a b δ 0 = 0 := by
      unfold qBumpD1
      have hlt : (0 - a) / δ < 0 := div_neg_of_neg_of_pos (by linarith only [ha]) hδ0
      have h0a : qStep ((0 - a) / δ) = 0 := qStep_of_le_zero hlt.le
      have h0d : qStepD1 ((0 - a) / δ) = 0 := by unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.1, hlt]
      rw [h0a, h0d]; ring
    exact ⟨h1, h2⟩
  have hzero1 : qBump a b δ 1 = 0 ∧ qBumpD1 a b δ 1 = 0 := by
    have h1 : qBump a b δ 1 = 0 := qBump_eq_zero_of_ge hδ0 hb.le
    have h2 : qBumpD1 a b δ 1 = 0 := by
      unfold qBumpD1
      have hgt : 1 < (1 - b) / δ := (one_lt_div hδ0).mpr (by linarith only [hb])
      have h1b : qStep ((1 - b) / δ) = 1 := qStep_of_one_le hgt.le
      have h1d : qStepD1 ((1 - b) / δ) = 0 := by unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.2, hgt]
      rw [h1b, h1d]; ring
    exact ⟨h1, h2⟩
  have hf0 : f 0 = 0 := by dsimp [f]; rw [hzero0.1]; simp
  have hf1 : f 1 = 0 := by dsimp [f]; rw [hzero1.1]; simp
  have hf'0 : f' 0 = 0 := by dsimp [f']; rw [hzero0.1, hzero0.2]; simp
  have hf'1 : f' 1 = 0 := by dsimp [f']; rw [hzero1.1, hzero1.2]; simp
  have hω_le : ‖ω‖ ≤ 7 := by
    dsimp only [ω]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_of_nonneg (by positivity)]
    have hpi : Real.pi < 7 / 2 := by linarith only [Real.pi_lt_d2]
    nlinarith only [hpi, hγ0, hγ1]
  have hb'' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f'' t‖ ≤ 4000 / δ ^ 2 := fun t _ => by
    dsimp only [f'']
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have ht1 : ‖((qBumpD2 a b δ t : ℝ) : ℂ)‖ ≤ 2000 / δ ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_qBumpD2_le hδ0 t
    have ht2 : ‖2 * ω * ((qBumpD1 a b δ t : ℝ) : ℂ)‖ ≤ 840 / δ ^ 2 := by
      rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_eq_abs]
      have h1 := abs_qBumpD1_le (a := a) (b := b) hδ0 t
      have hinv : 1 / δ ≤ 1 / δ ^ 2 := by
        rw [div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0), one_mul, one_mul]
        nlinarith only [hδ0, hδ1]
      calc 2 * ‖ω‖ * |qBumpD1 a b δ t| ≤ 2 * 7 * (60 / δ) :=
            mul_le_mul (by linarith only [hω_le]) h1 (abs_nonneg _) (by norm_num)
        _ = 840 * (1 / δ) := by ring
        _ ≤ 840 * (1 / δ ^ 2) := mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ = 840 / δ ^ 2 := by ring
    have ht3 : ‖ω ^ 2 * ((qBump a b δ t : ℝ) : ℂ)‖ ≤ 49 / δ ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (qBump_nonneg _ _ _ _)]
      have h1 : ‖ω‖ ^ 2 ≤ 49 := by nlinarith only [hω_le, norm_nonneg ω]
      have h2 : 1 ≤ 1 / δ ^ 2 := (one_le_div (sq_pos_of_pos hδ0)).mpr (by nlinarith only [hδ0, hδ1])
      calc ‖ω‖ ^ 2 * qBump a b δ t ≤ 49 * 1 := mul_le_mul h1 (qBump_le_one _ _ _ _) (qBump_nonneg _ _ _ _) (by norm_num)
        _ ≤ 49 * (1 / δ ^ 2) := by nlinarith only [h2]
        _ = 49 / δ ^ 2 := by ring
    have htri1 := norm_add_le (((qBumpD2 a b δ t : ℝ) : ℂ) + 2 * ω * ((qBumpD1 a b δ t : ℝ) : ℂ))
      (ω ^ 2 * ((qBump a b δ t : ℝ) : ℂ))
    have htri2 := norm_add_le ((qBumpD2 a b δ t : ℝ) : ℂ) (2 * ω * ((qBumpD1 a b δ t : ℝ) : ℂ))
    have hnn : 0 ≤ (1 : ℝ) / δ ^ 2 := by positivity
    linarith only [htri1, htri2, ht1, ht2, ht3, hnn,
      show 2000 / δ ^ 2 + 840 / δ ^ 2 + 49 / δ ^ 2 = 2889 * ((1 : ℝ) / δ ^ 2) by ring,
      show 4000 / δ ^ 2 = 4000 * ((1 : ℝ) / δ ^ 2) by ring]
  have hf_exp := fourier_approx_of_c2_vanishing (B := 4000 / δ ^ 2) (by positivity)
    (fun t _ => hd1 t) (fun t _ => hd2 t) hc''.continuousOn hf0 hf1 hf'0 hf'1 hb''
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro m
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := 1) (f := fun t : ℝ => fourier (-m) (t : AddCircle (1 - 0 : ℝ)) • f t) fun t _ => by
        rw [norm_smul, show ‖fourier (-m) (t : AddCircle (1 - 0 : ℝ))‖ = 1 from Circle.norm_coe _, one_mul]
        dsimp only [f]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (qBump_nonneg _ _ _ _),
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact qBump_le_one _ _ _ _
    simpa only [sub_zero, abs_one, mul_one] using hnorm
  · intro hχ1
    rw [fourierCoeffOn_eq_integral]
    have hγ0' : γ = 0 := by dsimp only [γ]; rw [hχ1]; exact charAngle_one hd
    simp only [sub_zero, div_one, one_smul, neg_zero, smul_eq_mul, fourier_coe_apply,
      Int.cast_zero, zero_mul, mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero,
      one_mul, mul_one, hγ0']
    exact intervalIntegral.integral_ofReal
  · intro M hM y hy
    obtain ⟨_, ht0, ht1⟩ := isPrimary_iff_theta.mp hy
    have happrox := hf_exp.2 M hM (theta y) ht0 ht1
    have hmul_eq : qCharEval χ y * ((qBump a b δ (theta y) : ℝ) : ℂ) -
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          fourierCoeffOn (by norm_num : (0 : ℝ) < 1) f (-m) * psiChar χ m y =
        psiChar χ 0 y * (f (theta y) -
          ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            fourierCoeffOn (by norm_num : (0 : ℝ) < 1) f (-m) *
              Complex.exp (-(((2 * Real.pi * (m : ℝ) * theta y : ℝ) : ℂ) * Complex.I))) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · dsimp only [f, γ]
        rw [psiChar_of_isTP χ 0 hy.isTP]
        have h1 : Complex.exp (-(((2 * Real.pi * ((0 : ℤ) + charAngle χ) * theta y : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((2 * Real.pi * charAngle χ * theta y : ℝ) : ℂ) * Complex.I) = 1 := by
          rw [← Complex.exp_add]
          convert Complex.exp_zero using 2; push_cast; ring
        calc qCharEval χ y * ((qBump a b δ (theta y) : ℝ) : ℂ)
            = qCharEval χ y * ((qBump a b δ (theta y) : ℝ) : ℂ) * 1 := (mul_one _).symm
          _ = qCharEval χ y * ((qBump a b δ (theta y) : ℝ) : ℂ) *
                (Complex.exp (-(((2 * Real.pi * ((0 : ℤ) + charAngle χ) * theta y : ℝ) : ℂ) * Complex.I)) *
                 Complex.exp (((2 * Real.pi * charAngle χ * theta y : ℝ) : ℂ) * Complex.I)) := by rw [h1]
          _ = _ := by ring
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [psiChar_of_isTP χ m hy.isTP, psiChar_of_isTP χ 0 hy.isTP]
        have h2 : Complex.exp (-(((2 * Real.pi * ((0 : ℤ) + charAngle χ) * theta y : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (-(((2 * Real.pi * (m : ℝ) * theta y : ℝ) : ℂ) * Complex.I)) =
            Complex.exp (-(((2 * Real.pi * ((m : ℝ) + charAngle χ) * theta y : ℝ) : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc fourierCoeffOn (by norm_num : (0 : ℝ) < 1) f (-m) *
              (qCharEval χ y * Complex.exp (-(((2 * Real.pi * ((m : ℝ) + charAngle χ) * theta y : ℝ) : ℂ) * Complex.I)))
            = fourierCoeffOn (by norm_num : (0 : ℝ) < 1) f (-m) *
              (qCharEval χ y * (Complex.exp (-(((2 * Real.pi * ((0 : ℤ) + charAngle χ) * theta y : ℝ) : ℂ) * Complex.I)) *
                Complex.exp (-(((2 * Real.pi * (m : ℝ) * theta y : ℝ) : ℂ) * Complex.I)))) := by rw [h2]
          _ = _ := by ring
    change ‖qCharEval χ y * ((qBump a b δ (theta y) : ℝ) : ℂ) -
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          fourierCoeffOn (by norm_num : (0 : ℝ) < 1) f (-m) * psiChar χ m y‖ ≤ _
    rw [hmul_eq, norm_mul]
    calc ‖psiChar χ 0 y‖ * ‖f (theta y) - _‖
        ≤ 1 * (4 * (4000 / δ ^ 2) / (M : ℝ)) :=
          mul_le_mul (norm_psiChar_le_one hd χ 0 y) happrox (norm_nonneg _) zero_le_one
      _ = 16000 / (δ ^ 2 * (M : ℝ)) := by ring

/-! ### Section 3: Smooth Bump Siegel-Walfisz and Sharp Sector Siegel-Walfisz -/

/-- Trivial lattice-counting bound for `∑ qLambda y` on a thin angular strip `α ≤ theta y < β`. -/
lemma sum_qPrimaryBall_strip_le {X : ℕ} (hX : 2 ≤ X) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    ∑ y ∈ (qPrimaryBall X).filter (fun y => α ≤ theta y ∧ theta y < β), qLambda y ≤
      (2 * (β - α) * (X : ℝ) + 40 * Real.sqrt (X : ℝ) + 10) * Real.log (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hsub : (qPrimaryBall X).filter (fun y => α ≤ theta y ∧ theta y < β) ⊆
      (qSector (X : ℝ) α β).filter (fun y => (1 : QGold) ∣ y - 0) := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyB, hta, htb⟩
    rcases mem_qPrimaryBall.mp hyB with ⟨hyp, hyn⟩
    refine Finset.mem_filter.mpr ⟨(mem_qSector hXpos.le (by linarith only [hα]) (by linarith only [hβ])).mpr
      ⟨hyp.isTP, by exact_mod_cast hyn, hta, htb⟩, one_dvd _⟩
  have hcard := (abs_le.mp (card_sector_congruence_approx hXpos.le one_ne_zero 0
    (by linarith only [hα]) hαβ (by linarith only [hβ]))).2
  rw [qnorm_one, Nat.cast_one, div_one] at hcard
  have h2log_le2 : 2 * Real.log phi / Real.sqrt 8 ≤ 2 := by
    have hlog_le : Real.log phi ≤ 1 := by
      have : phi ≤ Real.exp 1 := by
        unfold phi; linarith only [sqrt8_lt_three, Real.exp_one_gt_d9]
      have h := Real.log_le_log phi_pos this; rwa [Real.log_exp] at h
    rw [div_le_iff₀ sqrt8_pos]
    have hsq5 := sqrt8_gt_two
    nlinarith only [hlog_le, hsq5]
  have hcard_le : ((((qPrimaryBall X).filter (fun y => α ≤ theta y ∧ theta y < β)).card) : ℝ) ≤
      2 * (β - α) * (X : ℝ) + 40 * Real.sqrt (X : ℝ) + 10 := by
    have h1 : ((((qPrimaryBall X).filter (fun y => α ≤ theta y ∧ theta y < β)).card) : ℝ) ≤
        ((((qSector (X : ℝ) α β).filter (fun y => (1 : QGold) ∣ y - 0)).card) : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 : (2 * Real.log phi / Real.sqrt 8) * (β - α) * (X : ℝ) ≤ 2 * (β - α) * (X : ℝ) := by
      have hnn : 0 ≤ (β - α) * (X : ℝ) := mul_nonneg (by linarith only [hαβ]) hXpos.le
      nlinarith only [h2log_le2, hnn]
    linarith only [h1, hcard, h2]
  calc ∑ y ∈ (qPrimaryBall X).filter (fun y => α ≤ theta y ∧ theta y < β), qLambda y
      ≤ ∑ _y ∈ (qPrimaryBall X).filter (fun y => α ≤ theta y ∧ theta y < β), Real.log (X : ℝ) := by
        refine Finset.sum_le_sum fun y hy => ?_
        rcases mem_qPrimaryBall.mp (Finset.mem_filter.mp hy).1 with ⟨hyp, hyn⟩
        have hgn : (0 : ℝ) < (qnorm y : ℝ) := by exact_mod_cast (qnorm_pos_iff y).mpr hyp.ne_zero
        exact (qLambda_le_log_qnorm hyp.ne_zero).trans (Real.log_le_log hgn (by exact_mod_cast hyn))
    _ = ((((qPrimaryBall X).filter (fun y => α ≤ theta y ∧ theta y < β)).card) : ℝ) * Real.log (X : ℝ) := by simp
    _ ≤ (2 * (β - α) * (X : ℝ) + 40 * Real.sqrt (X : ℝ) + 10) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right hcard_le hlogX.le

set_option maxHeartbeats 800000 in
/-- Smooth bump Siegel-Walfisz in congruence classes on `qPrimaryBall X`. -/
lemma qgold_bump_sw (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : QGold), d ≠ 0 → (qnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
      ∀ (b : QGold), IsCoprime b d →
      ∀ (a b' δ : ℝ), 0 < δ → δ ≤ 1 → (Real.log (X : ℝ)) ^ (-(B + 2)) ≤ δ →
        0 < a → a ≤ b' → b' + δ < 1 →
        |(∑ y ∈ (qPrimaryBall X).filter (fun y => d ∣ y - b), qLambda y * qBump a b' δ (theta y)) -
          (∫ t in (0 : ℝ)..1, qBump a b' δ t) * (X : ℝ) / (qTotient d : ℝ)| ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  let A' : ℝ := max A (3 * B + 12)
  have hA' : 0 < A' := lt_of_lt_of_le hA (le_max_left _ _)
  let B' : ℝ := 4 * B + 14
  have hB' : 0 < B' := by dsimp [B']; linarith only [hB]
  obtain ⟨C1, hC1, hsw_psi⟩ := qgold_siegel_walfisz_psi A' B' hA' hB'
  obtain ⟨C0, hC0, hsw_pr⟩ := qgold_siegel_walfisz_principal A' B' hA' hB'
  obtain ⟨Cpsi, hCpsi, hpit⟩ := qgold_prime_ideal_theorem 1 zero_lt_one
  let N0 : ℕ := max 3 ⌈Real.exp 2⌉₊
  let Csmall : ℝ := (2 + Cpsi / Real.log 2) * (Real.log (N0 : ℝ)) ^ B
  let Cbig : ℝ := 32000 * (1 + Cpsi / Real.log 2) + 8 * C1 + C0
  refine ⟨max Csmall Cbig, lt_of_lt_of_le (by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [Cbig]; positivity) (le_max_right _ _), ?_⟩
  intro X hX d hd hd_le b hcop a b' δ hδ0 hδ1 hδ_lo ha hab hb1
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hpsiX : ∑ y ∈ qPrimaryBall X, qLambda y ≤ (1 + Cpsi / Real.log 2) * (X : ℝ) := by
    have h1 := (abs_le.mp (hpit X hX)).2
    rw [Real.rpow_one] at h1
    have hlog2 : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
    have hdiv : Cpsi * (X : ℝ) / Real.log (X : ℝ) ≤ (Cpsi / Real.log 2) * (X : ℝ) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by norm_num)) hlog2
    linarith only [h1, hdiv]
  have hint_bounds : 0 ≤ (∫ t in (0 : ℝ)..1, qBump a b' δ t) ∧ (∫ t in (0 : ℝ)..1, qBump a b' δ t) ≤ 1 := by
    have hc : Continuous (qBump a b' δ) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_qBump hδ0 t).continuousAt
    constructor
    · exact intervalIntegral.integral_nonneg zero_le_one fun t _ => qBump_nonneg _ _ _ _
    · have h1 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one (hc.intervalIntegrable 0 1)
        ((continuous_const (y := (1 : ℝ))).intervalIntegrable 0 1) fun t _ => qBump_le_one a b' δ t
      simpa using h1
  have htot_pos : (0 : ℝ) < (qTotient d : ℝ) := by exact_mod_cast qTotient_pos hd
  have htot_ge1 : (1 : ℝ) ≤ (qTotient d : ℝ) := by exact_mod_cast qTotient_pos hd
  by_cases hsmall : X ≤ N0
  · have hsum_nn : 0 ≤ ∑ y ∈ (qPrimaryBall X).filter (fun y => d ∣ y - b), qLambda y * qBump a b' δ (theta y) :=
      Finset.sum_nonneg fun y _ => mul_nonneg (qLambda_nonneg y) (qBump_nonneg _ _ _ _)
    have hsum_le : ∑ y ∈ (qPrimaryBall X).filter (fun y => d ∣ y - b), qLambda y * qBump a b' δ (theta y) ≤
        (1 + Cpsi / Real.log 2) * (X : ℝ) := by
      calc _ ≤ ∑ y ∈ (qPrimaryBall X).filter (fun y => d ∣ y - b), qLambda y :=
            Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (qLambda_nonneg y) (qBump_le_one _ _ _ _)
        _ ≤ ∑ y ∈ qPrimaryBall X, qLambda y :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => qLambda_nonneg _
        _ ≤ (1 + Cpsi / Real.log 2) * (X : ℝ) := hpsiX
    have hmain_nn : 0 ≤ (∫ t in (0 : ℝ)..1, qBump a b' δ t) * (X : ℝ) / (qTotient d : ℝ) := by
      have := hint_bounds.1; positivity
    have hmain_le : (∫ t in (0 : ℝ)..1, qBump a b' δ t) * (X : ℝ) / (qTotient d : ℝ) ≤ (X : ℝ) := by
      calc (∫ t in (0 : ℝ)..1, qBump a b' δ t) * (X : ℝ) / (qTotient d : ℝ)
          ≤ 1 * (X : ℝ) / 1 := div_le_div₀ (by positivity) (by nlinarith only [hint_bounds.2, hXpos]) zero_lt_one htot_ge1
        _ = (X : ℝ) := by ring
    have hdiff_le : |(∑ y ∈ (qPrimaryBall X).filter (fun y => d ∣ y - b), qLambda y * qBump a b' δ (theta y)) -
        (∫ t in (0 : ℝ)..1, qBump a b' δ t) * (X : ℝ) / (qTotient d : ℝ)| ≤ (2 + Cpsi / Real.log 2) * (X : ℝ) := by
      rw [abs_le]; constructor <;> linarith only [hsum_nn, hsum_le, hmain_nn, hmain_le, hXpos]
    have hlog_le : (Real.log (X : ℝ)) ^ B ≤ (Real.log (N0 : ℝ)) ^ B :=
      Real.rpow_le_rpow hlogX_pos.le (Real.log_le_log hXpos (by exact_mod_cast hsmall)) hB.le
    calc _ ≤ (2 + Cpsi / Real.log 2) * (X : ℝ) := hdiff_le
      _ = ((2 + Cpsi / Real.log 2) * (Real.log (X : ℝ)) ^ B) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          field_simp [(Real.rpow_pos_of_pos hlogX_pos B).ne']
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hXpos.le) (by positivity)
          dsimp only [Csmall]
          have h1 : 0 < 2 + Cpsi / Real.log 2 := by
            have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
          exact mul_le_mul_of_nonneg_left hlog_le h1.le
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le) (by positivity)
  · push Not at hsmall
    have hX_gt_exp2 : Real.exp 2 < (X : ℝ) := by
      have h1 : (⌈Real.exp 2⌉₊ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast le_max_right 3 ⌈Real.exp 2⌉₊
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      linarith only [Nat.le_ceil (Real.exp 2), h1, h2]
    have hL2 : 2 ≤ Real.log (X : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos 2) hX_gt_exp2; rw [Real.log_exp] at this; exact this.le
    have hL1 : 1 ≤ Real.log (X : ℝ) := by linarith only [hL2]
    let L : ℝ := Real.log (X : ℝ)
    let M : ℕ := ⌈L ^ (3 * B + 10)⌉₊
    have hM_ge1 : 1 ≤ M := by
      have h1 : (1 : ℝ) ≤ L ^ (3 * B + 10) := Real.one_le_rpow hL1 (by linarith only [hB])
      have h2 : (1 : ℝ) ≤ (M : ℝ) := h1.trans (Nat.le_ceil _)
      exact_mod_cast h2
    have hM_ge : L ^ (3 * B + 10) ≤ (M : ℝ) := Nat.le_ceil _
    have hM_le : (M : ℝ) ≤ 2 * L ^ (3 * B + 10) := by
      have h1 : (1 : ℝ) ≤ L ^ (3 * B + 10) := Real.one_le_rpow hL1 (by linarith only [hB])
      have h2 : (M : ℝ) < L ^ (3 * B + 10) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith only [h1, h2]
    have hd_le' : (qnorm d : ℝ) ≤ L ^ A' :=
      hd_le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _))
    have hm_le_LA' : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), |(m : ℝ)| ≤ L ^ A' := by
      intro m hm
      have h1 : |(m : ℝ)| ≤ (M : ℝ) := by
        rcases Finset.mem_Icc.mp hm with ⟨hlo, hhi⟩
        rw [abs_le]
        constructor
        · exact_mod_cast hlo
        · exact_mod_cast hhi
      have h2 : 2 * L ^ (3 * B + 10) ≤ L ^ (3 * B + 12) := by
        calc 2 * L ^ (3 * B + 10) ≤ L ^ (2 : ℝ) * L ^ (3 * B + 10) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [Real.rpow_two]; nlinarith only [hL2]
          _ = L ^ (3 * B + 12) := by rw [← Real.rpow_add hlogX_pos]; congr 1; ring
      exact h1.trans (hM_le.trans (h2.trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _))))
    letI : Fintype (QChar d) := fintypeQChar hd
    let cF : QChar d → ℤ → ℂ := fun χ m =>
      fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
        (fun t : ℝ => ((qBump a b' δ t : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * charAngle χ * t : ℝ) : ℂ) * Complex.I)) m
    -- Character orthogonality + truncated Fourier expansion
    have horth : ∀ y : QGold,
        (if d ∣ y - b then ((qBump a b' δ (theta y) : ℝ) : ℂ) else 0) =
          ((qTotient d : ℂ)⁻¹) * ∑ χ : QChar d,
            star (qCharEval χ b) * (qCharEval χ y * ((qBump a b' δ (theta y) : ℝ) : ℂ)) := by
      intro y
      have h := sum_qChar_eval_orthog hd hcop y
      rw [qModMk_eq_iff] at h
      have hinv : (qTotient d : ℂ) ≠ 0 := by exact_mod_cast (qTotient_pos hd).ne'
      have h1 : (if d ∣ y - b then (1 : ℂ) else 0) =
          (qTotient d : ℂ)⁻¹ * ∑ χ : QChar d, star (qCharEval χ b) * qCharEval χ y := by
        change (if d ∣ y - b then (1 : ℂ) else 0) =
          (qTotient d : ℂ)⁻¹ * ∑ χ : QChar d, starRingEnd ℂ (qCharEval χ b) * qCharEval χ y
        rw [h]; split_ifs <;> simp [hinv]
      calc (if d ∣ y - b then ((qBump a b' δ (theta y) : ℝ) : ℂ) else 0)
          = (if d ∣ y - b then (1 : ℂ) else 0) * ((qBump a b' δ (theta y) : ℝ) : ℂ) := by split_ifs <;> simp
        _ = (qTotient d : ℂ)⁻¹ * (∑ χ : QChar d, star (qCharEval χ b) * qCharEval χ y) *
              ((qBump a b' δ (theta y) : ℝ) : ℂ) := by rw [h1]
        _ = (qTotient d : ℂ)⁻¹ * ∑ χ : QChar d,
              star (qCharEval χ b) * (qCharEval χ y * ((qBump a b' δ (theta y) : ℝ) : ℂ)) := by
            rw [mul_assoc, Finset.sum_mul]
            congr 1; refine Finset.sum_congr rfl fun χ _ => by ring
    let S_main : ℂ := ((qTotient d : ℂ)⁻¹) * ∑ χ : QChar d, star (qCharEval χ b) *
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        cF χ (-m) * (∑ y ∈ qPrimaryBall X, (qLambda y : ℂ) * psiChar χ m y)
    have hsum_cast : ((∑ y ∈ (qPrimaryBall X).filter (fun y => d ∣ y - b),
          qLambda y * qBump a b' δ (theta y) : ℝ) : ℂ) =
        ((qTotient d : ℂ)⁻¹) * ∑ χ : QChar d, star (qCharEval χ b) *
          ∑ y ∈ qPrimaryBall X, (qLambda y : ℂ) * (qCharEval χ y * ((qBump a b' δ (theta y) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sum, Finset.sum_filter]
      have hrew : ∀ y ∈ qPrimaryBall X,
          (if d ∣ y - b then ((qLambda y * qBump a b' δ (theta y) : ℝ) : ℂ) else 0) =
          ((qTotient d : ℂ)⁻¹) * ∑ χ : QChar d, star (qCharEval χ b) *
            ((qLambda y : ℂ) * (qCharEval χ y * ((qBump a b' δ (theta y) : ℝ) : ℂ))) := fun y _ => by
        have ho := horth y
        calc (if d ∣ y - b then ((qLambda y * qBump a b' δ (theta y) : ℝ) : ℂ) else 0)
            = (qLambda y : ℂ) * (if d ∣ y - b then ((qBump a b' δ (theta y) : ℝ) : ℂ) else 0) := by
              split_ifs <;> simp [Complex.ofReal_mul]
          _ = (qLambda y : ℂ) * (((qTotient d : ℂ)⁻¹) * ∑ χ : QChar d,
                star (qCharEval χ b) * (qCharEval χ y * ((qBump a b' δ (theta y) : ℝ) : ℂ))) := by rw [ho]
          _ = _ := by
              rw [mul_left_comm, Finset.mul_sum]; congr 1
              refine Finset.sum_congr rfl fun χ _ => by ring
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun χ _ => by rw [← Finset.mul_sum]
    -- Step 1: Bound Fourier truncation error ‖sum - S_main‖
    have htrunc : ‖((∑ y ∈ (qPrimaryBall X).filter (fun y => d ∣ y - b),
          qLambda y * qBump a b' δ (theta y) : ℝ) : ℂ) - S_main‖ ≤
        32000 * (1 + Cpsi / Real.log 2) * (X : ℝ) / L ^ B := by
      have hdiff_eq : ((∑ y ∈ (qPrimaryBall X).filter (fun y => d ∣ y - b),
            qLambda y * qBump a b' δ (theta y) : ℝ) : ℂ) - S_main =
          ((qTotient d : ℂ)⁻¹) * ∑ χ : QChar d, star (qCharEval χ b) *
            ∑ y ∈ qPrimaryBall X, (qLambda y : ℂ) *
              (qCharEval χ y * ((qBump a b' δ (theta y) : ℝ) : ℂ) -
                ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), cF χ (-m) * psiChar χ m y) := by
        rw [hsum_cast]
        dsimp only [S_main]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun χ _ => ?_
        rw [← mul_sub]
        congr 1
        have hswap : ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            cF χ (-m) * (∑ y ∈ qPrimaryBall X, (qLambda y : ℂ) * psiChar χ m y) =
            ∑ y ∈ qPrimaryBall X, (qLambda y : ℂ) *
              ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), cF χ (-m) * psiChar χ m y := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun m _ => by ring
        rw [hswap, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hdiff_eq, norm_mul, norm_inv, Complex.norm_natCast]
      have hcard_chi : (Fintype.card (QChar d) : ℝ) = (qTotient d : ℝ) := by
        exact_mod_cast card_qChar_eq_qTotient hd
      have hinner : ∀ χ : QChar d, ‖star (qCharEval χ b) *
            ∑ y ∈ qPrimaryBall X, (qLambda y : ℂ) *
              (qCharEval χ y * ((qBump a b' δ (theta y) : ℝ) : ℂ) -
                ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), cF χ (-m) * psiChar χ m y)‖ ≤
          (16000 / (δ ^ 2 * (M : ℝ))) * (∑ y ∈ qPrimaryBall X, qLambda y) := by
        intro χ
        rw [norm_mul, norm_star]
        refine (mul_le_of_le_one_left (norm_nonneg _) (norm_qCharEval_le_one hd χ b)).trans ?_
        calc ‖∑ y ∈ qPrimaryBall X, _‖
            ≤ ∑ y ∈ qPrimaryBall X, ‖(qLambda y : ℂ) * _‖ := norm_sum_le _ _
          _ ≤ ∑ y ∈ qPrimaryBall X, qLambda y * (16000 / (δ ^ 2 * (M : ℝ))) := by
              refine Finset.sum_le_sum fun y hy => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (qLambda_nonneg y)]
              have ha' := (qBump_psiChar_fourier_approx hd χ hδ0 hδ1 ha hb1).2.2
                M hM_ge1 y (mem_qPrimaryBall.mp hy).1
              exact mul_le_mul_of_nonneg_left ha' (qLambda_nonneg y)
          _ = (16000 / (δ ^ 2 * (M : ℝ))) * ∑ y ∈ qPrimaryBall X, qLambda y := by
              rw [← Finset.sum_mul, mul_comm]
      have hdm : 16000 / (δ ^ 2 * (M : ℝ)) ≤ 16000 / L ^ B := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        have hδ2 : L ^ (-(2 * B + 4)) ≤ δ ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hδ_lo 2
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlogX_pos.le] at h1
          simpa only [show -(B + 2) * ((2 : ℕ) : ℝ) = -(2 * B + 4) by push_cast; ring] using h1
        calc L ^ B ≤ L ^ (B + 6) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only)
          _ = L ^ (-(2 * B + 4)) * L ^ (3 * B + 10) := by
              rw [← Real.rpow_add hlogX_pos]; congr 1; ring
          _ ≤ δ ^ 2 * (M : ℝ) := mul_le_mul hδ2 hM_ge (by positivity) (by positivity)
      calc (qTotient d : ℝ)⁻¹ * ‖∑ χ : QChar d, _‖
          ≤ (qTotient d : ℝ)⁻¹ * ∑ χ : QChar d, ‖_‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (qTotient d : ℝ)⁻¹ * ∑ _χ : QChar d, ((16000 / (δ ^ 2 * (M : ℝ))) * ∑ y ∈ qPrimaryBall X, qLambda y) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => hinner χ) (by positivity)
        _ = (16000 / (δ ^ 2 * (M : ℝ))) * ∑ y ∈ qPrimaryBall X, qLambda y := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_chi, ← mul_assoc,
              inv_mul_cancel₀ htot_pos.ne', one_mul]
        _ ≤ (16000 / L ^ B) * ((1 + Cpsi / Real.log 2) * (X : ℝ)) :=
            mul_le_mul hdm hpsiX (Finset.sum_nonneg fun _ _ => qLambda_nonneg _) (by positivity)
        _ ≤ 32000 * (1 + Cpsi / Real.log 2) * (X : ℝ) / L ^ B := by
            have h1 : 0 ≤ (1 + Cpsi / Real.log 2) * (X : ℝ) / L ^ B := by
              have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
            linarith only [h1,
              show (16000 / L ^ B) * ((1 + Cpsi / Real.log 2) * (X : ℝ)) =
                16000 * ((1 + Cpsi / Real.log 2) * (X : ℝ) / L ^ B) by ring,
              show 32000 * (1 + Cpsi / Real.log 2) * (X : ℝ) / L ^ B =
                32000 * ((1 + Cpsi / Real.log 2) * (X : ℝ) / L ^ B) by ring]
    -- Step 2: Split S_main into (χ = 1, m = 0) and all other (χ, m) ≠ (1, 0)
    have hmain_err : ‖S_main - (((∫ t in (0 : ℝ)..1, qBump a b' δ t) * (X : ℝ) / (qTotient d : ℝ) : ℝ) : ℂ)‖ ≤
        (8 * C1 + C0) * (X : ℝ) / L ^ B := by
      have hstar1 : star (qCharEval (1 : QChar d) b) = 1 := by
        rw [qCharEval_one_apply, ite_eq_left hcop, star_one]
      have hc10 : cF (1 : QChar d) (-0) = ((∫ t in (0 : ℝ)..1, qBump a b' δ t : ℝ) : ℂ) := by
        rw [neg_zero]
        exact (qBump_psiChar_fourier_approx hd (1 : QChar d) hδ0 hδ1 ha hb1).2.1 rfl
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      let Pfilt : Finset (QChar d × ℤ) :=
        ((Finset.univ : Finset (QChar d)) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun p => p.1 ≠ 1 ∨ p.2 ≠ 0)
      have hS_split : S_main - (((∫ t in (0 : ℝ)..1, qBump a b' δ t) * (X : ℝ) / (qTotient d : ℝ) : ℝ) : ℂ) =
          ((qTotient d : ℂ)⁻¹) *
            (cF (1 : QChar d) (-0) * ((∑ y ∈ qPrimaryBall X, (qLambda y : ℂ) * psiChar (1 : QChar d) 0 y) - (X : ℂ)) +
            ∑ p ∈ Pfilt,
              star (qCharEval p.1 b) * (cF p.1 (-p.2) * ∑ y ∈ qPrimaryBall X, (qLambda y : ℂ) * psiChar p.1 p.2 y)) := by
        dsimp only [S_main, Pfilt]
        have hpair : ∑ χ : QChar d, star (qCharEval χ b) *
            ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              cF χ (-m) * (∑ y ∈ qPrimaryBall X, (qLambda y : ℂ) * psiChar χ m y) =
            ∑ p ∈ (Finset.univ : Finset (QChar d)) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ),
              star (qCharEval p.1 b) * (cF p.1 (-p.2) * ∑ y ∈ qPrimaryBall X, (qLambda y : ℂ) * psiChar p.1 p.2 y) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun χ _ => by rw [Finset.mul_sum]
        rw [hpair]
        have h10_mem : ((1 : QChar d), (0 : ℤ)) ∈ (Finset.univ : Finset (QChar d)) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
          Finset.mem_product.mpr ⟨Finset.mem_univ _, h0mem⟩
        have herase : ((Finset.univ : Finset (QChar d)) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun p => p.1 ≠ 1 ∨ p.2 ≠ 0) =
            ((Finset.univ : Finset (QChar d)) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).erase ((1 : QChar d), (0 : ℤ)) := by
          ext ⟨χ, m⟩; simp [Finset.mem_filter, Finset.mem_erase, Prod.ext_iff]; tauto
        rw [herase, ← Finset.add_sum_erase _ _ h10_mem]
        simp only [hstar1, one_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, hc10]
        ring
      rw [hS_split, norm_mul, norm_inv, Complex.norm_natCast]
      have hterm10 : ‖cF (1 : QChar d) (-0) * ((∑ y ∈ qPrimaryBall X, (qLambda y : ℂ) * psiChar (1 : QChar d) 0 y) - (X : ℂ))‖ ≤
          C0 * (X : ℝ) / L ^ B := by
        rw [norm_mul]
        have hc_le := (qBump_psiChar_fourier_approx hd (1 : QChar d) hδ0 hδ1 ha hb1).1 (-0)
        refine (mul_le_of_le_one_left (norm_nonneg _) hc_le).trans ?_
        have h1 := hsw_pr X hX d hd hd_le'
        refine h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [B']; linarith only [hB])))
      have hcard_filt : (Pfilt.card : ℝ) ≤ (qTotient d : ℝ) * (8 * L ^ (3 * B + 10)) := by
        have h1 : Pfilt.card ≤ ((Finset.univ : Finset (QChar d)) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        rw [Finset.card_product, Finset.card_univ, card_qChar_eq_qTotient hd, Int.card_Icc] at h1
        have h1r : (Pfilt.card : ℝ) ≤ (qTotient d : ℝ) * ((2 * M + 1 : ℕ) : ℝ) := by
          have h2 : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
          rw [h2] at h1; exact_mod_cast h1
        refine h1r.trans (mul_le_mul_of_nonneg_left ?_ htot_pos.le)
        push_cast
        have h1L : (1 : ℝ) ≤ L ^ (3 * B + 10) := Real.one_le_rpow hL1 (by linarith only [hB])
        linarith only [hM_le, h1L]
      have hterm_np : ‖∑ p ∈ Pfilt,
            star (qCharEval p.1 b) * (cF p.1 (-p.2) * ∑ y ∈ qPrimaryBall X, (qLambda y : ℂ) * psiChar p.1 p.2 y)‖ ≤
          (qTotient d : ℝ) * (8 * C1 * (X : ℝ) / L ^ B) := by
        have hsum_le : ∑ p ∈ Pfilt,
              ‖star (qCharEval p.1 b) * (cF p.1 (-p.2) * ∑ y ∈ qPrimaryBall X, (qLambda y : ℂ) * psiChar p.1 p.2 y)‖ ≤
            (Pfilt.card : ℝ) * (C1 * (X : ℝ) / L ^ B') := by
          calc ∑ p ∈ Pfilt, ‖star (qCharEval p.1 b) * (cF p.1 (-p.2) * ∑ y ∈ qPrimaryBall X, (qLambda y : ℂ) * psiChar p.1 p.2 y)‖
              ≤ ∑ _p ∈ Pfilt, C1 * (X : ℝ) / L ^ B' := by
                refine Finset.sum_le_sum fun p hp => ?_
                rcases Finset.mem_filter.mp hp with ⟨hp_prod, hp_ne⟩
                have hm_mem := (Finset.mem_product.mp hp_prod).2
                rw [norm_mul, norm_mul, norm_star]
                refine (mul_le_of_le_one_left (by positivity) (norm_qCharEval_le_one hd p.1 b)).trans ?_
                have hc_le := (qBump_psiChar_fourier_approx hd p.1 hδ0 hδ1 ha hb1).1 (-p.2)
                refine (mul_le_of_le_one_left (norm_nonneg _) hc_le).trans ?_
                exact hsw_psi X hX d hd hd_le' p.1 p.2 hp_ne (hm_le_LA' p.2 hm_mem)
            _ = (Pfilt.card : ℝ) * (C1 * (X : ℝ) / L ^ B') := by simp
        calc ‖∑ p ∈ Pfilt, star (qCharEval p.1 b) * (cF p.1 (-p.2) * ∑ y ∈ qPrimaryBall X, (qLambda y : ℂ) * psiChar p.1 p.2 y)‖
            ≤ (Pfilt.card : ℝ) * (C1 * (X : ℝ) / L ^ B') := (norm_sum_le _ _).trans hsum_le
          _ ≤ ((qTotient d : ℝ) * (8 * L ^ (3 * B + 10))) * (C1 * (X : ℝ) / L ^ B') :=
              mul_le_mul_of_nonneg_right hcard_filt (by positivity)
          _ = (qTotient d : ℝ) * (8 * C1 * (X : ℝ) * (L ^ (3 * B + 10) / L ^ B')) := by ring
          _ ≤ (qTotient d : ℝ) * (8 * C1 * (X : ℝ) / L ^ B) := by
              refine mul_le_mul_of_nonneg_left ?_ htot_pos.le
              rw [div_eq_mul_inv (8 * C1 * (X : ℝ)) (L ^ B)]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← Real.rpow_add hlogX_pos]
              exact Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [B']; linarith only [hB])
      have htot_inv_le : (qTotient d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ htot_ge1
      have hsum_comb : ‖cF (1 : QChar d) (-0) * ((∑ y ∈ qPrimaryBall X, (qLambda y : ℂ) * psiChar (1 : QChar d) 0 y) - (X : ℂ)) +
            ∑ p ∈ Pfilt, star (qCharEval p.1 b) * (cF p.1 (-p.2) * ∑ y ∈ qPrimaryBall X, (qLambda y : ℂ) * psiChar p.1 p.2 y)‖ ≤
          C0 * (X : ℝ) / L ^ B + (qTotient d : ℝ) * (8 * C1 * (X : ℝ) / L ^ B) :=
        (norm_add_le _ _).trans (add_le_add hterm10 hterm_np)
      calc (qTotient d : ℝ)⁻¹ * ‖cF (1 : QChar d) (-0) * ((∑ y ∈ qPrimaryBall X, (qLambda y : ℂ) * psiChar (1 : QChar d) 0 y) - (X : ℂ)) +
            ∑ p ∈ Pfilt, star (qCharEval p.1 b) * (cF p.1 (-p.2) * ∑ y ∈ qPrimaryBall X, (qLambda y : ℂ) * psiChar p.1 p.2 y)‖
          ≤ (qTotient d : ℝ)⁻¹ * (C0 * (X : ℝ) / L ^ B + (qTotient d : ℝ) * (8 * C1 * (X : ℝ) / L ^ B)) :=
            mul_le_mul_of_nonneg_left hsum_comb (by positivity)
        _ = (qTotient d : ℝ)⁻¹ * (C0 * (X : ℝ) / L ^ B) + 8 * C1 * (X : ℝ) / L ^ B := by
            rw [mul_add, ← mul_assoc, inv_mul_cancel₀ htot_pos.ne', one_mul]
        _ ≤ 1 * (C0 * (X : ℝ) / L ^ B) + 8 * C1 * (X : ℝ) / L ^ B :=
            (add_le_add (mul_le_mul_of_nonneg_right htot_inv_le (by positivity)) le_rfl)
        _ = (8 * C1 + C0) * (X : ℝ) / L ^ B := by ring
    have hcomb := norm_add_le
      (((∑ y ∈ (qPrimaryBall X).filter (fun y => d ∣ y - b), qLambda y * qBump a b' δ (theta y) : ℝ) : ℂ) - S_main)
      (S_main - (((∫ t in (0 : ℝ)..1, qBump a b' δ t) * (X : ℝ) / (qTotient d : ℝ) : ℝ) : ℂ))
    rw [sub_add_sub_cancel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hcomb
    calc _ ≤ 32000 * (1 + Cpsi / Real.log 2) * (X : ℝ) / L ^ B + (8 * C1 + C0) * (X : ℝ) / L ^ B :=
          hcomb.trans (add_le_add htrunc hmain_err)
      _ = Cbig * (X : ℝ) / L ^ B := by dsimp only [Cbig]; ring
      _ ≤ max Csmall Cbig * (X : ℝ) / L ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le) (by positivity)

/-- **Primary Sector Siegel-Walfisz Theorem** for all `0 ≤ α ≤ β ≤ 1`. -/
theorem qgold_primary_sector_sw (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : QGold), d ≠ 0 → (qnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
      ∀ (b : QGold), IsCoprime b d →
      ∀ (α β : ℝ), 0 ≤ α → α ≤ β → β ≤ 1 →
        |(∑ y ∈ (qPrimaryBall X).filter (fun y => α ≤ theta y ∧ theta y < β ∧ d ∣ y - b), qLambda y) -
          (β - α) * (X : ℝ) / (qTotient d : ℝ)| ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨Cb, hCb, hbump⟩ := qgold_bump_sw A B hA hB
  obtain ⟨Cpsi, hCpsi, hpit⟩ := qgold_prime_ideal_theorem 1 zero_lt_one
  have hev1 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (B + 2) (by norm_num : (0 : ℝ) < 1 / 2)
  have hev2 : ∀ᶠ x : ℝ in atTop, 10 ≤ (Real.log x) ^ (B + 2) := by
    filter_upwards [eventually_ge_atTop (Real.exp 10)] with x hx
    have h10 : 10 ≤ Real.log x := by have := Real.log_le_log (Real.exp_pos 10) hx; rwa [Real.log_exp] at this
    calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 10).symm
      _ ≤ (Real.log x) ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) h10 zero_le_one
      _ ≤ (Real.log x) ^ (B + 2) := Real.rpow_le_rpow_of_exponent_le (by linarith only [h10]) (by linarith only [hB])
  have hev := hev1.and (hev2.and (eventually_ge_atTop (Real.exp 2)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 3 ⌈X0⌉₊
  let Csmall : ℝ := (2 + Cpsi / Real.log 2) * (Real.log (N0 : ℝ)) ^ B
  let Cbig : ℝ := Cb + 200
  refine ⟨max Csmall Cbig, lt_of_lt_of_le (by dsimp only [Cbig]; positivity) (le_max_right _ _), ?_⟩
  intro X hX d hd hd_le b hcop α β hα hαβ hβ
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have htot_ge1 : (1 : ℝ) ≤ (qTotient d : ℝ) := by exact_mod_cast qTotient_pos hd
  by_cases hsmall : X ≤ N0
  · have hpsiX : ∑ y ∈ qPrimaryBall X, qLambda y ≤ (1 + Cpsi / Real.log 2) * (X : ℝ) := by
      have h1 := (abs_le.mp (hpit X hX)).2
      rw [Real.rpow_one] at h1
      have hlog2 : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
      have hdiv : Cpsi * (X : ℝ) / Real.log (X : ℝ) ≤ (Cpsi / Real.log 2) * (X : ℝ) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by norm_num)) hlog2
      linarith only [h1, hdiv]
    have hsum_nn : 0 ≤ ∑ y ∈ (qPrimaryBall X).filter (fun y => α ≤ theta y ∧ theta y < β ∧ d ∣ y - b), qLambda y :=
      Finset.sum_nonneg fun y _ => qLambda_nonneg y
    have hsum_le : ∑ y ∈ (qPrimaryBall X).filter (fun y => α ≤ theta y ∧ theta y < β ∧ d ∣ y - b), qLambda y ≤
        (1 + Cpsi / Real.log 2) * (X : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => qLambda_nonneg _).trans hpsiX
    have hmain_nn : 0 ≤ (β - α) * (X : ℝ) / (qTotient d : ℝ) := by
      have : 0 ≤ β - α := by linarith only [hαβ]
      positivity
    have hmain_le : (β - α) * (X : ℝ) / (qTotient d : ℝ) ≤ (X : ℝ) := by
      have hba : β - α ≤ 1 := by linarith only [hα, hβ]
      calc (β - α) * (X : ℝ) / (qTotient d : ℝ) ≤ 1 * (X : ℝ) / 1 :=
            div_le_div₀ (by positivity) (by nlinarith only [hba, hXpos]) zero_lt_one htot_ge1
        _ = (X : ℝ) := by ring
    have hlog_le : (Real.log (X : ℝ)) ^ B ≤ (Real.log (N0 : ℝ)) ^ B :=
      Real.rpow_le_rpow hlogX_pos.le (Real.log_le_log hXpos (by exact_mod_cast hsmall)) hB.le
    have habs : |(∑ y ∈ (qPrimaryBall X).filter (fun y => α ≤ theta y ∧ theta y < β ∧ d ∣ y - b), qLambda y) -
        (β - α) * (X : ℝ) / (qTotient d : ℝ)| ≤ (2 + Cpsi / Real.log 2) * (X : ℝ) := by
      rw [abs_le]; constructor <;> linarith only [hsum_nn, hsum_le, hmain_nn, hmain_le, hXpos]
    calc _ ≤ (2 + Cpsi / Real.log 2) * (X : ℝ) := habs
      _ = ((2 + Cpsi / Real.log 2) * (Real.log (X : ℝ)) ^ B) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          field_simp [(Real.rpow_pos_of_pos hlogX_pos B).ne']
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hXpos.le) (by positivity)
          dsimp only [Csmall]
          have h1 : 0 < 2 + Cpsi / Real.log 2 := by
            have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
          exact mul_le_mul_of_nonneg_left hlog_le h1.le
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le) (by positivity)
  · push Not at hsmall
    have hX_ge_X0 : X0 ≤ (X : ℝ) := by
      have h1 : (⌈X0⌉₊ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast le_max_right 3 ⌈X0⌉₊
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      linarith only [Nat.le_ceil X0, h1, h2]
    obtain ⟨hsqrt_log, h10_log, hexp2⟩ := hX0 (X : ℝ) hX_ge_X0
    have hL2 : 2 ≤ Real.log (X : ℝ) := by
      have := Real.log_le_log (Real.exp_pos 2) hexp2; rwa [Real.log_exp] at this
    have hL1 : 1 ≤ Real.log (X : ℝ) := by linarith only [hL2]
    let L : ℝ := Real.log (X : ℝ)
    let δ : ℝ := L ^ (-(B + 2))
    have hδ0 : 0 < δ := Real.rpow_pos_of_pos hlogX_pos _
    have hδ_le10 : δ ≤ 1 / 10 := by
      dsimp only [δ]; rw [Real.rpow_neg hlogX_pos.le, one_div]
      exact inv_anti₀ (by norm_num) h10_log
    have hδ1 : δ ≤ 1 := by linarith only [hδ_le10]
    have hsqrt_le : Real.sqrt (X : ℝ) * L ≤ (X : ℝ) / L ^ B := by
      rw [Real.sqrt_eq_rpow]
      have h1 : L ^ (B + 2) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := hsqrt_log
      have hLB : L ^ B * L ≤ L ^ (B + 2) := by
        calc L ^ B * L = L ^ (B + 1) := by rw [← Real.rpow_add_one hlogX_pos.ne']
          _ ≤ L ^ (B + 2) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only)
      rw [le_div_iff₀ (by positivity)]
      calc (X : ℝ) ^ (1 / 2 : ℝ) * L * L ^ B = (X : ℝ) ^ (1 / 2 : ℝ) * (L ^ B * L) := by ring
        _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left (hLB.trans h1) (by positivity)
        _ = (X : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
    have h10_le_sqrt : (10 : ℝ) ≤ 10 * Real.sqrt (X : ℝ) := by
      have : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt zero_le_one hXpos.le]; exact_mod_cast (by omega : 1 ≤ X)
      linarith only [this]
    have hδXL : δ * (X : ℝ) * L ≤ (X : ℝ) / L ^ B := by
      have hLpos : 0 < L := hlogX_pos
      dsimp only [δ]
      rw [Real.rpow_neg hLpos.le, div_eq_mul_inv]
      have h1 : (L ^ (B + 2))⁻¹ * L = (L ^ (B + 1))⁻¹ := by
        rw [Real.rpow_add hLpos, Real.rpow_two, Real.rpow_add_one hLpos.ne']
        field_simp [hLpos.ne', (Real.rpow_pos_of_pos hLpos B).ne']
      have h2 : (L ^ (B + 1))⁻¹ ≤ (L ^ B)⁻¹ :=
        inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only))
      calc (L ^ (B + 2))⁻¹ * (X : ℝ) * L = (X : ℝ) * ((L ^ (B + 2))⁻¹ * L) := by ring
        _ = (X : ℝ) * (L ^ (B + 1))⁻¹ := by rw [h1]
        _ ≤ (X : ℝ) * (L ^ B)⁻¹ := mul_le_mul_of_nonneg_left h2 hXpos.le
    have hδX : δ * (X : ℝ) ≤ (X : ℝ) / L ^ B := by
      have hL1' : 1 ≤ L := hL1
      have hδX_pos : 0 < δ * (X : ℝ) := mul_pos hδ0 hXpos
      have h1 : δ * (X : ℝ) ≤ δ * (X : ℝ) * L := by nlinarith only [hL1', hδX_pos]
      exact h1.trans hδXL
    -- Helper: bound any strip of length ≤ c * δ
    have hstrip_short : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → v - u ≤ 8 * δ →
        ∑ y ∈ (qPrimaryBall X).filter (fun y => u ≤ theta y ∧ theta y < v ∧ d ∣ y - b), qLambda y ≤
          66 * (X : ℝ) / L ^ B := by
      intro u v hu huv hv hlen
      have hsub : (qPrimaryBall X).filter (fun y => u ≤ theta y ∧ theta y < v ∧ d ∣ y - b) ⊆
          (qPrimaryBall X).filter (fun y => u ≤ theta y ∧ theta y < v) := by
        intro y hy; simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.1, hy.2.2.1⟩
      calc _ ≤ ∑ y ∈ (qPrimaryBall X).filter (fun y => u ≤ theta y ∧ theta y < v), qLambda y :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => qLambda_nonneg _
        _ ≤ (2 * (v - u) * (X : ℝ) + 40 * Real.sqrt (X : ℝ) + 10) * L := sum_qPrimaryBall_strip_le hX hu huv hv
        _ ≤ (16 * δ * (X : ℝ) + 50 * Real.sqrt (X : ℝ)) * L := by
            refine mul_le_mul_of_nonneg_right ?_ hlogX_pos.le
            nlinarith only [hlen, hXpos, h10_le_sqrt]
        _ = 16 * (δ * (X : ℝ) * L) + 50 * (Real.sqrt (X : ℝ) * L) := by ring
        _ ≤ 16 * ((X : ℝ) / L ^ B) + 50 * ((X : ℝ) / L ^ B) :=
            (add_le_add (mul_le_mul_of_nonneg_left hδXL (by norm_num))
              (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)))
        _ = 66 * (X : ℝ) / L ^ B := by ring
    -- Case 1: short interval β - α ≤ 8 * δ
    by_cases hshort : β - α ≤ 8 * δ
    · have h1 := hstrip_short α β hα hαβ hβ hshort
      have hsum_nn : 0 ≤ ∑ y ∈ (qPrimaryBall X).filter (fun y => α ≤ theta y ∧ theta y < β ∧ d ∣ y - b), qLambda y :=
        Finset.sum_nonneg fun y _ => qLambda_nonneg y
      have hmain_nn : 0 ≤ (β - α) * (X : ℝ) / (qTotient d : ℝ) := by
        have : 0 ≤ β - α := by linarith only [hαβ]
        positivity
      have hmain_le : (β - α) * (X : ℝ) / (qTotient d : ℝ) ≤ 8 * (X : ℝ) / L ^ B := by
        calc (β - α) * (X : ℝ) / (qTotient d : ℝ)
            ≤ (8 * δ) * (X : ℝ) / 1 := div_le_div₀ (by positivity) (by nlinarith only [hshort, hXpos]) zero_lt_one htot_ge1
          _ = 8 * (δ * (X : ℝ)) := by ring
          _ ≤ 8 * ((X : ℝ) / L ^ B) := mul_le_mul_of_nonneg_left hδX (by norm_num)
          _ = 8 * (X : ℝ) / L ^ B := by ring
      have habs : |(∑ y ∈ (qPrimaryBall X).filter (fun y => α ≤ theta y ∧ theta y < β ∧ d ∣ y - b), qLambda y) -
          (β - α) * (X : ℝ) / (qTotient d : ℝ)| ≤ 66 * (X : ℝ) / L ^ B := by
        have hXL_nn : (0 : ℝ) ≤ (X : ℝ) / L ^ B := by positivity
        rw [abs_le]; constructor <;> linarith only [hsum_nn, h1, hmain_nn, hmain_le, hXL_nn,
          show 8 * (X : ℝ) / L ^ B = 8 * ((X : ℝ) / L ^ B) by ring,
          show 66 * (X : ℝ) / L ^ B = 66 * ((X : ℝ) / L ^ B) by ring]
      refine habs.trans ?_
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hXpos.le) (by positivity)
      exact (show (66 : ℝ) ≤ Cbig by dsimp only [Cbig]; linarith only [hCb]).trans (le_max_right _ _)
    -- Case 2: β - α > 8 * δ. Trim to [α', β'] ⊆ [2δ, 1 - 2δ] with α' + 2δ < β'!
    · push Not at hshort
      set α' : ℝ := max α (2 * δ)
      set β' : ℝ := min β (1 - 2 * δ)
      have hα'_ge : 2 * δ ≤ α' := le_max_right _ _
      have hβ'_le : β' ≤ 1 - 2 * δ := min_le_right _ _
      have hα_le_α' : α ≤ α' := le_max_left _ _
      have hβ'_le_β : β' ≤ β := min_le_left _ _
      have hgap : α' + 4 * δ < β' := by
        dsimp only [α', β']
        rw [← max_add_add_right]
        have h1 : α + 4 * δ < β := by linarith only [hshort, hδ0]
        have h2 : α + 4 * δ < 1 - 2 * δ := by linarith only [hshort, hβ, hδ0]
        have h3 : 2 * δ + 4 * δ < β := by linarith only [hshort, hα, hδ0]
        have h4 : 2 * δ + 4 * δ < 1 - 2 * δ := by linarith only [hδ_le10]
        exact lt_min (max_lt h1 h3) (max_lt h2 h4)
      have hα'_diff : α' - α ≤ 2 * δ := by
        dsimp only [α']; exact sub_le_iff_le_add.mpr (max_le (by linarith only [hδ0]) (by linarith only [hα]))
      have hβ'_diff : β - β' ≤ 2 * δ := by
        dsimp only [β']; exact sub_le_iff_le_add.mpr (by
          by_cases h : β ≤ 1 - 2 * δ
          · rw [min_eq_left h]; linarith only [hδ0]
          · rw [min_eq_right (le_of_not_ge h)]; linarith only [hβ])
      -- Split sum over [α, β) into [α, α') + [α', β') + [β', β)
      let Sfull := (qPrimaryBall X).filter (fun y => α ≤ theta y ∧ theta y < β ∧ d ∣ y - b)
      let Sleft := (qPrimaryBall X).filter (fun y => α ≤ theta y ∧ theta y < α' ∧ d ∣ y - b)
      let Smid := (qPrimaryBall X).filter (fun y => α' ≤ theta y ∧ theta y < β' ∧ d ∣ y - b)
      let Sright := (qPrimaryBall X).filter (fun y => β' ≤ theta y ∧ theta y < β ∧ d ∣ y - b)
      have hS_eq : ∑ y ∈ Sfull, qLambda y =
          (∑ y ∈ Sleft, qLambda y) + (∑ y ∈ Smid, qLambda y) + (∑ y ∈ Sright, qLambda y) := by
        have hdisj1 : Disjoint Sleft Smid := Finset.disjoint_left.mpr fun y hy1 hy2 => by
          have h1 := (Finset.mem_filter.mp hy1).2.2.1
          have h2 := (Finset.mem_filter.mp hy2).2.1
          linarith only [h1, h2]
        have hdisj2 : Disjoint (Sleft ∪ Smid) Sright := Finset.disjoint_left.mpr fun y hy1 hy2 => by
          have h2 := (Finset.mem_filter.mp hy2).2.1
          rcases Finset.mem_union.mp hy1 with h | h
          · have h1 := (Finset.mem_filter.mp h).2.2.1; linarith only [h1, h2, hgap, hδ0]
          · have h1 := (Finset.mem_filter.mp h).2.2.1; linarith only [h1, h2]
        have hunion : Sfull = (Sleft ∪ Smid) ∪ Sright := by
          ext y; simp only [Sfull, Sleft, Smid, Sright, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hyB, h1, h2, hdvd⟩
            by_cases ha' : theta y < α'
            · exact Or.inl (Or.inl ⟨hyB, h1, ha', hdvd⟩)
            · by_cases hb' : theta y < β'
              · exact Or.inl (Or.inr ⟨hyB, le_of_not_gt ha', hb', hdvd⟩)
              · exact Or.inr ⟨hyB, le_of_not_gt hb', h2, hdvd⟩
          · rintro ((⟨hyB, h1, h2, hdvd⟩ | ⟨hyB, h1, h2, hdvd⟩) | ⟨hyB, h1, h2, hdvd⟩)
            · exact ⟨hyB, h1, by linarith only [h2, hgap, hδ0, hβ'_le_β], hdvd⟩
            · exact ⟨hyB, by linarith only [h1, hα_le_α'], by linarith only [h2, hβ'_le_β], hdvd⟩
            · exact ⟨hyB, by linarith only [h1, hα_le_α', hgap, hδ0], h2, hdvd⟩
        rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      have hleft_le : ∑ y ∈ Sleft, qLambda y ≤ 66 * (X : ℝ) / L ^ B :=
        hstrip_short α α' hα hα_le_α' (by linarith only [hgap, hδ0, hβ'_le]) (by linarith only [hα'_diff, hδ0])
      have hright_le : ∑ y ∈ Sright, qLambda y ≤ 66 * (X : ℝ) / L ^ B :=
        hstrip_short β' β (by linarith only [hα'_ge, hgap, hδ0]) hβ'_le_β hβ (by linarith only [hβ'_diff, hδ0])
      have hleft_nn : 0 ≤ ∑ y ∈ Sleft, qLambda y := Finset.sum_nonneg fun _ _ => qLambda_nonneg _
      have hright_nn : 0 ≤ ∑ y ∈ Sright, qLambda y := Finset.sum_nonneg fun _ _ => qLambda_nonneg _
      -- Upper bump on [α' - δ, β' + δ]: qBump (α' - δ) β' δ ≥ 1_[α', β']
      have hup_sw := (abs_le.mp (hbump X hX d hd hd_le b hcop (α' - δ) β' δ hδ0 hδ1 le_rfl
        (by linarith only [hα'_ge, hδ0]) (by linarith only [hgap, hδ0]) (by linarith only [hβ'_le, hδ0]))).2
      have hmid_le_up : ∑ y ∈ Smid, qLambda y ≤
          ∑ y ∈ (qPrimaryBall X).filter (fun y => d ∣ y - b), qLambda y * qBump (α' - δ) β' δ (theta y) := by
        have h1 : ∑ y ∈ Smid, qLambda y = ∑ y ∈ Smid, qLambda y * qBump (α' - δ) β' δ (theta y) := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hy' := (Finset.mem_filter.mp hy).2
          rw [qBump_eq_one_of_mem hδ0 (by linarith only [hy'.1]) hy'.2.1.le, mul_one]
        rw [h1]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => mul_nonneg (qLambda_nonneg y) (qBump_nonneg _ _ _ _)
        intro y hy; simp only [Smid, Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.2.2⟩
      have hint_up : ∫ t in (0 : ℝ)..1, qBump (α' - δ) β' δ t ≤ (β' - α') + 2 * δ := by
        have hc : Continuous (qBump (α' - δ) β' δ) :=
          continuous_iff_continuousAt.mpr fun t => (hasDerivAt_qBump hδ0 t).continuousAt
        have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hc.intervalIntegrable 0 (α' - δ)) (hc.intervalIntegrable (α' - δ) 1)).symm
        have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hc.intervalIntegrable (α' - δ) (β' + δ)) (hc.intervalIntegrable (β' + δ) 1)).symm
        have hz1 : ∫ t in (0 : ℝ)..(α' - δ), qBump (α' - δ) β' δ t = 0 := by
          rw [intervalIntegral.integral_congr fun t ht => qBump_eq_zero_of_le hδ0
            (by rw [Set.uIcc_of_le (by linarith only [hα'_ge, hδ0])] at ht; exact ht.2)]
          simp
        have hz2 : ∫ t in (β' + δ)..(1 : ℝ), qBump (α' - δ) β' δ t = 0 := by
          rw [intervalIntegral.integral_congr fun t ht => qBump_eq_zero_of_ge hδ0
            (by rw [Set.uIcc_of_le (by linarith only [hβ'_le, hδ0])] at ht; exact ht.1)]
          simp
        have hmid_int : ∫ t in (α' - δ)..(β' + δ), qBump (α' - δ) β' δ t ≤ (β' + δ) - (α' - δ) := by
          have h := intervalIntegral.integral_mono_on (μ := volume) (a := α' - δ) (b := β' + δ)
            (by linarith only [hgap, hδ0])
            (hc.intervalIntegrable (α' - δ) (β' + δ))
            ((continuous_const (y := (1 : ℝ))).intervalIntegrable (α' - δ) (β' + δ))
            fun t _ => qBump_le_one (α' - δ) β' δ t
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
          exact h
        linarith only [hsplit1, hsplit2, hz1, hz2, hmid_int]
      -- Lower bump on [α', β']: qBump α' (β' - δ) δ ≤ 1_[α', β']
      have hlo_sw := (abs_le.mp (hbump X hX d hd hd_le b hcop α' (β' - δ) δ hδ0 hδ1 le_rfl
        (by linarith only [hα'_ge, hδ0]) (by linarith only [hgap, hδ0]) (by linarith only [hβ'_le, hδ0]))).1
      have hlo_le_mid : ∑ y ∈ (qPrimaryBall X).filter (fun y => d ∣ y - b), qLambda y * qBump α' (β' - δ) δ (theta y) ≤
          ∑ y ∈ Smid, qLambda y := by
        have hsupp : ∀ y ∈ (qPrimaryBall X).filter (fun y => d ∣ y - b), y ∉ Smid →
            qLambda y * qBump α' (β' - δ) δ (theta y) = 0 := by
          intro y hy hnot
          rcases Finset.mem_filter.mp hy with ⟨hyB, hdvd⟩
          have hcase : theta y < α' ∨ β' ≤ theta y := by
            by_contra h; push Not at h
            exact hnot (Finset.mem_filter.mpr ⟨hyB, h.1, h.2, hdvd⟩)
          rcases hcase with h1 | h2
          · rw [qBump_eq_zero_of_le hδ0 h1.le, mul_zero]
          · rw [qBump_eq_zero_of_ge hδ0 (by linarith only [h2]), mul_zero]
        have hsub : Smid ⊆ (qPrimaryBall X).filter (fun y => d ∣ y - b) := by
          intro y hy; simp only [Smid, Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.2.2⟩
        rw [← Finset.sum_subset hsub hsupp]
        exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (qLambda_nonneg y) (qBump_le_one _ _ _ _)
      have hint_lo : (β' - α') - 2 * δ ≤ ∫ t in (0 : ℝ)..1, qBump α' (β' - δ) δ t := by
        have hc : Continuous (qBump α' (β' - δ) δ) :=
          continuous_iff_continuousAt.mpr fun t => (hasDerivAt_qBump hδ0 t).continuousAt
        have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hc.intervalIntegrable 0 (α' + δ)) (hc.intervalIntegrable (α' + δ) 1)).symm
        have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hc.intervalIntegrable (α' + δ) (β' - δ)) (hc.intervalIntegrable (β' - δ) 1)).symm
        have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..(α' + δ), qBump α' (β' - δ) δ t :=
          intervalIntegral.integral_nonneg (by linarith only [hα'_ge, hδ0]) fun t _ => qBump_nonneg _ _ _ _
        have hnn2 : 0 ≤ ∫ t in (β' - δ)..(1 : ℝ), qBump α' (β' - δ) δ t :=
          intervalIntegral.integral_nonneg (by linarith only [hβ'_le, hδ0]) fun t _ => qBump_nonneg _ _ _ _
        have hmid_int : (β' - δ) - (α' + δ) = ∫ t in (α' + δ)..(β' - δ), qBump α' (β' - δ) δ t := by
          rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => by
            rw [Set.uIcc_of_le (by linarith only [hgap, hδ0])] at ht
            exact qBump_eq_one_of_mem hδ0 ht.1 ht.2,
            intervalIntegral.integral_const, smul_eq_mul, mul_one]
        linarith only [hsplit1, hsplit2, hnn1, hnn2, hmid_int]
      have htot_pos : (0 : ℝ) < (qTotient d : ℝ) := by exact_mod_cast qTotient_pos hd
      have hδX_tot : δ * (X : ℝ) / (qTotient d : ℝ) ≤ (X : ℝ) / L ^ B := by
        calc δ * (X : ℝ) / (qTotient d : ℝ) ≤ δ * (X : ℝ) / 1 :=
              div_le_div_of_nonneg_left (by positivity) zero_lt_one htot_ge1
          _ = δ * (X : ℝ) := div_one _
          _ ≤ (X : ℝ) / L ^ B := hδX
      have hmain_diff : |((β' - α') - (β - α))| * (X : ℝ) / (qTotient d : ℝ) ≤ 4 * (X : ℝ) / L ^ B := by
        have h1 : |((β' - α') - (β - α))| ≤ 4 * δ := by
          rw [abs_le]; constructor <;> linarith only [hα'_diff, hβ'_diff, hα_le_α', hβ'_le_β]
        calc |((β' - α') - (β - α))| * (X : ℝ) / (qTotient d : ℝ)
            ≤ 4 * (δ * (X : ℝ) / (qTotient d : ℝ)) := by
              rw [show 4 * (δ * (X : ℝ) / (qTotient d : ℝ)) = (4 * δ) * (X : ℝ) / (qTotient d : ℝ) by ring]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hXpos.le) htot_pos.le
          _ ≤ 4 * ((X : ℝ) / L ^ B) := mul_le_mul_of_nonneg_left hδX_tot (by norm_num)
          _ = 4 * (X : ℝ) / L ^ B := by ring
      have hupper : ∑ y ∈ Sfull, qLambda y - (β - α) * (X : ℝ) / (qTotient d : ℝ) ≤ Cbig * (X : ℝ) / L ^ B := by
        have h1 : (∫ t in (0 : ℝ)..1, qBump (α' - δ) β' δ t) * (X : ℝ) / (qTotient d : ℝ) ≤
            (β - α) * (X : ℝ) / (qTotient d : ℝ) + 2 * (X : ℝ) / L ^ B := by
          have hba : (β' - α') + 2 * δ ≤ (β - α) + 2 * δ := by linarith only [hα_le_α', hβ'_le_β]
          calc (∫ t in (0 : ℝ)..1, qBump (α' - δ) β' δ t) * (X : ℝ) / (qTotient d : ℝ)
              ≤ ((β - α) + 2 * δ) * (X : ℝ) / (qTotient d : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hint_up.trans hba) hXpos.le) htot_pos.le
            _ = (β - α) * (X : ℝ) / (qTotient d : ℝ) + 2 * (δ * (X : ℝ) / (qTotient d : ℝ)) := by ring
            _ ≤ (β - α) * (X : ℝ) / (qTotient d : ℝ) + 2 * ((X : ℝ) / L ^ B) :=
                (add_le_add le_rfl (mul_le_mul_of_nonneg_left hδX_tot (by norm_num)))
            _ = (β - α) * (X : ℝ) / (qTotient d : ℝ) + 2 * (X : ℝ) / L ^ B := by ring
        dsimp only [Cbig]
        have hnn : 0 ≤ (X : ℝ) / L ^ B := by positivity
        linarith only [hS_eq, hleft_le, hright_le, hmid_le_up, hup_sw, h1, hnn,
          show (Cb + 200) * (X : ℝ) / L ^ B = Cb * (X : ℝ) / L ^ B + 200 * ((X : ℝ) / L ^ B) by ring,
          show 66 * (X : ℝ) / L ^ B = 66 * ((X : ℝ) / L ^ B) by ring,
          show 2 * (X : ℝ) / L ^ B = 2 * ((X : ℝ) / L ^ B) by ring]
      have hlower : -(Cbig * (X : ℝ) / L ^ B) ≤ ∑ y ∈ Sfull, qLambda y - (β - α) * (X : ℝ) / (qTotient d : ℝ) := by
        have h1 : (β - α) * (X : ℝ) / (qTotient d : ℝ) - 6 * (X : ℝ) / L ^ B ≤
            (∫ t in (0 : ℝ)..1, qBump α' (β' - δ) δ t) * (X : ℝ) / (qTotient d : ℝ) := by
          have hba : (β - α) - 6 * δ ≤ (β' - α') - 2 * δ := by linarith only [hα'_diff, hβ'_diff]
          calc (β - α) * (X : ℝ) / (qTotient d : ℝ) - 6 * (X : ℝ) / L ^ B
              ≤ (β - α) * (X : ℝ) / (qTotient d : ℝ) - 6 * (δ * (X : ℝ) / (qTotient d : ℝ)) := by
                linarith only [mul_le_mul_of_nonneg_left hδX_tot (by norm_num : (0 : ℝ) ≤ 6),
                  show 6 * (X : ℝ) / L ^ B = 6 * ((X : ℝ) / L ^ B) by ring]
            _ = ((β - α) - 6 * δ) * (X : ℝ) / (qTotient d : ℝ) := by ring
            _ ≤ (∫ t in (0 : ℝ)..1, qBump α' (β' - δ) δ t) * (X : ℝ) / (qTotient d : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hba.trans hint_lo) hXpos.le) htot_pos.le
        dsimp only [Cbig]
        have hnn : 0 ≤ (X : ℝ) / L ^ B := by positivity
        linarith only [hS_eq, hleft_nn, hright_nn, hlo_le_mid, hlo_sw, h1, hnn,
          show (Cb + 200) * (X : ℝ) / L ^ B = Cb * (X : ℝ) / L ^ B + 200 * ((X : ℝ) / L ^ B) by ring,
          show 6 * (X : ℝ) / L ^ B = 6 * ((X : ℝ) / L ^ B) by ring]
      have habs : |(∑ y ∈ Sfull, qLambda y) - (β - α) * (X : ℝ) / (qTotient d : ℝ)| ≤ Cbig * (X : ℝ) / L ^ B :=
        abs_le.mpr ⟨hlower, hupper⟩
      exact habs.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le) (by positivity))

/-! ### Section 4: General Hyperbolic Sector Siegel-Walfisz (`-1 ≤ α ≤ β ≤ 2`) -/

/-- Shifting a unit-interval slice of `qSector` by `epsZpow k` into `qPrimaryBall`. -/
private lemma sum_qSector_unit_slice_eq {X : ℕ} {d b : QGold} {α β : ℝ} {k : ℤ}
    (hα : -(k : ℝ) ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1 - (k : ℝ))
    (hk : -1 ≤ k ∧ k ≤ 1) :
    ∑ x ∈ (qSector (X : ℝ) α β).filter (fun x => d ∣ x - b), qLambda x =
      ∑ y ∈ (qPrimaryBall X).filter (fun y =>
          α + (k : ℝ) ≤ theta y ∧ theta y < β + (k : ℝ) ∧ d ∣ y - epsZpow k * b), qLambda y := by
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hα_ge : -2 ≤ α := by
    have : (k : ℝ) ≤ 1 := by exact_mod_cast hk.2
    linarith only [hα, this]
  have hβ_le : β ≤ 2 := by
    have : (-1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    linarith only [hβ, this]
  refine Finset.sum_nbij (fun x => epsZpow k * x) ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxS, hdvd⟩
    rcases (mem_qSector hXnn hα_ge hβ_le).mp hxS with ⟨htp, hqn, hta, htb⟩
    have htp' : IsTP (epsZpow k * x) := (isTP_epsZpow k).mul htp
    have hth : theta (epsZpow k * x) = theta x + (k : ℝ) := by rw [theta_epsZpow_mul k htp]; ring
    have hprim : IsPrimary (epsZpow k * x) := isPrimary_iff_theta.mpr
      ⟨htp', by linarith only [hth, hta, hα], by linarith only [hth, htb, hβ]⟩
    have hqn' : qnorm (epsZpow k * x) ≤ X := by
      rw [qnorm_mul, (qnorm_eq_one_iff _).mpr (isUnit_epsZpow k), one_mul]; exact_mod_cast hqn
    have hdvd' : d ∣ epsZpow k * x - epsZpow k * b := by
      rw [← mul_sub]; exact dvd_mul_of_dvd_right hdvd _
    exact Finset.mem_filter.mpr ⟨mem_qPrimaryBall.mpr ⟨hprim, hqn'⟩,
      by linarith only [hth, hta], by linarith only [hth, htb], hdvd'⟩
  · intro x1 _ x2 _ heq
    exact mul_left_cancel₀ (isTP_epsZpow k).ne_zero heq
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyB, hta, htb, hdvd⟩
    rcases mem_qPrimaryBall.mp hyB with ⟨hyp, hqn⟩
    refine ⟨epsZpow (-k) * y, ?_, by dsimp only; rw [← mul_assoc, ← epsZpow_add, add_neg_cancel, epsZpow_zero, one_mul]⟩
    have htp : IsTP (epsZpow (-k) * y) := (isTP_epsZpow (-k)).mul hyp.isTP
    have hth : theta (epsZpow (-k) * y) = theta y - (k : ℝ) := by
      rw [theta_epsZpow_mul (-k) hyp.isTP]; push_cast; ring
    have hqn' : (qnorm (epsZpow (-k) * y) : ℝ) ≤ (X : ℝ) := by
      rw [qnorm_mul, (qnorm_eq_one_iff _).mpr (isUnit_epsZpow (-k)), one_mul]; exact_mod_cast hqn
    have hdvd' : d ∣ epsZpow (-k) * y - b := by
      have h1 : epsZpow (-k) * (y - epsZpow k * b) = epsZpow (-k) * y - b := by
        rw [mul_sub, ← mul_assoc, ← epsZpow_add, neg_add_cancel, epsZpow_zero, one_mul]
      rw [← h1]; exact dvd_mul_of_dvd_right hdvd _
    exact Finset.mem_filter.mpr ⟨(mem_qSector hXnn hα_ge hβ_le).mpr
      ⟨htp, hqn', by linarith only [hth, hta], by linarith only [hth, htb]⟩, hdvd'⟩
  · intro x _
    symm
    exact qLambda_of_associated (by rw [mul_comm]; exact associated_mul_unit_left x _ (isUnit_epsZpow k))

/-- **General Hyperbolic Sector Siegel-Walfisz Theorem** for ALL `-1 ≤ α ≤ β ≤ 2`. -/
theorem qgold_sector_sw (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : QGold), d ≠ 0 → (qnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
      ∀ (b : QGold), IsCoprime b d →
      ∀ (α β : ℝ), -1 ≤ α → α ≤ β → β ≤ 2 →
        |(∑ x ∈ (qSector (X : ℝ) α β).filter (fun x => d ∣ x - b), qLambda x) -
          (β - α) * (X : ℝ) / (qTotient d : ℝ)| ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨C1, hC1, hsw1⟩ := qgold_primary_sector_sw A B hA hB
  refine ⟨3 * C1, by positivity, fun X hX d hd hd_le b hcop α β hα hαβ hβ => ?_⟩
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  -- Split [α, β) into three pieces inside [-1, 0], [0, 1], [1, 2]
  set α1 : ℝ := min α 0
  set β1 : ℝ := min β 0
  set α2 : ℝ := max (min α 1) 0
  set β2 : ℝ := max (min β 1) 0
  set α3 : ℝ := max α 1
  set β3 : ℝ := max β 1
  have hlen : (β1 - α1) + (β2 - α2) + (β3 - α3) = β - α := by
    dsimp only [α1, β1, α2, β2, α3, β3]
    rw [min_def, min_def, max_def, max_def, min_def, min_def, max_def, max_def]
    split_ifs <;> linarith
  have hα2 : -2 ≤ α := by linarith only [hα]
  have hα1_ge : -2 ≤ α1 := by dsimp [α1]; exact le_min hα2 (by norm_num)
  have hβ1_le : β1 ≤ 2 := by dsimp [β1]; linarith only [min_le_right β 0]
  have hα2_ge : -2 ≤ α2 := by dsimp [α2]; linarith only [le_max_right (min α 1) 0]
  have hβ2_le : β2 ≤ 2 := by dsimp [β2]; exact max_le ((min_le_right β 1).trans (by norm_num)) (by norm_num)
  have hα3_ge : -2 ≤ α3 := by dsimp [α3]; linarith only [le_max_right α 1]
  have hβ3_le : β3 ≤ 2 := by dsimp [β3]; exact max_le hβ (by norm_num)
  have hS_split : ∑ x ∈ (qSector (X : ℝ) α β).filter (fun x => d ∣ x - b), qLambda x =
      (∑ x ∈ (qSector (X : ℝ) α1 β1).filter (fun x => d ∣ x - b), qLambda x) +
      (∑ x ∈ (qSector (X : ℝ) α2 β2).filter (fun x => d ∣ x - b), qLambda x) +
      (∑ x ∈ (qSector (X : ℝ) α3 β3).filter (fun x => d ∣ x - b), qLambda x) := by
    let F := (qSector (X : ℝ) α β).filter (fun x => d ∣ x - b)
    let F1 := (qSector (X : ℝ) α1 β1).filter (fun x => d ∣ x - b)
    let F2 := (qSector (X : ℝ) α2 β2).filter (fun x => d ∣ x - b)
    let F3 := (qSector (X : ℝ) α3 β3).filter (fun x => d ∣ x - b)
    have hdisj12 : Disjoint F1 F2 := Finset.disjoint_left.mpr fun x hx1 hx2 => by
      have h1 := ((mem_qSector hXnn hα1_ge hβ1_le).mp (Finset.mem_filter.mp hx1).1).2.2.2
      have h2 := ((mem_qSector hXnn hα2_ge hβ2_le).mp (Finset.mem_filter.mp hx2).1).2.2.1
      have h1' : theta x < 0 := lt_of_lt_of_le h1 (min_le_right _ _)
      have h2' : 0 ≤ theta x := le_trans (le_max_right _ _) h2
      linarith only [h1', h2']
    have hdisj123 : Disjoint (F1 ∪ F2) F3 := Finset.disjoint_left.mpr fun x hx12 hx3 => by
      have h3 := ((mem_qSector hXnn hα3_ge hβ3_le).mp (Finset.mem_filter.mp hx3).1).2.2.1
      have h3' : 1 ≤ theta x := le_trans (le_max_right _ _) h3
      rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · have h1 := ((mem_qSector hXnn hα1_ge hβ1_le).mp (Finset.mem_filter.mp hx1).1).2.2.2
        linarith only [h1, min_le_right β 0, h3']
      · have h2 := ((mem_qSector hXnn hα2_ge hβ2_le).mp (Finset.mem_filter.mp hx2).1).2.2.2
        have h2' : theta x < 1 := lt_of_lt_of_le h2 (max_le (min_le_right _ _) (by norm_num))
        linarith only [h2', h3']
    have hunion : F = (F1 ∪ F2) ∪ F3 := by
      ext x
      simp only [F, F1, F2, F3, Finset.mem_union, Finset.mem_filter,
        mem_qSector hXnn hα2 hβ,
        mem_qSector hXnn hα1_ge hβ1_le,
        mem_qSector hXnn hα2_ge hβ2_le,
        mem_qSector hXnn hα3_ge hβ3_le]
      dsimp only [α1, β1, α2, β2, α3, β3]
      constructor
      · rintro ⟨⟨htp, hqn, hta, htb⟩, hdvd⟩
        by_cases ht0 : theta x < 0
        · exact Or.inl (Or.inl ⟨⟨htp, hqn, (min_le_left _ _).trans hta, lt_min htb ht0⟩, hdvd⟩)
        · by_cases ht1 : theta x < 1
          · exact Or.inl (Or.inr ⟨⟨htp, hqn, max_le ((min_le_left _ _).trans hta) (le_of_not_gt ht0),
              lt_max_of_lt_left (lt_min htb ht1)⟩, hdvd⟩)
          · exact Or.inr ⟨⟨htp, hqn, max_le hta (le_of_not_gt ht1), lt_max_of_lt_left htb⟩, hdvd⟩
      · rintro ((⟨⟨htp, hqn, hta, htb⟩, hdvd⟩ | ⟨⟨htp, hqn, hta, htb⟩, hdvd⟩) | ⟨⟨htp, hqn, hta, htb⟩, hdvd⟩)
        · have ht0 : theta x < 0 := lt_of_lt_of_le htb (min_le_right _ _)
          have hta' : α ≤ theta x := by
            by_cases h : α ≤ 0
            · rwa [min_eq_left h] at hta
            · rw [min_eq_right (le_of_not_ge h)] at hta; linarith only [hta, ht0]
          exact ⟨⟨htp, hqn, hta', lt_of_lt_of_le htb (min_le_left _ _)⟩, hdvd⟩
        · have ht0 : 0 ≤ theta x := le_trans (le_max_right _ _) hta
          have ht1 : theta x < 1 := lt_of_lt_of_le htb (max_le (min_le_right _ _) (by norm_num))
          have hta' : α ≤ theta x := by
            by_cases h : α ≤ 1
            · rw [min_eq_left h] at hta; exact (le_max_left _ _).trans hta
            · rw [min_eq_right (le_of_not_ge h)] at hta
              have : 1 ≤ theta x := (le_max_left _ _).trans hta; linarith only [this, ht1]
          have htb' : theta x < β := by
            by_cases h : β ≤ 0
            · have : max (min β 1) 0 = 0 := max_eq_right ((min_le_left _ _).trans h)
              rw [this] at htb; linarith only [ht0, htb]
            · rw [max_eq_left (le_min (le_of_not_gt (fun h' => h h'.le)) zero_le_one)] at htb
              exact lt_of_lt_of_le htb (min_le_left _ _)
          exact ⟨⟨htp, hqn, hta', htb'⟩, hdvd⟩
        · have ht1 : 1 ≤ theta x := le_trans (le_max_right _ _) hta
          have htb' : theta x < β := by
            by_cases h : 1 ≤ β
            · rwa [max_eq_left h] at htb
            · rw [max_eq_right (le_of_not_ge h)] at htb; linarith only [ht1, htb]
          exact ⟨⟨htp, hqn, (le_max_left _ _).trans hta, htb'⟩, hdvd⟩
    change ∑ x ∈ F, qLambda x = (∑ x ∈ F1, qLambda x) + (∑ x ∈ F2, qLambda x) + (∑ x ∈ F3, qLambda x)
    rw [hunion, Finset.sum_union hdisj123, Finset.sum_union hdisj12]
  have hcop_eps : ∀ k : ℤ, IsCoprime (epsZpow k) d := fun k =>
    ⟨epsZpow (-k), 0, by rw [← epsZpow_add, neg_add_cancel, epsZpow_zero, zero_mul, add_zero]⟩
  have hb1 : |(∑ x ∈ (qSector (X : ℝ) α1 β1).filter (fun x => d ∣ x - b), qLambda x) -
      (β1 - α1) * (X : ℝ) / (qTotient d : ℝ)| ≤ C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
    have h1 : α1 ≤ β1 := min_le_min_right 0 hαβ
    rw [sum_qSector_unit_slice_eq (k := 1) (by dsimp [α1]; push_cast; exact le_min hα (by norm_num))
      h1 (by dsimp [β1]; push_cast; linarith only [min_le_right β 0]) ⟨by omega, by omega⟩]
    have hcop1 : IsCoprime (epsZpow 1 * b) d := (hcop_eps 1).mul_left hcop
    simpa only [show (β1 + (1 : ℤ) : ℝ) - (α1 + (1 : ℤ) : ℝ) = β1 - α1 by push_cast; ring] using
      hsw1 X hX d hd hd_le (epsZpow 1 * b) hcop1 (α1 + (1 : ℤ)) (β1 + (1 : ℤ))
        (by dsimp [α1]; push_cast; linarith only [le_min hα (by norm_num : (-1 : ℝ) ≤ 0)])
        (by push_cast; linarith only [h1])
        (by dsimp [β1]; push_cast; linarith only [min_le_right β 0])
  have hb2 : |(∑ x ∈ (qSector (X : ℝ) α2 β2).filter (fun x => d ∣ x - b), qLambda x) -
      (β2 - α2) * (X : ℝ) / (qTotient d : ℝ)| ≤ C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
    have h2 : α2 ≤ β2 := max_le_max_right 0 (min_le_min_right 1 hαβ)
    rw [sum_qSector_unit_slice_eq (k := 0) (by dsimp [α2]; push_cast; exact le_max_right _ _)
      h2 (by dsimp [β2]; simp only [Int.cast_zero, sub_zero]; exact max_le (min_le_right _ _) (by norm_num)) ⟨by omega, by omega⟩]
    simpa only [Int.cast_zero, add_zero, epsZpow_zero, one_mul] using
      hsw1 X hX d hd hd_le b hcop α2 β2 (by dsimp [α2]; exact le_max_right _ _) h2
        (by dsimp [β2]; exact max_le (min_le_right _ _) (by norm_num))
  have hb3 : |(∑ x ∈ (qSector (X : ℝ) α3 β3).filter (fun x => d ∣ x - b), qLambda x) -
      (β3 - α3) * (X : ℝ) / (qTotient d : ℝ)| ≤ C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
    have h3 : α3 ≤ β3 := max_le_max_right 1 hαβ
    rw [sum_qSector_unit_slice_eq (k := -1) (by dsimp [α3]; push_cast; linarith only [le_max_right α 1])
      h3 (by dsimp [β3]; push_cast; linarith only [max_le hβ (by norm_num : (1 : ℝ) ≤ 2)]) ⟨by omega, by omega⟩]
    have hcop3 : IsCoprime (epsZpow (-1) * b) d := (hcop_eps (-1)).mul_left hcop
    simpa only [show (β3 + ((-1 : ℤ) : ℝ)) - (α3 + ((-1 : ℤ) : ℝ)) = β3 - α3 by push_cast; ring] using
      hsw1 X hX d hd hd_le (epsZpow (-1) * b) hcop3 (α3 + ((-1 : ℤ) : ℝ)) (β3 + ((-1 : ℤ) : ℝ))
        (by dsimp [α3]; push_cast; linarith only [le_max_right α 1])
        (by push_cast; linarith only [h3])
        (by dsimp [β3]; push_cast; linarith only [max_le hβ (by norm_num : (1 : ℝ) ≤ 2)])
  have hrew : (∑ x ∈ (qSector (X : ℝ) α β).filter (fun x => d ∣ x - b), qLambda x) -
      (β - α) * (X : ℝ) / (qTotient d : ℝ) =
      ((∑ x ∈ (qSector (X : ℝ) α1 β1).filter (fun x => d ∣ x - b), qLambda x) - (β1 - α1) * (X : ℝ) / (qTotient d : ℝ)) +
      ((∑ x ∈ (qSector (X : ℝ) α2 β2).filter (fun x => d ∣ x - b), qLambda x) - (β2 - α2) * (X : ℝ) / (qTotient d : ℝ)) +
      ((∑ x ∈ (qSector (X : ℝ) α3 β3).filter (fun x => d ∣ x - b), qLambda x) - (β3 - α3) * (X : ℝ) / (qTotient d : ℝ)) := by
    rw [hS_split, ← hlen]; ring
  rw [hrew]
  have htri1 := abs_add_le
    (((∑ x ∈ (qSector (X : ℝ) α1 β1).filter (fun x => d ∣ x - b), qLambda x) - (β1 - α1) * (X : ℝ) / (qTotient d : ℝ)) +
     ((∑ x ∈ (qSector (X : ℝ) α2 β2).filter (fun x => d ∣ x - b), qLambda x) - (β2 - α2) * (X : ℝ) / (qTotient d : ℝ)))
    ((∑ x ∈ (qSector (X : ℝ) α3 β3).filter (fun x => d ∣ x - b), qLambda x) - (β3 - α3) * (X : ℝ) / (qTotient d : ℝ))
  have htri2 := abs_add_le
    ((∑ x ∈ (qSector (X : ℝ) α1 β1).filter (fun x => d ∣ x - b), qLambda x) - (β1 - α1) * (X : ℝ) / (qTotient d : ℝ))
    ((∑ x ∈ (qSector (X : ℝ) α2 β2).filter (fun x => d ∣ x - b), qLambda x) - (β2 - α2) * (X : ℝ) / (qTotient d : ℝ))
  linarith only [htri1, htri2, hb1, hb2, hb3,
    show 3 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B =
      C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B + C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B +
      C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B by ring]

end

end QGold2Mitsui
