import Mathlib
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianLinearSieve
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.QuadArith
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.MertensQuad

/-!
# Richert Weighted Sieve and Lower Bound for Quadratic Almost-Primes `P₂`

Using the Rosser–Iwaniec linear-sieve functions `GaussianChen.sieveF` and
`GaussianChen.sievef` together with the box-dissected well-factorable sieve at
level `D₁ = X^{1.081}` (`u = 9/2`, `v = 109/100`), we prove:
1. Closed-form bounds `sievef(u) ≥ sieveConst * log(u - 1) / u` for `u ≥ 2` and
   `sieveF(s) ≤ sieveConst * (1 + (s - 3)^2 / 4) / s` on `[3, 4]`,
2. Strictly positive closed-form Richert margin `+0.000907 * sieveConst > (1 / 2000) * sieveConst`,
3. Dyadic large-square bound `#{k ≤ X : ∃ p ≥ z, p^2 ∣ g(k)} = o(X / log X)`,
4. Richert logarithmic-weight inequality and final `quad_almost_primes_lower_bound`.
-/

noncomputable section

open Finset Real
open scoped BigOperators Classical

namespace Iwaniec1978

/-- For all `s ≥ 3`, `GaussianChen.sieveF s ≥ GaussianChen.sieveConst / s`. -/
lemma sieveF_ge_const_div {s : ℝ} (hs : 3 ≤ s) :
    GaussianChen.sieveConst / s ≤ GaussianChen.sieveF s := by
  have hs_pos : 0 < s := by linarith
  have h3 : 3 * GaussianChen.sieveF 3 = GaussianChen.sieveConst := by
    rw [GaussianChen.sieveF_Icc_one_three (by norm_num) le_rfl]
    field_simp
  have hint := GaussianChen.mul_sieveF_sub_eq_integral (a := 3) (b := s) (by norm_num) hs
  have hnn : 0 ≤ ∫ t in (3 : ℝ)..s, GaussianChen.sievef (t - 1) := by
    refine intervalIntegral.integral_nonneg hs fun t ht => ?_
    have ht2 : 2 ≤ t - 1 := by linarith [ht.1]
    have hf2 : GaussianChen.sievef 2 = 0 := by
      rw [GaussianChen.sievef_Icc_one_two (by norm_num) le_rfl]
    have hmono := GaussianChen.sieveF_antitone_and_sievef_monotone.2
    have hge := hmono (by norm_num : (1 : ℝ) ≤ 2) (by linarith : (1 : ℝ) ≤ t - 1) ht2
    linarith
  rw [div_le_iff₀ hs_pos]
  linarith

/-- For all `u ≥ 2`, `GaussianChen.sievef u ≥ GaussianChen.sieveConst * log (u - 1) / u`. -/
lemma sievef_ge_const_mul_log_sub_one_div {u : ℝ} (hu : 2 ≤ u) :
    GaussianChen.sieveConst * Real.log (u - 1) / u ≤ GaussianChen.sievef u := by
  by_cases hu4 : u ≤ 4
  · rw [GaussianChen.sievef_Icc_two_four hu hu4]
  · push Not at hu4
    have hu_pos : 0 < u := by linarith
    have hint := GaussianChen.mul_sievef_sub_eq_integral (a := 4) (b := u) (by norm_num) hu4.le
    have hf4 : 4 * GaussianChen.sievef 4 = GaussianChen.sieveConst * Real.log 3 := by
      rw [GaussianChen.sievef_Icc_two_four (by norm_num) le_rfl]
      norm_num; field_simp
    have hcontF : ContinuousOn (fun t : ℝ => GaussianChen.sieveF (t - 1)) (Set.uIcc 4 u) := by
      rw [Set.uIcc_of_le hu4.le]
      exact GaussianChen.sieveF_continuousOn.comp (continuousOn_id.sub continuousOn_const) fun t ht => by
        show 1 ≤ t - 1; linarith [ht.1]
    have hcontC : ContinuousOn (fun t : ℝ => GaussianChen.sieveConst / (t - 1)) (Set.uIcc 4 u) := by
      rw [Set.uIcc_of_le hu4.le]
      exact continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun t ht => by
        show t - 1 ≠ 0; linarith [ht.1]
    have hInt_ge : ∫ t in (4 : ℝ)..u, GaussianChen.sieveConst / (t - 1) ≤
        ∫ t in (4 : ℝ)..u, GaussianChen.sieveF (t - 1) := by
      refine intervalIntegral.integral_mono_on hu4.le hcontC.intervalIntegrable hcontF.intervalIntegrable ?_
      intro t ht
      exact sieveF_ge_const_div (by linarith [ht.1])
    have hInt_eval : ∫ t in (4 : ℝ)..u, GaussianChen.sieveConst / (t - 1) =
        GaussianChen.sieveConst * (Real.log (u - 1) - Real.log 3) := by
      have hderiv : ∀ t ∈ Set.uIcc (4 : ℝ) u,
          HasDerivAt (fun x : ℝ => GaussianChen.sieveConst * Real.log (x - 1))
            (GaussianChen.sieveConst / (t - 1)) t := by
        intro t ht
        rw [Set.uIcc_of_le hu4.le] at ht
        have ht1 : t - 1 ≠ 0 := by linarith [ht.1]
        have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 t := (hasDerivAt_id t).sub_const (1 : ℝ)
        have h2 := (h1.log ht1).const_mul GaussianChen.sieveConst
        convert h2 using 1; field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcontC.intervalIntegrable]
      norm_num; ring
    rw [div_le_iff₀ hu_pos]
    linarith

/-- For `s ∈ [3, 4]`, `GaussianChen.sieveF s ≤ GaussianChen.sieveConst * (1 + (s - 3)^2 / 4) / s`. -/
lemma sieveF_le_quad_upper {s : ℝ} (hs3 : 3 ≤ s) (hs4 : s ≤ 4) :
    GaussianChen.sieveF s ≤ GaussianChen.sieveConst * (1 + (s - 3) ^ 2 / 4) / s := by
  have hs_pos : 0 < s := by linarith
  have h3 : 3 * GaussianChen.sieveF 3 = GaussianChen.sieveConst := by
    rw [GaussianChen.sieveF_Icc_one_three (by norm_num) le_rfl]; field_simp
  have hint := GaussianChen.mul_sieveF_sub_eq_integral (a := 3) (b := s) (by norm_num) hs3
  have hcontf : ContinuousOn (fun t : ℝ => GaussianChen.sievef (t - 1)) (Set.uIcc 3 s) := by
    rw [Set.uIcc_of_le hs3]
    exact GaussianChen.sievef_continuousOn.comp (continuousOn_id.sub continuousOn_const) fun t ht => by
      show 1 ≤ t - 1; linarith [ht.1]
  have hcontL : ContinuousOn (fun t : ℝ => GaussianChen.sieveConst * ((t - 3) / 2)) (Set.uIcc 3 s) :=
    (continuous_const.mul ((continuous_id.sub continuous_const).div_const 2)).continuousOn
  have hInt_le : ∫ t in (3 : ℝ)..s, GaussianChen.sievef (t - 1) ≤
      ∫ t in (3 : ℝ)..s, GaussianChen.sieveConst * ((t - 3) / 2) := by
    refine intervalIntegral.integral_mono_on hs3 hcontf.intervalIntegrable hcontL.intervalIntegrable ?_
    intro t ht
    have ht1_ge2 : 2 ≤ t - 1 := by linarith [ht.1]
    have ht1_le4 : t - 1 ≤ 4 := by linarith [ht.2, hs4]
    rw [GaussianChen.sievef_Icc_two_four ht1_ge2 ht1_le4]
    have hlog : Real.log (t - 1 - 1) ≤ t - 3 := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith [ht.1] : 0 < t - 1 - 1)
      linarith
    have hlog_nn : 0 ≤ Real.log (t - 1 - 1) := Real.log_nonneg (by linarith [ht.1])
    have hdiv : Real.log (t - 1 - 1) / (t - 1) ≤ (t - 3) / 2 := by
      calc Real.log (t - 1 - 1) / (t - 1)
          ≤ Real.log (t - 1 - 1) / 2 := div_le_div_of_nonneg_left hlog_nn (by norm_num) ht1_ge2
        _ ≤ (t - 3) / 2 := div_le_div_of_nonneg_right hlog (by norm_num)
    have hrew : GaussianChen.sieveConst * Real.log (t - 1 - 1) / (t - 1) =
        GaussianChen.sieveConst * (Real.log (t - 1 - 1) / (t - 1)) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hdiv GaussianChen.sieveConst_pos.le
  have hInt_eval : ∫ t in (3 : ℝ)..s, GaussianChen.sieveConst * ((t - 3) / 2) =
      GaussianChen.sieveConst * ((s - 3) ^ 2 / 4) := by
    have hderiv : ∀ t ∈ Set.uIcc (3 : ℝ) s,
        HasDerivAt (fun x : ℝ => GaussianChen.sieveConst * ((x - 3) ^ 2 / 4))
          (GaussianChen.sieveConst * ((t - 3) / 2)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => x - 3) 1 t := (hasDerivAt_id t).sub_const (3 : ℝ)
      have h2 := ((h1.pow 2).div_const 4).const_mul GaussianChen.sieveConst
      convert h2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcontL.intervalIntegrable]
    ring
  rw [le_div_iff₀ hs_pos]
  linarith

/-- Explicit upper bound on `Real.exp x` for `0 ≤ x ≤ 2` via Mathlib's `Real.exp_bound`. -/
lemma exp_le_taylor_sum {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    Real.exp x ≤ (∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)) +
      x ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) := by
  have hb := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) (by omega : 0 < n)
  rw [abs_of_nonneg hx0] at hb
  linarith [(abs_le.mp hb).2]

/-- Explicit lower bound `a ≤ Real.log b` from `Real.exp a ≤ b` for `0 < b`. -/
lemma le_log_of_exp_le {a b : ℝ} (hb : 0 < b) (h : Real.exp a ≤ b) : a ≤ Real.log b := by
  have := Real.log_le_log (Real.exp_pos a) h
  rwa [Real.log_exp] at this

/-- Explicit upper bound `Real.log b ≤ a` from `b ≤ Real.exp a` for `0 < b`. -/
lemma log_le_of_le_exp {a b : ℝ} (hb : 0 < b) (h : b ≤ Real.exp a) : Real.log b ≤ a := by
  have := Real.log_le_log hb h
  rwa [Real.log_exp] at this

/-- Closed-form Richert upper-sieve integrand `F_ub(s)` bounding `sieveF(s) / sieveConst` on `(0, 4]`. -/
def richertFUb (s : ℝ) : ℝ :=
  if s ≤ 3 then 1 / s else (1 + (s - 3) ^ 2 / 4) / s

lemma sieveF_le_const_mul_richertFUb {s : ℝ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    GaussianChen.sieveF s ≤ GaussianChen.sieveConst * richertFUb s := by
  unfold richertFUb
  by_cases hs3 : s ≤ 3
  · rw [if_pos hs3, GaussianChen.sieveF_Icc_one_three hs1 hs3]; ring_nf; exact le_rfl
  · rw [if_neg hs3]
    have h := sieveF_le_quad_upper (le_of_not_ge hs3) hs4
    linarith [show GaussianChen.sieveConst * (1 + (s - 3) ^ 2 / 4) / s =
      GaussianChen.sieveConst * ((1 + (s - 3) ^ 2 / 4) / s) by ring]

/-- Rigorous numerical Richert margin at `D₁ = X^{1.081}`, `u = 9/2`, `v = 109/100`:
`∫_{1/u}^{1/v} (1 - v α) * richertFUb ((1 - α) u) / α dα ≤ (3 - g v) * (log (u - 1) / u - 1 / 2000)`. -/
theorem richert_integral_margin_pos :
    let u : ℝ := 9 / 2
    let v : ℝ := 109 / 100
    let g_exp : ℝ := 2000 / 1081
    (∫ α in (1 / u)..(1 / v), (1 - v * α) * richertFUb ((1 - α) * u) / α) ≤
      (3 - g_exp * v) * (Real.log (u - 1) / u - 1 / 2000) := by
  intro u v g_exp
  -- Three rational Taylor log bounds
  have hlog_7_2 : (1252 / 1000 : ℝ) ≤ Real.log (7 / 2 : ℝ) := by
    refine le_log_of_exp_le (by norm_num) ?_
    have h1 := exp_le_taylor_sum (x := (626 / 1000 : ℝ)) (by norm_num) (by norm_num) 7 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one] at h1
    have hsq : Real.exp (1252 / 1000 : ℝ) = (Real.exp (626 / 1000 : ℝ)) ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    rw [hsq]
    have h1' : Real.exp (626 / 1000 : ℝ) ≤ 1871 / 1000 := by norm_num at h1; linarith
    have hpos := (Real.exp_pos (626 / 1000 : ℝ)).le
    nlinarith
  have hlog_450_109 : Real.log (450 / 109 : ℝ) ≤ 1418 / 1000 := by
    refine log_le_of_le_exp (by norm_num) ?_
    have h1 := Real.sum_le_exp_of_nonneg (x := (709 / 1000 : ℝ)) (by norm_num) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
    have hsq : Real.exp (1418 / 1000 : ℝ) = (Real.exp (709 / 1000 : ℝ)) ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    rw [hsq]
    have h1' : (20319 / 10000 : ℝ) ≤ Real.exp (709 / 1000 : ℝ) := by norm_num at h1; linarith
    nlinarith
  have hlog_763_81 : (2241 / 1000 : ℝ) ≤ Real.log (763 / 81 : ℝ) := by
    refine le_log_of_exp_le (by norm_num) ?_
    have h1 := exp_le_taylor_sum (x := (747 / 1000 : ℝ)) (by norm_num) (by norm_num) 7 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one] at h1
    have hcb : Real.exp (2241 / 1000 : ℝ) = (Real.exp (747 / 1000 : ℝ)) ^ 3 := by
      rw [pow_succ, sq, ← Real.exp_add, ← Real.exp_add]; norm_num
    rw [hcb]
    have h1' : Real.exp (747 / 1000 : ℝ) ≤ 2111 / 1000 := by norm_num at h1; linarith
    have hpos := (Real.exp_pos (747 / 1000 : ℝ)).le
    have hsq : (Real.exp (747 / 1000 : ℝ)) ^ 2 ≤ (2111 / 1000 : ℝ) ^ 2 := by nlinarith
    have hcb_le : (Real.exp (747 / 1000 : ℝ)) ^ 3 ≤ (2111 / 1000 : ℝ) ^ 3 := by
      rw [pow_succ, pow_succ]; nlinarith
    linarith [show ((2111 / 1000 : ℝ) ^ 3) ≤ 763 / 81 by norm_num]
  -- Split integral into main part (1 - v α) / (u α (1 - α)) + excess on [2/9, 1/3]
  have ha01 : (1 / u : ℝ) ≤ 1 / v := by dsimp only [u, v]; norm_num
  have hmain_eval :
      ∫ α in (1 / u)..(1 / v), (1 - v * α) / (α * ((1 - α) * u)) =
        (1 / u) * (Real.log (450 / 109 : ℝ) - (v - 1) * Real.log (763 / 81 : ℝ)) := by
    have hcont : ContinuousOn (fun α : ℝ => (1 - v * α) / (α * ((1 - α) * u))) (Set.uIcc (1 / u) (1 / v)) := by
      rw [Set.uIcc_of_le ha01]
      refine (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div
        (continuousOn_id.mul ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)) ?_
      intro α hα; dsimp only [u, v] at hα ⊢
      have h1 : (0 : ℝ) < α := by linarith [hα.1]
      have h2 : (0 : ℝ) < 1 - α := by linarith [hα.2]
      exact ne_of_gt (mul_pos h1 (mul_pos h2 (by norm_num : (0 : ℝ) < 9 / 2)))
    have hderiv : ∀ α ∈ Set.uIcc (1 / u) (1 / v),
        HasDerivAt (fun x : ℝ => (1 / u) * (Real.log x + (v - 1) * Real.log (1 - x)))
          ((1 - v * α) / (α * ((1 - α) * u))) α := by
      intro α hα
      rw [Set.uIcc_of_le ha01] at hα
      have hα0 : α ≠ 0 := by dsimp only [u] at hα; linarith [hα.1]
      have h1α0 : 1 - α ≠ 0 := by dsimp only [v] at hα; linarith [hα.2]
      have hd1 : HasDerivAt Real.log (α⁻¹) α := Real.hasDerivAt_log hα0
      have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - α)⁻¹) α := by
        have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) α := (hasDerivAt_id α).const_sub (1 : ℝ)
        convert hsub.log h1α0 using 1; ring
      have hd := (hd1.add (hd2.const_mul (v - 1))).const_mul (1 / u)
      convert hd using 1
      have hu0 : u ≠ 0 := by dsimp only [u]; norm_num
      field_simp [hα0, h1α0, hu0]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have h1 : Real.log (1 / v) - Real.log (1 / u) = Real.log (450 / 109 : ℝ) := by
      rw [← Real.log_div (by dsimp only [v]; positivity) (by dsimp only [u]; positivity)]
      dsimp only [u, v]; norm_num
    have h2 : Real.log (1 - 1 / u) - Real.log (1 - 1 / v) = Real.log (763 / 81 : ℝ) := by
      rw [← Real.log_div (by dsimp only [u]; norm_num) (by dsimp only [v]; norm_num)]
      dsimp only [u, v]; norm_num
    linarith [h1, h2]
  -- Bound the excess (richertFUb((1-α)u) - 1/((1-α)u)) on [2/9, 1/3]
  let exc : ℝ → ℝ := fun α => if α ≤ 1 / 3 then (1 - v * α) * (((1 - α) * u - 3) ^ 2 / 4) / (α * ((1 - α) * u)) else 0
  have hpointwise : ∀ α ∈ Set.Icc (1 / u) (1 / v),
      (1 - v * α) * richertFUb ((1 - α) * u) / α =
        (1 - v * α) / (α * ((1 - α) * u)) + exc α := by
    intro α hα
    unfold richertFUb exc
    have hα0 : α ≠ 0 := by dsimp only [u] at hα; linarith [hα.1]
    have h1α0 : (1 - α) * u ≠ 0 := by dsimp only [u, v] at hα ⊢; linarith [hα.2]
    by_cases h3 : α ≤ 1 / 3
    · by_cases hs : (1 - α) * u ≤ 3
      · have heq : α = 1 / 3 := by dsimp only [u] at hs; linarith
        subst heq; rw [if_pos hs, if_pos h3]; dsimp only [u]; norm_num
      · rw [if_neg hs, if_pos h3]; field_simp [hα0, h1α0]
    · have hs : (1 - α) * u ≤ 3 := by dsimp only [u]; linarith
      rw [if_pos hs, if_neg h3]; field_simp [hα0, h1α0]; ring
  have hexc_int : ∫ α in (1 / u)..(1 / v), exc α ≤
      (1 - v * (2 / 9)) / ((2 / 9) * 3) * (1 / 432) := by
    have h13_le : (1 / 3 : ℝ) ≤ 1 / v := by dsimp only [v]; norm_num
    have hu_13 : (1 / u : ℝ) ≤ 1 / 3 := by dsimp only [u]; norm_num
    have hcont1 : ContinuousOn (fun α : ℝ => (1 - v * α) * (((1 - α) * u - 3) ^ 2 / 4) / (α * ((1 - α) * u)))
        (Set.Icc (1 / u) (1 / 3)) := by
      refine (((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul
        ((((continuousOn_const.sub continuousOn_id).mul continuousOn_const).sub continuousOn_const).pow 2 |>.div_const 4)).div
        (continuousOn_id.mul ((continuousOn_const.sub continuousOn_id).mul continuousOn_const))) ?_
      intro α hα; dsimp only [u] at hα ⊢
      have h1 : (0 : ℝ) < α := by linarith [hα.1]
      have h2 : (0 : ℝ) < 1 - α := by linarith [hα.2]
      exact ne_of_gt (mul_pos h1 (mul_pos h2 (by norm_num : (0 : ℝ) < 9 / 2)))
    have hI1 : IntervalIntegrable exc MeasureTheory.volume (1 / u) (1 / 3) := by
      refine (hcont1.intervalIntegrable_of_Icc hu_13).congr_ae ?_
      refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun α hα => ?_
      rw [Set.uIoc_of_le hu_13] at hα
      dsimp only [exc]; rw [if_pos hα.2]
    have hI2 : IntervalIntegrable exc MeasureTheory.volume (1 / 3) (1 / v) := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun α hα => ?_
      rw [Set.uIoc_of_le h13_le] at hα
      dsimp only [exc]; rw [if_neg (not_le.mpr hα.1)]
    rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
    have hzero : ∫ α in (1 / 3)..(1 / v), exc α = 0 := by
      calc ∫ α in (1 / 3)..(1 / v), exc α = ∫ _α in (1 / 3)..(1 / v), (0 : ℝ) := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards with α hα
            rw [Set.uIoc_of_le h13_le] at hα
            dsimp only [exc]; rw [if_neg (not_le.mpr hα.1)]
        _ = 0 := by simp
    rw [hzero, add_zero]
    have hC_bound : ∀ α ∈ Set.Icc (1 / u) (1 / 3),
        exc α ≤ ((1 - v * (2 / 9)) / ((2 / 9) * 3)) * (((1 - α) * u - 3) ^ 2 / 4) := by
      intro α hα
      dsimp only [exc]; rw [if_pos hα.2]
      have hα_ge : (2 / 9 : ℝ) ≤ α := by dsimp only [u] at hα; linarith [hα.1]
      have hs_ge : (3 : ℝ) ≤ (1 - α) * u := by dsimp only [u]; linarith [hα.2]
      have hnum : 1 - v * α ≤ 1 - v * (2 / 9) := by dsimp only [v]; linarith
      have hnum_nn : 0 ≤ 1 - v * α := by dsimp only [v]; linarith [hα.2]
      have hden : (2 / 9 : ℝ) * 3 ≤ α * ((1 - α) * u) := mul_le_mul hα_ge hs_ge (by norm_num) (by linarith)
      have hfrac : (1 - v * α) / (α * ((1 - α) * u)) ≤ (1 - v * (2 / 9)) / ((2 / 9) * 3) :=
        div_le_div₀ (by dsimp only [v]; norm_num) hnum (by norm_num) hden
      have hrew : (1 - v * α) * (((1 - α) * u - 3) ^ 2 / 4) / (α * ((1 - α) * u)) =
          ((1 - v * α) / (α * ((1 - α) * u))) * (((1 - α) * u - 3) ^ 2 / 4) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hfrac (by positivity)
    have hcontR : ContinuousOn (fun α : ℝ => ((1 - v * (2 / 9)) / ((2 / 9) * 3)) * (((1 - α) * u - 3) ^ 2 / 4))
        (Set.Icc (1 / u) (1 / 3)) :=
      (continuous_const.mul ((((continuous_const.sub continuous_id).mul continuous_const).sub continuous_const).pow 2 |>.div_const 4)).continuousOn
    have hmono := intervalIntegral.integral_mono_on hu_13 hI1 (hcontR.intervalIntegrable_of_Icc hu_13) hC_bound
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hderiv : ∀ α ∈ Set.uIcc (1 / u) (1 / 3),
        HasDerivAt (fun x : ℝ => -(((1 - x) * u - 3) ^ 3 / (12 * u))) (((1 - α) * u - 3) ^ 2 / 4) α := by
      intro α _
      have h1 : HasDerivAt (fun x : ℝ => (1 - x) * u - 3) (-u) α := by
        have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) α := (hasDerivAt_id α).const_sub (1 : ℝ)
        convert (ha.mul_const u).sub_const (3 : ℝ) using 1; ring
      have h2 := ((h1.pow 3).div_const (12 * u)).neg
      convert h2 using 1
      have hu0 : u ≠ 0 := by dsimp only [u]; norm_num
      field_simp [hu0]; ring
    have hcont_sq : ContinuousOn (fun α : ℝ => ((1 - α) * u - 3) ^ 2 / 4) (Set.uIcc (1 / u) (1 / 3)) :=
      ((((continuous_const.sub continuous_id).mul continuous_const).sub continuous_const).pow 2 |>.div_const 4).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_sq.intervalIntegrable]
    dsimp only [u]; norm_num
  have hI_split :
      (∫ α in (1 / u)..(1 / v), (1 - v * α) * richertFUb ((1 - α) * u) / α) =
        (∫ α in (1 / u)..(1 / v), (1 - v * α) / (α * ((1 - α) * u))) +
        (∫ α in (1 / u)..(1 / v), exc α) := by
    have hcontM : ContinuousOn (fun α : ℝ => (1 - v * α) / (α * ((1 - α) * u))) (Set.uIcc (1 / u) (1 / v)) := by
      rw [Set.uIcc_of_le ha01]
      refine (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div
        (continuousOn_id.mul ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)) ?_
      intro α hα; dsimp only [u, v] at hα ⊢
      have h1 : (0 : ℝ) < α := by linarith [hα.1]
      have h2 : (0 : ℝ) < 1 - α := by linarith [hα.2]
      exact ne_of_gt (mul_pos h1 (mul_pos h2 (by norm_num : (0 : ℝ) < 9 / 2)))
    have hu_13 : (1 / u : ℝ) ≤ 1 / 3 := by dsimp only [u]; norm_num
    have h13_le : (1 / 3 : ℝ) ≤ 1 / v := by dsimp only [v]; norm_num
    have hcont1 : ContinuousOn (fun α : ℝ => (1 - v * α) * (((1 - α) * u - 3) ^ 2 / 4) / (α * ((1 - α) * u)))
        (Set.Icc (1 / u) (1 / 3)) := by
      refine (((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul
        ((((continuousOn_const.sub continuousOn_id).mul continuousOn_const).sub continuousOn_const).pow 2 |>.div_const 4)).div
        (continuousOn_id.mul ((continuousOn_const.sub continuousOn_id).mul continuousOn_const))) ?_
      intro α hα; dsimp only [u] at hα ⊢
      have h1 : (0 : ℝ) < α := by linarith [hα.1]
      have h2 : (0 : ℝ) < 1 - α := by linarith [hα.2]
      exact ne_of_gt (mul_pos h1 (mul_pos h2 (by norm_num : (0 : ℝ) < 9 / 2)))
    have hIexc : IntervalIntegrable exc MeasureTheory.volume (1 / u) (1 / v) := by
      have hI1 : IntervalIntegrable exc MeasureTheory.volume (1 / u) (1 / 3) := by
        refine (hcont1.intervalIntegrable_of_Icc hu_13).congr_ae ?_
        refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun α hα => ?_
        rw [Set.uIoc_of_le hu_13] at hα
        dsimp only [exc]; rw [if_pos hα.2]
      have hI2 : IntervalIntegrable exc MeasureTheory.volume (1 / 3) (1 / v) := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
        refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun α hα => ?_
        rw [Set.uIoc_of_le h13_le] at hα
        dsimp only [exc]; rw [if_neg (not_le.mpr hα.1)]
      exact hI1.trans hI2
    rw [← intervalIntegral.integral_add hcontM.intervalIntegrable hIexc]
    refine intervalIntegral.integral_congr fun α hα => ?_
    rw [Set.uIcc_of_le ha01] at hα
    exact hpointwise α hα
  rw [hI_split, hmain_eval]
  have hu1 : u - 1 = 7 / 2 := by dsimp only [u]; norm_num
  rw [hu1]
  dsimp only [u, v, g_exp] at hlog_7_2 hlog_450_109 hlog_763_81 hexc_int ⊢
  linarith

/-- For a prime `p > g.badMod`, there are at most `2` roots of `g(r) ≡ 0 [ZMOD p^2]` in `range (p^2)`. -/
private lemma quad_roots_mod_prime_sq_le_two (g : QuadPoly) {p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p g.badMod) :
    ((Finset.range (p ^ 2)).filter (fun (r : ℕ) => ((p ^ 2 : ℕ) : ℤ) ∣ g.eval (r : ℤ))).card ≤ 2 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : 0 < p := hp.pos
  have hp2_pos : 0 < p ^ 2 := by positivity
  have hbad_parts : Nat.Coprime p 2 ∧ Nat.Coprime p g.a ∧ Nat.Coprime p g.disc.natAbs := by
    unfold QuadPoly.badMod at hcop
    have h1 := Nat.coprime_mul_iff_right.mp hcop
    have h2 := Nat.coprime_mul_iff_right.mp h1.1
    exact ⟨h2.1, h2.2, h1.2⟩
  have hcop_2a : IsCoprime ((p ^ 2 : ℕ) : ℤ) (2 * (g.a : ℤ)) := by
    have h1 : Nat.Coprime (p ^ 2) (2 * g.a) := (hbad_parts.1.mul_right hbad_parts.2.1).pow_left 2
    exact Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_mul] using h1)
  have hnot_dvd_disc : ¬((p : ℤ) ∣ g.disc) := by
    intro h
    have h1 : p ∣ g.disc.natAbs := Int.natCast_dvd.mp h
    have h2 : p ∣ Nat.gcd p g.disc.natAbs := Nat.dvd_gcd dvd_rfl h1
    rw [hbad_parts.2.2.gcd_eq_one] at h2
    exact hp.not_dvd_one h2
  have hpair : ∀ r₁ r₂ : ℕ, r₁ < p ^ 2 → r₂ < p ^ 2 →
      ((p ^ 2 : ℕ) : ℤ) ∣ g.eval (r₁ : ℤ) → ((p ^ 2 : ℕ) : ℤ) ∣ g.eval (r₂ : ℤ) →
      r₁ = r₂ ∨ ((p ^ 2 : ℕ) : ℤ) ∣ (2 * (g.a : ℤ) * (r₁ : ℤ) + g.b) + (2 * (g.a : ℤ) * (r₂ : ℤ) + g.b) := by
    intro r₁ r₂ hlt₁ hlt₂ hd₁ hd₂
    set x₁ : ℤ := 2 * (g.a : ℤ) * (r₁ : ℤ) + g.b
    set x₂ : ℤ := 2 * (g.a : ℤ) * (r₂ : ℤ) + g.b
    have hsq1 : ((p ^ 2 : ℕ) : ℤ) ∣ x₁ ^ 2 - g.disc := by
      have hid : 4 * (g.a : ℤ) * g.eval (r₁ : ℤ) = x₁ ^ 2 - g.disc := by unfold QuadPoly.eval QuadPoly.disc; dsimp only [x₁]; ring
      rw [← hid]; exact dvd_mul_of_dvd_right hd₁ _
    have hsq2 : ((p ^ 2 : ℕ) : ℤ) ∣ x₂ ^ 2 - g.disc := by
      have hid : 4 * (g.a : ℤ) * g.eval (r₂ : ℤ) = x₂ ^ 2 - g.disc := by unfold QuadPoly.eval QuadPoly.disc; dsimp only [x₂]; ring
      rw [← hid]; exact dvd_mul_of_dvd_right hd₂ _
    have hprod : ((p ^ 2 : ℕ) : ℤ) ∣ (x₁ - x₂) * (x₁ + x₂) := by
      have hsub : (x₁ - x₂) * (x₁ + x₂) = (x₁ ^ 2 - g.disc) - (x₂ ^ 2 - g.disc) := by ring
      rw [hsub]; exact dvd_sub hsq1 hsq2
    have hnot_both : ¬((p : ℤ) ∣ x₁ - x₂ ∧ (p : ℤ) ∣ x₁ + x₂) := by
      rintro ⟨ha, hb⟩
      have h2x : (p : ℤ) ∣ 2 * x₁ := by
        have : 2 * x₁ = (x₁ - x₂) + (x₁ + x₂) := by ring
        rw [this]; exact dvd_add ha hb
      have hcop2 : IsCoprime (p : ℤ) 2 := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hbad_parts.1)
      have hx1 : (p : ℤ) ∣ x₁ := hcop2.dvd_of_dvd_mul_left h2x
      have hp_sq1 : (p : ℤ) ∣ x₁ ^ 2 - g.disc := dvd_trans (by push_cast; exact dvd_pow_self (p : ℤ) (by norm_num)) hsq1
      have : (p : ℤ) ∣ g.disc := by
        have heq : g.disc = x₁ ^ 2 - (x₁ ^ 2 - g.disc) := by ring
        rw [heq]; exact dvd_sub (dvd_pow hx1 (by norm_num)) hp_sq1
      exact hnot_dvd_disc this
    have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hdvd_either : ((p ^ 2 : ℕ) : ℤ) ∣ (x₁ - x₂) ∨ ((p ^ 2 : ℕ) : ℤ) ∣ (x₁ + x₂) := by
      by_cases h1 : (p : ℤ) ∣ x₁ - x₂
      · left
        have hnot2 : ¬((p : ℤ) ∣ x₁ + x₂) := fun h2 => hnot_both ⟨h1, h2⟩
        have hcop_sum : IsCoprime ((p ^ 2 : ℕ) : ℤ) (x₁ + x₂) := by
          have hp_cop : IsCoprime (p : ℤ) (x₁ + x₂) :=
            (hprimeZ.coprime_iff_not_dvd).mpr hnot2
          push_cast; exact hp_cop.pow_left
        exact hcop_sum.dvd_of_dvd_mul_right hprod
      · right
        have hcop_diff : IsCoprime ((p ^ 2 : ℕ) : ℤ) (x₁ - x₂) := by
          have hp_cop : IsCoprime (p : ℤ) (x₁ - x₂) :=
            (hprimeZ.coprime_iff_not_dvd).mpr h1
          push_cast; exact hp_cop.pow_left
        exact hcop_diff.dvd_of_dvd_mul_left hprod
    rcases hdvd_either with hdiff | hsum
    · left
      have h2a_diff : ((p ^ 2 : ℕ) : ℤ) ∣ (2 * (g.a : ℤ)) * ((r₁ : ℤ) - (r₂ : ℤ)) := by
        have heq : (2 * (g.a : ℤ)) * ((r₁ : ℤ) - (r₂ : ℤ)) = x₁ - x₂ := by dsimp only [x₁, x₂]; ring
        rwa [heq]
      have hr_dvd : ((p ^ 2 : ℕ) : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) := hcop_2a.dvd_of_dvd_mul_left h2a_diff
      have hmod : r₂ ≡ r₁ [MOD p ^ 2] := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hr_dvd)
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
      exact hmod.symm
    · right; exact hsum
  set S := (Finset.range (p ^ 2)).filter (fun (r : ℕ) => ((p ^ 2 : ℕ) : ℤ) ∣ g.eval (r : ℤ))
  by_contra hgt
  have h3 : 2 < S.card := Nat.lt_of_not_ge hgt
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, h12, h13, h23⟩ :
      ∃ r₁ ∈ S, ∃ r₂ ∈ S, ∃ r₃ ∈ S, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ := by
    obtain ⟨r₁, hr₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hcard1 : 1 < (S.erase r₁).card := by rw [Finset.card_erase_of_mem hr₁]; omega
    obtain ⟨r₂, hr₂'⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase r₁).card)
    have hcard2 : 0 < ((S.erase r₁).erase r₂).card := by rw [Finset.card_erase_of_mem hr₂']; omega
    obtain ⟨r₃, hr₃'⟩ := Finset.card_pos.mp hcard2
    exact ⟨r₁, hr₁, r₂, Finset.mem_of_mem_erase hr₂', r₃,
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr₃'),
      (Finset.ne_of_mem_erase hr₂').symm,
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr₃')).symm,
      (Finset.ne_of_mem_erase hr₃').symm⟩
  have hm1 := Finset.mem_filter.mp hr₁
  have hm2 := Finset.mem_filter.mp hr₂
  have hm3 := Finset.mem_filter.mp hr₃
  have hs12 := (hpair r₁ r₂ (Finset.mem_range.mp hm1.1) (Finset.mem_range.mp hm2.1) hm1.2 hm2.2).resolve_left h12
  have hs13 := (hpair r₁ r₃ (Finset.mem_range.mp hm1.1) (Finset.mem_range.mp hm3.1) hm1.2 hm3.2).resolve_left h13
  have hdiff23 : ((p ^ 2 : ℕ) : ℤ) ∣ (2 * (g.a : ℤ)) * ((r₂ : ℤ) - (r₃ : ℤ)) := by
    have heq : (2 * (g.a : ℤ)) * ((r₂ : ℤ) - (r₃ : ℤ)) =
        ((2 * (g.a : ℤ) * (r₁ : ℤ) + g.b) + (2 * (g.a : ℤ) * (r₂ : ℤ) + g.b)) -
        ((2 * (g.a : ℤ) * (r₁ : ℤ) + g.b) + (2 * (g.a : ℤ) * (r₃ : ℤ) + g.b)) := by ring
    rw [heq]; exact dvd_sub hs12 hs13
  have hr23 : ((p ^ 2 : ℕ) : ℤ) ∣ (r₂ : ℤ) - (r₃ : ℤ) := hcop_2a.dvd_of_dvd_mul_left hdiff23
  have hmod23 : r₃ ≡ r₂ [MOD p ^ 2] := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hr23)
  rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hm2.1), Nat.mod_eq_of_lt (Finset.mem_range.mp hm3.1)] at hmod23
  exact h23 hmod23.symm

/-- Elementary telescoping bound `∑_{n ∈ Icc A B} 1 / n^2 ≤ 2 / A` for `1 ≤ A`. -/
private lemma sum_inv_sq_Icc_le {A B : ℕ} (hA : 1 ≤ A) :
    ∑ n ∈ Finset.Icc A B, (1 / ((n : ℝ) ^ 2)) ≤ 2 / (A : ℝ) := by
  by_cases hAB : B < A
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  have hA_le : A ≤ B := by omega
  have hsplit : Finset.Icc A B = insert A (Finset.Icc (A + 1) B) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have htail : ∑ n ∈ Finset.Icc (A + 1) B, (1 / ((n : ℝ) ^ 2)) ≤ 1 / (A : ℝ) := by
    have htele : ∀ K : ℕ, ∑ n ∈ Finset.Icc (A + 1) (A + K), (1 / ((n : ℝ) ^ 2)) ≤ 1 / (A : ℝ) - 1 / ((A + K : ℕ) : ℝ) := by
      intro K
      induction K with
      | zero => simp
      | succ k ih =>
        have hstep : Finset.Icc (A + 1) (A + (k + 1)) = insert (A + k + 1) (Finset.Icc (A + 1) (A + k)) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hstep, Finset.sum_insert (by simp)]
        have h1 : 1 / (((A + k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / ((A + k : ℕ) : ℝ) - 1 / ((A + k + 1 : ℕ) : ℝ) := by
          have hp1 : (0 : ℝ) < ((A + k : ℕ) : ℝ) := by positivity
          have hp2 : (0 : ℝ) < ((A + k + 1 : ℕ) : ℝ) := by positivity
          have hsub : 1 / ((A + k : ℕ) : ℝ) - 1 / ((A + k + 1 : ℕ) : ℝ) =
              1 / (((A + k : ℕ) : ℝ) * ((A + k + 1 : ℕ) : ℝ)) := by
            field_simp [hp1.ne', hp2.ne']; push_cast; ring
          rw [hsub, one_div_le_one_div (by positivity) (by positivity)]
          rw [sq]; exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hp2.le
        have hcast : ((A + (k + 1) : ℕ) : ℝ) = ((A + k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast]; linarith
    have hK := htele (B - A)
    have hBA : A + (B - A) = B := by omega
    rw [hBA] at hK
    linarith [show (0 : ℝ) ≤ 1 / (B : ℝ) by positivity]
  have h1 : 1 / ((A : ℝ) ^ 2) ≤ 1 / (A : ℝ) := by
    rw [one_div_le_one_div (by positivity) (by positivity), sq]
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    nlinarith
  have h2A : 1 / (A : ℝ) + 1 / (A : ℝ) = 2 / (A : ℝ) := by ring
  linarith

/-- Elementary 1D packing/pigeonhole bound: a finset mapped into `[c - R, c + R]` with
pairwise separation `≥ δ > 0` has cardinality at most `⌊2 * R / δ⌋₊ + 1`. -/
private lemma card_le_of_separated_in_Icc {α : Type*} (S : Finset α) (f : α → ℝ) {c R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 < δ)
    (hball : ∀ a ∈ S, |f a - c| ≤ R)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ ≤ |f a - f b|) :
    S.card ≤ ⌊2 * R / δ⌋₊ + 1 := by
  let box : α → ℕ := fun a => ⌊(f a - (c - R)) / δ⌋₊
  have hmaps : ∀ a ∈ S, box a ∈ Finset.range (⌊2 * R / δ⌋₊ + 1) := by
    intro a ha
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hab := abs_le.mp (hball a ha)
    have hnum : f a - (c - R) ≤ 2 * R := by linarith
    exact Nat.floor_mono (div_le_div_of_nonneg_right hnum hδ.le)
  have hinj : Set.InjOn box ↑S := by
    intro a ha b hb heq
    by_contra hne
    have hs := hsep a ha b hb hne
    have ha_nn : 0 ≤ (f a - (c - R)) / δ := div_nonneg (by linarith [(abs_le.mp (hball a ha)).1]) hδ.le
    have hb_nn : 0 ≤ (f b - (c - R)) / δ := div_nonneg (by linarith [(abs_le.mp (hball b hb)).1]) hδ.le
    have ha1 := Nat.floor_le ha_nn
    have ha2 := Nat.lt_floor_add_one ((f a - (c - R)) / δ)
    have hb1 := Nat.floor_le hb_nn
    have hb2 := Nat.lt_floor_add_one ((f b - (c - R)) / δ)
    dsimp only [box] at heq
    rw [heq] at ha1 ha2
    have hdiff : |(f a - (c - R)) / δ - (f b - (c - R)) / δ| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have hrew : (f a - (c - R)) / δ - (f b - (c - R)) / δ = (f a - f b) / δ := by ring
    rw [hrew, abs_div, abs_of_pos hδ, div_lt_one hδ] at hdiff
    linarith
  calc S.card = (S.image box).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (⌊2 * R / δ⌋₊ + 1)).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    _ = ⌊2 * R / δ⌋₊ + 1 := Finset.card_range _

set_option maxHeartbeats 600000 in
/-- Large-square count bound: for any `g : QuadPoly` whose values are coprime to `g.badMod`,
`#{k ∈ [1, X] : ∃ p ≥ X^{1081/4500} prime, p^2 ∣ g(k)} ≤ C * X^{91/100}`. -/
theorem large_square_count_bound (g : QuadPoly)
    (hcop_all : ∀ k : ℤ, Nat.Coprime (g.eval k).natAbs g.badMod) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 4 ≤ X →
      let z : ℝ := (X : ℝ) ^ (1081 / 4500 : ℝ)
      (((Finset.Icc 1 X).filter (fun k : ℕ =>
        ∃ p : ℕ, p.Prime ∧ z ≤ (p : ℝ) ∧ ((p ^ 2 : ℕ) : ℤ) ∣ g.eval (k : ℤ))).card : ℝ) ≤
      C * (X : ℝ) ^ (91 / 100 : ℝ) := by
  let Cg : ℕ := g.a + g.b.natAbs + g.c.natAbs + 1
  let K₀ : ℕ := g.b.natAbs + g.disc.natAbs + 2
  let C_big : ℝ := 10 + (K₀ : ℝ) + ((4 * g.disc.natAbs + 1 : ℕ) : ℝ) * (Cg : ℝ) * (2 * (Cg : ℝ) + 5)
  refine ⟨C_big, by dsimp only [C_big]; positivity, ?_⟩
  intro X hX z
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hCg1 : 1 ≤ Cg := by dsimp only [Cg]; omega
  -- Split into Range 1 (z ≤ p ≤ X^{9/10}) and Range 2 (p > X^{9/10})
  let P_cut : ℕ := ⌊(X : ℝ) ^ (9 / 10 : ℝ)⌋₊
  let S_all := (Finset.Icc 1 X).filter (fun k : ℕ =>
    ∃ p : ℕ, p.Prime ∧ z ≤ (p : ℝ) ∧ ((p ^ 2 : ℕ) : ℤ) ∣ g.eval (k : ℤ))
  let S₁ := (Finset.Icc 1 X).filter (fun k : ℕ =>
    ∃ p : ℕ, p.Prime ∧ z ≤ (p : ℝ) ∧ p ≤ P_cut ∧ ((p ^ 2 : ℕ) : ℤ) ∣ g.eval (k : ℤ))
  let S₂ := (Finset.Icc 1 X).filter (fun k : ℕ =>
    ∃ p : ℕ, p.Prime ∧ P_cut < p ∧ ((p ^ 2 : ℕ) : ℤ) ∣ g.eval (k : ℤ))
  have hsub_union : S_all ⊆ S₁ ∪ S₂ := by
    intro k hk
    have hm := Finset.mem_filter.mp hk
    obtain ⟨p, hp, hpz, hdvd⟩ := hm.2
    rw [Finset.mem_union]
    by_cases hpc : p ≤ P_cut
    · exact Or.inl (Finset.mem_filter.mpr ⟨hm.1, p, hp, hpz, hpc, hdvd⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hm.1, p, hp, by omega, hdvd⟩)
  -- Range 1 bound: ≤ 6 * X^{91/100}
  have hS₁_le : (S₁.card : ℝ) ≤ 6 * (X : ℝ) ^ (91 / 100 : ℝ) := by
    let P_set := (Finset.Icc ⌈z⌉₊ P_cut).filter (fun p => p.Prime ∧ Nat.Coprime p g.badMod)
    have hS₁_sub : S₁ ⊆ P_set.biUnion (fun p => (Finset.Icc 1 X).filter (fun k => ((p ^ 2 : ℕ) : ℤ) ∣ g.eval (k : ℤ))) := by
      intro k hk
      have hm := Finset.mem_filter.mp hk
      obtain ⟨p, hp, hpz, hpc, hdvd⟩ := hm.2
      have hcop_p : Nat.Coprime p g.badMod := by
        have h1 : p ∣ (g.eval (k : ℤ)).natAbs := dvd_trans (dvd_pow_self p (by norm_num)) (Int.natCast_dvd.mp hdvd)
        exact (hcop_all (k : ℤ)).coprime_dvd_left h1
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hpz, hpc⟩, hp, hcop_p⟩,
        Finset.mem_filter.mpr ⟨hm.1, hdvd⟩⟩
    have hfib : ∀ p ∈ P_set,
        (((Finset.Icc 1 X).filter (fun k : ℕ => ((p ^ 2 : ℕ) : ℤ) ∣ g.eval (k : ℤ))).card : ℝ) ≤
        2 * ((X : ℝ) / ((p : ℝ) ^ 2) + 1) := by
      intro p hp
      have hpm := (Finset.mem_filter.mp hp).2
      have hp2_pos : 0 < p ^ 2 := pow_pos hpm.1.pos 2
      let R_p := (Finset.range (p ^ 2)).filter (fun (r : ℕ) => ((p ^ 2 : ℕ) : ℤ) ∣ g.eval (r : ℤ))
      have hR_card : R_p.card ≤ 2 := quad_roots_mod_prime_sq_le_two g hpm.1 hpm.2
      have hsub_r : (Finset.Icc 1 X).filter (fun k : ℕ => ((p ^ 2 : ℕ) : ℤ) ∣ g.eval (k : ℤ)) ⊆
          R_p.biUnion (fun r => (Finset.Icc 1 X).filter (fun k : ℕ => k % p ^ 2 = r)) := by
        intro k hk
        have hkm := Finset.mem_filter.mp hk
        refine Finset.mem_biUnion.mpr ⟨k % p ^ 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt k hp2_pos), ?_⟩,
          Finset.mem_filter.mpr ⟨hkm.1, rfl⟩⟩
        have hmod : (((k % p ^ 2 : ℕ) : ℤ) : ZMod (p ^ 2)) = ((k : ℤ) : ZMod (p ^ 2)) := by
          rw [ZMod.intCast_eq_intCast_iff]; exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq k (p ^ 2))
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hkm ⊢
        rw [g.eval_mod_eq hmod]; exact hkm.2
      have hper_r : ∀ r ∈ R_p, ((Finset.Icc 1 X).filter (fun k : ℕ => k % p ^ 2 = r)).card ≤ X / p ^ 2 + 1 := by
        intro r _
        have hinj : Set.InjOn (fun k : ℕ => k / p ^ 2) ↑((Finset.Icc 1 X).filter (fun k : ℕ => k % p ^ 2 = r)) := by
          intro k₁ h1 k₂ h2 heq
          dsimp only at heq
          have hr1 := (Finset.mem_filter.mp h1).2; have hr2 := (Finset.mem_filter.mp h2).2
          calc k₁ = p ^ 2 * (k₁ / p ^ 2) + k₁ % p ^ 2 := (Nat.div_add_mod k₁ (p ^ 2)).symm
            _ = p ^ 2 * (k₂ / p ^ 2) + k₂ % p ^ 2 := by rw [heq, hr1, hr2]
            _ = k₂ := Nat.div_add_mod k₂ (p ^ 2)
        have hmaps : ∀ k ∈ (Finset.Icc 1 X).filter (fun k : ℕ => k % p ^ 2 = r), k / p ^ 2 ∈ Finset.range (X / p ^ 2 + 1) := by
          intro k hk
          rw [Finset.mem_range, Nat.lt_succ_iff]
          exact Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
        calc ((Finset.Icc 1 X).filter (fun k : ℕ => k % p ^ 2 = r)).card
            = (((Finset.Icc 1 X).filter (fun k : ℕ => k % p ^ 2 = r)).image (fun k => k / p ^ 2)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (X / p ^ 2 + 1)).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
          _ = X / p ^ 2 + 1 := Finset.card_range _
      have hcN : ((Finset.Icc 1 X).filter (fun k : ℕ => ((p ^ 2 : ℕ) : ℤ) ∣ g.eval (k : ℤ))).card ≤ 2 * (X / p ^ 2 + 1) := by
        calc _ ≤ ∑ r ∈ R_p, ((Finset.Icc 1 X).filter (fun k : ℕ => k % p ^ 2 = r)).card :=
              (Finset.card_le_card hsub_r).trans Finset.card_biUnion_le
          _ ≤ ∑ _r ∈ R_p, (X / p ^ 2 + 1) := Finset.sum_le_sum hper_r
          _ = R_p.card * (X / p ^ 2 + 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 2 * (X / p ^ 2 + 1) := Nat.mul_le_mul_right _ hR_card
      calc (((Finset.Icc 1 X).filter _).card : ℝ) ≤ ((2 * (X / p ^ 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hcN
        _ = 2 * (((X / p ^ 2 : ℕ) : ℝ) + 1) := by push_cast; ring
        _ ≤ 2 * ((X : ℝ) / ((p : ℝ) ^ 2) + 1) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by norm_num)
            have hdiv : ((X / p ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
            simpa [Nat.cast_pow] using hdiv
    have hz_ge1 : (1 : ℝ) ≤ z := Real.one_le_rpow hX_ge1 (by norm_num)
    have hcz_ge1 : 1 ≤ ⌈z⌉₊ := Nat.one_le_iff_ne_zero.mpr (by intro h0; have := Nat.le_ceil z; rw [h0, Nat.cast_zero] at this; linarith)
    have hcard_le : (S₁.card : ℝ) ≤ ∑ p ∈ P_set, 2 * ((X : ℝ) / ((p : ℝ) ^ 2) + 1) := by
      have h1 : S₁.card ≤ ∑ p ∈ P_set, ((Finset.Icc 1 X).filter (fun (k : ℕ) => ((p ^ 2 : ℕ) : ℤ) ∣ g.eval (k : ℤ))).card :=
        (Finset.card_le_card hS₁_sub).trans Finset.card_biUnion_le
      have h1R : (S₁.card : ℝ) ≤ ∑ p ∈ P_set, (((Finset.Icc 1 X).filter (fun (k : ℕ) => ((p ^ 2 : ℕ) : ℤ) ∣ g.eval (k : ℤ))).card : ℝ) := by
        simpa only [Nat.cast_sum] using (by exact_mod_cast h1 : (S₁.card : ℝ) ≤ ((∑ p ∈ P_set, ((Finset.Icc 1 X).filter (fun (k : ℕ) => ((p ^ 2 : ℕ) : ℤ) ∣ g.eval (k : ℤ))).card : ℕ) : ℝ))
      exact h1R.trans (Finset.sum_le_sum hfib)
    have hsum_le : ∑ p ∈ P_set, 2 * ((X : ℝ) / ((p : ℝ) ^ 2) + 1) ≤
        2 * (X : ℝ) * (∑ p ∈ Finset.Icc ⌈z⌉₊ P_cut, (1 / ((p : ℝ) ^ 2))) + ∑ _p ∈ Finset.Icc ⌈z⌉₊ P_cut, (2 : ℝ) := by
      calc ∑ p ∈ P_set, 2 * ((X : ℝ) / ((p : ℝ) ^ 2) + 1)
          ≤ ∑ p ∈ Finset.Icc ⌈z⌉₊ P_cut, 2 * ((X : ℝ) / ((p : ℝ) ^ 2) + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ = ∑ p ∈ Finset.Icc ⌈z⌉₊ P_cut, (2 * (X : ℝ) * (1 / ((p : ℝ) ^ 2)) + 2) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ = 2 * (X : ℝ) * (∑ p ∈ Finset.Icc ⌈z⌉₊ P_cut, (1 / ((p : ℝ) ^ 2))) + ∑ _p ∈ Finset.Icc ⌈z⌉₊ P_cut, (2 : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
    have hinv_sum := sum_inv_sq_Icc_le (B := P_cut) hcz_ge1
    have hterm1 : 2 * (X : ℝ) * (∑ p ∈ Finset.Icc ⌈z⌉₊ P_cut, (1 / ((p : ℝ) ^ 2))) ≤ 4 * (X : ℝ) ^ (91 / 100 : ℝ) := by
      have h1 : 2 / (⌈z⌉₊ : ℝ) ≤ 2 / z := div_le_div_of_nonneg_left (by norm_num) (by linarith) (Nat.le_ceil z)
      calc 2 * (X : ℝ) * (∑ p ∈ Finset.Icc ⌈z⌉₊ P_cut, (1 / ((p : ℝ) ^ 2)))
          ≤ 2 * (X : ℝ) * (2 / z) := mul_le_mul_of_nonneg_left (hinv_sum.trans h1) (by positivity)
        _ = 4 * ((X : ℝ) / z) := by ring
        _ = 4 * (X : ℝ) ^ (3419 / 4500 : ℝ) := by
            dsimp only [z]; conv_lhs => rhs; lhs; rw [← Real.rpow_one (X : ℝ)]
            rw [← Real.rpow_sub hX_pos]; norm_num
        _ ≤ 4 * (X : ℝ) ^ (91 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)) (by norm_num)
    have hterm2 : ∑ _p ∈ Finset.Icc ⌈z⌉₊ P_cut, (2 : ℝ) ≤ 2 * (X : ℝ) ^ (91 / 100 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.Icc ⌈z⌉₊ P_cut).card ≤ P_cut := by rw [Nat.card_Icc]; omega
      calc ((Finset.Icc ⌈z⌉₊ P_cut).card : ℝ) * 2 ≤ (P_cut : ℝ) * 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by norm_num)
        _ ≤ (X : ℝ) ^ (9 / 10 : ℝ) * 2 := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by norm_num)
        _ = 2 * (X : ℝ) ^ (9 / 10 : ℝ) := by ring
        _ ≤ 2 * (X : ℝ) ^ (91 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)) (by norm_num)
    linarith only [hcard_le, hsum_le, hterm1, hterm2]
  -- Range 2 bound: dyadic pigeonhole on U/p
  have hS₂_le : (S₂.card : ℝ) ≤ ((K₀ : ℝ) + ((4 * g.disc.natAbs + 1 : ℕ) : ℝ) * (Cg : ℝ) * (2 * (Cg : ℝ) + 5)) * (X : ℝ) ^ (91 / 100 : ℝ) := by
    let S₂_lo := S₂.filter (fun k => k ≤ K₀)
    let S₂_hi := S₂.filter (fun k => K₀ < k)
    have hS₂_split : S₂.card ≤ S₂_lo.card + S₂_hi.card := by
      have hsub : S₂ ⊆ S₂_lo ∪ S₂_hi := by
        intro k hk; rw [Finset.mem_union]; by_cases h : k ≤ K₀
        · exact Or.inl (Finset.mem_filter.mpr ⟨hk, h⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hk, by omega⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hlo_card : S₂_lo.card ≤ K₀ := by
      have hsub : S₂_lo ⊆ Finset.Icc 1 K₀ := fun k hk =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1).1,
          (Finset.mem_filter.mp hk).2⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    let M_max : ℕ := ⌊(Cg : ℝ) * (X : ℝ) ^ (2 / 10 : ℝ)⌋₊
    let J_max : ℕ := Nat.log 2 (Cg * X) + 1
    let cell : ℕ → ℕ → Finset ℕ := fun m j =>
      S₂_hi.filter (fun k => ∃ p : ℕ, p.Prime ∧ 2 ^ j ≤ p ∧ p < 2 ^ (j + 1) ∧ (g.eval (k : ℤ)).natAbs = m * p ^ 2)
    have hS₂_hi_sub : S₂_hi ⊆ (Finset.Icc 1 M_max ×ˢ Finset.range J_max).biUnion (fun q => cell q.1 q.2) := by
      intro k hk
      have hkm := Finset.mem_filter.mp hk
      have hS2m := Finset.mem_filter.mp hkm.1
      have hkI := Finset.mem_Icc.mp hS2m.1
      obtain ⟨p, hp, hpc, hdvd⟩ := hS2m.2
      have hne0 : g.eval (k : ℤ) ≠ 0 := by
        intro h0
        have hid := g.four_mul_a_mul_eval (k : ℤ)
        rw [h0, mul_zero] at hid
        exact g.hdisc (2 * (g.a : ℤ) * (k : ℤ) + g.b) (by unfold QuadPoly.disc at hid; linarith)
      have hval_le : (g.eval (k : ℤ)).natAbs ≤ Cg * X ^ 2 := by
        have h1 : (g.eval (k : ℤ)).natAbs ≤ g.a * k ^ 2 + g.b.natAbs * k + g.c.natAbs := by
          have ha : ((g.a : ℤ) * (k : ℤ) ^ 2).natAbs = g.a * k ^ 2 := by
            rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow, Int.natAbs_natCast]
          have hb : (g.b * (k : ℤ)).natAbs = g.b.natAbs * k := by
            rw [Int.natAbs_mul, Int.natAbs_natCast]
          unfold QuadPoly.eval
          calc ((g.a : ℤ) * (k : ℤ) ^ 2 + g.b * (k : ℤ) + g.c).natAbs
              ≤ ((g.a : ℤ) * (k : ℤ) ^ 2 + g.b * (k : ℤ)).natAbs + g.c.natAbs := Int.natAbs_add_le _ _
            _ ≤ ((g.a : ℤ) * (k : ℤ) ^ 2).natAbs + (g.b * (k : ℤ)).natAbs + g.c.natAbs := by
                have := Int.natAbs_add_le ((g.a : ℤ) * (k : ℤ) ^ 2) (g.b * (k : ℤ)); omega
            _ = g.a * k ^ 2 + g.b.natAbs * k + g.c.natAbs := by rw [ha, hb]
        have hk2 : k ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hkI.2 2
        have hkX2 : k ≤ X ^ 2 := hkI.2.trans (by rw [sq]; exact Nat.le_mul_of_pos_right X (by omega))
        have h1X2 : 1 ≤ X ^ 2 := by rw [sq]; exact Nat.mul_pos (by omega) (by omega)
        have ht1 : g.a * k ^ 2 ≤ g.a * X ^ 2 := Nat.mul_le_mul_left _ hk2
        have ht2 : g.b.natAbs * k ≤ g.b.natAbs * X ^ 2 := Nat.mul_le_mul_left _ hkX2
        have ht3 : g.c.natAbs ≤ g.c.natAbs * X ^ 2 := Nat.le_mul_of_pos_right _ h1X2
        have hsum : g.a * X ^ 2 + g.b.natAbs * X ^ 2 + g.c.natAbs * X ^ 2 ≤ Cg * X ^ 2 := by
          dsimp only [Cg]; nlinarith
        omega
      have hp2_dvd : p ^ 2 ∣ (g.eval (k : ℤ)).natAbs := Int.natCast_dvd.mp hdvd
      obtain ⟨m, hm_eq⟩ := hp2_dvd
      have hm_pos : 1 ≤ m := by
        by_contra h0; have : m = 0 := by omega
        rw [this, mul_zero] at hm_eq; exact hne0 (Int.natAbs_eq_zero.mp hm_eq)
      have hp_gt : (X : ℝ) ^ (9 / 10 : ℝ) < (p : ℝ) := by
        have h1 := Nat.lt_floor_add_one ((X : ℝ) ^ (9 / 10 : ℝ))
        have h2 : (P_cut : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (by omega : P_cut + 1 ≤ p)
        linarith
      have hm_le : m ≤ M_max := by
        refine Nat.le_floor ?_
        have hmp2 : (m : ℝ) * ((X : ℝ) ^ (9 / 10 : ℝ)) ^ 2 ≤ (Cg : ℝ) * (X : ℝ) ^ 2 := by
          have h1 : (m : ℝ) * (p : ℝ) ^ 2 ≤ (Cg : ℝ) * (X : ℝ) ^ 2 := by
            have hcast : ((p ^ 2 * m : ℕ) : ℝ) ≤ ((Cg * X ^ 2 : ℕ) : ℝ) := by
              exact_mod_cast (hm_eq ▸ hval_le)
            push_cast at hcast; linarith
          have h2 : ((X : ℝ) ^ (9 / 10 : ℝ)) ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hp_gt.le 2
          nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
        have hpow : ((X : ℝ) ^ (9 / 10 : ℝ)) ^ 2 = (X : ℝ) ^ (18 / 10 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
        rw [hpow] at hmp2
        have hmul_eq : ((Cg : ℝ) * (X : ℝ) ^ (2 / 10 : ℝ)) * (X : ℝ) ^ (18 / 10 : ℝ) = (Cg : ℝ) * (X : ℝ) ^ 2 := by
          rw [mul_assoc, ← Real.rpow_add hX_pos]; norm_num
        have hdiv : (m : ℝ) * (X : ℝ) ^ (18 / 10 : ℝ) ≤ ((Cg : ℝ) * (X : ℝ) ^ (2 / 10 : ℝ)) * (X : ℝ) ^ (18 / 10 : ℝ) := by
          linarith
        exact le_of_mul_le_mul_right hdiv (by positivity)
      have hp_le_CgX : p ≤ Cg * X := by
        have hp2_le : p ^ 2 ≤ (Cg * X) ^ 2 := by
          have h1 : p ^ 2 ≤ Cg * X ^ 2 := (Nat.le_mul_of_pos_right _ hm_pos).trans (hm_eq ▸ hval_le)
          have h2 : Cg * X ^ 2 ≤ Cg ^ 2 * X ^ 2 := Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.le_mul_of_pos_right Cg hCg1)
          simpa [mul_pow] using h1.trans h2
        by_contra hlt
        have : (Cg * X) ^ 2 < p ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
        omega
      have hj_lt : Nat.log 2 p < J_max := Nat.lt_succ_of_le (Nat.log_mono_right hp_le_CgX)
      refine Finset.mem_biUnion.mpr ⟨(m, Nat.log 2 p),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, Finset.mem_range.mpr hj_lt⟩,
        Finset.mem_filter.mpr ⟨hk, p, hp, Nat.pow_log_le_self 2 hp.ne_zero,
          Nat.lt_pow_succ_log_self (by norm_num) p, by rw [hm_eq, mul_comm]⟩⟩
    -- Pigeonhole bound per cell (m, j): card ≤ 4 * g.disc.natAbs + 1
    have hcell_card : ∀ q ∈ Finset.Icc 1 M_max ×ˢ Finset.range J_max,
        (cell q.1 q.2).card ≤ 4 * g.disc.natAbs + 1 := by
      intro q hq
      have hm1 : 1 ≤ q.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hq).1).1
      set P : ℕ := 2 ^ q.2
      have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ P)
      let p_of : ℕ → ℕ := fun k =>
        if h : ∃ p : ℕ, p.Prime ∧ P ≤ p ∧ p < 2 * P ∧ (g.eval (k : ℤ)).natAbs = q.1 * p ^ 2 then h.choose else 1
      let U_of : ℕ → ℤ := fun k => 2 * (g.a : ℤ) * (k : ℤ) + g.b
      let f : ℕ → ℝ := fun k => (U_of k : ℝ) / (p_of k : ℝ)
      have hcell_prop : ∀ k ∈ cell q.1 q.2,
          (p_of k).Prime ∧ P ≤ p_of k ∧ p_of k < 2 * P ∧ (g.eval (k : ℤ)).natAbs = q.1 * (p_of k) ^ 2 ∧
          0 < U_of k ∧ g.eval (k : ℤ) = ((q.1 * (p_of k) ^ 2 : ℕ) : ℤ) := by
        intro k hk
        have hm := Finset.mem_filter.mp hk
        have hhi := (Finset.mem_filter.mp hm.1).2
        have hex : ∃ p : ℕ, p.Prime ∧ P ≤ p ∧ p < 2 * P ∧ (g.eval (k : ℤ)).natAbs = q.1 * p ^ 2 := by
          obtain ⟨p, h1, h2, h3, h4⟩ := hm.2
          exact ⟨p, h1, h2, by simpa [P, pow_succ, mul_comm] using h3, h4⟩
        have hspec := hex.choose_spec
        have hp_eq : p_of k = hex.choose := dif_pos hex
        rw [← hp_eq] at hspec
        have hU_gt : (g.disc.natAbs : ℤ) + 1 < U_of k := by
          dsimp only [U_of, K₀] at hhi ⊢
          have ha1 := g.ha
          have hhiZ : (g.b.natAbs : ℤ) + (g.disc.natAbs : ℤ) + 2 < (k : ℤ) := by exact_mod_cast hhi
          have hb_le : -g.b ≤ (g.b.natAbs : ℤ) := (neg_le_abs g.b).trans (by rw [Int.abs_eq_natAbs])
          have h1 : (2 : ℤ) * (k : ℤ) ≤ 2 * (g.a : ℤ) * (k : ℤ) := by nlinarith
          linarith
        have hU_pos : 0 < U_of k := by omega
        have heval_pos : 0 < g.eval (k : ℤ) := by
          have hid := g.four_mul_a_mul_eval (k : ℤ)
          have hd_le : g.disc ≤ (g.disc.natAbs : ℤ) := le_abs_self g.disc |>.trans (by rw [Int.abs_eq_natAbs])
          have hsq : g.disc < (U_of k) ^ 2 := by nlinarith
          have ha_pos : (0 : ℤ) < 4 * (g.a : ℤ) := by have := g.ha; omega
          nlinarith
        have heval_eq : g.eval (k : ℤ) = ((q.1 * (p_of k) ^ 2 : ℕ) : ℤ) := by
          rw [← hspec.2.2.2, Int.natAbs_of_nonneg heval_pos.le]
        exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2, hU_pos, heval_eq⟩
      have hball : ∀ k ∈ cell q.1 q.2, |f k - Real.sqrt ((4 * g.a * q.1 : ℕ) : ℝ)| ≤ (g.disc.natAbs : ℝ) / (2 * (P : ℝ) ^ 2) := by
        intro k hk
        obtain ⟨hpr, hP_le, _, _, hU_pos, heval_eq⟩ := hcell_prop k hk
        have hp_pos : (0 : ℝ) < (p_of k : ℝ) := by exact_mod_cast hpr.pos
        have hsq_id : (f k) ^ 2 - ((4 * g.a * q.1 : ℕ) : ℝ) = (g.disc : ℝ) / ((p_of k : ℝ) ^ 2) := by
          have hid := g.four_mul_a_mul_eval (k : ℤ)
          rw [heval_eq] at hid
          have hidR : ((4 * g.a * q.1 : ℕ) : ℝ) * (p_of k : ℝ) ^ 2 = (U_of k : ℝ) ^ 2 - (g.disc : ℝ) := by
            have : (4 * (g.a : ℤ) * ((q.1 * (p_of k) ^ 2 : ℕ) : ℤ) : ℤ) = (U_of k) ^ 2 - g.disc := hid
            have hR : ((4 * (g.a : ℤ) * ((q.1 * (p_of k) ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) = (((U_of k) ^ 2 - g.disc : ℤ) : ℝ) := by
              exact_mod_cast this
            push_cast at hR ⊢; linarith
          dsimp only [f]; field_simp [hp_pos.ne']; linarith
        have hfac : (f k - Real.sqrt ((4 * g.a * q.1 : ℕ) : ℝ)) * (f k + Real.sqrt ((4 * g.a * q.1 : ℕ) : ℝ)) =
            (g.disc : ℝ) / ((p_of k : ℝ) ^ 2) := by
          have h1 : (f k - Real.sqrt ((4 * g.a * q.1 : ℕ) : ℝ)) * (f k + Real.sqrt ((4 * g.a * q.1 : ℕ) : ℝ)) =
              (f k) ^ 2 - (Real.sqrt ((4 * g.a * q.1 : ℕ) : ℝ)) ^ 2 := by ring
          rw [h1, Real.sq_sqrt (by positivity), hsq_id]
        have hsum_ge2 : (2 : ℝ) ≤ f k + Real.sqrt ((4 * g.a * q.1 : ℕ) : ℝ) := by
          have hf_pos : 0 < f k := div_pos (by exact_mod_cast hU_pos) hp_pos
          have hsq2 : (2 : ℝ) ≤ Real.sqrt ((4 * g.a * q.1 : ℕ) : ℝ) := by
            rw [Real.le_sqrt (by norm_num) (by positivity)]
            have : 4 ≤ 4 * g.a * q.1 := by have := g.ha; nlinarith
            exact_mod_cast this
          linarith
        have habs_eq := congrArg abs hfac
        rw [abs_mul, abs_of_pos (by linarith : 0 < f k + Real.sqrt ((4 * g.a * q.1 : ℕ) : ℝ)),
          abs_div, abs_of_pos (sq_pos_of_pos hp_pos), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at habs_eq
        have hdiv : |f k - Real.sqrt ((4 * g.a * q.1 : ℕ) : ℝ)| =
            (g.disc.natAbs : ℝ) / ((p_of k : ℝ) ^ 2 * (f k + Real.sqrt ((4 * g.a * q.1 : ℕ) : ℝ))) := by
          rw [eq_div_iff (by positivity), mul_comm ((p_of k : ℝ) ^ 2), ← mul_assoc, habs_eq]
          field_simp [hp_pos.ne']
        rw [hdiv]
        refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
        have hp2_ge : (P : ℝ) ^ 2 ≤ (p_of k : ℝ) ^ 2 := pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hP_le) 2
        nlinarith
      have hsep : ∀ k₁ ∈ cell q.1 q.2, ∀ k₂ ∈ cell q.1 q.2, k₁ ≠ k₂ → 1 / (4 * (P : ℝ) ^ 2) ≤ |f k₁ - f k₂| := by
        intro k₁ hk₁ k₂ hk₂ hne
        obtain ⟨hpr₁, _, hp₁_lt, hval₁, _, heval₁⟩ := hcell_prop k₁ hk₁
        obtain ⟨hpr₂, _, hp₂_lt, hval₂, _, heval₂⟩ := hcell_prop k₂ hk₂
        have hnum_ne : U_of k₁ * (p_of k₂ : ℤ) - U_of k₂ * (p_of k₁ : ℤ) ≠ 0 := by
          intro h0
          have heq_mul : U_of k₁ * (p_of k₂ : ℤ) = U_of k₂ * (p_of k₁ : ℤ) := sub_eq_zero.mp h0
          have hp1_dvd : (p_of k₁ : ℤ) ∣ U_of k₁ * (p_of k₂ : ℤ) := ⟨U_of k₂, by linarith⟩
          have hp1_not_U : ¬((p_of k₁ : ℤ) ∣ U_of k₁) := by
            intro hdU
            have hid := g.four_mul_a_mul_eval (k₁ : ℤ)
            have hp1_e : (p_of k₁ : ℤ) ∣ g.eval (k₁ : ℤ) := by
              rw [heval₁]; push_cast; exact ⟨(q.1 : ℤ) * (p_of k₁ : ℤ), by ring⟩
            have hp1_disc : (p_of k₁ : ℤ) ∣ g.disc := by
              have h1 : (p_of k₁ : ℤ) ∣ (U_of k₁) ^ 2 - 4 * (g.a : ℤ) * g.eval (k₁ : ℤ) :=
                dvd_sub (dvd_pow hdU (by norm_num)) (dvd_mul_of_dvd_right hp1_e _)
              have h2 : g.disc = (U_of k₁) ^ 2 - 4 * (g.a : ℤ) * g.eval (k₁ : ℤ) := by linarith
              rwa [h2]
            have hcop := hcop_all (k₁ : ℤ)
            have hd1 : p_of k₁ ∣ (g.eval (k₁ : ℤ)).natAbs := Int.natCast_dvd.mp hp1_e
            have hd2 : p_of k₁ ∣ g.badMod := dvd_trans (Int.natCast_dvd.mp hp1_disc) (by unfold QuadPoly.badMod; exact dvd_mul_left _ _)
            exact hpr₁.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
          have hp1_primeZ : Prime (p_of k₁ : ℤ) := Nat.prime_iff_prime_int.mp hpr₁
          have hp1_dvd_p2 : p_of k₁ ∣ p_of k₂ :=
            Int.natCast_dvd_natCast.mp ((hp1_primeZ.dvd_or_dvd hp1_dvd).resolve_left hp1_not_U)
          have hp_eq : p_of k₁ = p_of k₂ := (Nat.prime_dvd_prime_iff_eq hpr₁ hpr₂).mp hp1_dvd_p2
          rw [hp_eq] at heq_mul
          have hU_eq : U_of k₁ = U_of k₂ := mul_right_cancel₀ (by exact_mod_cast hpr₂.ne_zero) heq_mul
          have ha_ne : (2 * (g.a : ℤ)) ≠ 0 := by have := g.ha; omega
          have hk_eq : (k₁ : ℤ) = (k₂ : ℤ) := mul_left_cancel₀ ha_ne (by dsimp only [U_of] at hU_eq; linarith)
          exact hne (Int.ofNat.inj hk_eq)
        have hp1_pos : (0 : ℝ) < (p_of k₁ : ℝ) := by exact_mod_cast hpr₁.pos
        have hp2_pos : (0 : ℝ) < (p_of k₂ : ℝ) := by exact_mod_cast hpr₂.pos
        have hdiff_eq : f k₁ - f k₂ =
            ((U_of k₁ * (p_of k₂ : ℤ) - U_of k₂ * (p_of k₁ : ℤ) : ℤ) : ℝ) / ((p_of k₁ : ℝ) * (p_of k₂ : ℝ)) := by
          dsimp only [f]; push_cast; field_simp [hp1_pos.ne', hp2_pos.ne']
        rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hp1_pos hp2_pos)]
        have hnum_ge1 : (1 : ℝ) ≤ |((U_of k₁ * (p_of k₂ : ℤ) - U_of k₂ * (p_of k₁ : ℤ) : ℤ) : ℝ)| := by
          have : (1 : ℤ) ≤ |U_of k₁ * (p_of k₂ : ℤ) - U_of k₂ * (p_of k₁ : ℤ)| := Int.one_le_abs hnum_ne
          exact_mod_cast this
        have hden_le : (p_of k₁ : ℝ) * (p_of k₂ : ℝ) ≤ 4 * (P : ℝ) ^ 2 := by
          have h1 : (p_of k₁ : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hp₁_lt.le
          have h2 : (p_of k₂ : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hp₂_lt.le
          nlinarith
        exact div_le_div₀ (by norm_num) hnum_ge1 (mul_pos hp1_pos hp2_pos) hden_le
      have hpack := card_le_of_separated_in_Icc (cell q.1 q.2) f
        (c := Real.sqrt ((4 * g.a * q.1 : ℕ) : ℝ))
        (R := (g.disc.natAbs : ℝ) / (2 * (P : ℝ) ^ 2))
        (δ := 1 / (4 * (P : ℝ) ^ 2)) (by positivity) (by positivity) hball hsep
      have hrat : 2 * ((g.disc.natAbs : ℝ) / (2 * (P : ℝ) ^ 2)) / (1 / (4 * (P : ℝ) ^ 2)) = ((4 * g.disc.natAbs : ℕ) : ℝ) := by
        push_cast; field_simp [hP_pos.ne']
      rw [hrat, Nat.floor_natCast] at hpack
      exact hpack
    have hhi_card : (S₂_hi.card : ℝ) ≤ ((4 * g.disc.natAbs + 1 : ℕ) : ℝ) * (Cg : ℝ) * (2 * (Cg : ℝ) + 5) * (X : ℝ) ^ (91 / 100 : ℝ) := by
      have hcN : S₂_hi.card ≤ (M_max * J_max) * (4 * g.disc.natAbs + 1) := by
        calc S₂_hi.card ≤ ∑ q ∈ Finset.Icc 1 M_max ×ˢ Finset.range J_max, (cell q.1 q.2).card :=
              (Finset.card_le_card hS₂_hi_sub).trans Finset.card_biUnion_le
          _ ≤ ∑ _q ∈ Finset.Icc 1 M_max ×ˢ Finset.range J_max, (4 * g.disc.natAbs + 1) := Finset.sum_le_sum hcell_card
          _ = (Finset.Icc 1 M_max ×ˢ Finset.range J_max).card * (4 * g.disc.natAbs + 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ = (M_max * J_max) * (4 * g.disc.natAbs + 1) := by
              rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Finset.card_range]
      have hJ_le : (J_max : ℝ) ≤ (2 * (Cg : ℝ) + 5) * (X : ℝ) ^ (1 / 2 : ℝ) := by
        have hpow : (2 : ℝ) ^ (Nat.log 2 (Cg * X)) ≤ (Cg : ℝ) * (X : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by positivity)
        have hlog_le : (Nat.log 2 (Cg * X) : ℝ) * Real.log 2 ≤ Real.log ((Cg : ℝ) * (X : ℝ)) := by
          have := Real.log_le_log (by positivity) hpow; rwa [Real.log_pow] at this
        have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hlog_CgX : Real.log ((Cg : ℝ) * (X : ℝ)) ≤ ((Cg : ℝ) + 2) * (X : ℝ) ^ (1 / 2 : ℝ) := by
          have h1 : Real.log ((Cg : ℝ) * (X : ℝ)) = Real.log (Cg : ℝ) + Real.log (X : ℝ) :=
            Real.log_mul (by positivity) hX_pos.ne'
          have h2 : Real.log (Cg : ℝ) ≤ (Cg : ℝ) := by linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (Cg : ℝ))]
          have h3 : Real.log (X : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
            have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hX_pos)
            rw [Real.log_sqrt hX_pos.le, Real.sqrt_eq_rpow] at hsq; linarith
          have hX12 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
          have hCgR : (1 : ℝ) ≤ (Cg : ℝ) := by exact_mod_cast hCg1
          nlinarith
        have h1 : (J_max : ℝ) = (Nat.log 2 (Cg * X) : ℝ) + 1 := by dsimp only [J_max]; push_cast; rfl
        have hX12 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
        nlinarith
      have hM_le : (M_max : ℝ) ≤ (Cg : ℝ) * (X : ℝ) ^ (2 / 10 : ℝ) := Nat.floor_le (by positivity)
      calc (S₂_hi.card : ℝ) ≤ (((M_max * J_max) * (4 * g.disc.natAbs + 1) : ℕ) : ℝ) := by exact_mod_cast hcN
        _ = ((4 * g.disc.natAbs + 1 : ℕ) : ℝ) * ((M_max : ℝ) * (J_max : ℝ)) := by push_cast; ring
        _ ≤ ((4 * g.disc.natAbs + 1 : ℕ) : ℝ) * (((Cg : ℝ) * (X : ℝ) ^ (2 / 10 : ℝ)) * ((2 * (Cg : ℝ) + 5) * (X : ℝ) ^ (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hM_le hJ_le (by positivity) (by positivity)) (by positivity)
        _ = ((4 * g.disc.natAbs + 1 : ℕ) : ℝ) * (Cg : ℝ) * (2 * (Cg : ℝ) + 5) * ((X : ℝ) ^ (2 / 10 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = ((4 * g.disc.natAbs + 1 : ℕ) : ℝ) * (Cg : ℝ) * (2 * (Cg : ℝ) + 5) * (X : ℝ) ^ (7 / 10 : ℝ) := by
            rw [← Real.rpow_add hX_pos]; norm_num
        _ ≤ ((4 * g.disc.natAbs + 1 : ℕ) : ℝ) * (Cg : ℝ) * (2 * (Cg : ℝ) + 5) * (X : ℝ) ^ (91 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)) (by positivity)
    have hX91 : (1 : ℝ) ≤ (X : ℝ) ^ (91 / 100 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
    have hS₂_R : (S₂.card : ℝ) ≤ (S₂_lo.card : ℝ) + (S₂_hi.card : ℝ) := by exact_mod_cast hS₂_split
    have hlo_R : (S₂_lo.card : ℝ) ≤ (K₀ : ℝ) * (X : ℝ) ^ (91 / 100 : ℝ) :=
      (by exact_mod_cast hlo_card : (S₂_lo.card : ℝ) ≤ (K₀ : ℝ)).trans (le_mul_of_one_le_right (by positivity) hX91)
    linarith
  have hS_all_R : (S_all.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
  dsimp only [C_big]
  linarith [show (0 : ℝ) ≤ (X : ℝ) ^ (91 / 100 : ℝ) by positivity]

end Iwaniec1978
