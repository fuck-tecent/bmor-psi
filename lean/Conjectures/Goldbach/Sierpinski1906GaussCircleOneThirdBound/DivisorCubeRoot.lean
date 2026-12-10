import Conjectures.Goldbach.Sierpinski1906GaussCircleOneThirdBound.DyadicDivisorEstimates

/- Adapted from the AnalyticNumberTheory project by lixiang90, AnalyticNumberTheory.DivisorProblems.DivisorCubeRoot. Apache License 2.0. -/

noncomputable section

open Finset

namespace Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

theorem sum_Icc_inv_sqrt_le (K : ℕ) :
    ∑ n ∈ Icc 1 K, (Real.sqrt (n : ℝ))⁻¹ ≤ 2 * Real.sqrt K :=
  Sierpinski1906GaussCircleOneThirdBoundAux.AnalyticTools.Summation.sum_Icc_inv_sqrt_le K

theorem sum_Ioc_inv_mul_sqrt_le {K H : ℕ} (hK : 1 ≤ K) (hKH : K ≤ H) :
    ∑ n ∈ Ioc K H, 1 / ((n : ℝ) * Real.sqrt n) ≤ 2 / Real.sqrt K - 2 / Real.sqrt H := by
  induction H, hKH using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ioc_succ_top hm]
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (hK.trans hm)
    let a := Real.sqrt ((m + 1 : ℕ) : ℝ)
    let b := Real.sqrt (m : ℝ)
    have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
    have hb : 0 < b := Real.sqrt_pos.2 hm'
    have hab : b ≤ a := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
    have ha2 : a ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have hb2 : b ^ 2 = (m : ℝ) := Real.sq_sqrt hm'.le
    have hstep : 1 / (((m + 1 : ℕ) : ℝ) * a) ≤ 2 / b - 2 / a := by
      rw [← ha2]
      have hdiff : (a - b) * (a + b) = 1 := by
        push_cast at ha2
        nlinarith only [ha2, hb2]
      field_simp [ha.ne', hb.ne']
      nlinarith only [show 0 ≤ (a - b) * ((a - b) * (2 * a + b)) by positivity,
        congrArg (fun r : ℝ => r * b) hdiff, sub_nonneg.mpr hab]
    change _ + 1 / (((m + 1 : ℕ) : ℝ) * a) ≤ 2 / Real.sqrt K - 2 / a
    change _ ≤ 2 / Real.sqrt K - 2 / b at ih
    linarith only [ih, hstep]

theorem sum_smoothed_frequencies_le {K H : ℕ} (hK : 1 ≤ K) (hKH : K ≤ H)
    {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    (∑ n ∈ Icc 1 H, (K : ℝ) * min 2 (2 * Real.pi * n / K) *
      (U * Real.sqrt n + V / Real.sqrt n) / (n : ℝ) ^ 2) ≤
      U * ((4 * Real.pi + 4) * Real.sqrt K) + V * (6 * Real.pi) := by
  let w (n : ℕ) := (K : ℝ) * min 2 (2 * Real.pi * n / K)
  let f (n : ℕ) := w n * Real.sqrt n / (n : ℝ) ^ 2
  let g (n : ℕ) := w n / Real.sqrt n / (n : ℝ) ^ 2
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hw (n : ℕ) : w n ≤ 2 * Real.pi * n := by
    calc w n ≤ K * (2 * Real.pi * n / K) := mul_le_mul_of_nonneg_left (min_le_right ..) hKpos.le
         _ = _ := by field_simp
  have hfsmall (n : ℕ) (hn : 1 ≤ n) : f n ≤ 2 * Real.pi * (Real.sqrt n)⁻¹ := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hs := Real.sq_sqrt hn0.le
    calc f n ≤ (2 * Real.pi * n) * Real.sqrt n / (n : ℝ) ^ 2 := by
           dsimp only [f]; gcongr; exact hw n
         _ = _ := by field_simp; exact hs
  have hflarge (n : ℕ) (hn : 1 ≤ n) : f n ≤ (2 * K) * (1 / ((n : ℝ) * Real.sqrt n)) := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hs := Real.sq_sqrt hn0.le
    calc f n ≤ ((K : ℝ) * 2) * Real.sqrt n / (n : ℝ) ^ 2 := by
           dsimp only [f, w]; gcongr; exact min_le_left ..
         _ = _ := by field_simp; exact hs
  have hg (n : ℕ) (hn : 1 ≤ n) : g n ≤ (2 * Real.pi) * (1 / ((n : ℝ) * Real.sqrt n)) := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc g n ≤ (2 * Real.pi * n) / Real.sqrt n / (n : ℝ) ^ 2 := by
           dsimp only [g]; gcongr; exact hw n
         _ = _ := by field_simp
  have hsplit : (∑ n ∈ Icc 1 K, f n) + ∑ n ∈ Ioc K H, f n = ∑ n ∈ Icc 1 H, f n := by
    simpa only [← Icc_add_one_left_eq_Ioc, zero_add] using sum_Ioc_consecutive f (Nat.zero_le K) hKH
  have hf1 : (∑ n ∈ Icc 1 K, f n) ≤ 2 * Real.pi * (2 * Real.sqrt K) := by
    calc _ ≤ ∑ n ∈ Icc 1 K, 2 * Real.pi * (Real.sqrt n)⁻¹ :=
           sum_le_sum fun n hn => hfsmall n (mem_Icc.mp hn).1
         _ ≤ _ := by rw [← mul_sum]; gcongr; exact sum_Icc_inv_sqrt_le K
  have hf2 : (∑ n ∈ Ioc K H, f n) ≤ 4 * Real.sqrt K := by
    calc _ ≤ ∑ n ∈ Ioc K H, (2 * K : ℝ) * (1 / ((n : ℝ) * Real.sqrt n)) :=
           sum_le_sum fun n hn => hflarge n (hK.trans (mem_Ioc.mp hn).1.le)
         _ ≤ (2 * K : ℝ) * (2 / Real.sqrt K) := by
           rw [← mul_sum]
           gcongr
           exact (sum_Ioc_inv_mul_sqrt_le hK hKH).trans (sub_le_self _ (by positivity))
         _ = _ := by field_simp; nlinarith only [Real.sq_sqrt hKpos.le]
  have hf : ∑ n ∈ Icc 1 H, f n ≤ (4 * Real.pi + 4) * Real.sqrt K := by
    rw [← hsplit]
    linarith only [hf1, hf2]
  have hg' : ∑ n ∈ Icc 1 H, g n ≤ 6 * Real.pi := by
    calc _ ≤ ∑ n ∈ Icc 1 H, 2 * Real.pi * (1 / ((n : ℝ) * Real.sqrt n)) :=
           sum_le_sum fun n hn => hg n (mem_Icc.mp hn).1
         _ ≤ (2 * Real.pi) * 3 := by
           rw [← mul_sum]
           gcongr
           rw [← add_sum_Ioc_eq_sum_Icc (hK.trans hKH)]
           have htail := sum_Ioc_inv_mul_sqrt_le (K := 1) le_rfl (hK.trans hKH)
           norm_num at htail ⊢
           linarith only [htail, show (0 : ℝ) ≤ 2 / Real.sqrt H by positivity]
         _ = _ := by ring
  calc _ = U * (∑ n ∈ Icc 1 H, f n) + V * ∑ n ∈ Icc 1 H, g n := by
         rw [mul_sum, mul_sum, ← sum_add_distrib]
         exact sum_congr rfl fun n _ => by dsimp [f, g, w]; ring
       _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hf hU) (mul_le_mul_of_nonneg_left hg' hV)

end Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
