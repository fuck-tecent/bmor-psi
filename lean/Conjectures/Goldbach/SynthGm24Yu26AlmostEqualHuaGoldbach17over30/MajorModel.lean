import Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30.Base
import Conjectures.Goldbach.MontgomeryVaughan1975TruncatedSingularSeriesTail
import Conjectures.Goldbach.Weyl1916PolynomialExponentialSumInequality

open Finset MeasureTheory
open scoped Classical

noncomputable section

namespace YuAlmostEqual

private theorem wave_conj (x : ℝ) : starRingEnd ℂ (wave x) = wave (-x) := by
  unfold wave
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private theorem centered_orthogonality (k : ℤ) :
    (∫ β in (-(1 / 2 : ℝ))..(1 / 2), wave ((k : ℝ) * β)) =
      if k = 0 then (1 : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    norm_num [wave, intervalIntegral.integral_const, smul_eq_mul]
  rw [if_neg hk]
  let c : ℂ := (↑(2 * Real.pi * (k : ℝ)) : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    unfold c
    apply mul_ne_zero _ Complex.I_ne_zero
    exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (Int.cast_ne_zero.mpr hk : (k : ℝ) ≠ 0)
  have hphase (β : ℝ) : wave ((k : ℝ) * β) = Complex.exp (c * (β : ℂ)) := by
    unfold c wave
    congr 1
    push_cast
    ring
  simp_rw [hphase]
  rw [integral_exp_mul_complex hc]
  have hequal : wave ((k : ℝ) * (1 / 2)) = wave ((k : ℝ) * (-(1 / 2))) := by
    rw [show (k : ℝ) * (1 / 2) = (k : ℝ) * (-(1 / 2)) + (k : ℝ) by ring,
      wave_add, wave_int, mul_one]
  rw [hphase, hphase] at hequal
  rw [hequal, sub_self, zero_div]

private def modelIntegrand (L R v : ℕ) (β : ℝ) : ℂ :=
  modelSum L R β ^ 2 * wave (-(v : ℝ) * β)

private def modelCoefficient (L R v : ℕ) (Δ : ℝ) : ℂ :=
  ∫ β in -Δ..Δ, modelIntegrand L R v β

private theorem modelIntegrand_continuous (L R v : ℕ) : Continuous (modelIntegrand L R v) := by
  unfold modelIntegrand
  exact ((continuous_modelSum L R).pow 2).mul
    (continuous_wave.comp (continuous_const.mul continuous_id))

private theorem modelIntegrand_neg (L R v : ℕ) (β : ℝ) :
    modelIntegrand L R v (-β) = starRingEnd ℂ (modelIntegrand L R v β) := by
  unfold modelIntegrand
  rw [map_mul, map_pow, wave_conj, mul_neg]
  have hmodel : modelSum L R (-β) = starRingEnd ℂ (modelSum L R β) := by
    unfold modelSum
    rw [map_sum]
    simp_rw [wave_conj, mul_neg]
  rw [hmodel]

private theorem modelCoefficient_im (L R v : ℕ) (Δ : ℝ) :
    (modelCoefficient L R v Δ).im = 0 := by
  unfold modelCoefficient
  have h := intervalIntegral.integral_comp_neg (a := -Δ) (b := Δ)
    (f := modelIntegrand L R v)
  simp_rw [neg_neg, modelIntegrand_neg] at h
  have hc := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
    ((modelIntegrand_continuous L R v).intervalIntegrable (-Δ) Δ)
  change (∫ β in -Δ..Δ, starRingEnd ℂ (modelIntegrand L R v β)) =
    starRingEnd ℂ (∫ β in -Δ..Δ, modelIntegrand L R v β) at hc
  have hh := congrArg Complex.im (hc.symm.trans h)
  simp only [Complex.conj_im] at hh
  linarith

private theorem modelCoefficient_full (L R v : ℕ) :
    modelCoefficient L R v (1 / 2) =
      ∑ x ∈ Ioc L R, ∑ y ∈ Ioc L R, if x + y = v then (1 : ℂ) else 0 := by
  have hexpand (β : ℝ) : modelIntegrand L R v β =
      ∑ x ∈ Ioc L R, ∑ y ∈ Ioc L R, wave (((x : ℤ) + y - v : ℤ) * β) := by
    unfold modelIntegrand modelSum
    rw [pow_two, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← wave_add, ← wave_add]
    congr 1
    push_cast
    ring
  unfold modelCoefficient
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [centered_orthogonality]
      have heq : ((x : ℤ) + y - v : ℤ) = 0 ↔ x + y = v := by omega
      by_cases h : x + y = v
      · simp [h, (heq.mpr h)]
      · simp [h, (mt heq.mp h)]
    · intro y _
      exact (continuous_wave.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  · intro x _
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ fun y _ =>
      continuous_wave.comp (continuous_const.mul continuous_id)

private theorem modelCoefficient_full_lower {N U v : ℕ} (hUN : U ≤ N)
    (hlo : 2 * N - U ≤ v) (hhi : v ≤ 2 * N) :
    (U : ℝ) - 1 ≤ (modelCoefficient (N - U) (N + U) v (1 / 2)).re := by
  rw [modelCoefficient_full]
  simp only [Complex.re_sum]
  let f : ℕ → ℕ → ℝ := fun x y => (if x + y = v then (1 : ℂ) else 0).re
  change (U : ℝ) - 1 ≤ ∑ x ∈ Ioc (N - U) (N + U), ∑ y ∈ Ioc (N - U) (N + U), f x y
  have hnonneg (x y : ℕ) : 0 ≤ f x y := by
    unfold f
    split_ifs <;> simp
  have hsub : Ioc (N - U) (N - 1) ⊆ Ioc (N - U) (N + U) := by
    intro x hx
    simp only [mem_Ioc] at hx ⊢
    omega
  have hone (x : ℕ) (hx : x ∈ Ioc (N - U) (N - 1)) :
      (1 : ℝ) ≤ ∑ y ∈ Ioc (N - U) (N + U), f x y := by
    rw [mem_Ioc] at hx
    have hmem : v - x ∈ Ioc (N - U) (N + U) := by
      rw [mem_Ioc]
      omega
    have hsing : f x (v - x) = 1 := by
      simp [f, show x + (v - x) = v by omega]
    rw [← hsing]
    exact single_le_sum (s := Ioc (N - U) (N + U)) (fun y _ => hnonneg x y) hmem
  calc
    (U : ℝ) - 1 ≤ ∑ _x ∈ Ioc (N - U) (N - 1), (1 : ℝ) := by
      simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
      by_cases hU : 1 ≤ U
      · rw [show N - 1 - (N - U) = U - 1 by omega, Nat.cast_sub hU, Nat.cast_one]
      · have : U = 0 := by omega
        simp [this]
    _ ≤ ∑ x ∈ Ioc (N - U) (N - 1), ∑ y ∈ Ioc (N - U) (N + U), f x y :=
      sum_le_sum hone
    _ ≤ _ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => sum_nonneg fun y _ => hnonneg x y)

private theorem norm_modelSum_tail {L R : ℕ} (hLR : L ≤ R) {β : ℝ}
    (hβ : 0 < β) (hβh : β ≤ 1 / 2) : ‖modelSum L R β‖ ≤ 1 / (2 * β) := by
  have hnot : ∀ n : ℤ, β ≠ n := by
    intro n h
    have hn : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
    linarith
  have hd : AnalyticNumberTheory.ExponentialSums.distToInt β = β := by
    unfold AnalyticNumberTheory.ExponentialSums.distToInt
    rcases hβh.eq_or_lt with he | hl
    · have hround : round (1 / 2 : ℝ) = 1 := by simpa [one_div] using (round_two_inv (α := ℝ))
      rw [he, hround]
      norm_num
    · have hround : round β = 0 := by
        rw [round_eq_zero_iff]
        exact ⟨by linarith, hl⟩
      rw [hround, Int.cast_zero, sub_zero, abs_of_pos hβ]
  have h := AnalyticNumberTheory.ExponentialSums.norm_sum_Ioc_e_le_inv_two_dist β hnot L (R - L)
  rw [Nat.add_sub_of_le hLR, hd] at h
  have hsum : modelSum L R β =
      ∑ n ∈ Ioc L R, AnalyticNumberTheory.ExponentialSums.e (β * (n : ℝ)) := by
    unfold modelSum
    exact sum_congr rfl fun n _ => by
      rw [mul_comm (n : ℝ) β]
      unfold wave AnalyticNumberTheory.ExponentialSums.e
      push_cast <;> rfl
  rwa [hsum]

private theorem modelTail_right {L R v : ℕ} (hLR : L ≤ R) {Δ : ℝ}
    (hΔ : 0 < Δ) (hΔh : Δ ≤ 1 / 2) :
    ‖∫ β in Δ..(1 / 2 : ℝ), modelIntegrand L R v β‖ ≤ 1 / (4 * Δ) := by
  have hinv : IntervalIntegrable (fun β : ℝ => (1 / 4 : ℝ) * β ^ (-2 : ℤ))
      volume Δ (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hΔh]
    intro β hβ
    have hb : β ≠ 0 := (hΔ.trans_le hβ.1).ne'
    simp only [show (-2 : ℤ) = -(2 : ℕ) by norm_num, zpow_neg, zpow_natCast]
    exact (continuousAt_const.mul ((continuous_pow 2).continuousAt.inv₀
      (pow_ne_zero _ hb))).continuousWithinAt
  calc
    ‖∫ β in Δ..(1 / 2 : ℝ), modelIntegrand L R v β‖ ≤
        ∫ β in Δ..(1 / 2 : ℝ), ‖modelIntegrand L R v β‖ :=
      intervalIntegral.norm_integral_le_integral_norm hΔh
    _ ≤ ∫ β in Δ..(1 / 2 : ℝ), (1 / 4 : ℝ) * β ^ (-2 : ℤ) := by
      apply intervalIntegral.integral_mono_on hΔh
        ((modelIntegrand_continuous L R v).norm.intervalIntegrable _ _) hinv
      intro β hβ
      have hb := hΔ.trans_le hβ.1
      rw [modelIntegrand, norm_mul, norm_pow, norm_wave, mul_one]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_modelSum_tail hLR hb hβ.2) 2).trans_eq ?_
      rw [show (-2 : ℤ) = -(2 : ℕ) by norm_num, zpow_neg, zpow_natCast]
      field_simp [hb.ne']
      <;> ring
    _ ≤ 1 / (4 * Δ) := by
      rw [intervalIntegral.integral_const_mul, integral_zpow]
      · norm_num [zpow_neg_one]
        field_simp [hΔ.ne']
        <;> linarith
      · refine Or.inr ⟨by norm_num, ?_⟩
        rw [Set.uIcc_of_le hΔh]
        intro h0
        exact hΔ.not_ge h0.1

private theorem modelCoefficient_lower {N U v : ℕ} (hUN : U ≤ N) (hU : 4 ≤ U)
    (hlo : 2 * N - U ≤ v) (hhi : v ≤ 2 * N) {Δ : ℝ}
    (hΔ : 0 < Δ) (hΔh : Δ ≤ 1 / 2) (hΔU : 2 ≤ Δ * (U : ℝ)) :
    (U : ℝ) / 2 ≤ (modelCoefficient (N - U) (N + U) v Δ).re := by
  let f := modelIntegrand (N - U) (N + U) v
  have hcont : Continuous f := modelIntegrand_continuous _ _ _
  have hsplit :
      (∫ β in (-(1 / 2 : ℝ))..-Δ, f β) +
        (∫ β in -Δ..Δ, f β) + (∫ β in Δ..(1 / 2 : ℝ), f β) =
        ∫ β in (-(1 / 2 : ℝ))..(1 / 2), f β := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have ht := modelTail_right (L := N - U) (R := N + U) (v := v) (by omega) hΔ hΔh
  have hleft :
      (∫ β in (-(1 / 2 : ℝ))..-Δ, f β) =
        starRingEnd ℂ (∫ β in Δ..(1 / 2 : ℝ), f β) := by
    rw [← intervalIntegral.integral_comp_neg]
    have hneg (β : ℝ) : f (-β) = starRingEnd ℂ (f β) := modelIntegrand_neg _ _ _ _
    simp_rw [hneg]
    exact Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
      (hcont.intervalIntegrable _ _)
  have hreal := congrArg Complex.re hsplit
  simp only [Complex.add_re] at hreal
  have htr := (Complex.re_le_norm (∫ β in Δ..(1 / 2 : ℝ), f β)).trans ht
  rw [hleft, Complex.conj_re] at hreal
  have hfull := modelCoefficient_full_lower hUN hlo hhi
  have hquarter : 1 / (4 * Δ) ≤ (U : ℝ) / 8 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * Δ)).mpr
    nlinarith only [hΔU]
  change (U : ℝ) - 1 ≤ (∫ β in (-(1 / 2 : ℝ))..(1 / 2), f β).re at hfull
  change (U : ℝ) / 2 ≤ (∫ β in -Δ..Δ, f β).re
  have hUr : (4 : ℝ) ≤ U := by exact_mod_cast hU
  linarith only [hreal, htr, hfull, hquarter, hUr]

private def twinFactor (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) - 1) ^ 2

private theorem twinFactor_nonneg {n : ℕ} (hn : 3 ≤ n) : 0 ≤ twinFactor n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold twinFactor
  exact sub_nonneg.mpr ((div_le_one (sq_pos_of_pos (by linarith : 0 < (n : ℝ) - 1))).mpr
    (by nlinarith only [hn', sq_nonneg ((n : ℝ) - 2)]))

private theorem twin_prod_all {P : ℕ} (hP : 3 ≤ P) :
    ∏ p ∈ Icc 3 P, twinFactor p = (P : ℝ) / (2 * ((P : ℝ) - 1)) := by
  induction P, hP using Nat.le_induction with
  | base => norm_num [twinFactor]
  | succ n hn ih =>
    have hset : Icc 3 (n + 1) = insert (n + 1) (Icc 3 n) := by
      ext p
      simp only [mem_Icc, mem_insert]
      omega
    rw [hset, prod_insert (by simp), ih, twinFactor]
    push_cast
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]
    <;> ring

private theorem twin_prod_prime {P : ℕ} (hP : 3 ≤ P) :
    (1 / 2 : ℝ) ≤ ∏ p ∈ (Icc 3 P).filter Nat.Prime, twinFactor p := by
  have hPr : (3 : ℝ) ≤ P := by exact_mod_cast hP
  have hle : (1 / 2 : ℝ) ≤ (P : ℝ) / (2 * ((P : ℝ) - 1)) := by
    apply (le_div_iff₀ (by linarith : 0 < 2 * ((P : ℝ) - 1))).mpr
    linarith
  apply hle.trans
  rw [← twin_prod_all hP, prod_filter]
  refine prod_le_prod₀ (fun p hp => twinFactor_nonneg (mem_Icc.mp hp).1) ?_
  intro p hp
  split_ifs with h
  · exact le_rfl
  · exact sub_le_self _ (by positivity)

private theorem singular_product_lower {m P : ℕ} (hP : 3 ≤ P) :
    1 ≤ 2 * (∏ p ∈ (Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
        (∏ p ∈ (Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ m),
          (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
    have h1 := twin_prod_prime hP
    have h2 : 1 ≤ ∏ p ∈ (Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ m),
        (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      apply one_le_prod₀
      intro p hp
      have hp' : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
      apply (le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 2)).mpr
      linarith
    have hge : 1 ≤ 2 * (∏ p ∈ (Icc 3 P).filter Nat.Prime, twinFactor p) *
        (∏ p ∈ (Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ m),
          (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
      have hh := mul_le_mul h1 h2 zero_le_one (by linarith : 0 ≤ ∏ p ∈
        (Icc 3 P).filter Nat.Prime, twinFactor p)
      linarith
    exact hge

private theorem arc_weight_re (m q a : ℕ) :
      (ramanujanFactor q ^ 2 * wave (-((2 * m : ℕ) : ℝ) * ratCenter q a)).re =
        ((((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2) / ((Nat.totient q : ℝ) ^ 2)) *
          Real.cos (2 * Real.pi * (a : ℝ) * (2 * (m : ℝ)) / (q : ℝ)) := by
    unfold ramanujanFactor ratCenter wave
    rw [show (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) =
        (↑(((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ)) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, div_pow]
    have harg : 2 * Real.pi * (-((2 * m : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) =
        -(2 * Real.pi * (a : ℝ) * (2 * (m : ℝ)) / (q : ℝ)) := by
      push_cast
      ring
    rw [harg, Real.cos_neg]
private theorem arcReps_sum (Q : ℕ) (f : ℕ → ℕ → ℝ) :
      (∑ qa ∈ arcReps Q, f qa.1 qa.2) =
        ∑ q ∈ Icc 1 Q, ∑ a ∈ (Icc 1 q).filter (fun a : ℕ => a.Coprime q), f q a := by
    unfold arcReps
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun q hq => ?_
    let g (a : ℕ) : ℝ := if a ≤ q ∧ a.Coprime q then f q a else 0
    change (∑ a ∈ Icc 1 Q, g a) = ∑ a ∈ (Icc 1 q).filter (fun a => a.Coprime q), f q a
    calc
      _ = ∑ a ∈ Icc 1 q, g a := by
        symm
        apply Finset.sum_subset (f := g)
        · intro a ha
          exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1, (mem_Icc.mp ha).2.trans (mem_Icc.mp hq).2⟩
        · intro a ha hnot
          have hlt : ¬ a ≤ q := fun h => hnot (mem_Icc.mpr ⟨(mem_Icc.mp ha).1, h⟩)
          simp [g, hlt]
      _ = _ := by
        rw [Finset.sum_filter]
        exact sum_congr rfl fun a ha => by simp [g, (mem_Icc.mp ha).2]

private theorem singular_partial_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m Q : ℕ), 2 ≤ m → 1 ≤ Q →
      C * (((2 * m : ℕ) : ℝ) ^ ε) / (Q : ℝ) ≤ 1 / 2 →
      (1 / 2 : ℝ) ≤ (∑ qa ∈ arcReps Q,
        ramanujanFactor qa.1 ^ 2 * wave (-((2 * m : ℕ) : ℝ) * ratCenter qa.1 qa.2)).re := by
  obtain ⟨singular, hlim, htail⟩ := Conjectures.Goldbach.MontgomeryVaughan1975TruncatedSingularSeriesTail
  obtain ⟨C, hC, htail⟩ := htail ε hε
  refine ⟨C, hC, fun m Q hm hQ herror => ?_⟩
  have hsingular : 1 ≤ singular m := by
    by_contra! hs
    obtain ⟨P, hP, hlim⟩ := hlim m ((1 - singular m) / 2) hm (by linarith)
    let product : ℝ :=
      2 * (∏ p ∈ (Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
        (∏ p ∈ (Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ m),
          (((p : ℝ) - 1) / ((p : ℝ) - 2)))
    have hProd : 1 ≤ product := singular_product_lower hP
    have hclose : |product - singular m| < (1 - singular m) / 2 := by
      convert hlim P le_rfl using 1 <;> congr!
    have hupper := (abs_lt.mp hclose).2
    linarith only [hProd, hupper, hs]
  rw [Complex.re_sum]
  simp only [arc_weight_re]
  rw [arcReps_sum Q (fun q a =>
    ((((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2) / ((Nat.totient q : ℝ) ^ 2)) *
      Real.cos (2 * Real.pi * (a : ℝ) * (2 * (m : ℝ)) / (q : ℝ)))]
  simp only [← Finset.mul_sum]
  let F : ℝ := ∑ q ∈ Icc 1 Q,
    ((((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2) / ((Nat.totient q : ℝ) ^ 2)) *
      ∑ a ∈ (Icc 1 q).filter (fun a : ℕ => a.Coprime q),
        Real.cos (2 * Real.pi * (a : ℝ) * (2 * (m : ℝ)) / (q : ℝ))
  change 1 / 2 ≤ F
  have htail' : |F - singular m| ≤ C * (((2 * m : ℕ) : ℝ) ^ ε) / (Q : ℝ) := by
    convert htail m Q hm hQ using 1 <;> congr!
  have hcl := (abs_le.mp htail').1
  linarith only [hcl, herror, hsingular]

theorem major_model_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k P N U Q : ℕ) (Δ : ℝ), 2 ≤ k → (2 * P) ^ k ≤ U → U ≤ N →
        4 ≤ U → 4 ≤ N → 1 ≤ Q → 0 < Δ → Δ ≤ 1 / 2 → 2 ≤ Δ * (U : ℝ) →
        C * ((2 * (N : ℝ)) ^ ε) / (Q : ℝ) ≤ 1 / 2 →
      (1 / 4 : ℝ) * (U : ℝ) * (((Icc 1 P).filter Nat.Prime).card : ℝ) ≤
        (∑ qa ∈ arcReps Q, ∫ β in -Δ..Δ,
          (ramanujanFactor qa.1 * modelSum (N - U) (N + U) β) ^ 2 *
          polynomialSum k P (ratCenter qa.1 qa.2 + β) *
          wave (-(2 * (N : ℝ)) * (ratCenter qa.1 qa.2 + β))).re := by
  obtain ⟨C, hC, hsingular⟩ := singular_partial_lower hε
  refine ⟨C, hC, fun k P N U Q Δ hk hP hUN hU hN hQ hΔ hΔh hΔU herror => ?_⟩
  let S := (Icc 1 P).filter Nat.Prime
  let v (p : ℕ) := 2 * N - (2 * p) ^ k
  have hv (p : ℕ) (hp : p ∈ S) : 2 * N - U ≤ v p ∧ v p ≤ 2 * N := by
    have hpP := (mem_Icc.mp (mem_filter.mp hp).1).2
    have hpow : (2 * p) ^ k ≤ U :=
      (Nat.pow_le_pow_left (by omega : 2 * p ≤ 2 * P) _).trans hP
    unfold v
    omega
  have hshift (p : ℕ) (hp : p ∈ S) :
      (((2 * p) ^ k : ℕ) : ℝ) + -(2 * (N : ℝ)) = -(v p : ℝ) := by
    have hpP := (mem_Icc.mp (mem_filter.mp hp).1).2
    have hpow : (2 * p) ^ k ≤ 2 * N :=
      ((Nat.pow_le_pow_left (by omega : 2 * p ≤ 2 * P) k).trans hP).trans (by omega)
    dsimp [v]
    rw [Nat.cast_sub hpow]
    push_cast
    ring
  let coef (qa : ℕ × ℕ) (p : ℕ) :=
    ramanujanFactor qa.1 ^ 2 * wave (-(v p : ℝ) * ratCenter qa.1 qa.2)
  have hpoint (qa : ℕ × ℕ) (β : ℝ) :
      (ramanujanFactor qa.1 * modelSum (N - U) (N + U) β) ^ 2 *
        polynomialSum k P (ratCenter qa.1 qa.2 + β) *
        wave (-(2 * (N : ℝ)) * (ratCenter qa.1 qa.2 + β)) =
      ∑ p ∈ S, coef qa p * modelIntegrand (N - U) (N + U) (v p) β := by
    unfold polynomialSum
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    have hphase :
        wave ((((2 * p) ^ k : ℕ) : ℝ) * (ratCenter qa.1 qa.2 + β)) *
          wave (-(2 * (N : ℝ)) * (ratCenter qa.1 qa.2 + β)) =
        wave (-(v p : ℝ) * ratCenter qa.1 qa.2) * wave (-(v p : ℝ) * β) := by
      rw [← wave_add, ← add_mul, hshift p hp, mul_add, wave_add]
    calc
      _ = (ramanujanFactor qa.1 * modelSum (N - U) (N + U) β) ^ 2 *
          (wave ((((2 * p) ^ k : ℕ) : ℝ) * (ratCenter qa.1 qa.2 + β)) *
            wave (-(2 * (N : ℝ)) * (ratCenter qa.1 qa.2 + β))) := mul_assoc _ _ _
      _ = _ := by
        rw [hphase, mul_pow]
        unfold coef modelIntegrand
        ring
  have hsum (qa : ℕ × ℕ) :
      (∫ β in -Δ..Δ, (ramanujanFactor qa.1 * modelSum (N - U) (N + U) β) ^ 2 *
        polynomialSum k P (ratCenter qa.1 qa.2 + β) *
        wave (-(2 * (N : ℝ)) * (ratCenter qa.1 qa.2 + β))) =
      ∑ p ∈ S, coef qa p * modelCoefficient (N - U) (N + U) (v p) Δ := by
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finsetSum]
    · simp [modelCoefficient, intervalIntegral.integral_const_mul]
    · intro p _
      exact (continuous_const.mul (modelIntegrand_continuous _ _ _)).intervalIntegrable _ _
  simp_rw [hsum]
  rw [sum_comm]
  simp_rw [← sum_mul]
  rw [Complex.re_sum]
  simp_rw [Complex.mul_re, modelCoefficient_im, mul_zero, sub_zero]
  have hu : 0 ≤ (U : ℝ) / 2 := by positivity
  have hterm (p : ℕ) (hp : p ∈ S) :
      (1 / 4 : ℝ) * (U : ℝ) ≤ (∑ qa ∈ arcReps Q, coef qa p).re *
        (modelCoefficient (N - U) (N + U) (v p) Δ).re := by
    have hJ := modelCoefficient_lower hUN hU (hv p hp).1 (hv p hp).2 hΔ hΔh hΔU
    obtain ⟨r, hr⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
    have htwo : 2 ∣ (2 * p) ^ k := by
      rw [hr, pow_succ]
      exact dvd_mul_of_dvd_right (dvd_mul_right 2 p) _
    obtain ⟨j, hj⟩ := htwo
    have hveq : v p = 2 * (N - j) := by unfold v; omega
    have hm : 2 ≤ N - j := by
      have := (hv p hp).1
      omega
    have hclose : C * (((2 * (N - j) : ℕ) : ℝ) ^ ε) / (Q : ℝ) ≤ 1 / 2 := by
      apply le_trans _ herror
      have hnz : (0 : ℝ) ≤ ((2 * (N - j) : ℕ) : ℝ) := by positivity
      have hN' : ((2 * (N - j) : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left 2 (Nat.sub_le N j)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnz hN' hε.le) hC.le) (by positivity)
    have hSeries : (1 / 2 : ℝ) ≤ (∑ qa ∈ arcReps Q, coef qa p).re := by
      simpa only [coef, hveq] using hsingular (N - j) Q hm hQ hclose
    rw [show (1 / 4 : ℝ) * (U : ℝ) = (1 / 2) * ((U : ℝ) / 2) by ring]
    exact mul_le_mul hSeries hJ hu (by linarith)
  calc
    _ = ∑ _p ∈ S, (1 / 4 : ℝ) * (U : ℝ) := by
      rw [sum_const, nsmul_eq_mul]
      simp only [S]
      ring
    _ ≤ _ := sum_le_sum hterm

end YuAlmostEqual
