import Conjectures.TwinPrimes.ChenMidRangeGrh.Core1A

section
namespace BuchstabSwitchingK2.SmoothExplicitFormula
open Complex Set Filter Topology Metric MeasureTheory
open scoped BigOperators Classical
noncomputable section
section RightHalfPlaneGrowth
theorem norm_LFunction_le_of_sixteenth_le_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 16 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 68 * (q : ℝ) * (1 + ‖s‖) := by
  let Ap : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)
  let dterm : ℂ → ℕ → ℂ := fun w n => Ap n * ((n : ℂ) ^ (-w) - ((n : ℂ) + 1) ^ (-w))
  let G : ℂ → ℂ := fun w => ∑' n : ℕ, dterm w n
  let B : ℝ := (q : ℝ) + 1
  have hB : ∀ M : ℕ, ‖Ap M‖ ≤ B := norm_character_sum_Icc_le χ hχ
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hdterm_zero : ∀ w : ℂ, dterm w 0 = 0 := fun w => by simp [dterm, Ap]
  have hdterm_le : ∀ {w : ℂ}, 0 < w.re → ∀ n : ℕ,
      ‖dterm w n‖ ≤ B * (‖w‖ * (n : ℝ) ^ (-w.re - 1)) := by
    intro w hw n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hdterm_zero, norm_zero]
      exact mul_nonneg hB0 (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · have hx : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have key := norm_cpow_sub_le_rpow_point hx le_rfl (by linarith) hw
      have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [← hcast, Complex.ofReal_natCast] at key
      dsimp only [dterm]
      rw [norm_mul]
      exact mul_le_mul (hB n) key (norm_nonneg _) hB0
  have hsummable : ∀ {w : ℂ}, 0 < w.re → Summable (dterm w) := by
    intro w hw
    refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hdterm_le hw) ?_).of_norm
    exact ((Real.summable_nat_rpow.mpr (by linarith)).mul_left ‖w‖).mul_left B
  have hpart_id : ∀ (w : ℂ) (M : ℕ),
      ∑ n ∈ Finset.range (M + 1), dterm w n + Ap M * ((M : ℂ) + 1) ^ (-w) =
        ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) * (n : ℂ) ^ (-w) := by
    intro w M
    induction M with
    | zero => simp [hdterm_zero, Ap]
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ← ih]
      dsimp only [dterm, Ap]
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      ring
  have hG_diff : DifferentiableOn ℂ G {w : ℂ | 0 < w.re} := by
    intro s0 hs0
    have hs0' : 0 < s0.re := hs0
    let U : Set ℂ := {w : ℂ | s0.re / 2 < w.re} ∩ ball 0 (‖s0‖ + 1)
    have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
    have hs0U : s0 ∈ U := ⟨by show s0.re / 2 < s0.re; linarith, by simp⟩
    have hdiff : DifferentiableOn ℂ (fun w => ∑' n, dterm w n) U := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        (u := fun n : ℕ => B * ((‖s0‖ + 1) * (n : ℝ) ^ (-(s0.re / 2) - 1)))
        (((Real.summable_nat_rpow.mpr (by linarith)).mul_left _).mul_left _) ?_ hUo ?_
      · intro n w hw
        have hw0 : w ≠ 0 := fun h => by
          have h1 : s0.re / 2 < w.re := hw.1
          rw [h, zero_re] at h1
          linarith
        refine DifferentiableAt.differentiableWithinAt ?_
        dsimp only [dterm]
        exact ((differentiableAt_id.neg.const_cpow (Or.inr (neg_ne_zero.mpr hw0))).sub
          (differentiableAt_id.neg.const_cpow (Or.inr (neg_ne_zero.mpr hw0)))).const_mul _
      · intro n w hw
        have h1 : s0.re / 2 < w.re := hw.1
        have h2 : ‖w‖ < ‖s0‖ + 1 := by simpa using hw.2
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [hdterm_zero, norm_zero]
          exact mul_nonneg hB0 (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        · refine (hdterm_le (by linarith) n).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ hB0
          exact mul_le_mul h2.le
            (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by linarith))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    exact (hdiff.differentiableAt (hUo.mem_nhds hs0U)).differentiableWithinAt
  have hL_eq_G : ∀ {w : ℂ}, 0 < w.re → DirichletCharacter.LFunction χ w = G w := by
    intro w hw
    have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hL_an : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 0 < z.re} :=
      (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU
    have hG_an : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} := hG_diff.analyticOnNhd hU
    have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] G := by
      have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [ho.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
      rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
      have hsumL := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz
      have ht1 := (hsumL.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
      have ht_d := ((hsummable (by linarith : 0 < z.re)).hasSum.tendsto_sum_nat).comp
        (tendsto_add_atTop_nat 1)
      have ht_rem : Tendsto (fun M : ℕ => Ap M * ((M : ℂ) + 1) ^ (-z)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hg : Tendsto (fun M : ℕ => B * ((M : ℝ) + 1) ^ (-z.re)) atTop (𝓝 0) := by
          simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < z.re)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul B
        refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) hg
        have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        have hcast : ((M : ℂ) + 1) = (((M : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [norm_mul, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hM, Complex.neg_re]
        exact mul_le_mul_of_nonneg_right (hB M) (Real.rpow_nonneg hM.le _)
      have ht2 := (ht_d.add ht_rem).congr (hpart_id z)
      rw [add_zero] at ht2
      refine tendsto_nhds_unique (ht1.congr fun M => ?_) ht2
      dsimp only [Function.comp_apply]
      have hIcc_range : ∑ n ∈ Finset.range (M + 1), LSeries.term (χ ·) z n =
          ∑ n ∈ Finset.Icc 1 M, LSeries.term (χ ·) z n := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M),
          LSeries.term_zero, zero_add]
        have hI : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hI]
      rw [hIcc_range]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      rw [LSeries.term_of_ne_zero hn0, Complex.cpow_neg, div_eq_mul_inv]
    exact hL_an.eqOn_of_preconnected_of_eventuallyEq hG_an
      (convex_halfSpace_re_gt 0).isPreconnected (show (0 : ℝ) < (2 : ℂ).re by norm_num) hev hw
  have hs_pos : 0 < s.re := by linarith
  rw [hL_eq_G hs_pos]
  have hsplitG : G s = (∑ n ∈ Finset.range 2, dterm s n) + ∑' i : ℕ, dterm s (i + 2) :=
    ((hsummable hs_pos).sum_add_tsum_nat_add 2).symm
  have h1_id := hpart_id s 1
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_cpow, mul_one] at h1_id
  have hrewG : G s = χ (1 : ZMod q) + (∑' i : ℕ, dterm s (i + 2) - Ap 1 * ((1 : ℂ) + 1) ^ (-s)) := by
    have h1_eq : ∑ n ∈ Finset.range 2, dterm s n = χ (1 : ZMod q) - Ap 1 * ((1 : ℂ) + 1) ^ (-s) :=
      eq_sub_of_add_eq h1_id
    rw [hsplitG, h1_eq]
    ring
  rw [hrewG]
  have htail : ‖∑' i : ℕ, dterm s (i + 2)‖ ≤ B * (‖s‖ / s.re) := by
    let maj : ℕ → ℝ := fun i => B * ((‖s‖ / s.re) *
      ((((i + 2 : ℕ) : ℝ)) ^ (-s.re) - (((i + 1 + 2 : ℕ) : ℝ)) ^ (-s.re)))
    have hterm_maj : ∀ i : ℕ, ‖dterm s (i + 2)‖ ≤ maj i := by
      intro i
      dsimp only [dterm, maj]
      rw [norm_mul]
      have hx : (0 : ℝ) < ((i + 2 : ℕ) : ℝ) := by positivity
      have key := norm_cpow_sub_le_rpow_diff hx hs_pos
      have hcast1 : (((i + 2 : ℕ) : ℂ) + 1) = ((((i + 2 : ℕ) : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      have hcast2 : (((i + 2 : ℕ) : ℝ) + 1) = ((i + 1 + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [← hcast1, Complex.ofReal_natCast, hcast2] at key
      exact mul_le_mul (hB (i + 2)) key (norm_nonneg _) hB0
    have hmaj_nn : ∀ i : ℕ, 0 ≤ maj i := by
      intro i
      dsimp only [maj]
      refine mul_nonneg hB0 (mul_nonneg (div_nonneg (norm_nonneg _) hs_pos.le) (sub_nonneg.mpr ?_))
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (by omega : i + 2 ≤ i + 1 + 2))
        (by linarith)
    have hpart_maj : ∀ n : ℕ, ∑ i ∈ Finset.range n, maj i ≤ B * (‖s‖ / s.re) := by
      intro n
      dsimp only [maj]
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub']
      have h2_le : (((0 + 2 : ℕ) : ℝ)) ^ (-s.re) ≤ 1 := by
        rw [Nat.zero_add, Nat.cast_ofNat]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      have hend_nn : 0 ≤ (((n + 2 : ℕ) : ℝ)) ^ (-s.re) := Real.rpow_nonneg (by positivity) _
      have hc_nn : 0 ≤ B * (‖s‖ / s.re) := mul_nonneg hB0 (div_nonneg (norm_nonneg _) hs_pos.le)
      calc B * ((‖s‖ / s.re) * ((((0 + 2 : ℕ) : ℝ)) ^ (-s.re) - (((n + 2 : ℕ) : ℝ)) ^ (-s.re)))
          = (B * (‖s‖ / s.re)) * ((((0 + 2 : ℕ) : ℝ)) ^ (-s.re) - (((n + 2 : ℕ) : ℝ)) ^ (-s.re)) := by ring
        _ ≤ (B * (‖s‖ / s.re)) * 1 := mul_le_mul_of_nonneg_left (by linarith) hc_nn
        _ = B * (‖s‖ / s.re) := mul_one _
    have hsf := summable_of_sum_range_le hmaj_nn hpart_maj
    have hsn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_maj hsf
    exact (norm_tsum_le_tsum_norm hsn).trans
      ((Summable.tsum_le_tsum hterm_maj hsn hsf).trans (Real.tsum_le_of_sum_range_le hmaj_nn hpart_maj))
  have hAp1 : ‖Ap 1 * ((1 : ℂ) + 1) ^ (-s)‖ ≤ B := by
    have hcast : ((1 : ℂ) + 1) = ((2 : ℝ) : ℂ) := by norm_num
    rw [norm_mul, hcast, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re]
    have h2_le : (2 : ℝ) ^ (-s.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    calc ‖Ap 1‖ * (2 : ℝ) ^ (-s.re) ≤ B * 1 :=
          mul_le_mul (hB 1) h2_le (Real.rpow_nonneg (by norm_num) _) hB0
      _ = B := mul_one B
  have hdiv : ‖s‖ / s.re ≤ 16 * ‖s‖ := by
    rw [div_le_iff₀ hs_pos]
    nlinarith [norm_nonneg s]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
  have hnorm_tot : ‖χ (1 : ZMod q) + (∑' i : ℕ, dterm s (i + 2) - Ap 1 * ((1 : ℂ) + 1) ^ (-s))‖ ≤
      1 + B * (16 * ‖s‖) + B := by
    have ht1 := norm_add_le (χ (1 : ZMod q))
      (∑' i : ℕ, dterm s (i + 2) - Ap 1 * ((1 : ℂ) + 1) ^ (-s))
    have ht2 := norm_sub_le (∑' i : ℕ, dterm s (i + 2)) (Ap 1 * ((1 : ℂ) + 1) ^ (-s))
    have hc1 := χ.norm_le_one (1 : ZMod q)
    nlinarith
  refine hnorm_tot.trans ?_
  dsimp [B]
  nlinarith [norm_nonneg s]
private lemma tsum_inv_sq_from_two_le_three_quarters :
    ∑' k : ℕ, (1 / ((k + 2 : ℕ) : ℝ) ^ 2) ≤ 3 / 4 := by
  let g : ℕ → ℝ := fun k =>
    if k = 0 then 1 / 4 else 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)
  have hg_nn : ∀ k : ℕ, 0 ≤ g k := by
    intro k
    dsimp only [g]
    split_ifs with hk0
    · norm_num
    · refine sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) ?_)
      exact_mod_cast (by omega : k + 1 ≤ k + 2)
  have hle : ∀ k : ℕ, 1 / ((k + 2 : ℕ) : ℝ) ^ 2 ≤ g k := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num [g]
    · dsimp only [g]
      simp only [hk0, ↓reduceIte]
      have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hsub : 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) =
          1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
        field_simp
        push_cast
        ring
      rw [hsub]
      refine one_div_le_one_div_of_le (mul_pos h1 h2) ?_
      push_cast
      nlinarith
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, g k ≤ 3 / 4 := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN0
    · simp; norm_num
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M)]
      have hIco : ∑ k ∈ Finset.Ico 1 (M + 1), g k =
          ∑ j ∈ Finset.range M, (1 / ((j + 2 : ℕ) : ℝ) - 1 / ((j + 1 + 2 : ℕ) : ℝ)) := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [g]
        have hj1 : 1 + j ≠ 0 := by omega
        simp only [hj1, ↓reduceIte]
        congr 2 <;> push_cast <;> ring
      rw [hIco, Finset.sum_range_sub']
      dsimp only [g]
      simp only [↓reduceIte, zero_add]
      have hnn : 0 ≤ 1 / (((M + 2 : ℕ) : ℝ)) := by positivity
      push_cast at hnn ⊢
      linarith
  have hsg := summable_of_sum_range_le hg_nn hpart
  have hsf := Summable.of_nonneg_of_le (fun _ => by positivity) hle hsg
  exact (Summable.tsum_le_tsum hle hsf hsg).trans (Real.tsum_le_of_sum_range_le hg_nn hpart)
theorem quarter_le_norm_LFunction_two_add_im {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (1 / 4 : ℝ) ≤ ‖DirichletCharacter.LFunction χ ((2 : ℂ) + (t : ℂ) * I)‖ := by
  set c : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hre : c.re = 2 := by simp [c]
  have hre1 : 1 < c.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hre1]
  have hsum := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hre1
  have hsplit := (hsum.sum_add_tsum_nat_add 2).symm
  change 1 / 4 ≤ ‖∑' n : ℕ, LSeries.term (χ ·) c n‖
  rw [hsplit, Finset.sum_range_succ, Finset.sum_range_one, LSeries.term_zero, zero_add,
    LSeries.term_of_ne_zero one_ne_zero]
  simp only [Nat.cast_one, one_cpow, div_one, map_one]
  have htail : ‖∑' k : ℕ, LSeries.term (χ ·) c (k + 2)‖ ≤ 3 / 4 := by
    have hterm : ∀ k : ℕ, ‖LSeries.term (χ ·) c (k + 2)‖ ≤ 1 / ((k + 2 : ℕ) : ℝ) ^ 2 := by
      intro k
      rw [LSeries.term_of_ne_zero (by omega), norm_div, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre, Real.rpow_two]
      exact div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)
    have hsn := (hsum.comp_injective (fun _ _ h => Nat.succ.inj (Nat.succ.inj h))).norm
    have hsg : Summable (fun k : ℕ => 1 / ((k + 2 : ℕ) : ℝ) ^ 2) := by
      have hs' := Real.summable_nat_rpow.mpr (show (-2 : ℝ) < -1 by norm_num)
      refine Summable.congr (hs'.comp_injective (fun _ _ h => Nat.succ.inj (Nat.succ.inj h))) fun k => ?_
      have hp : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      rw [Function.comp_apply, Real.rpow_neg hp.le, Real.rpow_two, one_div]
    exact (norm_tsum_le_tsum_norm hsn).trans
      ((Summable.tsum_le_tsum hterm hsn hsg).trans tsum_inv_sq_from_two_le_three_quarters)
  have htri := norm_sub_norm_le (1 : ℂ) (-∑' k : ℕ, LSeries.term (χ ·) c (k + 2))
  rw [sub_neg_eq_add, norm_one, norm_neg] at htri
  linarith
end RightHalfPlaneGrowth
section ConcreteStripAndHeights
private lemma one_sixth_le_log_thirty_one_twenty_sixths :
    (1 / 6 : ℝ) ≤ Real.log (31 / 26) := by
  have hexp : Real.exp 1 ≤ (31 / 26 : ℝ) ^ (6 : ℕ) := by
    have h1 := Real.exp_one_lt_d9
    norm_num at h1 ⊢
    linarith
  have hlog := Real.log_le_log (Real.exp_pos 1) hexp
  rw [Real.log_exp, Real.log_pow] at hlog
  norm_num at hlog
  linarith
private lemma one_sixteenth_le_log_thirty_one_twenty_ninths :
    (1 / 16 : ℝ) ≤ Real.log (31 / 29) := by
  have hexp : Real.exp 1 ≤ (31 / 29 : ℝ) ^ (16 : ℕ) := by
    have h1 := Real.exp_one_lt_d9
    norm_num at h1 ⊢
    linarith
  have hlog := Real.log_le_log (Real.exp_pos 1) hexp
  rw [Real.log_exp, Real.log_pow] at hlog
  norm_num at hlog
  linarith
theorem local_expansion_LFunction_at_height {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    ∃ Z₁ : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z₁ ↔
        (ρ ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) (29 / 16) ∧
          DirichletCharacter.LFunction χ ρ = 0)) ∧
      (∀ ρ ∈ Z₁, 1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) ∧
      (∑ ρ ∈ Z₁.filter (fun ρ => ρ ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) (13 / 8)),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
        6 * (Real.log (q : ℝ) + Real.log (680 * (|t| + 2))) ∧
      (∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
        16 * (Real.log (q : ℝ) + Real.log (680 * (|t| + 2))) ∧
      ∀ s ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) (7 / 4),
        DirichletCharacter.LFunction χ s ≠ 0 →
          ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s -
              ∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)‖ ≤
            3750 * (Real.log (q : ℝ) + Real.log (680 * (|t| + 2))) := by
  set z₀ : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
  set M : ℝ := 680 * (q : ℝ) * (|t| + 2)
  have hM1 : 1 ≤ M := by dsimp [M]; nlinarith [abs_nonneg t]
  have hlow := quarter_le_norm_LFunction_two_add_im χ t
  have hfz₀ : DirichletCharacter.LFunction χ z₀ ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hlow)
  have hbound : ∀ z ∈ closedBall z₀ (31 / 16),
      ‖DirichletCharacter.LFunction χ z‖ ≤ M * ‖DirichletCharacter.LFunction χ z₀‖ := by
    intro z hz
    have hre : 1 / 16 ≤ z.re := by
      have h1 := (Complex.abs_re_le_norm (z - z₀)).trans (by simpa [mem_closedBall, dist_eq_norm] using hz)
      have h2 : z₀.re = 2 := by simp [z₀]
      rw [sub_re, h2, abs_le] at h1
      linarith
    have hzn : 1 + ‖z‖ ≤ (5 / 2) * (|t| + 2) := by
      have h1 : ‖z - z₀‖ ≤ 31 / 16 := by simpa [mem_closedBall, dist_eq_norm] using hz
      have h2 : ‖z₀‖ ≤ 2 + |t| := (norm_add_le _ _).trans (by simp)
      have h4 : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      linarith [abs_nonneg t]
    have hg := norm_LFunction_le_of_sixteenth_le_re χ hχ hre
    have h4low : 1 ≤ 4 * ‖DirichletCharacter.LFunction χ z₀‖ := by linarith
    calc ‖DirichletCharacter.LFunction χ z‖
        ≤ 68 * (q : ℝ) * (1 + ‖z‖) := hg
      _ ≤ 68 * (q : ℝ) * ((5 / 2) * (|t| + 2)) :=
          mul_le_mul_of_nonneg_left hzn (by positivity)
      _ = (170 * (q : ℝ) * (|t| + 2)) * 1 := by ring
      _ ≤ (170 * (q : ℝ) * (|t| + 2)) * (4 * ‖DirichletCharacter.LFunction χ z₀‖) :=
          mul_le_mul_of_nonneg_left h4low (by positivity)
      _ = M * ‖DirichletCharacter.LFunction χ z₀‖ := by dsimp [M]; ring
  obtain ⟨Z₁, hZ₁, hm_pos, hc0, hc1, hder⟩ :=
    blaschke_borel_disk (DirichletCharacter.LFunction χ) z₀ (31 / 16) (29 / 16) (13 / 8) (7 / 4) M
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hM1
      (DirichletCharacter.differentiable_LFunction hχ).differentiableOn hfz₀ hbound
  have hlogM_eq : Real.log M = Real.log (q : ℝ) + Real.log (680 * (|t| + 2)) := by
    have heq : M = (q : ℝ) * (680 * (|t| + 2)) := by dsimp [M]; ring
    rw [heq, Real.log_mul (by positivity) (by positivity)]
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hrat0 : (31 / 16 : ℝ) / (13 / 8) = 31 / 26 := by norm_num
  have hrat1 : (31 / 16 : ℝ) / (29 / 16) = 31 / 29 := by norm_num
  rw [hrat0] at hc0
  rw [hrat1] at hc1 hder
  have hl26 := one_sixth_le_log_thirty_one_twenty_sixths
  have hl29 := one_sixteenth_le_log_thirty_one_twenty_ninths
  refine ⟨Z₁, hZ₁, hm_pos, ?_, ?_, fun s hs hfs => ?_⟩
  · have hsum_nn : 0 ≤ ∑ ρ ∈ Z₁.filter (fun ρ => ρ ∈ closedBall z₀ (13 / 8)),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hl26 hsum_nn
    rw [← hlogM_eq]
    linarith
  · have hsum_nn : 0 ≤ ∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hl29 hsum_nn
    rw [← hlogM_eq]
    linarith
  · refine (hder s hs hfs).trans ?_
    rw [← hlogM_eq]
    refine mul_le_mul_of_nonneg_right ?_ hlogM_nn
    have hdiv_le : ((29 / 16 : ℝ) / ((31 / 16) ^ 2 - (29 / 16) * (7 / 4))) /
        Real.log (31 / 29) ≤ 64 := by
      have hnum : (29 / 16 : ℝ) / ((31 / 16) ^ 2 - (29 / 16) * (7 / 4)) = 464 / 149 := by norm_num
      rw [hnum, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hl29)]
      linarith
    have hmain_const : (4 : ℝ) * (7 / 4 + 29 / 16) / (29 / 16 - 7 / 4) ^ 2 = 3648 := by norm_num
    linarith
theorem exists_far_from_finset (S : Finset ℝ) (T : ℝ) :
    ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
      ∀ x ∈ S, 1 / (2 * ((S.card : ℝ) + 1)) ≤ |x - T'| := by
  classical
  by_contra hcon
  push Not at hcon
  have hn : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
  have key : ∀ k ∈ Finset.range (S.card + 1), ∃ x ∈ S,
      |x - (T + (k : ℝ) / ((S.card : ℝ) + 1))| < 1 / (2 * ((S.card : ℝ) + 1)) := by
    intro k hk
    have hk' : (k : ℝ) ≤ S.card := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    apply hcon
    · have : 0 ≤ (k : ℝ) / ((S.card : ℝ) + 1) := by positivity
      linarith
    · have : (k : ℝ) / ((S.card : ℝ) + 1) ≤ 1 := by rw [div_le_one hn]; linarith
      linarith
  choose! g hgS hg using key
  obtain ⟨a, ha, b, hb, hab, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (S.card + 1)) (t := S)
      (by simp) (fun k hk => hgS k hk)
  have h1 := hg a ha
  have h2 := hg b hb
  rw [heq] at h1
  have hclose : |(a : ℝ) / ((S.card : ℝ) + 1) - (b : ℝ) / ((S.card : ℝ) + 1)|
      < 1 / ((S.card : ℝ) + 1) := by
    calc |(a : ℝ) / ((S.card : ℝ) + 1) - (b : ℝ) / ((S.card : ℝ) + 1)|
        = |(g b - (T + (b : ℝ) / ((S.card : ℝ) + 1))) -
            (g b - (T + (a : ℝ) / ((S.card : ℝ) + 1)))| := by congr 1; ring
      _ ≤ |g b - (T + (b : ℝ) / ((S.card : ℝ) + 1))| +
            |g b - (T + (a : ℝ) / ((S.card : ℝ) + 1))| := abs_sub _ _
      _ < 1 / (2 * ((S.card : ℝ) + 1)) + 1 / (2 * ((S.card : ℝ) + 1)) := add_lt_add h2 h1
      _ = 1 / ((S.card : ℝ) + 1) := by field_simp; ring
  rw [← sub_div, abs_div, abs_of_pos hn, div_lt_div_iff_of_pos_right hn] at hclose
  have hsep : (1 : ℝ) ≤ |(a : ℝ) - b| := by
    rcases lt_or_gt_of_ne hab with h | h
    · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  linarith
private lemma closedBall_cover_of_crit_zero {y₀ y : ℝ} {w : ℂ}
    (h1 : y₀ ≤ y) (h2 : y ≤ y₀ + 1) (hw_re : w.re = 1 / 2)
    (h5 : w ∈ closedBall ((2 : ℂ) + (y : ℂ) * I) (29 / 16)) :
    w ∈ closedBall ((2 : ℂ) + (y₀ : ℂ) * I) (29 / 16) ∨
      w ∈ closedBall ((2 : ℂ) + ((y₀ + 1 : ℝ) : ℂ) * I) (29 / 16) := by
  have hnorm_iff : ∀ η : ℝ,
      w ∈ closedBall ((2 : ℂ) + (η : ℂ) * I) (29 / 16) ↔
        (w.re - 2) ^ 2 + (w.im - η) ^ 2 ≤ (29 / 16) ^ 2 := by
    intro η
    have heq : Complex.normSq (w - ((2 : ℂ) + (η : ℂ) * I)) = (w.re - 2) ^ 2 + (w.im - η) ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [sub_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, sub_im, add_im, im_ofNat, mul_im, zero_add]
      ring
    rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      Complex.sq_norm, heq]
  rw [hnorm_iff, hw_re] at h5
  rw [hnorm_iff, hnorm_iff, hw_re]
  by_cases hv : w.im ≤ y₀ + 1 / 2
  · left
    by_cases hv' : y₀ ≤ w.im
    · nlinarith [mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr hv)]
    · push Not at hv'
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ y + y₀ - 2 * w.im by linarith)]
  · right
    push Not at hv
    by_cases hv' : w.im ≤ y₀ + 1
    · nlinarith [mul_nonneg (show 0 ≤ w.im - y₀ - 1 / 2 by linarith) (sub_nonneg.mpr hv')]
    · push Not at hv'
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 2 * w.im - y - y₀ - 1 by linarith)]
theorem exists_good_shift_height_LFunction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {T : ℝ} (hT : 2 ≤ T) :
    ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
      ∀ (x y : ℝ), 1 / 4 ≤ x → x ≤ 3 / 2 → (y = T' ∨ y = -T') →
        DirichletCharacter.LFunction χ ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
          ‖deriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (y : ℂ) * I) /
              DirichletCharacter.LFunction χ ((x : ℂ) + (y : ℂ) * I)‖ ≤
            3000 * (Real.log (q : ℝ) + Real.log (680 * (T + 3))) ^ 2 := by
  classical
  obtain ⟨Z_p0, hZp0, hmp0, _, hcp0, _⟩ := local_expansion_LFunction_at_height χ hχ T
  obtain ⟨Z_p1, hZp1, hmp1, _, hcp1, _⟩ := local_expansion_LFunction_at_height χ hχ (T + 1)
  obtain ⟨Z_n0, hZn0, hmn0, _, hcn0, _⟩ := local_expansion_LFunction_at_height χ hχ (-T)
  obtain ⟨Z_n1, hZn1, hmn1, _, hcn1, _⟩ := local_expansion_LFunction_at_height χ hχ (-(T + 1))
  let L_max : ℝ := Real.log (q : ℝ) + Real.log (680 * (T + 3))
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
  have hL_ge6 : 6 ≤ L_max := by
    have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
    have h680 : Real.exp 6 ≤ 680 * (T + 3) := by
      have he1 := Real.exp_one_lt_d9
      have he6 : Real.exp 6 = (Real.exp 1) ^ (6 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      rw [he6]
      have hp : (Real.exp 1) ^ (6 : ℕ) ≤ (2.72 : ℝ) ^ (6 : ℕ) :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 6
      norm_num at hp
      linarith
    have hl2 : 6 ≤ Real.log (680 * (T + 3)) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr h680
    dsimp [L_max]; linarith
  have hcard_le : ∀ (Z : Finset ℂ) (η : ℝ), |η| ≤ T + 1 →
      (∀ ρ ∈ Z, 1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) →
      (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
        16 * (Real.log (q : ℝ) + Real.log (680 * (|η| + 2))) →
      (Z.card : ℝ) ≤ 16 * L_max := by
    intro Z η hη hm hc
    have h1 : (Z.card : ℝ) ≤ ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      exact Finset.sum_le_sum fun ρ hρ => by exact_mod_cast hm ρ hρ
    have hlog_mono : Real.log (680 * (|η| + 2)) ≤ Real.log (680 * (T + 3)) :=
      Real.log_le_log (by positivity) (by linarith)
    dsimp [L_max]; linarith
  let Z_all : Finset ℂ := (Z_p0 ∪ Z_p1) ∪ (Z_n0 ∪ Z_n1)
  let S_sym : Finset ℝ := Z_all.image (fun ρ => |ρ.im|)
  have hS_card : (S_sym.card : ℝ) + 1 ≤ 65 * L_max := by
    have hc_img : S_sym.card ≤ Z_all.card := Finset.card_image_le
    have hc_u : Z_all.card ≤ Z_p0.card + Z_p1.card + Z_n0.card + Z_n1.card := by
      have u1 := Finset.card_union_le (Z_p0 ∪ Z_p1) (Z_n0 ∪ Z_n1)
      have u2 := Finset.card_union_le Z_p0 Z_p1
      have u3 := Finset.card_union_le Z_n0 Z_n1
      dsimp [Z_all] at u1 ⊢; omega
    have h1 : (S_sym.card : ℝ) ≤
        (Z_p0.card : ℝ) + (Z_p1.card : ℝ) + (Z_n0.card : ℝ) + (Z_n1.card : ℝ) := by
      exact_mod_cast hc_img.trans hc_u
    have b0 := hcard_le Z_p0 T (by rw [abs_of_nonneg (by linarith)]; linarith) hmp0 hcp0
    have b1 := hcard_le Z_p1 (T + 1) (by rw [abs_of_nonneg (by linarith)]) hmp1 hcp1
    have bn0 := hcard_le Z_n0 (-T) (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith) hmn0 hcn0
    have bn1 := hcard_le Z_n1 (-(T + 1)) (by rw [abs_neg, abs_of_nonneg (by linarith)]) hmn1 hcn1
    linarith
  obtain ⟨T', hT1, hT2, hfar⟩ := exists_far_from_finset S_sym T
  refine ⟨T', hT1, hT2, fun x y hx1 hx2 hy => ?_⟩
  have hy_abs : |y| = T' := by
    rcases hy with rfl | rfl
    · exact abs_of_nonneg (by linarith)
    · rw [abs_neg, abs_of_nonneg (by linarith)]
  have hcrit_of_ball : ∀ (η : ℝ) (ρ : ℂ),
      ρ ∈ closedBall ((2 : ℂ) + (η : ℂ) * I) (29 / 16) →
      DirichletCharacter.LFunction χ ρ = 0 → ρ.re = 1 / 2 := by
    intro η ρ hb hz
    have hre_pos : 0 < ρ.re := by
      have h1 := (Complex.abs_re_le_norm (ρ - ((2 : ℂ) + (η : ℂ) * I))).trans
        (by simpa [mem_closedBall, dist_eq_norm] using hb)
      rw [sub_re, abs_le] at h1; simp at h1; linarith
    have hre_lt1 : ρ.re < 1 := by
      by_contra hge1
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (not_lt.mp hge1) hz
    exact hLine ρ hre_pos hre_lt1 hz
  have hmem_Zall : ∀ ρ : ℂ, ρ ∈ closedBall ((2 : ℂ) + (y : ℂ) * I) (29 / 16) →
      DirichletCharacter.LFunction χ ρ = 0 → ρ ∈ Z_all := by
    intro ρ hb hz
    have hhalf := hcrit_of_ball y ρ hb hz
    rcases hy with rfl | rfl
    · rcases closedBall_cover_of_crit_zero hT1 hT2 hhalf hb with hcov | hcov
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((hZp0 ρ).mpr ⟨hcov, hz⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((hZp1 ρ).mpr ⟨hcov, hz⟩))
    · have hcov_neg := closedBall_cover_of_crit_zero (y₀ := -(T + 1)) (y := -T')
        (by linarith) (by linarith) hhalf hb
      have hshift_eq : ((-(T + 1) + 1 : ℝ) : ℂ) = ((-T : ℝ) : ℂ) := by push_cast; ring
      rcases hcov_neg with hcov | hcov
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ ((hZn1 ρ).mpr ⟨hcov, hz⟩))
      · rw [hshift_eq] at hcov
        exact Finset.mem_union_right _ (Finset.mem_union_left _ ((hZn0 ρ).mpr ⟨hcov, hz⟩))
  have hgap : ∀ ρ ∈ Z_all, 1 / (130 * L_max) ≤ |ρ.im - y| := by
    intro ρ hρ
    have hmem_S : |ρ.im| ∈ S_sym := Finset.mem_image_of_mem _ hρ
    have hf := hfar |ρ.im| hmem_S
    have hpos_S : 0 < 2 * ((S_sym.card : ℝ) + 1) := by
      have : (0 : ℝ) ≤ S_sym.card := Nat.cast_nonneg _
      linarith
    have hden_le : 1 / (130 * L_max) ≤ 1 / (2 * ((S_sym.card : ℝ) + 1)) :=
      one_div_le_one_div_of_le hpos_S (by linarith)
    have hgap0 : 1 / (130 * L_max) ≤ |(|ρ.im| - T')| := hden_le.trans hf
    have hsmall : 1 / (130 * L_max) ≤ 2 := by
      have : (1 : ℝ) ≤ 130 * L_max := by linarith
      exact (div_le_one (by linarith)).mpr this |>.trans (by norm_num)
    rcases hy with hy_eq | hy_eq <;> rw [hy_eq]
    · rcases le_or_gt 0 ρ.im with him | him
      · rwa [abs_of_nonneg him] at hgap0
      · have : 2 ≤ |ρ.im - T'| := by rw [abs_of_neg (by linarith)]; linarith
        exact hsmall.trans this
    · rcases le_or_gt ρ.im 0 with him | him
      · rw [abs_of_nonpos him] at hgap0
        have heq : |ρ.im - -T'| = |-ρ.im - T'| := by
          rw [← abs_neg]; congr 1; ring
        rwa [heq]
      · have : 2 ≤ |ρ.im - -T'| := by rw [abs_of_pos (by linarith)]; linarith
        exact hsmall.trans this
  set s : ℂ := (x : ℂ) + (y : ℂ) * I
  have hs_mem : s ∈ closedBall ((2 : ℂ) + (y : ℂ) * I) (7 / 4) := by
    rw [mem_closedBall, dist_eq_norm]
    have hdiff : s - ((2 : ℂ) + (y : ℂ) * I) = ((x - 2 : ℝ) : ℂ) := by
      dsimp [s]; push_cast; ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hs_ne0 : DirichletCharacter.LFunction χ s ≠ 0 := by
    intro h0
    have hs_29 : s ∈ closedBall ((2 : ℂ) + (y : ℂ) * I) (29 / 16) :=
      closedBall_subset_closedBall (by norm_num) hs_mem
    have hs_Zall := hmem_Zall s hs_29 h0
    have hg := hgap s hs_Zall
    have him_s : s.im = y := by simp [s]
    rw [him_s, sub_self, abs_zero] at hg
    have hpos : 0 < 1 / (130 * L_max) := by positivity
    linarith
  refine ⟨hs_ne0, ?_⟩
  obtain ⟨Z₁, hZ₁, _, _, hc1, hder⟩ := local_expansion_LFunction_at_height χ hχ y
  have hmain := hder s hs_mem hs_ne0
  have hLy_le : Real.log (q : ℝ) + Real.log (680 * (|y| + 2)) ≤ L_max := by
    dsimp [L_max]
    have hmono : Real.log (680 * (|y| + 2)) ≤ Real.log (680 * (T + 3)) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have hsum_le : ‖∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)‖ ≤
      2080 * L_max ^ 2 := by
    calc ‖∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ Z₁, ‖(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z₁, (130 * L_max) *
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rcases (hZ₁ ρ).mp hρ with ⟨hρ_ball, hρ_zero⟩
          have hρ_Zall := hmem_Zall ρ hρ_ball hρ_zero
          have hdist : 1 / (130 * L_max) ≤ ‖s - ρ‖ := by
            have h1 := Complex.abs_im_le_norm (s - ρ)
            have him_s : s.im = y := by simp [s]
            rw [sub_im, him_s, abs_sub_comm] at h1
            exact (hgap ρ hρ_Zall).trans h1
          have hpos_d : 0 < 1 / (130 * L_max) := by positivity
          rw [norm_div, Complex.norm_natCast, div_le_iff₀ (lt_of_lt_of_le hpos_d hdist)]
          have hm_nn : (0 : ℝ) ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
            Nat.cast_nonneg _
          have hmul := mul_le_mul_of_nonneg_left hdist
            (show 0 ≤ (130 * L_max) * (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
              by positivity)
          have hcancel : ((130 * L_max) *
              (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) *
                (1 / (130 * L_max)) =
              (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
            field_simp [(show (0 : ℝ) < L_max by linarith).ne']
          linarith
      _ = (130 * L_max) *
            ∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
          (Finset.mul_sum ..).symm
      _ ≤ (130 * L_max) * (16 * L_max) :=
          mul_le_mul_of_nonneg_left (hc1.trans (by linarith)) (by positivity)
      _ = 2080 * L_max ^ 2 := by ring
  have hmain_sq : 3750 * (Real.log (q : ℝ) + Real.log (680 * (|y| + 2))) ≤ 625 * L_max ^ 2 := by
    nlinarith [hLy_le, hL_ge6]
  have htri := norm_add_le
    (deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s -
      ∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ))
    (∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ))
  rw [sub_add_cancel] at htri
  nlinarith
end ConcreteStripAndHeights
end
end BuchstabSwitchingK2.SmoothExplicitFormula
end
section
namespace BuchstabSwitchingK2.SmoothExplicitFormula
open Complex Set Filter Topology Metric MeasureTheory ArithmeticFunction
open scoped BigOperators
noncomputable section
private lemma not_neg_nat_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
theorem logDeriv_Gammaℝ_eq {s : ℂ} (hs : 0 < s.re) :
    deriv Gammaℝ s / Gammaℝ s =
      -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (s / 2) := by
  have hs2 : 0 < (s / 2).re := by rw [div_ofNat_re]; linarith
  have hm : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := not_neg_nat_of_re_pos hs2
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd_pow : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * (-(Real.log Real.pi : ℂ) / 2)) s := by
    have hlin : HasDerivAt (fun z : ℂ => -z / 2) (-(1 / 2 : ℂ)) s := by
      simpa [neg_div] using ((hasDerivAt_id s).neg).div_const (2 : ℂ)
    refine (hlin.const_cpow (Or.inl hpi_ne)).congr_deriv ?_
    rw [Complex.ofReal_log Real.pi_pos.le]
    ring
  have hp_ne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hpi_ne h.1
  have hg_ne : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero hm
  have hd_g : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma (s / 2) hm).comp s (differentiableAt_id.div_const 2)
  change logDeriv Gammaℝ s = _
  rw [show Gammaℝ = fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from funext Gammaℝ_def,
    logDeriv_fun_mul s hp_ne hg_ne hd_pow.differentiableAt hd_g]
  have hlg1 : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s = -(Real.log Real.pi : ℂ) / 2 := by
    rw [logDeriv_apply, hd_pow.deriv, mul_div_cancel_left₀ _ hp_ne]
  have hlg2 : logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s = (1 / 2 : ℂ) * Complex.digamma (s / 2) := by
    have hlin2 : HasDerivAt (fun z : ℂ => z / 2) (1 / 2 : ℂ) s := by
      simpa [one_div] using (hasDerivAt_id s).div_const (2 : ℂ)
    exact hlin2.logDeriv_Gamma hm
  rw [hlg1, hlg2]
end
end BuchstabSwitchingK2.SmoothExplicitFormula
end
namespace BuchstabSwitchingK2.FiniteSlabs
theorem exp_lower_of_dyadic {x b : ℝ} (k n : ℕ) (hk : 0 < k) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hsum : b ≤ ∑ i ∈ Finset.range n, (x / (k : ℝ)) ^ i / (i.factorial : ℝ)) :
    b ^ k ≤ Real.exp x := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hstep : b ≤ Real.exp (x / (k : ℝ)) :=
    hsum.trans (Real.sum_le_exp_of_nonneg (div_nonneg hx hkR.le) n)
  have hpow := pow_le_pow_left₀ hb hstep k
  rw [← Real.exp_nat_mul] at hpow
  have hmul : (k : ℝ) * (x / (k : ℝ)) = x := by field_simp [hkR.ne']
  rwa [hmul] at hpow
theorem exp_upper_of_dyadic {x u : ℝ} (k n : ℕ) (hk : 0 < k) (hn : 0 < n)
    (habs : |x / (k : ℝ)| ≤ 1)
    (hub : (∑ m ∈ Finset.range n, (x / (k : ℝ)) ^ m / (m.factorial : ℝ)) +
      |x / (k : ℝ)| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) ≤ u) :
    Real.exp x ≤ u ^ k := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hbnd := Real.exp_bound habs hn
  have hle : Real.exp (x / (k : ℝ)) ≤ u := by
    linarith [(abs_sub_le_iff.mp hbnd).1]
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hle k
  rw [← Real.exp_nat_mul] at hpow
  have hmul : (k : ℝ) * (x / (k : ℝ)) = x := by field_simp [hkR.ne']
  rwa [hmul] at hpow
end BuchstabSwitchingK2.FiniteSlabs
section
namespace BuchstabSwitchingK2.FiniteSlabs
open Complex Set Filter Topology Metric MeasureTheory ArithmeticFunction
open BuchstabSwitchingK2.SmoothExplicitFormula
open scoped BigOperators
noncomputable section
private def ceilDivNat (a b : ℕ) : ℕ := (a + b - 1) / b
private lemma div_le_ceilDivNat_real (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDivNat a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  unfold ceilDivNat
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    have hmod : Nat.mod (a + b - 1) b < b := Nat.mod_lt _ hb
    have hdiv : b * ((a + b - 1) / b) + Nat.mod (a + b - 1) b = a + b - 1 := Nat.div_add_mod _ b
    rw [Nat.mul_comm] at hdiv; omega
  exact_mod_cast h1
private lemma natDiv_real_le_div (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b
theorem eulerMascheroniConstant_gt_57_div_100 : (57 / 100 : ℝ) < Real.eulerMascheroniConstant := by
  have hlt : Real.eulerMascheroniSeq 80 < Real.eulerMascheroniConstant :=
    Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 80
  have hsum_nat : (4965450 : ℕ) ≤ ∑ k ∈ Finset.range 80, 1000000 / (k + 1) := by decide
  have hharm : (4965450 / 1000000 : ℝ) ≤ (harmonic 80 : ℝ) := by
    have hcast : (harmonic 80 : ℝ) = ∑ k ∈ Finset.range 80, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      unfold harmonic
      push_cast
      simp [one_div]
    rw [hcast, div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000)]
    have h1 : (4965450 : ℝ) ≤ ∑ k ∈ Finset.range 80, ((1000000 / (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    have h2 : ∑ k ∈ Finset.range 80, ((1000000 / (k + 1) : ℕ) : ℝ) ≤
        (∑ k ∈ Finset.range 80, (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) * 1000000 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      have hk := natDiv_real_le_div 1000000 (Nat.succ_pos k)
      have heq : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) * 1000000 = 1000000 / ((k + 1 : ℕ) : ℝ) := by ring
      rw [heq]
      simpa using hk
    exact h1.trans h2
  have hlog3 : Real.log 3 < 109862 / 100000 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hstep : (1316075 / 1000000 : ℝ) ^ 4 ≤ Real.exp (109862 / 100000 : ℝ) := by
      apply exp_lower_of_dyadic 4 8 (by decide) (by norm_num) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact lt_of_lt_of_le (by norm_num) hstep
  have hlog81 : Real.log (80 + 1 : ℝ) < 439448 / 100000 := by
    have h81 : (80 + 1 : ℝ) = (3 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h81, Real.log_pow]
    push_cast
    linarith
  have hseq : (57 / 100 : ℝ) < Real.eulerMascheroniSeq 80 := by
    unfold Real.eulerMascheroniSeq
    linarith
  exact lt_trans hseq hlt
theorem log_pi_gt_11447 : (11447 / 10000 : ℝ) < Real.log Real.pi := by
  rw [Real.lt_log_iff_exp_lt Real.pi_pos]
  have hstep : Real.exp (11447 / 10000 : ℝ) ≤ (133133 / 100000 : ℝ) ^ 4 := by
    apply exp_upper_of_dyadic 4 8 (by decide) (by decide)
    · rw [abs_of_nonneg (by norm_num)]; norm_num
    · rw [abs_of_nonneg (by norm_num)]
      norm_num [Finset.sum_range_succ, Nat.factorial]
  have hpi := Real.pi_gt_d6
  exact lt_of_le_of_lt hstep (by norm_num at hpi ⊢; linarith)
theorem log_pi_lt_11448 : Real.log Real.pi < (11448 / 10000 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp Real.pi_pos]
  have hstep : (133135 / 100000 : ℝ) ^ 4 ≤ Real.exp (11448 / 10000 : ℝ) := by
    apply exp_lower_of_dyadic 4 8 (by decide) (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hpi := Real.pi_lt_d4
  exact lt_of_lt_of_le (by norm_num at hpi ⊢; linarith) hstep
def digammaTerm (k : ℕ) (z : ℂ) : ℂ :=
  ((k + 1 : ℕ) : ℂ)⁻¹ - (z + (k : ℂ))⁻¹
def digammaSeries (z : ℂ) : ℂ :=
  -(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, digammaTerm k z
lemma digammaTerm_eq_div {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    digammaTerm k z = (z - 1) / (((k + 1 : ℕ) : ℂ) * (z + (k : ℂ))) := by
  unfold digammaTerm
  have hk1 : (((k + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hzk : z + (k : ℂ) ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
  field_simp [hk1, hzk]
  push_cast
  ring
lemma norm_digammaTerm_le_of_pos_re {z : ℂ} (hz : 0 < z.re) {k : ℕ} (hk : 1 ≤ k) :
    ‖digammaTerm k z‖ ≤ ‖z - 1‖ / (k : ℝ) ^ 2 := by
  rw [digammaTerm_eq_div hz, norm_div, norm_mul, Complex.norm_natCast]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hzk_ge : (k : ℝ) ≤ ‖z + (k : ℂ)‖ := by
    have hre : (k : ℝ) ≤ (z + (k : ℂ)).re := by simp; linarith
    exact hre.trans (Complex.re_le_norm _)
  have hk1_ge : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hprod : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * ‖z + (k : ℂ)‖ := by
    nlinarith [norm_nonneg (z + (k : ℂ))]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hprod
lemma summable_digammaTerm {z : ℂ} (hz : 0 < z.re) :
    Summable (fun k : ℕ => digammaTerm k z) := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ => ‖z - 1‖ * ((k : ℝ) ^ 2)⁻¹) ?_ ?_
  · exact (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left _
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
    simpa [div_eq_mul_inv] using norm_digammaTerm_le_of_pos_re hz hk
private lemma not_neg_nat_of_re_pos' {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
private lemma differentiableOn_digammaSeries :
    DifferentiableOn ℂ digammaSeries {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsum_unif : SummableLocallyUniformlyOn digammaTerm {z : ℂ | 0 < z.re} := by
    refine SummableLocallyUniformlyOn.of_locally_bounded_eventually hopen fun K hK hKc => ?_
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
    let C : ℝ := |R| + 1
    refine ⟨fun k : ℕ => C * ((k : ℝ) ^ 2)⁻¹,
      (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left C, ?_⟩
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk z hzK
    have hz_re : 0 < z.re := hK hzK
    have hz_norm : ‖z‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hzK
    have hz1 : ‖z - 1‖ ≤ C := by
      have htri := norm_sub_le z (1 : ℂ)
      rw [norm_one] at htri
      dsimp [C]
      linarith [le_abs_self R]
    calc ‖digammaTerm k z‖ ≤ ‖z - 1‖ / (k : ℝ) ^ 2 := norm_digammaTerm_le_of_pos_re hz_re hk
      _ ≤ C / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right hz1 (sq_nonneg _)
      _ = C * ((k : ℝ) ^ 2)⁻¹ := div_eq_mul_inv _ _
  have hd_tsum : DifferentiableOn ℂ (fun z => ∑' k : ℕ, digammaTerm k z) {z : ℂ | 0 < z.re} := by
    refine hsum_unif.differentiableOn hopen fun k z hz => ?_
    have hz' : 0 < z.re := hz
    have hzk : z + (k : ℂ) ≠ 0 :=
      Complex.ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
    unfold digammaTerm
    exact (differentiableAt_const _).sub ((differentiableAt_id.add_const _).inv hzk)
  exact (differentiableOn_const _).add hd_tsum
private lemma differentiableOn_digamma_rightHalf' :
    DifferentiableOn ℂ Complex.digamma {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdG : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} :=
    fun z hz => (Complex.differentiableAt_Gamma z (not_neg_nat_of_re_pos' hz)).differentiableWithinAt
  have hanG : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} := hdG.analyticOnNhd hopen
  intro z hz
  rw [Complex.digamma_def]
  have ha := hanG z hz
  exact (ha.deriv.differentiableAt.fun_div ha.differentiableAt
    (Complex.Gamma_ne_zero (not_neg_nat_of_re_pos' hz))).differentiableWithinAt
private lemma digamma_ofReal_eq_deriv_log_Gamma' {t : ℝ} (ht : 0 < t) :
    Complex.digamma (t : ℂ) = ((deriv (Real.log ∘ Real.Gamma) t : ℝ) : ℂ) := by
  have ht_re : 0 < (t : ℂ).re := by simp [ht]
  have hdC : DifferentiableAt ℂ Complex.Gamma (t : ℂ) :=
    Complex.differentiableAt_Gamma (t : ℂ) (not_neg_nat_of_re_pos' ht_re)
  have hdR : DifferentiableAt ℝ Real.Gamma t :=
    Real.differentiableAt_Gamma fun m => ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hcompC : HasDerivAt (fun x : ℝ => Complex.Gamma (x : ℂ)) (deriv Complex.Gamma (t : ℂ)) t :=
    hdC.hasDerivAt.comp_ofReal
  have hcompR : HasDerivAt (fun x : ℝ => ((Real.Gamma x : ℝ) : ℂ)) ((deriv Real.Gamma t : ℝ) : ℂ) t :=
    hdR.hasDerivAt.ofReal_comp
  have hfun : (fun x : ℝ => ((Real.Gamma x : ℝ) : ℂ)) = fun x : ℝ => Complex.Gamma (x : ℂ) := by
    ext x; exact (Complex.Gamma_ofReal x).symm
  have hder_eq : deriv Complex.Gamma (t : ℂ) = ((deriv Real.Gamma t : ℝ) : ℂ) :=
    hcompC.unique (hfun ▸ hcompR)
  have hlog_der : deriv (Real.log ∘ Real.Gamma) t = deriv Real.Gamma t / Real.Gamma t := by
    rw [Function.comp_def, deriv.log hdR (Real.Gamma_pos_of_pos ht).ne']
  rw [Complex.digamma_def, logDeriv_apply, hder_eq, Complex.Gamma_ofReal, hlog_der,
    Complex.ofReal_div]
theorem digamma_eq_digammaSeries {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma z = digammaSeries z := by
  have hIoo : ∀ x : ℝ, x ∈ Ioo (1 : ℝ) 2 → Complex.digamma (x : ℂ) = digammaSeries (x : ℂ) := by
    intro x ⟨hx1, hx2⟩
    have hx_pos : 0 < x := lt_trans zero_lt_one hx1
    have hx_re : 0 < (x : ℂ).re := by simp [hx_pos]
    let f : ℝ → ℝ := Real.log ∘ Real.Gamma
    have hc : ConvexOn ℝ (Ioi 0) f := Real.convexOn_log_Gamma
    have h_rec : ∀ t : ℝ, 0 < t → f (t + 1) = f t + Real.log t := fun t ht => by
      simp only [f, Function.comp_apply, Real.Gamma_add_one ht.ne',
        Real.log_mul ht.ne' (Real.Gamma_pos_of_pos ht).ne', add_comm]
    have hder : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ f t := fun t ht =>
      (Real.differentiableAt_Gamma fun m => ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) m])).log
        (Real.Gamma_pos_of_pos ht).ne'
    have hder_rec : ∀ t : ℝ, 0 < t → deriv f (t + 1) = deriv f t + 1 / t := fun t ht => by
      rw [← deriv_comp_add_const, one_div, ← Real.deriv_log,
        ← deriv_add (hder t ht) (Real.differentiableAt_log ht.ne')]
      apply EventuallyEq.deriv_eq
      filter_upwards [eventually_gt_nhds ht] with u hu using h_rec u hu
    have hmono : ∀ a b : ℝ, 0 < a → a < b → deriv f a ≤ deriv f b := by
      intro a b ha hab
      have hb : 0 < b := lt_trans ha hab
      exact (hc.deriv_le_slope ha hb hab (hder a ha)).trans
        (hc.slope_le_deriv ha hb hab (hder b hb))
    have hpartial : ∀ n : ℕ,
        (-(Real.eulerMascheroniConstant : ℂ) + ∑ k ∈ Finset.range n, digammaTerm k (x : ℂ)) -
            Complex.digamma (x : ℂ) =
          ((deriv f ((n : ℝ) + 1) - deriv f (x + (n : ℝ)) : ℝ) : ℂ) := by
      intro n
      have h1 := Complex.digamma_apply_add_nat (not_neg_nat_of_re_pos' hx_re) n
      have h2 := Complex.digamma_nat_add_one n
      have hharm : ((harmonic n : ℚ) : ℂ) = ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹ := by
        unfold harmonic; push_cast; rfl
      rw [hharm] at h2
      have hsum_split : ∑ k ∈ Finset.range n, digammaTerm k (x : ℂ) =
          (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹) -
            ∑ k ∈ Finset.range n, ((x : ℂ) + (k : ℂ))⁻¹ := by
        unfold digammaTerm; exact Finset.sum_sub_distrib _ _
      have hn1_eq : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      have hxn_eq : ((x : ℂ) + (n : ℂ)) = ((x + (n : ℝ) : ℝ) : ℂ) := by push_cast; ring
      have hd_n1 := digamma_ofReal_eq_deriv_log_Gamma' (show 0 < (n : ℝ) + 1 by positivity)
      have hd_xn := digamma_ofReal_eq_deriv_log_Gamma' (show 0 < x + (n : ℝ) by positivity)
      rw [← hn1_eq] at hd_n1
      rw [← hxn_eq] at hd_xn
      rw [hsum_split, Complex.ofReal_sub, ← hd_n1, ← hd_xn]
      linear_combination h1 - h2
    have htend_diff : Tendsto (fun n : ℕ =>
        (-(Real.eulerMascheroniConstant : ℂ) + ∑ k ∈ Finset.range n, digammaTerm k (x : ℂ)) -
          Complex.digamma (x : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
      rw [hpartial n, Complex.norm_real, Real.norm_eq_abs]
      have hlo := hmono ((n : ℝ) + 1) (x + (n : ℝ)) (by positivity) (by linarith)
      have hhi := hmono (x + (n : ℝ)) (((n : ℝ) + 1) + 1) (by positivity) (by linarith)
      rw [hder_rec ((n : ℝ) + 1) (by positivity)] at hhi
      rw [abs_le]; constructor <;> linarith
    have htend_lhs : Tendsto (fun n : ℕ =>
        (-(Real.eulerMascheroniConstant : ℂ) + ∑ k ∈ Finset.range n, digammaTerm k (x : ℂ)) -
          Complex.digamma (x : ℂ)) atTop (𝓝 (digammaSeries (x : ℂ) - Complex.digamma (x : ℂ))) :=
      ((tendsto_const_nhds.add (summable_digammaTerm hx_re).hasSum.tendsto_sum_nat).sub
        tendsto_const_nhds)
    exact (sub_eq_zero.mp (tendsto_nhds_unique htend_lhs htend_diff)).symm
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have han1 : AnalyticOnNhd ℂ Complex.digamma U := differentiableOn_digamma_rightHalf'.analyticOnNhd hopen
  have han2 : AnalyticOnNhd ℂ digammaSeries U := differentiableOn_digammaSeries.analyticOnNhd hopen
  have hz0 : (3 / 2 : ℂ) ∈ U := by change (0 : ℝ) < (3 / 2 : ℂ).re; norm_num
  have hfreq : ∃ᶠ w in 𝓝[≠] (3 / 2 : ℂ), Complex.digamma w = digammaSeries w := by
    let seq : ℕ → ℂ := fun m => ((3 / 2 + 1 / ((m + 3 : ℕ) : ℝ) : ℝ) : ℂ)
    have hseq_tend : Tendsto seq atTop (𝓝[≠] (3 / 2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m => ?_⟩
      · have hr : Tendsto (fun m : ℕ => (3 / 2 : ℝ) + 1 / ((m + 3 : ℕ) : ℝ)) atTop (𝓝 (3 / 2 : ℝ)) := by
          have hinv : Tendsto (fun m : ℕ => ((m : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (3 : ℝ))))
          simpa [Function.comp_def, one_div, Nat.cast_add, Nat.cast_ofNat] using
            tendsto_const_nhds.add hinv
        have hc : ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) := by norm_num
        simpa [seq, Function.comp_def, hc] using (Complex.continuous_ofReal.tendsto (3 / 2 : ℝ)).comp hr
      · intro heq
        have h := congrArg Complex.re heq
        dsimp only [seq] at h
        rw [Complex.ofReal_re] at h
        have h32 : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
        rw [h32] at h
        have hpos : (0 : ℝ) < 1 / ((m + 3 : ℕ) : ℝ) := by positivity
        linarith
    intro hnot
    obtain ⟨m, hm⟩ := (hseq_tend.eventually hnot).exists
    apply hm
    refine hIoo _ ⟨?_, ?_⟩
    · have : (0 : ℝ) < 1 / ((m + 3 : ℕ) : ℝ) := by positivity
      linarith
    · have : 1 / ((m + 3 : ℕ) : ℝ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 3 ≤ m + 3))
      linarith
  exact han1.eqOn_of_preconnected_of_frequently_eq han2
    (convex_halfSpace_re_gt 0).isPreconnected hz0 hfreq hz
theorem digamma_conj {z : ℂ} (hz : 0 < z.re) :
    starRingEnd ℂ (Complex.digamma z) = Complex.digamma (starRingEnd ℂ z) := by
  have hz' : 0 < (starRingEnd ℂ z).re := by simpa using hz
  rw [digamma_eq_digammaSeries hz, digamma_eq_digammaSeries hz']
  unfold digammaSeries
  rw [map_add, map_neg, Complex.conj_ofReal]
  congr 1
  have hsum := (summable_digammaTerm hz).hasSum
  have hconj : HasSum (fun k : ℕ => starRingEnd ℂ (digammaTerm k z))
      (starRingEnd ℂ (∑' k : ℕ, digammaTerm k z)) :=
    hsum.map (starRingEnd ℂ) Complex.continuous_conj
  have hterm : (fun k : ℕ => starRingEnd ℂ (digammaTerm k z)) =
      fun k : ℕ => digammaTerm k (starRingEnd ℂ z) := by
    ext k
    unfold digammaTerm
    simp [map_sub, map_add]
  rw [hterm] at hconj
  exact hconj.tsum_eq.symm
theorem re_digamma_ofReal_le_prefix_Icc {x : ℝ} (hx1 : 1 ≤ x) {N : ℕ} (hN : 1 ≤ N) :
    (Complex.digamma (x : ℂ)).re ≤
      -Real.eulerMascheroniConstant +
        (∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ) - 1 / (x + (k : ℝ)))) +
        (x - 1) / (N : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hx_re : 0 < (x : ℂ).re := by simp [hx_pos]
  rw [digamma_eq_digammaSeries hx_re]
  unfold digammaSeries
  have hsum := summable_digammaTerm hx_re
  have hre_sum : Summable (fun k : ℕ => (digammaTerm k (x : ℂ)).re) := by
    simpa [Function.comp_def] using Complex.reCLM.summable hsum
  have hre_lhs : (-(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, digammaTerm k (x : ℂ)).re =
      -Real.eulerMascheroniConstant + ∑' k : ℕ, (digammaTerm k (x : ℂ)).re := by
    rw [add_re, neg_re, ofReal_re]
    congr 1
    exact Complex.reCLM.map_tsum hsum
  rw [hre_lhs, ← hre_sum.sum_add_tsum_nat_add N]
  have hterm_re : ∀ k : ℕ, (digammaTerm k (x : ℂ)).re =
      1 / ((k + 1 : ℕ) : ℝ) - 1 / (x + (k : ℝ)) := by
    intro k
    unfold digammaTerm
    have hc1 : (((k + 1 : ℕ) : ℂ)) = ((((k + 1 : ℕ) : ℝ) : ℂ)) := by norm_cast
    have hc2 : (x : ℂ) + (k : ℂ) = ((x + (k : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hc1, hc2, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub,
      Complex.ofReal_re, one_div, one_div]
  have hpref : ∑ k ∈ Finset.range N, (digammaTerm k (x : ℂ)).re =
      ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ) - 1 / (x + (k : ℝ))) :=
    Finset.sum_congr rfl fun k _ => hterm_re k
  rw [hpref, ← add_assoc]
  have htele_sum : HasSum (fun j : ℕ => 1 / ((j + N : ℕ) : ℝ) - 1 / ((j + N + 1 : ℕ) : ℝ)) (1 / (N : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ m : ℕ, ∑ j ∈ Finset.range m,
          (1 / ((j + N : ℕ) : ℝ) - 1 / ((j + N + 1 : ℕ) : ℝ)) =
          1 / (N : ℝ) - 1 / ((m + N : ℕ) : ℝ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hpart]
      have hadd : Tendsto (fun m : ℕ => (m : ℝ) + (N : ℝ)) atTop atTop :=
        Filter.tendsto_atTop_add_const_right atTop (N : ℝ) tendsto_natCast_atTop_atTop
      have hlim : Tendsto (fun m : ℕ => ((m : ℝ) + (N : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hadd
      have hlim1 : Tendsto (fun m : ℕ => 1 / ((m + N : ℕ) : ℝ)) atTop (𝓝 0) := by
        simpa [one_div, Nat.cast_add] using hlim
      simpa [sub_zero] using hlim1.const_sub (1 / (N : ℝ))
    · intro j
      have hj_pos : (0 : ℝ) < ((j + N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hle : ((j + N : ℕ) : ℝ) ≤ ((j + N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hj_pos hle)
  have htele := htele_sum.mul_left (x - 1)
  have hle_pt : ∀ j : ℕ, (digammaTerm (j + N) (x : ℂ)).re ≤
      (x - 1) * (1 / ((j + N : ℕ) : ℝ) - 1 / ((j + N + 1 : ℕ) : ℝ)) := by
    intro j
    rw [hterm_re]
    set a : ℝ := ((j + N : ℕ) : ℝ)
    have ha : 0 < a := Nat.cast_pos.mpr (by omega)
    have ha1 : ((j + N + 1 : ℕ) : ℝ) = a + 1 := by simp [a]
    rw [ha1]
    have ha1_pos : 0 < a + 1 := by linarith
    have hax : 0 < x + a := by linarith
    have hlhs : 1 / (a + 1) - 1 / (x + a) = (x - 1) / ((a + 1) * (x + a)) := by
      field_simp [ha1_pos.ne', hax.ne']; ring
    have hrhs : (x - 1) * (1 / a - 1 / (a + 1)) = (x - 1) / ((a + 1) * a) := by
      field_simp [ha.ne', ha1_pos.ne']; ring
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_left (by linarith) (mul_pos ha1_pos ha)
      (mul_le_mul_of_nonneg_left (by linarith) ha1_pos.le)
  have hts : (∑' j : ℕ, (digammaTerm (j + N) (x : ℂ)).re) ≤ (x - 1) / (N : ℝ) := by
    have h := ((summable_nat_add_iff N).mpr hre_sum).tsum_le_tsum hle_pt htele.summable
    rw [htele.tsum_eq] at h
    exact h.trans_eq (by ring)
  exact add_le_add le_rfl hts
private lemma re_digamma_rat_le {num den N M : ℕ} (hden : 0 < den) (h1 : den ≤ num)
    (hN : 1 ≤ N)
    (hsum : ∑ k ∈ Finset.range N, ceilDivNat (1000000 * (num - den)) ((k + 1) * (num + den * k)) ≤ M) :
    (Complex.digamma (((num : ℝ) / (den : ℝ)) : ℂ)).re ≤
      -57 / 100 + (M : ℝ) / 1000000 + ((num : ℝ) / (den : ℝ) - 1) / (N : ℝ) := by
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hnumR : (0 : ℝ) < (num : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hden h1)
  have hx1 : (1 : ℝ) ≤ (num : ℝ) / (den : ℝ) := (one_le_div hdenR).mpr (by exact_mod_cast h1)
  have hpref := re_digamma_ofReal_le_prefix_Icc hx1 hN
  have hγ := eulerMascheroniConstant_gt_57_div_100
  have hsum_le : ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((num : ℝ) / (den : ℝ) + (k : ℝ))) ≤
      (M : ℝ) / 1000000 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000), Finset.sum_mul]
    have hM_real : (∑ k ∈ Finset.range N,
        ((ceilDivNat (1000000 * (num - den)) ((k + 1) * (num + den * k)) : ℕ) : ℝ)) ≤ (M : ℝ) := by
      exact_mod_cast hsum
    refine (Finset.sum_le_sum fun k _ => ?_).trans hM_real
    have hpos_b : 0 < (k + 1) * (num + den * k) := Nat.mul_pos (Nat.succ_pos k) (by omega)
    have hterm_eq : (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((num : ℝ) / (den : ℝ) + (k : ℝ))) * 1000000 =
        ((1000000 * (num - den) : ℕ) : ℝ) / (((k + 1) * (num + den * k) : ℕ) : ℝ) := by
      have hsub : ((num - den : ℕ) : ℝ) = (num : ℝ) - (den : ℝ) := Nat.cast_sub h1
      have hden_ne : (den : ℝ) ≠ 0 := hdenR.ne'
      have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hkd_ne : (num : ℝ) + (den : ℝ) * (k : ℝ) ≠ 0 := by positivity
      have hkd_ne' : (k : ℝ) * (den : ℝ) + (num : ℝ) ≠ 0 := by positivity
      have hnk_ne : (num : ℝ) / (den : ℝ) + (k : ℝ) ≠ 0 := by positivity
      push_cast
      rw [hsub]
      field_simp [hden_ne, hk1_ne, hkd_ne, hkd_ne', hnk_ne]
      ring
    rw [hterm_eq]
    exact div_le_ceilDivNat_real (1000000 * (num - den)) hpos_b
  rw [← Complex.ofReal_div]
  linarith
theorem re_digamma_1215_le : (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re ≤ -262 / 1000 := by
  have h := re_digamma_rat_le (num := 243) (den := 200) (N := 40) (M := 301750)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at h ⊢; linarith
theorem re_digamma_1715_le : (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re ≤ 229 / 1000 := by
  have h := re_digamma_rat_le (num := 343) (den := 200) (N := 40) (M := 780120)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at h ⊢; linarith
theorem sum_inv_succ_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 + Real.log (K : ℝ) := by
  induction K with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hih := ih hm1
      rw [Finset.sum_range_succ]
      have hstep : (1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) ≤
          Real.log ((m + 1 + 1 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hp1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hp2 : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hp2.ne' hp1.ne']
        have hinv := Real.one_sub_inv_le_log_of_pos (div_pos hp2 hp1)
        have heq : 1 - (((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))⁻¹ =
            1 / ((m + 1 + 1 : ℕ) : ℝ) := by
          field_simp [hp1.ne', hp2.ne']; push_cast; ring
        linarith
      linarith
theorem norm_digamma_le_log_of_quarter_le_re {z : ℂ} (hz : 1 / 4 ≤ z.re) :
    ‖Complex.digamma z‖ ≤ 10 + 5 * Real.log (1 + ‖z‖) := by
  have hz_pos : 0 < z.re := by linarith
  rw [digamma_eq_digammaSeries hz_pos]
  unfold digammaSeries
  have hsum := summable_digammaTerm hz_pos
  set K : ℕ := Nat.floor ‖z‖ + 1
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hK_ge : ‖z‖ < (K : ℝ) := by
    have := Nat.lt_floor_add_one ‖z‖
    simpa [K] using this
  have hK_le : (K : ℝ) ≤ 1 + ‖z‖ := by
    have hfl := Nat.floor_le (norm_nonneg z)
    dsimp [K]; push_cast; linarith
  rw [← hsum.sum_add_tsum_nat_add K]
  have hγ : ‖-(Real.eulerMascheroniConstant : ℂ)‖ ≤ 2 / 3 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant)]
    exact Real.eulerMascheroniConstant_lt_two_thirds.le
  have hhead : ‖∑ k ∈ Finset.range K, digammaTerm k z‖ ≤ 5 * (1 + Real.log (K : ℝ)) := by
    calc ‖∑ k ∈ Finset.range K, digammaTerm k z‖
        ≤ ∑ k ∈ Finset.range K, ‖digammaTerm k z‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range K, 5 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          unfold digammaTerm
          have h1 : ‖(((k + 1 : ℕ) : ℂ))⁻¹‖ = 1 / ((k + 1 : ℕ) : ℝ) := by
            rw [norm_inv, Complex.norm_natCast, one_div]
          have h2 : ‖(z + (k : ℂ))⁻¹‖ ≤ 4 / ((k + 1 : ℕ) : ℝ) := by
            rw [norm_inv, ← one_div]
            have hre : ((k + 1 : ℕ) : ℝ) / 4 ≤ (z + (k : ℂ)).re := by
              simp; linarith
            have hnorm_ge : ((k + 1 : ℕ) : ℝ) / 4 ≤ ‖z + (k : ℂ)‖ :=
              hre.trans (Complex.re_le_norm _)
            rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hnorm_ge) (by positivity)]
            linarith
          have htri := norm_sub_le ((((k + 1 : ℕ) : ℂ))⁻¹) ((z + (k : ℂ))⁻¹)
          have h5 : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) + 4 / ((k + 1 : ℕ) : ℝ) =
              5 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by ring
          linarith
      _ = 5 * ∑ k ∈ Finset.range K, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ 5 * (1 + Real.log (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_succ_le_one_add_log hK1) (by norm_num)
  have htail : ‖∑' j : ℕ, digammaTerm (j + K) z‖ ≤ 2 := by
    have htele1 : HasSum (fun j : ℕ => 1 / ((j + K : ℕ) : ℝ) - 1 / ((j + K + 1 : ℕ) : ℝ)) (1 / (K : ℝ)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ m : ℕ, ∑ j ∈ Finset.range m,
            (1 / ((j + K : ℕ) : ℝ) - 1 / ((j + K + 1 : ℕ) : ℝ)) =
            1 / (K : ℝ) - 1 / ((m + K : ℕ) : ℝ) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]; push_cast; ring
        simp_rw [hpart]
        have hlim : Tendsto (fun m : ℕ => ((m : ℝ) + (K : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hlim' : Tendsto (fun m : ℕ => 1 / ((m + K : ℕ) : ℝ)) atTop (𝓝 0) := by
          simpa [one_div, Nat.cast_add] using hlim
        simpa [sub_zero] using tendsto_const_nhds.sub hlim'
      · intro j
        have hj_pos : (0 : ℝ) < ((j + K : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        linarith [one_div_le_one_div_of_le hj_pos (show ((j + K : ℕ) : ℝ) ≤ ((j + K + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ _)]
    have htele := htele1.mul_left ‖z - 1‖
    have hpt : ∀ j : ℕ, ‖digammaTerm (j + K) z‖ ≤
        ‖z - 1‖ * (1 / ((j + K : ℕ) : ℝ) - 1 / ((j + K + 1 : ℕ) : ℝ)) := by
      intro j
      rw [digammaTerm_eq_div hz_pos, norm_div, norm_mul, Complex.norm_natCast]
      have hjp : (0 : ℝ) < ((j + K : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hj1 : (0 : ℝ) < ((j + K + 1 : ℕ) : ℝ) := by positivity
      have hzk_ge : ((j + K : ℕ) : ℝ) ≤ ‖z + ((j + K : ℕ) : ℂ)‖ := by
        have hre : ((j + K : ℕ) : ℝ) ≤ (z + ((j + K : ℕ) : ℂ)).re := by simp; linarith
        exact hre.trans (Complex.re_le_norm _)
      have hrhs : ‖z - 1‖ * (1 / ((j + K : ℕ) : ℝ) - 1 / ((j + K + 1 : ℕ) : ℝ)) =
          ‖z - 1‖ / (((j + K + 1 : ℕ) : ℝ) * ((j + K : ℕ) : ℝ)) := by
        field_simp [hjp.ne', hj1.ne']; push_cast; ring
      rw [hrhs]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hzk_ge hj1.le)
    have hsum_shift : Summable (fun j : ℕ => ‖digammaTerm (j + K) z‖) :=
      (summable_nat_add_iff K).mpr hsum.norm
    have hnorm_le := (norm_tsum_le_tsum_norm hsum_shift).trans (hsum_shift.tsum_le_tsum hpt htele.summable)
    rw [htele.tsum_eq] at hnorm_le
    have hz1 : ‖z - 1‖ ≤ ‖z‖ + 1 := by simpa using norm_sub_le z 1
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfrac : ‖z - 1‖ * (1 / (K : ℝ)) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ hK_pos]
      have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      linarith
    exact hnorm_le.trans hfrac
  have hlogK : Real.log (K : ℝ) ≤ Real.log (1 + ‖z‖) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < K)) hK_le
  have htri1 := norm_add_le (-(Real.eulerMascheroniConstant : ℂ))
    ((∑ k ∈ Finset.range K, digammaTerm k z) + ∑' j : ℕ, digammaTerm (j + K) z)
  have htri2 := norm_add_le (∑ k ∈ Finset.range K, digammaTerm k z)
    (∑' j : ℕ, digammaTerm (j + K) z)
  linarith
private def ppFin60 : Finset ℕ :=
  {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59}
private def ppCap60 (n : ℕ) : ℕ :=
  match n with
  | 2 => 12885 | 3 => 7627 | 4 => 2402 | 5 => 3240 | 7 => 1742 | 8 => 448 | 9 => 531
  | 16 => 102 | 25 => 72 | 27 => 42 | 32 => 19 | 49 => 23
  | _ => if n ≤ 20 then ceilDivNat 30000000 (n ^ 2 * 268) else ceilDivNat 41200000 (n ^ 2 * 360)
private lemma ppFin60_cover_aux :
    ∀ n ∈ Finset.range 61, n ∈ ppFin60 ∨ n = 0 ∨ n = 1 ∨ ∃ a ∈ Finset.range 61,
      1 < a ∧ a < n ∧ a ∣ n ∧ Nat.Coprime a (n / a) := by decide
private lemma ppFin60_subset_range : ppFin60 ⊆ Finset.range 61 := by decide
private lemma sum_ppCap60_le : ∑ n ∈ ppFin60, ppCap60 n ≤ 32250 := by decide
theorem neg_logDeriv_zeta_243_le :
    (∑' n : ℕ, (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ))) ≤ 335 / 1000 := by
  have hterm_nn : ∀ n : ℕ, 0 ≤ (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ)) := fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hrpow_lb : ∀ {a b : ℝ}, 0 ≤ a → 1 ≤ b → a ^ (7 : ℕ) ≤ b ^ (17 : ℕ) →
      a ≤ b ^ (243 / 100 : ℝ) := by
    intro a b ha hb hpow
    have hl : a = (a ^ (7 : ℕ)) ^ (1 / 7 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    have hr : b ^ (17 / 7 : ℝ) = (b ^ (17 : ℕ)) ^ (1 / 7 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have h1 : a ≤ b ^ (17 / 7 : ℝ) := by
      rw [hl, hr]
      exact Real.rpow_le_rpow (by positivity) hpow (by norm_num)
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hb (by norm_num))
  have hrpow43_lb : ∀ {a b : ℝ}, 0 ≤ a → 1 ≤ b → a ^ (7 : ℕ) ≤ b ^ (3 : ℕ) →
      a ≤ b ^ (43 / 100 : ℝ) := by
    intro a b ha hb hpow
    have hl : a = (a ^ (7 : ℕ)) ^ (1 / 7 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    have hr : b ^ (3 / 7 : ℝ) = (b ^ (3 : ℕ)) ^ (1 / 7 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have h1 : a ≤ b ^ (3 / 7 : ℝ) := by
      rw [hl, hr]
      exact Real.rpow_le_rpow (by positivity) hpow (by norm_num)
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hb (by norm_num))
  have h61_rpow : (58 / 10 : ℝ) ≤ (61 : ℝ) ^ (43 / 100 : ℝ) :=
    hrpow43_lb (by norm_num) (by norm_num) (by norm_num)
  have hlog61 : Real.log (61 : ℝ) ≤ 412 / 100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hstep : (16736 / 10000 : ℝ) ^ 8 ≤ Real.exp (412 / 100 : ℝ) := by
      apply exp_lower_of_dyadic 8 8 (by decide) (by norm_num) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact le_trans (by norm_num) hstep
  have hlog_tail : ∀ n : ℕ, 61 ≤ n → Real.log (n : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ) ^ (43 / 100 : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn61 : (61 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : Real.log ((n : ℝ) / 61) ≤ (100 / 43 : ℝ) * (((n : ℝ) / 61) ^ (43 / 100 : ℝ) - 1) := by
      have hlog_sub := Real.log_le_sub_one_of_pos
        (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 61) (43 / 100 : ℝ))
      rw [Real.log_rpow (by positivity)] at hlog_sub
      linarith
    have hlog_split : Real.log (n : ℝ) = Real.log 61 + Real.log ((n : ℝ) / 61) := by
      rw [Real.log_div hn_pos.ne' (by norm_num)]; ring
    have hrpow_div : ((n : ℝ) / 61) ^ (43 / 100 : ℝ) = (n : ℝ) ^ (43 / 100 : ℝ) / (61 : ℝ) ^ (43 / 100 : ℝ) :=
      Real.div_rpow hn_pos.le (by norm_num) _
    have hnrpow_ge : (58 / 10 : ℝ) ≤ (n : ℝ) ^ (43 / 100 : ℝ) :=
      h61_rpow.trans (Real.rpow_le_rpow (by norm_num) hn61 (by norm_num))
    have hdiv_le : (n : ℝ) ^ (43 / 100 : ℝ) / (61 : ℝ) ^ (43 / 100 : ℝ) ≤
        (n : ℝ) ^ (43 / 100 : ℝ) / (58 / 10 : ℝ) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le _) (by norm_num) h61_rpow
    rw [hrpow_div] at h1
    rw [hlog_split]
    linarith
  have htail_pt : ∀ j : ℕ, (Λ (j + 61) : ℝ) / (((j + 61 : ℕ) : ℝ) ^ (243 / 100 : ℝ)) ≤
      (3 / 4 : ℝ) * (1 / ((j + 60 : ℕ) : ℝ) - 1 / ((j + 61 : ℕ) : ℝ)) := by
    intro j
    have hn61 : 61 ≤ j + 61 := by omega
    have hn_pos : (0 : ℝ) < ((j + 61 : ℕ) : ℝ) := by positivity
    have hΛ_le : (Λ (j + 61) : ℝ) ≤ Real.log ((j + 61 : ℕ) : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    have hrpow_split : ((j + 61 : ℕ) : ℝ) ^ (243 / 100 : ℝ) =
        ((j + 61 : ℕ) : ℝ) ^ (43 / 100 : ℝ) * ((j + 61 : ℕ) : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]; congr 1; norm_num
    have h1 : (Λ (j + 61) : ℝ) / (((j + 61 : ℕ) : ℝ) ^ (243 / 100 : ℝ)) ≤
        (3 / 4 : ℝ) / ((j + 61 : ℕ) : ℝ) ^ (2 : ℕ) := by
      rw [hrpow_split]
      have hnum : (Λ (j + 61) : ℝ) ≤ (3 / 4 : ℝ) * ((j + 61 : ℕ) : ℝ) ^ (43 / 100 : ℝ) :=
        hΛ_le.trans (hlog_tail (j + 61) hn61)
      have hpos43 : 0 < ((j + 61 : ℕ) : ℝ) ^ (43 / 100 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      rw [div_le_div_iff₀ (mul_pos hpos43 (by positivity)) (by positivity)]
      nlinarith
    have h2 : (3 / 4 : ℝ) / ((j + 61 : ℕ) : ℝ) ^ (2 : ℕ) ≤
        (3 / 4 : ℝ) * (1 / ((j + 60 : ℕ) : ℝ) - 1 / ((j + 61 : ℕ) : ℝ)) := by
      have hp0 : (0 : ℝ) < ((j + 60 : ℕ) : ℝ) := by positivity
      have hrhs : (3 / 4 : ℝ) * (1 / ((j + 60 : ℕ) : ℝ) - 1 / ((j + 61 : ℕ) : ℝ)) =
          (3 / 4 : ℝ) / (((j + 60 : ℕ) : ℝ) * ((j + 61 : ℕ) : ℝ)) := by
        field_simp [hp0.ne', hn_pos.ne']; push_cast; ring
      rw [hrhs]
      have hsq : ((j + 60 : ℕ) : ℝ) * ((j + 61 : ℕ) : ℝ) ≤ ((j + 61 : ℕ) : ℝ) ^ (2 : ℕ) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (j + 60)) hn_pos.le
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
    exact h1.trans h2
  have htele1 : HasSum (fun j : ℕ => 1 / ((j + 60 : ℕ) : ℝ) - 1 / ((j + 61 : ℕ) : ℝ)) (1 / (60 : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ m : ℕ, ∑ j ∈ Finset.range m,
          (1 / ((j + 60 : ℕ) : ℝ) - 1 / ((j + 61 : ℕ) : ℝ)) =
          1 / (60 : ℝ) - 1 / ((m + 60 : ℕ) : ℝ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hpart]
      have hlim : Tendsto (fun m : ℕ => ((m : ℝ) + (60 : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim' : Tendsto (fun m : ℕ => 1 / ((m + 60 : ℕ) : ℝ)) atTop (𝓝 0) := by
        simpa [one_div, Nat.cast_add] using hlim
      simpa [sub_zero] using tendsto_const_nhds.sub hlim'
    · intro j
      have hp0 : (0 : ℝ) < ((j + 60 : ℕ) : ℝ) := by positivity
      linarith [one_div_le_one_div_of_le hp0 (show ((j + 60 : ℕ) : ℝ) ≤ ((j + 61 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ _)]
  have htele := htele1.mul_left (3 / 4 : ℝ)
  have hsummable : Summable (fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ))) := by
    rw [← summable_nat_add_iff 61]
    exact Summable.of_nonneg_of_le (fun j => hterm_nn (j + 61)) htail_pt htele.summable
  rw [← hsummable.sum_add_tsum_nat_add 61]
  have htail_le : (∑' j : ℕ, (Λ (j + 61) : ℝ) / (((j + 61 : ℕ) : ℝ) ^ (243 / 100 : ℝ))) ≤ 1 / 80 := by
    have hts := ((summable_nat_add_iff 61).mpr hsummable).tsum_le_tsum htail_pt htele.summable
    rw [htele.tsum_eq] at hts
    linarith

  have hpp_cover : ∀ n ∈ Finset.range 61, IsPrimePow n → n ∈ ppFin60 := by
    intro n hn hpp
    rcases ppFin60_cover_aux n hn with h | hnot
    · exact h
    · exfalso
      rcases hnot with rfl | rfl | ⟨a, _, ha1, han, hadvd, hcop⟩
      · exact hpp.ne_zero rfl
      · exact hpp.ne_one rfl
      · rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, hk, hpk⟩
        have hb1 : 1 < n / a := by
          have hmul := Nat.mul_div_cancel' hadvd
          by_contra hle
          have : n / a ≤ 1 := Nat.le_of_not_lt hle
          have : a * (n / a) ≤ a * 1 := Nat.mul_le_mul_left a this
          omega
        have ha_dvd : a ∣ p ^ k := by rw [hpk]; exact hadvd
        have hb_dvd : n / a ∣ p ^ k := by rw [hpk]; exact Nat.div_dvd_of_dvd hadvd
        obtain ⟨i, _, hi_eq⟩ := (Nat.dvd_prime_pow hp).mp ha_dvd
        obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hb_dvd
        have hi : 0 < i := by
          rcases Nat.eq_zero_or_pos i with rfl | h
          · simp at hi_eq; omega
          · exact h
        have hj : 0 < j := by
          rcases Nat.eq_zero_or_pos j with rfl | h
          · simp at hj_eq; omega
          · exact h
        have hp_dvd_a : p ∣ a := hi_eq ▸ dvd_pow_self p hi.ne'
        have hp_dvd_b : p ∣ n / a := hj_eq ▸ dvd_pow_self p hj.ne'
        exact hp.ne_one (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hp_dvd_a hp_dvd_b))
  have hsum_eq : ∑ n ∈ Finset.range 61, (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ)) =
      ∑ n ∈ ppFin60, (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ)) := by
    symm
    refine Finset.sum_subset ppFin60_subset_range fun n hn hnot => ?_
    have hnp : ¬ IsPrimePow n := fun hpp => hnot (hpp_cover n hn hpp)
    simp [ArithmeticFunction.vonMangoldt_apply, hnp]
  rw [hsum_eq]
  have hlog2 : Real.log 2 ≤ 6932 / 10000 := by have := Real.log_two_lt_d9; linarith
  have hlog3 : Real.log 3 ≤ 1099 / 1000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hstep : (13162 / 10000 : ℝ) ^ 4 ≤ Real.exp (1099 / 1000 : ℝ) := by
      apply exp_lower_of_dyadic 4 6 (by decide) (by norm_num) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact le_trans (by norm_num) hstep
  have hlog5 : Real.log 5 ≤ 161 / 100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hstep : (14955 / 10000 : ℝ) ^ 4 ≤ Real.exp (161 / 100 : ℝ) := by
      apply exp_lower_of_dyadic 4 6 (by decide) (by norm_num) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact le_trans (by norm_num) hstep
  have hlog7 : Real.log 7 ≤ 195 / 100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hstep : (16282 / 10000 : ℝ) ^ 4 ≤ Real.exp (195 / 100 : ℝ) := by
      apply exp_lower_of_dyadic 4 6 (by decide) (by norm_num) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact le_trans (by norm_num) hstep
  have hlog20 : Real.log 20 ≤ 3 := by
    have h20 : (20 : ℝ) = 2 * 2 * 5 := by norm_num
    rw [h20, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have h2p : (538 / 100 : ℝ) ≤ (2 : ℝ) ^ (243 / 100 : ℝ) := hrpow_lb (by norm_num) (by norm_num) (by norm_num)
  have h3p : (1441 / 100 : ℝ) ≤ (3 : ℝ) ^ (243 / 100 : ℝ) := hrpow_lb (by norm_num) (by norm_num) (by norm_num)
  have h4p : (289 / 10 : ℝ) ≤ (4 : ℝ) ^ (243 / 100 : ℝ) := hrpow_lb (by norm_num) (by norm_num) (by norm_num)
  have h5p : (497 / 10 : ℝ) ≤ (5 : ℝ) ^ (243 / 100 : ℝ) := hrpow_lb (by norm_num) (by norm_num) (by norm_num)
  have h7p : (112 : ℝ) ≤ (7 : ℝ) ^ (243 / 100 : ℝ) := hrpow_lb (by norm_num) (by norm_num) (by norm_num)
  have h8p : (155 : ℝ) ≤ (8 : ℝ) ^ (243 / 100 : ℝ) := hrpow_lb (by norm_num) (by norm_num) (by norm_num)
  have h9p : (207 : ℝ) ≤ (9 : ℝ) ^ (243 / 100 : ℝ) := hrpow_lb (by norm_num) (by norm_num) (by norm_num)
  have h10_43 : (268 / 100 : ℝ) ≤ (10 : ℝ) ^ (43 / 100 : ℝ) := hrpow43_lb (by norm_num) (by norm_num) (by norm_num)
  have h20_43 : (360 / 100 : ℝ) ≤ (20 : ℝ) ^ (43 / 100 : ℝ) := hrpow43_lb (by norm_num) (by norm_num) (by norm_num)
  have hge10 : ∀ n : ℕ, 10 ≤ n → ((n : ℝ) ^ (2 : ℕ) * (268 / 100 : ℝ)) ≤ (n : ℝ) ^ (243 / 100 : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsplit : (n : ℝ) ^ (243 / 100 : ℝ) = (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (43 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]; congr 1; norm_num
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (h10_43.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num))) (by positivity)
  have hge20 : ∀ n : ℕ, 20 ≤ n → ((n : ℝ) ^ (2 : ℕ) * (360 / 100 : ℝ)) ≤ (n : ℝ) ^ (243 / 100 : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsplit : (n : ℝ) ^ (243 / 100 : ℝ) = (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (43 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]; congr 1; norm_num
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (h20_43.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num))) (by positivity)
  have hΛ_pow : ∀ (p k : ℕ), p.Prime → 1 ≤ k → Λ (p ^ k) = Real.log (p : ℝ) := fun p k hp hk => by
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega), ArithmeticFunction.vonMangoldt_apply_prime hp]

  have hΛ4 : Λ 4 = Real.log 2 := by
    have h := hΛ_pow 2 2 (by decide) (by decide); norm_num at h; exact h
  have hΛ8 : Λ 8 = Real.log 2 := by
    have h := hΛ_pow 2 3 (by decide) (by decide); norm_num at h; exact h
  have hΛ9 : Λ 9 = Real.log 3 := by
    have h := hΛ_pow 3 2 (by decide) (by decide); norm_num at h; exact h
  have hΛ16 : Λ 16 = Real.log 2 := by
    have h := hΛ_pow 2 4 (by decide) (by decide); norm_num at h; exact h
  have hΛ25 : Λ 25 = Real.log 5 := by
    have h := hΛ_pow 5 2 (by decide) (by decide); norm_num at h; exact h
  have hΛ27 : Λ 27 = Real.log 3 := by
    have h := hΛ_pow 3 3 (by decide) (by decide); norm_num at h; exact h
  have hΛ32 : Λ 32 = Real.log 2 := by
    have h := hΛ_pow 2 5 (by decide) (by decide); norm_num at h; exact h
  have hΛ49 : Λ 49 = Real.log 7 := by
    have h := hΛ_pow 7 2 (by decide) (by decide); norm_num at h; exact h
  have h10_ceil : ∀ n : ℕ, 10 ≤ n → n ≤ 20 → (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ)) ≤
      (ceilDivNat 30000000 (n ^ 2 * 268) : ℝ) / 100000 := by
    intro n h10 h20
    have hΛ : Λ n ≤ 3 := ArithmeticFunction.vonMangoldt_le_log.trans
      ((Real.log_le_log (by positivity) (by exact_mod_cast h20)).trans hlog20)
    have h1 : (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ)) ≤ 3 / ((n : ℝ) ^ (2 : ℕ) * (268 / 100 : ℝ)) :=
      div_le_div₀ (by norm_num) hΛ (by positivity) (hge10 n h10)
    have h2 := div_le_ceilDivNat_real 30000000 (show 0 < n ^ 2 * 268 by positivity)
    have h3 : (3 : ℝ) / ((n : ℝ) ^ (2 : ℕ) * (268 / 100 : ℝ)) =
        ((30000000 : ℕ) : ℝ) / ((n ^ 2 * 268 : ℕ) : ℝ) / 100000 := by
      push_cast; field_simp [show (n : ℝ) ≠ 0 by positivity]; ring
    rw [h3] at h1
    exact h1.trans (div_le_div_of_nonneg_right h2 (by norm_num))
  have h20_ceil : ∀ n : ℕ, 20 ≤ n → n ≤ 61 → (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ)) ≤
      (ceilDivNat 41200000 (n ^ 2 * 360) : ℝ) / 100000 := by
    intro n h20 h61
    have hΛ : Λ n ≤ 412 / 100 := ArithmeticFunction.vonMangoldt_le_log.trans
      ((Real.log_le_log (by positivity) (by exact_mod_cast h61)).trans hlog61)
    have h1 : (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ)) ≤ (412 / 100 : ℝ) / ((n : ℝ) ^ (2 : ℕ) * (360 / 100 : ℝ)) :=
      div_le_div₀ (by norm_num) hΛ (by positivity) (hge20 n h20)
    have h2 := div_le_ceilDivNat_real 41200000 (show 0 < n ^ 2 * 360 by positivity)
    have h3 : (412 / 100 : ℝ) / ((n : ℝ) ^ (2 : ℕ) * (360 / 100 : ℝ)) =
        ((41200000 : ℕ) : ℝ) / ((n ^ 2 * 360 : ℕ) : ℝ) / 100000 := by
      push_cast; field_simp [show (n : ℝ) ≠ 0 by positivity]; ring
    rw [h3] at h1
    exact h1.trans (div_le_div_of_nonneg_right h2 (by norm_num))
  have hcap_pt : ∀ n ∈ ppFin60, (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ)) ≤ (ppCap60 n : ℝ) / 100000 := by
    intro n hn
    by_cases hspec : n ∈ ({2, 3, 4, 5, 7, 8, 9, 16, 25, 27, 32, 49} : Finset ℕ)
    · fin_cases hspec
      · rw [ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 2)]
        exact (div_le_div₀ (by norm_num) hlog2 (by norm_num) h2p).trans (by norm_num [ppCap60])
      · rw [ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 3)]
        exact (div_le_div₀ (by norm_num) hlog3 (by norm_num) h3p).trans (by norm_num [ppCap60])
      · rw [hΛ4]; exact (div_le_div₀ (by norm_num) hlog2 (by norm_num) h4p).trans (by norm_num [ppCap60])
      · rw [ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 5)]
        exact (div_le_div₀ (by norm_num) hlog5 (by norm_num) h5p).trans (by norm_num [ppCap60])
      · rw [ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 7)]
        exact (div_le_div₀ (by norm_num) hlog7 (by norm_num) h7p).trans (by norm_num [ppCap60])
      · rw [hΛ8]; exact (div_le_div₀ (by norm_num) hlog2 (by norm_num) h8p).trans (by norm_num [ppCap60])
      · rw [hΛ9]; exact (div_le_div₀ (by norm_num) hlog3 (by norm_num) h9p).trans (by norm_num [ppCap60])
      · rw [hΛ16]; exact (div_le_div₀ (by norm_num) hlog2 (by norm_num) (hge10 16 (by decide))).trans (by norm_num [ppCap60])
      · rw [hΛ25]; exact (div_le_div₀ (by norm_num) hlog5 (by norm_num) (hge20 25 (by decide))).trans (by norm_num [ppCap60])
      · rw [hΛ27]; exact (div_le_div₀ (by norm_num) hlog3 (by norm_num) (hge20 27 (by decide))).trans (by norm_num [ppCap60])
      · rw [hΛ32]; exact (div_le_div₀ (by norm_num) hlog2 (by norm_num) (hge20 32 (by decide))).trans (by norm_num [ppCap60])
      · rw [hΛ49]; exact (div_le_div₀ (by norm_num) hlog7 (by norm_num) (hge20 49 (by decide))).trans (by norm_num [ppCap60])
    · have hbounds : 10 ≤ n ∧ n ≤ 61 ∧ ppCap60 n =
          if n ≤ 20 then ceilDivNat 30000000 (n ^ 2 * 268) else ceilDivNat 41200000 (n ^ 2 * 360) := by
        revert n hn hspec; decide
      rcases hbounds with ⟨h10, h61, hcap_eq⟩
      rw [hcap_eq]
      split_ifs with hle20
      · exact h10_ceil n h10 hle20
      · exact h20_ceil n (by omega) h61
  have hpref_le : ∑ n ∈ ppFin60, (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ)) ≤ 32250 / 100000 := by
    calc ∑ n ∈ ppFin60, (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ))
        ≤ ∑ n ∈ ppFin60, (ppCap60 n : ℝ) / 100000 := Finset.sum_le_sum hcap_pt
      _ = (∑ n ∈ ppFin60, (ppCap60 n : ℝ)) / 100000 := (Finset.sum_div ..).symm
      _ ≤ 32250 / 100000 := div_le_div_of_nonneg_right (by exact_mod_cast sum_ppCap60_le) (by norm_num)
  linarith
theorem tendsto_vertical_two_pole_zero (s₁ s₂ : ℂ) {σ₁ : ℝ}
    (h1 : s₁.re < σ₁) (h2 : s₂.re < σ₁) :
    Tendsto (fun T : ℝ =>
      ∫ y : ℝ in -T..T,
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - s₁) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - s₂)))
      atTop (𝓝 0) := by
  have hone : ∀ (a b : ℝ) (ha : 0 < a),
      ∀ T : ℝ, ∫ y : ℝ in -T..T, (1 : ℂ) / (((a : ℂ) + ((y - b : ℝ) : ℂ) * I)) =
        ((Real.arctan ((T - b) / a) - Real.arctan ((-T - b) / a) : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * Real.log ((a ^ 2 + (T - b) ^ 2) / (a ^ 2 + (-T - b) ^ 2)) : ℝ) : ℂ) * I := by
    intro a b ha T

    have hre_deriv : ∀ y : ℝ, HasDerivAt (fun u : ℝ => Real.arctan ((u - b) / a))
        (a / (a ^ 2 + (y - b) ^ 2)) y := by
      intro y
      have hlin : HasDerivAt (fun u : ℝ => (u - b) / a) (1 / a) y := by
        simpa using ((hasDerivAt_id y).sub_const b).div_const a
      refine (hlin.arctan).congr_deriv ?_
      have ha_ne : a ≠ 0 := ha.ne'
      have hden_ne : a ^ 2 + (y - b) ^ 2 ≠ 0 := by positivity
      field_simp [ha_ne, hden_ne]
    have him_deriv : ∀ y : ℝ, HasDerivAt (fun u : ℝ => -(1 / 2 : ℝ) * Real.log (a ^ 2 + (u - b) ^ 2))
        (-(y - b) / (a ^ 2 + (y - b) ^ 2)) y := by
      intro y
      have hsq : HasDerivAt (fun u : ℝ => a ^ 2 + (u - b) ^ 2) (2 * (y - b)) y := by
        have h1 : HasDerivAt (fun u : ℝ => u - b) 1 y := by
          simpa using (hasDerivAt_id y).sub_const b
        have h2 := h1.pow 2
        simpa [pow_one] using (hasDerivAt_const y (a ^ 2)).fun_add h2
      have hpos : a ^ 2 + (y - b) ^ 2 ≠ 0 := by positivity
      refine ((hsq.log hpos).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
      field_simp [hpos]
    have hre_cont : Continuous (fun y : ℝ => a / (a ^ 2 + (y - b) ^ 2)) :=
      continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        (fun y => show a ^ 2 + (y - b) ^ 2 ≠ 0 by positivity)
    have him_cont : Continuous (fun y : ℝ => -(y - b) / (a ^ 2 + (y - b) ^ 2)) :=
      (continuous_id.sub continuous_const).neg.div
        (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        (fun y => show a ^ 2 + (y - b) ^ 2 ≠ 0 by positivity)
    have hre_int : ∫ y : ℝ in -T..T, a / (a ^ 2 + (y - b) ^ 2) =
        Real.arctan ((T - b) / a) - Real.arctan ((-T - b) / a) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hre_deriv y)
        (hre_cont.intervalIntegrable _ _)
    have him_int : ∫ y : ℝ in -T..T, -(y - b) / (a ^ 2 + (y - b) ^ 2) =
        -(1 / 2 : ℝ) * Real.log ((a ^ 2 + (T - b) ^ 2) / (a ^ 2 + (-T - b) ^ 2)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => him_deriv y)
        (him_cont.intervalIntegrable _ _)]
      rw [Real.log_div (by positivity) (by positivity)]
      ring
    have hcongr : ∫ y : ℝ in -T..T, (1 : ℂ) / (((a : ℂ) + ((y - b : ℝ) : ℂ) * I)) =
        (∫ y : ℝ in -T..T, ((a / (a ^ 2 + (y - b) ^ 2) : ℝ) : ℂ)) +
          (∫ y : ℝ in -T..T, ((-(y - b) / (a ^ 2 + (y - b) ^ 2) : ℝ) : ℂ)) * I := by
      have h1 : ∀ y : ℝ, (1 : ℂ) / (((a : ℂ) + ((y - b : ℝ) : ℂ) * I)) =
          (((a / (a ^ 2 + (y - b) ^ 2) : ℝ) : ℂ)) +
            (((-(y - b) / (a ^ 2 + (y - b) ^ 2) : ℝ) : ℂ)) * I := by
        intro y
        have hden_pos : 0 < a ^ 2 + (y - b) ^ 2 := by positivity
        have hne : ((a : ℂ) + ((y - b : ℝ) : ℂ) * I) ≠ 0 := by
          intro h0; have := congrArg Complex.re h0; simp at this; linarith
        rw [div_eq_iff hne]
        apply Complex.ext <;>
          simp only [add_mul, mul_add, mul_assoc,
            Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            Complex.one_re, Complex.one_im] <;>
          field_simp [hden_pos.ne'] <;> ring
      simp_rw [h1]
      have hi1 : IntervalIntegrable (fun y : ℝ => ((a / (a ^ 2 + (y - b) ^ 2) : ℝ) : ℂ)) volume (-T) T :=
        (Complex.continuous_ofReal.comp hre_cont).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun y : ℝ => ((-(y - b) / (a ^ 2 + (y - b) ^ 2) : ℝ) : ℂ) * I) volume (-T) T :=
        ((Complex.continuous_ofReal.comp him_cont).mul continuous_const).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const]
    rw [hcongr, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hre_int, him_int]
    push_cast
    ring
  have ha1 : 0 < σ₁ - s₁.re := by linarith
  have ha2 : 0 < σ₁ - s₂.re := by linarith
  have hrewrite : ∀ T : ℝ,
      (∫ y : ℝ in -T..T,
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - s₁) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - s₂))) =
      ((Real.arctan ((T - s₁.im) / (σ₁ - s₁.re)) - Real.arctan ((-T - s₁.im) / (σ₁ - s₁.re))) -
       (Real.arctan ((T - s₂.im) / (σ₁ - s₂.re)) - Real.arctan ((-T - s₂.im) / (σ₁ - s₂.re))) : ℝ) -
      ((((1 / 2 : ℝ) * Real.log (((σ₁ - s₁.re) ^ 2 + (T - s₁.im) ^ 2) / ((σ₁ - s₁.re) ^ 2 + (-T - s₁.im) ^ 2))) -
        ((1 / 2 : ℝ) * Real.log (((σ₁ - s₂.re) ^ 2 + (T - s₂.im) ^ 2) / ((σ₁ - s₂.re) ^ 2 + (-T - s₂.im) ^ 2))) : ℝ) : ℂ) * I := by
    intro T
    have hc1 : ∀ y : ℝ, ((σ₁ : ℂ) + (y : ℂ) * I) - s₁ =
        ((σ₁ - s₁.re : ℝ) : ℂ) + ((y - s₁.im : ℝ) : ℂ) * I := fun y => by
      apply Complex.ext <;> simp
    have hc2 : ∀ y : ℝ, ((σ₁ : ℂ) + (y : ℂ) * I) - s₂ =
        ((σ₁ - s₂.re : ℝ) : ℂ) + ((y - s₂.im : ℝ) : ℂ) * I := fun y => by
      apply Complex.ext <;> simp
    simp_rw [hc1, hc2]
    have hint1 : IntervalIntegrable (fun y : ℝ => (1 : ℂ) / (((σ₁ - s₁.re : ℝ) : ℂ) + ((y - s₁.im : ℝ) : ℂ) * I)) volume (-T) T :=
      (continuous_const.div (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul continuous_const))
        (fun y h0 => by have := congrArg Complex.re h0; simp at this; linarith)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun y : ℝ => (1 : ℂ) / (((σ₁ - s₂.re : ℝ) : ℂ) + ((y - s₂.im : ℝ) : ℂ) * I)) volume (-T) T :=
      (continuous_const.div (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul continuous_const))
        (fun y h0 => by have := congrArg Complex.re h0; simp at this; linarith)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hint1 hint2, hone _ _ ha1 T, hone _ _ ha2 T]
    push_cast
    ring
  simp_rw [hrewrite]
  have harctan_lim : ∀ (a b : ℝ) (ha : 0 < a),
      Tendsto (fun T : ℝ => Real.arctan ((T - b) / a) - Real.arctan ((-T - b) / a)) atTop (𝓝 Real.pi) := by
    intro a b ha
    have ht1 : Tendsto (fun T : ℝ => (T - b) / a) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const ha
    have ht2 : Tendsto (fun T : ℝ => (-T - b) / a) atTop atBot := by
      have hneg : Tendsto (fun T : ℝ => -T - b) atTop atBot := by
        simpa [sub_eq_add_neg] using tendsto_neg_atTop_atBot.atBot_add tendsto_const_nhds
      simpa [div_eq_mul_inv] using hneg.atBot_mul_const (inv_pos.mpr ha)
    have htop := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ht1
    have hbot := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp ht2
    simpa [Function.comp_def, sub_neg_eq_add, add_halves] using htop.sub hbot
  have hlog_lim : ∀ (a b : ℝ) (ha : 0 < a),
      Tendsto (fun T : ℝ => (1 / 2 : ℝ) * Real.log ((a ^ 2 + (T - b) ^ 2) / (a ^ 2 + (-T - b) ^ 2))) atTop (𝓝 0) := by
    intro a b ha
    have hratio : Tendsto (fun T : ℝ => (a ^ 2 + (T - b) ^ 2) / (a ^ 2 + (-T - b) ^ 2)) atTop (𝓝 1) := by
      have hinv0 : Tendsto (fun T : ℝ => 1 / T) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_inv_atTop_zero
      have hinv2 : Tendsto (fun T : ℝ => 1 / T ^ 2) atTop (𝓝 0) := by
        simpa [one_div, sq] using hinv0.mul hinv0
      have hnum : Tendsto (fun T : ℝ => a ^ 2 * (1 / T ^ 2) + (1 - b * (1 / T)) ^ 2) atTop (𝓝 1) := by
        have h1 : Tendsto (fun T : ℝ => a ^ 2 * (1 / T ^ 2)) atTop (𝓝 0) := by
          simpa using hinv2.const_mul (a ^ 2)
        have h2 : Tendsto (fun T : ℝ => (1 - b * (1 / T)) ^ 2) atTop (𝓝 1) := by
          have hb : Tendsto (fun T : ℝ => 1 - b * (1 / T)) atTop (𝓝 1) := by
            simpa using tendsto_const_nhds.sub (hinv0.const_mul b)
          simpa using hb.pow 2
        simpa using h1.add h2
      have hden : Tendsto (fun T : ℝ => a ^ 2 * (1 / T ^ 2) + (1 + b * (1 / T)) ^ 2) atTop (𝓝 1) := by
        have h1 : Tendsto (fun T : ℝ => a ^ 2 * (1 / T ^ 2)) atTop (𝓝 0) := by
          simpa using hinv2.const_mul (a ^ 2)
        have h2 : Tendsto (fun T : ℝ => (1 + b * (1 / T)) ^ 2) atTop (𝓝 1) := by
          have hb : Tendsto (fun T : ℝ => 1 + b * (1 / T)) atTop (𝓝 1) := by
            simpa using tendsto_const_nhds.add (hinv0.const_mul b)
          simpa using hb.pow 2
        simpa using h1.add h2
      have hev : (fun T : ℝ => (a ^ 2 * (1 / T ^ 2) + (1 - b * (1 / T)) ^ 2) /
            (a ^ 2 * (1 / T ^ 2) + (1 + b * (1 / T)) ^ 2)) =ᶠ[atTop]
          fun T : ℝ => (a ^ 2 + (T - b) ^ 2) / (a ^ 2 + (-T - b) ^ 2) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
        have hT0 : T ≠ 0 := hT.ne'
        have hd1 : a ^ 2 + (-T - b) ^ 2 ≠ 0 := by positivity
        field_simp [hT0, hd1]
        ring
      have hdiv := hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      exact hdiv.congr' hev
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [Real.log_one] at hlog
    simpa [Function.comp_def] using hlog.const_mul (1 / 2 : ℝ)
  have hre0 : Tendsto (fun T : ℝ =>
      ((Real.arctan ((T - s₁.im) / (σ₁ - s₁.re)) - Real.arctan ((-T - s₁.im) / (σ₁ - s₁.re))) -
       (Real.arctan ((T - s₂.im) / (σ₁ - s₂.re)) - Real.arctan ((-T - s₂.im) / (σ₁ - s₂.re))) : ℝ))
      atTop (𝓝 0) := by
    simpa using (harctan_lim _ _ ha1).sub (harctan_lim _ _ ha2)
  have him0 : Tendsto (fun T : ℝ =>
      ((1 / 2 : ℝ) * Real.log (((σ₁ - s₁.re) ^ 2 + (T - s₁.im) ^ 2) / ((σ₁ - s₁.re) ^ 2 + (-T - s₁.im) ^ 2))) -
      ((1 / 2 : ℝ) * Real.log (((σ₁ - s₂.re) ^ 2 + (T - s₂.im) ^ 2) / ((σ₁ - s₂.re) ^ 2 + (-T - s₂.im) ^ 2))))
      atTop (𝓝 0) := by
    simpa using (hlog_lim _ _ ha1).sub (hlog_lim _ _ ha2)
  have hc1 := (Complex.continuous_ofReal.tendsto 0).comp hre0
  have hc2 := ((Complex.continuous_ofReal.tendsto 0).comp him0).mul_const I
  simpa [Function.comp_def] using hc1.sub hc2
lemma integral_log_div_sq_le {A B R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 2 ≤ R) :
    ∀ t : ℝ, ∀ T : ℝ, 0 ≤ T →
      ∫ y : ℝ in -T..T, (A + B * Real.log (2 + R + |y|)) / (R ^ 2 + (y - t) ^ 2) ≤
        ((Real.pi + 32) / R) * (A + B * Real.log (2 + R + |t|) + B * (2 + Real.log R)) := by
  intro t T hT
  have hR_pos : 0 < R := by linarith
  have hsub : ∀ y : ℝ, Real.log (2 + R + |y|) ≤
      Real.log (2 + R + |t|) + Real.log R + 2 * Real.sqrt (|y - t| / R) := by
    intro y
    have htri : |y| ≤ |t| + |y - t| := by
      have := abs_add_le t (y - t); simpa [add_sub_cancel] using this
    have hmul : 2 + R + |y| ≤ (2 + R + |t|) * (R * (1 + |y - t| / R)) := by
      have h1 : R * (1 + |y - t| / R) = R + |y - t| := by field_simp [hR_pos.ne']
      rw [h1]
      nlinarith [abs_nonneg t, abs_nonneg (y - t)]
    have hlog1 : Real.log (2 + R + |y|) ≤
        Real.log (2 + R + |t|) + Real.log R + Real.log (1 + |y - t| / R) := by
      have h := Real.log_le_log (by positivity) hmul
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hR_pos.ne' (by positivity)] at h
      linarith
    have hlog2 : Real.log (1 + |y - t| / R) ≤ 2 * Real.sqrt (|y - t| / R) := by
      have hv_nn : 0 ≤ |y - t| / R := by positivity
      have hsq : 1 + |y - t| / R ≤ (1 + Real.sqrt (|y - t| / R)) ^ 2 := by
        have hsr : Real.sqrt (|y - t| / R) ^ 2 = |y - t| / R := Real.sq_sqrt hv_nn
        nlinarith [Real.sqrt_nonneg (|y - t| / R)]
      have h1 : Real.log (1 + |y - t| / R) ≤ 2 * Real.log (1 + Real.sqrt (|y - t| / R)) := by
        calc Real.log (1 + |y - t| / R)
            ≤ Real.log ((1 + Real.sqrt (|y - t| / R)) ^ 2) :=
              Real.log_le_log (by positivity) hsq
          _ = 2 * Real.log (1 + Real.sqrt (|y - t| / R)) := by
              rw [Real.log_pow]; push_cast; ring
      have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.sqrt (|y - t| / R) by positivity)
      linarith
    linarith
  have hsqrt_maj : ∀ y : ℝ, Real.sqrt (|y - t| / R) / (R ^ 2 + (y - t) ^ 2) ≤
      4 * R ^ (-(1 / 2 : ℝ)) * (R + |y - t|) ^ (-(3 / 2 : ℝ)) := by
    intro y
    set u : ℝ := |y - t|
    have hu_nn : 0 ≤ u := abs_nonneg _
    have hru_pos : 0 < R + u := by linarith
    have hsq_ineq : (R + u) ^ 3 * u ≤ 16 * (R ^ 2 + u ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (R - u), sq_nonneg (R ^ 2 - u ^ 2), sq_nonneg (2 * R - u)]
    have hsqrt_eq : Real.sqrt (u / R) = Real.sqrt u * R ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div hu_nn, div_eq_mul_inv, Real.sqrt_eq_rpow R, ← Real.rpow_neg hR_pos.le]
    have hlhs : Real.sqrt (u / R) / (R ^ 2 + u ^ 2) =
        R ^ (-(1 / 2 : ℝ)) * (Real.sqrt u / (R ^ 2 + u ^ 2)) := by
      rw [hsqrt_eq]; ring
    have hmain : Real.sqrt u / (R ^ 2 + u ^ 2) ≤ 4 * (R + u) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg hru_pos.le, div_le_iff₀ (by positivity)]
      have hmul_pos : 0 < (R + u) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hru_pos _
      have hrw : 4 * ((R + u) ^ (3 / 2 : ℝ))⁻¹ * (R ^ 2 + u ^ 2) =
          ((R ^ 2 + u ^ 2) * 4) / (R + u) ^ (3 / 2 : ℝ) := by ring
      rw [hrw, le_div_iff₀ hmul_pos]
      have hsq_pos : 0 ≤ Real.sqrt u * (R + u) ^ (3 / 2 : ℝ) := by positivity
      have hrhs_pos : 0 ≤ (R ^ 2 + u ^ 2) * 4 := by positivity
      have hpow2 : (Real.sqrt u * (R + u) ^ (3 / 2 : ℝ)) ^ 2 ≤ ((R ^ 2 + u ^ 2) * 4) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hu_nn, ← Real.rpow_natCast ((R + u) ^ _),
          ← Real.rpow_mul hru_pos.le]
        have h3 : ((3 / 2 : ℝ) * (2 : ℕ)) = (3 : ℕ) := by norm_num
        rw [h3, Real.rpow_natCast]
        nlinarith
      nlinarith
    have hR2 : 0 ≤ R ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hR_pos.le _
    have heq : (y - t) ^ 2 = u ^ 2 := by dsimp [u]; exact (sq_abs (y - t)).symm
    rw [heq, hlhs]
    have h := mul_le_mul_of_nonneg_left hmain hR2
    linarith

  have hint_atan : ∫ y : ℝ in -T..T, 1 / (R ^ 2 + (y - t) ^ 2) ≤ Real.pi / R := by
    have hder : ∀ y : ℝ, HasDerivAt (fun u : ℝ => (1 / R) * Real.arctan ((u - t) / R))
        (1 / (R ^ 2 + (y - t) ^ 2)) y := by
      intro y
      have hlin : HasDerivAt (fun u : ℝ => (u - t) / R) (1 / R) y := by
        simpa using ((hasDerivAt_id y).sub_const t).div_const R
      refine ((hlin.arctan).const_mul (1 / R)).congr_deriv ?_
      have hden : R ^ 2 + (y - t) ^ 2 ≠ 0 := by positivity
      field_simp [hR_pos.ne', hden]
    have hcont : Continuous (fun y : ℝ => 1 / (R ^ 2 + (y - t) ^ 2)) :=
      continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        (fun y => show R ^ 2 + (y - t) ^ 2 ≠ 0 by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)
      (hcont.intervalIntegrable _ _)]
    have h1 := Real.arctan_lt_pi_div_two ((T - t) / R)
    have h2 := Real.neg_pi_div_two_lt_arctan ((-T - t) / R)
    have hdiff : Real.arctan ((T - t) / R) - Real.arctan ((-T - t) / R) ≤ Real.pi := by linarith
    calc (1 / R) * Real.arctan ((T - t) / R) - (1 / R) * Real.arctan ((-T - t) / R)
        = (1 / R) * (Real.arctan ((T - t) / R) - Real.arctan ((-T - t) / R)) := by ring
      _ ≤ (1 / R) * Real.pi := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = Real.pi / R := by ring
  have hint_rpow : ∫ y : ℝ in -T..T, (R + |y - t|) ^ (-(3 / 2 : ℝ)) ≤ 4 * R ^ (-(1 / 2 : ℝ)) := by
    have hcont : Continuous (fun y : ℝ => (R + |y - t|) ^ (-(3 / 2 : ℝ))) :=
      (continuous_const.add (continuous_id.sub continuous_const).abs).rpow_const
        (fun y => Or.inl (show R + |y - t| ≠ 0 by linarith [abs_nonneg (y - t)]))

    set Lo : ℝ := min (-T) t
    set Hi : ℝ := max T t
    have hL_le : Lo ≤ -T := min_le_left _ _
    have hL_t : Lo ≤ t := min_le_right _ _
    have hT_U : T ≤ Hi := le_max_left _ _
    have ht_U : t ≤ Hi := le_max_right _ _
    have hsub_int : ∫ y : ℝ in -T..T, (R + |y - t|) ^ (-(3 / 2 : ℝ)) ≤
        ∫ y : ℝ in Lo..Hi, (R + |y - t|) ^ (-(3 / 2 : ℝ)) := by
      have h1 : ∫ y : ℝ in Lo..Hi, (R + |y - t|) ^ (-(3 / 2 : ℝ)) =
          (∫ y : ℝ in Lo..(-T), (R + |y - t|) ^ (-(3 / 2 : ℝ))) +
          ((∫ y : ℝ in (-T)..T, (R + |y - t|) ^ (-(3 / 2 : ℝ))) +
            ∫ y : ℝ in T..Hi, (R + |y - t|) ^ (-(3 / 2 : ℝ))) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable (-T) T) (hcont.intervalIntegrable T Hi),
          intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable Lo (-T)) (hcont.intervalIntegrable (-T) Hi)]
      have hnn1 : 0 ≤ ∫ y : ℝ in Lo..(-T), (R + |y - t|) ^ (-(3 / 2 : ℝ)) :=
        intervalIntegral.integral_nonneg hL_le fun y _ => Real.rpow_nonneg (by linarith [abs_nonneg (y - t)]) _
      have hnn2 : 0 ≤ ∫ y : ℝ in T..Hi, (R + |y - t|) ^ (-(3 / 2 : ℝ)) :=
        intervalIntegral.integral_nonneg hT_U fun y _ => Real.rpow_nonneg (by linarith [abs_nonneg (y - t)]) _
      linarith
    have hsplit_t : ∫ y : ℝ in Lo..Hi, (R + |y - t|) ^ (-(3 / 2 : ℝ)) =
        (∫ y : ℝ in Lo..t, (R + (t - y)) ^ (-(3 / 2 : ℝ))) +
        ∫ y : ℝ in t..Hi, (R + (y - t)) ^ (-(3 / 2 : ℝ)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable Lo t) (hcont.intervalIntegrable t Hi)]
      congr 1
      · refine intervalIntegral.integral_congr fun y hy => ?_
        rw [Set.uIcc_of_le hL_t] at hy
        rw [abs_of_nonpos (by linarith [hy.2]), neg_sub]
      · refine intervalIntegral.integral_congr fun y hy => ?_
        rw [Set.uIcc_of_le ht_U] at hy
        rw [abs_of_nonneg (by linarith [hy.1])]
    have hleft : ∫ y : ℝ in Lo..t, (R + (t - y)) ^ (-(3 / 2 : ℝ)) ≤ 2 * R ^ (-(1 / 2 : ℝ)) := by
      have hder : ∀ y ∈ Set.uIcc Lo t, HasDerivAt (fun u : ℝ => 2 * (R + (t - u)) ^ (-(1 / 2 : ℝ)))
          ((R + (t - y)) ^ (-(3 / 2 : ℝ))) y := by
        intro y hy
        rw [Set.uIcc_of_le hL_t] at hy
        have hpos : 0 < R + (t - y) := by linarith [hy.2]
        have hlin : HasDerivAt (fun u : ℝ => R + (t - u)) (-1) y := by
          simpa using (hasDerivAt_const y R).fun_add ((hasDerivAt_const y t).fun_sub (hasDerivAt_id y))
        refine ((hlin.rpow_const (Or.inl hpos.ne')).const_mul 2).congr_deriv ?_
        have heq : (-(1 / 2 : ℝ)) - 1 = -(3 / 2 : ℝ) := by norm_num
        rw [heq]; ring
      have hcontL : ContinuousOn (fun y : ℝ => (R + (t - y)) ^ (-(3 / 2 : ℝ))) (Set.uIcc Lo t) := by
        refine (continuousOn_const.add (continuousOn_const.sub continuousOn_id)).rpow_const fun y hy => ?_
        rw [Set.uIcc_of_le hL_t] at hy
        exact Or.inl (show R + (t - y) ≠ 0 by linarith [hy.2])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcontL.intervalIntegrable)]
      have hnn : 0 ≤ 2 * (R + (t - Lo)) ^ (-(1 / 2 : ℝ)) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
      simp only [sub_self, add_zero]
      linarith
    have hright : ∫ y : ℝ in t..Hi, (R + (y - t)) ^ (-(3 / 2 : ℝ)) ≤ 2 * R ^ (-(1 / 2 : ℝ)) := by
      have hder : ∀ y ∈ Set.uIcc t Hi, HasDerivAt (fun u : ℝ => -2 * (R + (u - t)) ^ (-(1 / 2 : ℝ)))
          ((R + (y - t)) ^ (-(3 / 2 : ℝ))) y := by
        intro y hy
        rw [Set.uIcc_of_le ht_U] at hy
        have hpos : 0 < R + (y - t) := by linarith [hy.1]
        have hlin : HasDerivAt (fun u : ℝ => R + (u - t)) 1 y := by
          simpa using (hasDerivAt_const y R).fun_add ((hasDerivAt_id y).sub_const t)
        refine ((hlin.rpow_const (Or.inl hpos.ne')).const_mul (-2)).congr_deriv ?_
        have heq : (-(1 / 2 : ℝ)) - 1 = -(3 / 2 : ℝ) := by norm_num
        rw [heq]; ring
      have hcontR : ContinuousOn (fun y : ℝ => (R + (y - t)) ^ (-(3 / 2 : ℝ))) (Set.uIcc t Hi) := by
        refine (continuousOn_const.add (continuousOn_id.sub continuousOn_const)).rpow_const fun y hy => ?_
        rw [Set.uIcc_of_le ht_U] at hy
        exact Or.inl (show R + (y - t) ≠ 0 by linarith [hy.1])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcontR.intervalIntegrable)]
      have hnn : 0 ≤ 2 * (R + (Hi - t)) ^ (-(1 / 2 : ℝ)) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
      simp only [sub_self, add_zero]
      linarith
    linarith
  set C0 : ℝ := A + B * Real.log (2 + R + |t|) + B * Real.log R
  have hC0_nn : 0 ≤ C0 := by
    have h1 : 0 ≤ Real.log (2 + R + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    have h2 : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    dsimp [C0]; positivity
  have hpt : ∀ y : ℝ, (A + B * Real.log (2 + R + |y|)) / (R ^ 2 + (y - t) ^ 2) ≤
      C0 * (1 / (R ^ 2 + (y - t) ^ 2)) +
        (8 * B * R ^ (-(1 / 2 : ℝ))) * (R + |y - t|) ^ (-(3 / 2 : ℝ)) := by
    intro y
    have hden_pos : 0 < R ^ 2 + (y - t) ^ 2 := by positivity
    have h1 : A + B * Real.log (2 + R + |y|) ≤ C0 + 2 * B * Real.sqrt (|y - t| / R) := by
      have hs := hsub y
      have hmul := mul_le_mul_of_nonneg_left hs hB
      dsimp [C0]; linarith
    have h2 : (A + B * Real.log (2 + R + |y|)) / (R ^ 2 + (y - t) ^ 2) ≤
        C0 * (1 / (R ^ 2 + (y - t) ^ 2)) + 2 * B * (Real.sqrt (|y - t| / R) / (R ^ 2 + (y - t) ^ 2)) := by
      have hdiv := div_le_div_of_nonneg_right h1 hden_pos.le
      have heq : (C0 + 2 * B * Real.sqrt (|y - t| / R)) / (R ^ 2 + (y - t) ^ 2) =
          C0 * (1 / (R ^ 2 + (y - t) ^ 2)) + 2 * B * (Real.sqrt (|y - t| / R) / (R ^ 2 + (y - t) ^ 2)) := by ring
      linarith
    have h3 := mul_le_mul_of_nonneg_left (hsqrt_maj y) (show 0 ≤ 2 * B by linarith)
    linarith
  have hcontL : Continuous (fun y : ℝ => (A + B * Real.log (2 + R + |y|)) / (R ^ 2 + (y - t) ^ 2)) :=
    (continuous_const.add (continuous_const.mul
      ((continuous_const.add continuous_abs).log fun y => show 2 + R + |y| ≠ 0 by linarith [abs_nonneg y]))).div
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun y => show R ^ 2 + (y - t) ^ 2 ≠ 0 by positivity)
  have hcont1 : Continuous (fun y : ℝ => C0 * (1 / (R ^ 2 + (y - t) ^ 2))) :=
    continuous_const.mul (continuous_const.div
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun y => show R ^ 2 + (y - t) ^ 2 ≠ 0 by positivity))
  have hcont2 : Continuous (fun y : ℝ => (8 * B * R ^ (-(1 / 2 : ℝ))) * (R + |y - t|) ^ (-(3 / 2 : ℝ))) :=
    continuous_const.mul ((continuous_const.add (continuous_id.sub continuous_const).abs).rpow_const
      fun y => Or.inl (show R + |y - t| ≠ 0 by linarith [abs_nonneg (y - t)]))
  have hint_le := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T ≤ T)
    (hcontL.intervalIntegrable (-T) T) ((hcont1.add hcont2).intervalIntegrable (-T) T)
    (fun y _ => hpt y)
  simp only [Pi.add_apply] at hint_le
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
  have hR_inv : R ^ (-(1 / 2 : ℝ)) * R ^ (-(1 / 2 : ℝ)) = 1 / R := by
    rw [← Real.rpow_add hR_pos]
    have heq : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -(1 : ℝ) := by norm_num
    rw [heq, Real.rpow_neg_one, one_div]
  have hterm1 : C0 * ∫ y : ℝ in -T..T, 1 / (R ^ 2 + (y - t) ^ 2) ≤ C0 * (Real.pi / R) :=
    mul_le_mul_of_nonneg_left hint_atan hC0_nn
  have hterm2 : (8 * B * R ^ (-(1 / 2 : ℝ))) * ∫ y : ℝ in -T..T, (R + |y - t|) ^ (-(3 / 2 : ℝ)) ≤
      (32 / R) * B := by
    have h := mul_le_mul_of_nonneg_left hint_rpow (show 0 ≤ 8 * B * R ^ (-(1 / 2 : ℝ)) by positivity)
    calc (8 * B * R ^ (-(1 / 2 : ℝ))) * ∫ y : ℝ in -T..T, (R + |y - t|) ^ (-(3 / 2 : ℝ))
        ≤ (8 * B * R ^ (-(1 / 2 : ℝ))) * (4 * R ^ (-(1 / 2 : ℝ))) := h
      _ = 32 * B * (R ^ (-(1 / 2 : ℝ)) * R ^ (-(1 / 2 : ℝ))) := by ring
      _ = 32 * B * (1 / R) := by rw [hR_inv]
      _ = (32 / R) * B := by ring
  have hB_le : B ≤ C0 + 2 * B := by linarith
  have hfinal : C0 * (Real.pi / R) + (32 / R) * B ≤
      ((Real.pi + 32) / R) * (C0 + 2 * B) := by
    have h1 : C0 * (Real.pi / R) ≤ (Real.pi / R) * (C0 + 2 * B) := by
      have : 0 ≤ Real.pi / R := by positivity
      nlinarith
    have h2 : (32 / R) * B ≤ (32 / R) * (C0 + 2 * B) := by
      have : 0 ≤ 32 / R := by positivity
      nlinarith
    have hsum := add_le_add h1 h2
    exact hsum.trans_eq (by ring)
  have hC0_eq : C0 + 2 * B = A + B * Real.log (2 + R + |t|) + B * (2 + Real.log R) := by
    dsimp [C0]; ring
  rw [hC0_eq] at hfinal
  linarith
lemma level_ne_one_of_ne_one' {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) :
    f ≠ 1 := by
  intro hf1
  subst hf1
  exact hψ (Subsingleton.elim ψ 1)
lemma gammaFactor_ne_zero_of_re_pos' {f : ℕ} (ψ : DirichletCharacter ℂ f)
    {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.gammaFactor ψ s ≠ 0 := by
  rcases ψ.even_or_odd with hψ | hψ
  · rw [hψ.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos hs
  · rw [hψ.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
private lemma differentiableOn_Gammaℝ_rightHalf' :
    DifferentiableOn ℂ Gammaℝ {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  have hs2 : 0 < (s / 2).re := by rw [div_ofNat_re]; linarith
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s :=
    ((differentiableAt_id.neg).div_const 2).const_cpow (Or.inl hpi)
  have hd2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma (s / 2) (not_neg_nat_of_re_pos' hs2)).comp s
      (differentiableAt_id.div_const 2)
  rw [show Gammaℝ = fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from funext Gammaℝ_def]
  exact (hd1.mul hd2).differentiableWithinAt
lemma differentiableOn_gammaFactor_rightHalf' {f : ℕ} (ψ : DirichletCharacter ℂ f) :
    DifferentiableOn ℂ (DirichletCharacter.gammaFactor ψ) {s : ℂ | 0 < s.re} := by
  have hd_GR := differentiableOn_Gammaℝ_rightHalf'
  rcases ψ.even_or_odd with hψ | hψ
  · rw [show DirichletCharacter.gammaFactor ψ = Gammaℝ from funext hψ.gammaFactor_def]
    exact hd_GR
  · rw [show DirichletCharacter.gammaFactor ψ = fun s => Gammaℝ (s + 1) from funext hψ.gammaFactor_def]
    intro s hs
    have hs1 : s + 1 ∈ {w : ℂ | 0 < w.re} := by
      have hs' : 0 < s.re := hs
      change 0 < (s + 1).re; simp; linarith
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    exact ((hd_GR.differentiableAt (hopen.mem_nhds hs1)).comp s
      (differentiableAt_id.add_const 1)).differentiableWithinAt
theorem logDeriv_gammaFactor_eq {f : ℕ} (ψ : DirichletCharacter ℂ f) {s : ℂ} (hs : 0 < s.re) :
    deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s =
      if ψ (-1) = 1 then -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (s / 2)
      else -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((s + 1) / 2) := by
  rcases ψ.even_or_odd with hψ | hψ
  · have hev : ψ (-1) = 1 := hψ
    simp only [hev, ↓reduceIte]
    have hfun : DirichletCharacter.gammaFactor ψ = Gammaℝ := funext hψ.gammaFactor_def
    rw [hfun]
    exact logDeriv_Gammaℝ_eq hs
  · have hnot : ¬ (ψ (-1) = 1) := fun he => by
      have h2 : ψ (-1) = -1 := hψ
      have : (1 : ℂ) = -1 := he.symm.trans h2
      norm_num at this
    simp only [hnot, ↓reduceIte]
    have hfun : DirichletCharacter.gammaFactor ψ = fun z => Gammaℝ (z + 1) := funext hψ.gammaFactor_def
    rw [hfun]
    have hs1 : 0 < (s + 1).re := by simp; linarith
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hd_GR : DifferentiableAt ℂ Gammaℝ (s + 1) :=
      differentiableOn_Gammaℝ_rightHalf'.differentiableAt (hopen.mem_nhds hs1)
    have hcomp : deriv (fun z => Gammaℝ (z + 1)) s = deriv Gammaℝ (s + 1) := by
      simpa [Function.comp_def] using (hd_GR.hasDerivAt.comp s ((hasDerivAt_id s).add_const (1 : ℂ))).deriv
    rw [hcomp]
    exact logDeriv_Gammaℝ_eq hs1
theorem norm_logDeriv_gammaFactor_le_log {f : ℕ} (ψ : DirichletCharacter ℂ f) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s‖ ≤
      6 + (5 / 2 : ℝ) * Real.log (2 + ‖s‖) := by
  have hs_pos : 0 < s.re := by linarith
  rw [logDeriv_gammaFactor_eq ψ hs_pos]
  have hpi : ‖-(Real.log Real.pi : ℂ) / 2‖ ≤ 3 / 5 := by
    rw [norm_div, norm_neg, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi]))]
    have h := log_pi_lt_11448
    linarith
  split_ifs
  · have hre : 1 / 4 ≤ (s / 2).re := by rw [div_ofNat_re]; linarith
    have hd := norm_digamma_le_log_of_quarter_le_re hre
    have hns : 1 + ‖s / 2‖ ≤ 2 + ‖s‖ := by
      rw [norm_div, Complex.norm_ofNat]; linarith [norm_nonneg s]
    have hlog := Real.log_le_log (by positivity) hns
    have htri := norm_add_le (-(Real.log Real.pi : ℂ) / 2) ((1 / 2 : ℂ) * Complex.digamma (s / 2))
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at htri
    linarith
  · have hre : 1 / 4 ≤ ((s + 1) / 2).re := by simp; linarith
    have hd := norm_digamma_le_log_of_quarter_le_re hre
    have hns : 1 + ‖(s + 1) / 2‖ ≤ 2 + ‖s‖ := by
      rw [norm_div, Complex.norm_ofNat]
      have h1 := norm_add_le s (1 : ℂ)
      rw [norm_one] at h1
      linarith [norm_nonneg s]
    have hlog := Real.log_le_log (by positivity) hns
    have htri := norm_add_le (-(Real.log Real.pi : ℂ) / 2) ((1 / 2 : ℂ) * Complex.digamma ((s + 1) / 2))
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at htri
    linarith
lemma isEven_inv_iff {f : ℕ} (ψ : DirichletCharacter ℂ f) :
    ψ⁻¹ (-1) = 1 ↔ ψ (-1) = 1 := by
  have hu : IsUnit ((-1 : ZMod f)) := isUnit_one.neg
  have hmul : ψ (-1) * ψ⁻¹ (-1) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
  constructor
  · intro h; rw [h, mul_one] at hmul; exact hmul
  · intro h; rw [h, one_mul] at hmul; exact hmul
theorem logDeriv_gammaFactor_conj {f : ℕ} (ψ : DirichletCharacter ℂ f) {s : ℂ} (hs : 0 < s.re) :
    starRingEnd ℂ (deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s) =
      deriv (DirichletCharacter.gammaFactor ψ⁻¹) (starRingEnd ℂ s) /
        DirichletCharacter.gammaFactor ψ⁻¹ (starRingEnd ℂ s) := by
  have hs' : 0 < (starRingEnd ℂ s).re := by simpa using hs
  rw [logDeriv_gammaFactor_eq ψ hs, logDeriv_gammaFactor_eq ψ⁻¹ hs']
  simp only [isEven_inv_iff]
  have hhalf_conj : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  split_ifs
  · rw [map_add, map_div₀, map_neg, Complex.conj_ofReal, map_ofNat, map_mul,
      hhalf_conj, digamma_conj (by rw [div_ofNat_re]; linarith), map_div₀, map_ofNat]
  · rw [map_add, map_div₀, map_neg, Complex.conj_ofReal, map_ofNat, map_mul,
      hhalf_conj, digamma_conj (by simp; linarith), map_div₀, map_add, map_one, map_ofNat]
lemma dirichlet_conj_eq_inv {f : ℕ} (χ : DirichletCharacter ℂ f) (n : ℕ) :
    starRingEnd ℂ (χ n) = χ⁻¹ n := by
  by_cases hu : IsUnit (n : ZMod f)
  · have hmul : χ n * χ⁻¹ n = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
    have hnorm : ‖χ n‖ = 1 := by
      have hle1 : ‖χ n‖ ≤ 1 := χ.norm_le_one n
      have hle2 : ‖χ⁻¹ n‖ ≤ 1 := χ⁻¹.norm_le_one n
      have hp : ‖χ n‖ * ‖χ⁻¹ n‖ = 1 := by rw [← norm_mul, hmul, norm_one]
      nlinarith [norm_nonneg (χ n), norm_nonneg (χ⁻¹ n)]
    have hsq : starRingEnd ℂ (χ n) * χ n = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    have hne : χ n ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
    exact mul_right_cancel₀ hne (by rw [hsq, mul_comm (χ⁻¹ n), hmul])
  · rw [χ.map_nonunit hu, χ⁻¹.map_nonunit hu, map_zero (starRingEnd ℂ)]
end
end BuchstabSwitchingK2.FiniteSlabs
end
