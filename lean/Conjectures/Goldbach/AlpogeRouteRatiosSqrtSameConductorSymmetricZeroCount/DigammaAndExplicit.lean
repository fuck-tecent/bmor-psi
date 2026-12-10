import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
import Conjectures.Goldbach.GmDirichletZeroCount
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSameConductorSymmetricZeroCount.GaussianKernel
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSameConductorSymmetricZeroCount.FourierLift

open Complex Real MeasureTheory Filter Set
open scoped Topology BigOperators Interval

namespace AlpogeSameConductorSymZeroCountAux

noncomputable section

abbrev hasSum_digamma_series :=
  @Conjectures.Goldbach.GmDirichletZeroCountAux.TernaryGoldbach.RSBounds.BacklundZeta23.DigammaSeries.hasSum_digamma_series

abbrev digamma_stirling :=
  @Conjectures.Goldbach.GmDirichletZeroCountAux.TernaryGoldbach.RSBounds.BacklundZeta23.StirlingVert.digamma_stirling

lemma re_one_div_add (a y : ℝ) :
    ((1 : ℂ) / ((a : ℂ) + (y : ℂ) * I)).re = a / (a ^ 2 + y ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply]
  simp [sq]

lemma digamma_re_hasSum {a y : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) - (a + n + 1) / ((a + n + 1) ^ 2 + y ^ 2))
      ((Complex.digamma ((a : ℂ) + (y : ℂ) * I)).re + Real.eulerMascheroniConstant +
        a / (a ^ 2 + y ^ 2)) := by
  have hw : 0 < ((a : ℂ) + (y : ℂ) * I).re := by simp [ha]
  have hs := Complex.reCLM.hasSum (hasSum_digamma_series hw)
  convert hs using 1
  · ext n
    simp only [Complex.reCLM_apply, Complex.sub_re]
    have h1 : ((1 : ℂ) / ((n : ℂ) + 1)).re = 1 / ((n : ℝ) + 1) := by
      rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    have h2 : ((1 : ℂ) / (((a : ℂ) + (y : ℂ) * I) + (n : ℂ) + 1)).re =
        (a + n + 1) / ((a + n + 1) ^ 2 + y ^ 2) := by
      rw [show ((a : ℂ) + (y : ℂ) * I) + (n : ℂ) + 1 =
        (((a + n + 1 : ℝ) : ℂ) + (y : ℂ) * I) by push_cast; ring]
      exact re_one_div_add (a + n + 1) y
    rw [h1, h2]
  · simp only [Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re, re_one_div_add]

lemma digamma_re_conj (a y : ℝ) (ha : 0 < a) :
    (Complex.digamma ((a : ℂ) + (-y : ℝ) * I)).re = (Complex.digamma ((a : ℂ) + (y : ℂ) * I)).re := by
  have h1 := digamma_re_hasSum ha (y := -y)
  have h2 := digamma_re_hasSum ha (y := y)
  simp only [neg_sq] at h1
  have heq := h1.unique h2
  linarith

lemma re_digamma_mono_im {a y₁ y₂ : ℝ} (ha : 0 < a) (hy : |y₁| ≤ |y₂|) :
    (Complex.digamma ((a : ℂ) + (y₁ : ℂ) * I)).re ≤
      (Complex.digamma ((a : ℂ) + (y₂ : ℂ) * I)).re := by
  have hy2 : y₁ ^ 2 ≤ y₂ ^ 2 := by rwa [sq_le_sq]
  have h1 := digamma_re_hasSum ha (y := y₁)
  have h2 := digamma_re_hasSum ha (y := y₂)
  have hterm : ∀ n : ℕ,
      1 / ((n : ℝ) + 1) - (a + n + 1) / ((a + n + 1) ^ 2 + y₁ ^ 2) ≤
      1 / ((n : ℝ) + 1) - (a + n + 1) / ((a + n + 1) ^ 2 + y₂ ^ 2) := fun n => by
    have hpos : 0 < a + n + 1 := by positivity
    have hdiv : (a + n + 1) / ((a + n + 1) ^ 2 + y₂ ^ 2) ≤
        (a + n + 1) / ((a + n + 1) ^ 2 + y₁ ^ 2) :=
      div_le_div_of_nonneg_left hpos.le (by positivity) (by linarith)
    linarith
  have hsum_le := hasSum_le hterm h1 h2
  have h0 : a / (a ^ 2 + y₂ ^ 2) ≤ a / (a ^ 2 + y₁ ^ 2) :=
    div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
  linarith

lemma re_cot_quarter_add_im (y : ℝ) :
    (Complex.cot ((Real.pi / 4 : ℂ) + (y : ℂ) * I)).re = 1 / Real.cosh (2 * y) := by
  rw [Complex.cot, Complex.cos_add, Complex.sin_add]
  have hcos_pi4 : Complex.cos (Real.pi / 4 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, Real.cos_pi_div_four]
  have hsin_pi4 : Complex.sin (Real.pi / 4 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin, Real.sin_pi_div_four]
  have hcos_I : Complex.cos ((y : ℂ) * I) = (Real.cosh y : ℂ) := by
    rw [Complex.cos_mul_I, ← Complex.ofReal_cosh]
  have hsin_I : Complex.sin ((y : ℂ) * I) = (Real.sinh y : ℂ) * I := by
    rw [Complex.sin_mul_I, ← Complex.ofReal_sinh]
  rw [hcos_pi4, hsin_pi4, hcos_I, hsin_I]
  have hr2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hnum : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (Real.cosh y : ℂ) -
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sinh y : ℂ) * I) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.cosh y : ℂ) - (Real.sinh y : ℂ) * I) := by ring
  have hden : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (Real.cosh y : ℂ) +
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sinh y : ℂ) * I) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.cosh y : ℂ) + (Real.sinh y : ℂ) * I) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hr2, div_eq_mul_inv, Complex.mul_re, Complex.inv_re,
    Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, zero_add, add_zero]
  have hcs := Real.cosh_sq_sub_sinh_sq y
  have h2y : Real.cosh (2 * y) = Real.cosh y ^ 2 + Real.sinh y ^ 2 := by
    rw [Real.cosh_two_mul]
  have hden_pos : 0 < Real.cosh y ^ 2 + Real.sinh y ^ 2 := by
    have := Real.cosh_pos y; positivity
  rw [h2y]
  field_simp [hden_pos.ne']
  nlinarith [hcs]

lemma re_digamma_three_quarters_sub_one_quarter (t : ℝ) :
    (Complex.digamma ((3 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re -
      (Complex.digamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re =
      Real.pi / Real.cosh (Real.pi * t) := by
  let s : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I
  have hs_ne : ∀ n : ℤ, s ≠ n := by
    intro n h
    have hre := congrArg Complex.re h
    simp [s] at hre
    have h4 : (4 : ℝ) * (n : ℝ) = 1 := by linarith
    have hz : (4 : ℤ) * n = 1 := by exact_mod_cast h4
    omega
  have href := Complex.digamma_one_sub hs_ne
  have h1ms : 1 - s = (3 / 4 : ℂ) + ((-(t / 2) : ℝ) : ℂ) * I := by
    apply Complex.ext
    · simp [s]; norm_num
    · simp [s]
  have hre_ref := congrArg Complex.re href
  rw [h1ms, Complex.add_re,
    show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; ring,
    digamma_re_conj (3 / 4) (t / 2) (by norm_num)] at hre_ref
  have hmul : (Real.pi : ℂ) * s = (Real.pi / 4 : ℂ) + ((Real.pi * t / 2 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [s] <;> ring
  rw [hmul, Complex.re_ofReal_mul, re_cot_quarter_add_im (Real.pi * t / 2),
    show 2 * (Real.pi * t / 2) = Real.pi * t by ring] at hre_ref
  have hcast : ((3 / 4 : ℝ) : ℂ) = (3 / 4 : ℂ) := by push_cast; ring
  rw [hcast] at hre_ref
  linarith [show Real.pi * (1 / Real.cosh (Real.pi * t)) = Real.pi / Real.cosh (Real.pi * t) by ring]

lemma integrable_pi_div_cosh_pi : Integrable (fun t : ℝ => Real.pi / Real.cosh (Real.pi * t)) := by
  have h1 : Integrable (fun t : ℝ => Real.exp (-Real.pi * |t|)) := by
    have hpos : IntegrableOn (fun t : ℝ => Real.exp (-Real.pi * |t|)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr Real.pi_pos) 0).congr_fun
        (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi
    have hneg : IntegrableOn (fun t : ℝ => Real.exp (-Real.pi * |t|)) (Set.Iic 0) := by
      have hm : MeasurableEmbedding (fun t : ℝ => -t) := (Homeomorph.neg ℝ).measurableEmbedding
      have hpre : (fun t : ℝ => -t) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by ext t; simp
      have hmap : IntegrableOn (fun t : ℝ => Real.exp (-Real.pi * |t|)) (Set.Iic 0) ↔
          IntegrableOn (fun t : ℝ => Real.exp (-Real.pi * |-t|)) (Set.Ici 0) := by
        conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
        rw [hm.integrableOn_map_iff, hpre]
        rfl
      rw [hmap, integrableOn_Ici_iff_integrableOn_Ioi]
      exact hpos.congr_fun (fun t _ => by rw [abs_neg]) measurableSet_Ioi
    have hun := hneg.union hpos
    rwa [Set.Iic_union_Ioi, MeasureTheory.integrableOn_univ] at hun
  have hcont : Continuous (fun t : ℝ => Real.pi / Real.cosh (Real.pi * t)) :=
    continuous_const.div (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
      fun t => (Real.cosh_pos _).ne'
  refine (h1.const_mul (2 * Real.pi)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (div_nonneg Real.pi_pos.le (Real.cosh_pos _).le)]
  have hcosh : Real.exp (Real.pi * |t|) / 2 ≤ Real.cosh (Real.pi * t) := by
    rw [Real.cosh_eq]
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(Real.pi * t))]
    · rw [abs_of_neg h, mul_neg]; linarith [Real.exp_pos (Real.pi * t)]
  rw [div_le_iff₀ (Real.cosh_pos _), show -Real.pi * |t| = -(Real.pi * |t|) by ring, Real.exp_neg]
  have hepos : 0 < Real.exp (Real.pi * |t|) := Real.exp_pos _
  calc Real.pi = 2 * Real.pi * (Real.exp (Real.pi * |t|))⁻¹ * (Real.exp (Real.pi * |t|) / 2) := by
        field_simp [hepos.ne']
    _ ≤ 2 * Real.pi * (Real.exp (Real.pi * |t|))⁻¹ * Real.cosh (Real.pi * t) :=
        mul_le_mul_of_nonneg_left hcosh (by positivity)

lemma integral_pi_div_cosh_pi : ∫ t : ℝ, Real.pi / Real.cosh (Real.pi * t) = Real.pi := by
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => 2 * Real.arctan (Real.exp (Real.pi * x)))
      (Real.pi / Real.cosh (Real.pi * t)) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (Real.pi * x)) (Real.exp (Real.pi * t) * Real.pi) t := by
      have hm : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi t := by
        simpa using (hasDerivAt_id t).const_mul Real.pi
      exact hm.exp
    have h2 := (h1.arctan).const_mul 2
    refine h2.congr_deriv ?_
    rw [Real.cosh_eq, Real.exp_neg]
    have he0 : Real.exp (Real.pi * t) ≠ 0 := (Real.exp_pos _).ne'
    have hd1 : 1 + (Real.exp (Real.pi * t)) ^ 2 ≠ 0 := by positivity
    have hd2 : Real.exp (Real.pi * t) + (Real.exp (Real.pi * t))⁻¹ ≠ 0 := by positivity
    field_simp [he0, hd1, hd2]
    ring
  have htop : Tendsto (fun x : ℝ => 2 * Real.arctan (Real.exp (Real.pi * x))) atTop (𝓝 Real.pi) := by
    have h1 : Tendsto (fun x : ℝ => Real.exp (Real.pi * x)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop Real.pi_pos tendsto_id)
    have h2 : Tendsto (fun x : ℝ => Real.arctan (Real.exp (Real.pi * x))) atTop (𝓝 (Real.pi / 2)) :=
      (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
    simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h2.const_mul 2
  have hbot : Tendsto (fun x : ℝ => 2 * Real.arctan (Real.exp (Real.pi * x))) atBot (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.exp (Real.pi * x)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atBot Real.pi_pos tendsto_id)
    have h2 : Tendsto (fun x : ℝ => Real.arctan (Real.exp (Real.pi * x))) atBot (𝓝 (Real.arctan 0)) :=
      (Real.continuous_arctan.continuousAt).tendsto.comp h1
    simpa [Real.arctan_zero] using h2.const_mul 2
  have hi := MeasureTheory.integral_of_hasDerivAt_of_tendsto hd integrable_pi_div_cosh_pi hbot htop
  linarith

lemma log_five_le : Real.log 5 ≤ 1.62 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hs := Real.sum_le_exp_of_nonneg (x := (1.62 : ℝ)) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at hs
  linarith

lemma re_digamma_three_quarters_le (t : ℝ) :
    (Complex.digamma ((3 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re ≤
      Real.log ((|t| + 2) / 2) + 3 / 2 := by
  have hst : ∀ y : ℝ, 2 ≤ |y| →
      (Complex.digamma ((3 / 4 : ℂ) + (y : ℂ) * I)).re ≤
        Real.log (Real.sqrt ((3 / 4) ^ 2 + y ^ 2)) - (3 / 8) / ((3 / 4) ^ 2 + y ^ 2) + 3 / y ^ 2 := by
    intro y hy
    let w : ℂ := (3 / 4 : ℂ) + (y : ℂ) * I
    have hw_re : w.re = 3 / 4 := by simp [w]
    have hw_im : w.im = y := by simp [w]
    have hds := digamma_stirling (w := w) (by rw [hw_re]; norm_num) (by rw [hw_im]; linarith)
    have hre := (Complex.abs_re_le_norm _).trans hds
    have hlog : (Complex.log w).re = Real.log (Real.sqrt ((3 / 4) ^ 2 + y ^ 2)) := by
      rw [Complex.log_re, Complex.norm_eq_sqrt_sq_add_sq, hw_re, hw_im]
    have hinv : ((1 / 2 : ℂ) / w).re = (3 / 8) / ((3 / 4) ^ 2 + y ^ 2) := by
      rw [show (1 / 2 : ℂ) / w = ((1 / 2 : ℝ) : ℂ) * (1 / w) by push_cast; ring,
        Complex.re_ofReal_mul, show w = ((3 / 4 : ℝ) : ℂ) + (y : ℂ) * I by simp [w],
        re_one_div_add (3 / 4) y]
      ring
    simp only [Complex.add_re, Complex.sub_re, hlog, hinv, hw_im] at hre
    linarith [(abs_le.mp hre).2]
  by_cases ht : 4 ≤ |t|
  · have hy : 2 ≤ |t / 2| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have h1 := hst (t / 2) hy
    have hsq : Real.sqrt ((3 / 4) ^ 2 + (t / 2) ^ 2) ≤ (|t| + 2) / 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [show (|t| + 2) / 2 = |t| / 2 + 1 by ring, add_sq,
        show (|t| / 2) ^ 2 = t ^ 2 / 4 by rw [div_pow, sq_abs]; norm_num,
        show (t / 2) ^ 2 = t ^ 2 / 4 by ring]
      nlinarith [abs_nonneg t]
    have hlog_le : Real.log (Real.sqrt ((3 / 4) ^ 2 + (t / 2) ^ 2)) ≤ Real.log ((|t| + 2) / 2) :=
      Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) hsq
    have hinv_nn : 0 ≤ (3 / 8 : ℝ) / ((3 / 4) ^ 2 + (t / 2) ^ 2) := by positivity
    have h3 : 3 / (t / 2) ^ 2 ≤ 3 / 4 := by
      have hsq4 : (4 : ℝ) ≤ (t / 2) ^ 2 := by
        rw [← sq_abs (t / 2)]; nlinarith
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq4
    linarith
  · have hle2 : |t / 2| ≤ 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [lt_of_not_ge ht]
    have hmono := re_digamma_mono_im (a := 3 / 4) (y₁ := t / 2) (y₂ := 2) (by norm_num)
      (by simpa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using hle2)
    have h2 := hst 2 (by norm_num)
    have hlog73 : Real.log (Real.sqrt ((3 / 4 : ℝ) ^ 2 + 2 ^ 2)) ≤ 0.81 := by
      rw [Real.log_sqrt (by norm_num)]
      have hl5 : Real.log ((3 / 4 : ℝ) ^ 2 + 2 ^ 2) ≤ Real.log 5 :=
        Real.log_le_log (by norm_num) (by norm_num)
      linarith [log_five_le]
    have hlog_nn : 0 ≤ Real.log ((|t| + 2) / 2) :=
      Real.log_nonneg (by linarith [abs_nonneg t])
    have hcast : ((3 / 4 : ℝ) : ℂ) = (3 / 4 : ℂ) := by push_cast; ring
    rw [hcast] at hmono
    have h2' : (Complex.digamma ((3 / 4 : ℂ) + ((2 : ℝ) : ℂ) * I)).re ≤
        0.81 - (3 / 8) / ((3 / 4 : ℝ) ^ 2 + 2 ^ 2) + 3 / 2 ^ 2 := by linarith [h2, hlog73]
    norm_num at h2'
    linarith

lemma re_digamma_one_quarter_le (t : ℝ) :
    (Complex.digamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re ≤
      Real.log ((|t| + 2) / 2) + 3 / 2 := by
  have hdiff := re_digamma_three_quarters_sub_one_quarter t
  have hpos : 0 < Real.pi / Real.cosh (Real.pi * t) := div_pos Real.pi_pos (Real.cosh_pos _)
  linarith [re_digamma_three_quarters_le t]

lemma sq_div_sq_add_sq_le_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    b ^ 2 / (a ^ 2 + b ^ 2) ≤ Real.sqrt b / Real.sqrt a := by
  rw [← Real.sqrt_div hb a]
  by_cases hba : b ≤ a
  · have h1 : b ^ 2 / (a ^ 2 + b ^ 2) ≤ (b / a) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg b) (sq_pos_of_pos ha) (by nlinarith [sq_nonneg b])
    have h2 : (b / a) ^ 2 ≤ Real.sqrt (b / a) := by
      have hu0 : 0 ≤ b / a := div_nonneg hb ha.le
      have hu1 : b / a ≤ 1 := (div_le_one ha).mpr hba
      rw [Real.le_sqrt (sq_nonneg _) hu0]
      nlinarith [sq_nonneg (b / a), mul_nonneg hu0 (sub_nonneg.mpr hu1)]
    exact h1.trans h2
  · have hab : a ≤ b := le_of_not_ge hba
    have h1 : b ^ 2 / (a ^ 2 + b ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg a]
    have h2 : 1 ≤ Real.sqrt (b / a) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]
      simpa using (one_le_div ha).mpr hab
    exact h1.trans h2

lemma integrable_sqrt_abs_div_one_add_sq :
    Integrable (fun y : ℝ => Real.sqrt |y| / (1 + y ^ 2)) := by
  have hcont : Continuous (fun y : ℝ => Real.sqrt |y| / (1 + y ^ 2)) :=
    (Real.continuous_sqrt.comp continuous_abs).div (continuous_const.add (continuous_pow 2))
      fun y => (by positivity : (0 : ℝ) < 1 + y ^ 2).ne'
  have hIoi : IntegrableOn (fun y : ℝ => Real.sqrt |y| / (1 + y ^ 2)) (Set.Ioi 1) := by
    have hr := integrableOn_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (by norm_num) (c := 1) zero_lt_one
    refine hr.mono' hcont.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy => ?_)
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [Real.norm_of_nonneg (by positivity), abs_of_pos hy0]
    have heq : y ^ (-(3 / 2 : ℝ)) = Real.sqrt y / y ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast y 2, ← Real.rpow_sub hy0]
      norm_num
    rw [heq]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by linarith)
  have hIio : IntegrableOn (fun y : ℝ => Real.sqrt |y| / (1 + y ^ 2)) (Set.Iio (-1)) := by
    have hm : MeasurableEmbedding (fun y : ℝ => -y) := (Homeomorph.neg ℝ).measurableEmbedding
    have hpre : (fun y : ℝ => -y) ⁻¹' Set.Iio (-1 : ℝ) = Set.Ioi (1 : ℝ) := by ext y; simp
    have hmap : IntegrableOn (fun y : ℝ => Real.sqrt |y| / (1 + y ^ 2)) (Set.Iio (-1)) ↔
        IntegrableOn (fun y : ℝ => Real.sqrt |-y| / (1 + (-y) ^ 2)) (Set.Ioi 1) := by
      conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
      rw [hm.integrableOn_map_iff, hpre]
      rfl
    rw [hmap]
    exact hIoi.congr_fun (fun y _ => by rw [abs_neg, neg_sq]) measurableSet_Ioi
  have hmid : IntegrableOn (fun y : ℝ => Real.sqrt |y| / (1 + y ^ 2)) (Set.Icc (-1) 1) :=
    hcont.integrableOn_Icc
  have hun : (Set.Iio (-1 : ℝ) ∪ Set.Icc (-1) 1) ∪ Set.Ioi 1 = Set.univ := by
    ext y; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases h1 : y < -1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : y ≤ 1
      · exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩)
      · exact Or.inr (not_le.mp h2)
  rw [← MeasureTheory.integrableOn_univ, ← hun]
  exact (hIio.union hmid).union hIoi

lemma digamma_series_term_bound {c : ℝ} (hc : 0 < c) (n : ℕ) (y : ℝ) :
    |1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2)| ≤
      c / (2 * ((n : ℝ) + 1) ^ 2) + Real.sqrt |y| / ((n : ℝ) + 1) ^ (3 / 2 : ℝ) := by
  set d : ℝ := 2 * (n : ℝ) + 2 + c
  have hd : 2 * ((n : ℝ) + 1) < d := by dsimp [d]; linarith
  have hd0 : 0 < d := by positivity
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hden : 0 < d ^ 2 + y ^ 2 := by positivity
  have halg : 1 / ((n : ℝ) + 1) - 2 * d / (d ^ 2 + y ^ 2) =
      (c * d + y ^ 2) / (((n : ℝ) + 1) * (d ^ 2 + y ^ 2)) := by
    have h2 : d - 2 * ((n : ℝ) + 1) = c := by dsimp [d]; ring
    field_simp [hn1.ne', hden.ne']
    dsimp [d]; ring
  rw [halg, abs_of_nonneg (by positivity), add_div]
  have h1 : c * d / (((n : ℝ) + 1) * (d ^ 2 + y ^ 2)) ≤ c / (2 * ((n : ℝ) + 1) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : 2 * ((n : ℝ) + 1) * d ≤ d ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
    nlinarith [mul_nonneg hc.le hn1.le]
  have h2 : y ^ 2 / (((n : ℝ) + 1) * (d ^ 2 + y ^ 2)) ≤ Real.sqrt |y| / ((n : ℝ) + 1) ^ (3 / 2 : ℝ) := by
    have hsq_abs : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    have hpart := sq_div_sq_add_sq_le_sqrt_div hd0 (abs_nonneg y)
    have hrt_d : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt d := Real.sqrt_le_sqrt (by linarith)
    have h32 : ((n : ℝ) + 1) ^ (3 / 2 : ℝ) = ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn1, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have ha_rew : y ^ 2 / (((n : ℝ) + 1) * (d ^ 2 + y ^ 2)) =
        (1 / ((n : ℝ) + 1)) * (|y| ^ 2 / (d ^ 2 + |y| ^ 2)) := by
      rw [hsq_abs, div_mul_div_comm, one_mul]
    have hb_rew : Real.sqrt |y| / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) =
        (1 / ((n : ℝ) + 1)) * (Real.sqrt |y| / Real.sqrt ((n : ℝ) + 1)) := by
      rw [div_mul_div_comm, one_mul]
    rw [h32, ha_rew, hb_rew]
    refine mul_le_mul_of_nonneg_left (hpart.trans ?_) (by positivity)
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hn1) hrt_d
  linarith

lemma integrable_WTest_mul_digamma (A B T : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ => WTest A B T y * (Complex.digamma (((c : ℝ) + (y : ℂ) * I) / 2)).re) := by
  obtain ⟨K, hK, hbdW⟩ := WTest_decay A B T
  have hseries_eq : ∀ y : ℝ,
      (Complex.digamma (((c : ℝ) + (y : ℂ) * I) / 2)).re =
        -Real.eulerMascheroniConstant - 2 * c / (c ^ 2 + y ^ 2) +
          ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2)) := by
    intro y
    have h1 := digamma_re_hasSum (a := c / 2) (y := y / 2) (by positivity)
    have harg : ((c / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I = (((c : ℝ) : ℂ) + (y : ℂ) * I) / 2 := by
      apply Complex.ext <;> simp
    rw [harg] at h1
    have hterm : ∀ n : ℕ,
        1 / ((n : ℝ) + 1) - (c / 2 + n + 1) / ((c / 2 + n + 1) ^ 2 + (y / 2) ^ 2) =
        1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2) := fun n => by
      have hd1 : (c / 2 + n + 1) ^ 2 + (y / 2) ^ 2 ≠ 0 := by positivity
      have hd2 : (2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2 ≠ 0 := by positivity
      congr 1; field_simp [hd1, hd2]; ring
    have h0 : (c / 2) / ((c / 2) ^ 2 + (y / 2) ^ 2) = 2 * c / (c ^ 2 + y ^ 2) := by
      have hd1 : (c / 2) ^ 2 + (y / 2) ^ 2 ≠ 0 := by positivity
      have hd2 : c ^ 2 + y ^ 2 ≠ 0 := by positivity
      field_simp [hd1, hd2]
    have hts := h1.tsum_eq
    simp_rw [hterm] at hts
    rw [h0] at hts
    linarith
  have hsum_bd : ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧ ∀ y : ℝ,
      |(Complex.digamma (((c : ℝ) + (y : ℂ) * I) / 2)).re| ≤ C1 + C2 * Real.sqrt |y| := by
    have hs1 : Summable (fun n : ℕ => c / (2 * ((n : ℝ) + 1) ^ 2)) := by
      have h := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
      have hsh := (summable_nat_add_iff 1).mpr h
      refine (hsh.mul_left (c / 2)).congr fun n => ?_
      push_cast; rw [Real.rpow_two]; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
    have hs2 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
      have h := (Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)
      have hsh := (summable_nat_add_iff 1).mpr h
      refine hsh.congr fun n => ?_
      push_cast; rw [one_div]
    have hs1_nn : 0 ≤ ∑' n : ℕ, c / (2 * ((n : ℝ) + 1) ^ 2) := tsum_nonneg fun _ => by positivity
    refine ⟨|Real.eulerMascheroniConstant| + 2 / c + ∑' n : ℕ, c / (2 * ((n : ℝ) + 1) ^ 2),
      ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ),
      by positivity,
      tsum_nonneg (fun _ => by positivity), fun y => ?_⟩
    rw [hseries_eq y]
    have htsum_le : |∑' n : ℕ, (1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2))| ≤
        (∑' n : ℕ, c / (2 * ((n : ℝ) + 1) ^ 2)) +
          (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) * Real.sqrt |y| := by
      have hdom : Summable (fun n : ℕ => c / (2 * ((n : ℝ) + 1) ^ 2) + Real.sqrt |y| / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) :=
        hs1.add ((hs2.mul_left (Real.sqrt |y|)).congr fun n => by ring)
      have hsf : Summable (fun n : ℕ => ‖1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun n => by rw [Real.norm_eq_abs]; exact digamma_series_term_bound hc n y) hdom
      have hle := (norm_tsum_le_tsum_norm hsf).trans
        (hsf.tsum_le_tsum (fun n => by rw [Real.norm_eq_abs]; exact digamma_series_term_bound hc n y) hdom)
      rw [Real.norm_eq_abs] at hle
      refine hle.trans_eq ?_
      rw [hs1.tsum_add ((hs2.mul_left (Real.sqrt |y|)).congr fun n => by ring)]
      congr 1
      have hpull : (fun n : ℕ => Real.sqrt |y| / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) =
          fun n : ℕ => Real.sqrt |y| * ((1 : ℝ) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) := by ext n; ring
      rw [hpull, tsum_mul_left, mul_comm]
    have h0 : |2 * c / (c ^ 2 + y ^ 2)| ≤ 2 / c := by
      rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) hc]
      nlinarith [sq_nonneg y]
    have ht1 := abs_add_le (-Real.eulerMascheroniConstant - 2 * c / (c ^ 2 + y ^ 2))
      (∑' n : ℕ, (1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2)))
    have ht2 := abs_sub (-Real.eulerMascheroniConstant) (2 * c / (c ^ 2 + y ^ 2))
    rw [abs_neg] at ht2
    linarith
  obtain ⟨C1, C2, hC1, hC2, hdig_bd⟩ := hsum_bd
  have hcont_dig : Continuous (fun y : ℝ => (Complex.digamma (((c : ℝ) + (y : ℂ) * I) / 2)).re) := by
    have hline : Continuous (fun y : ℝ => (((c : ℝ) : ℂ) + (y : ℂ) * I) / 2) := by fun_prop
    have hmem : ∀ y : ℝ, (((c : ℝ) : ℂ) + (y : ℂ) * I) / 2 ∈
        Conjectures.Goldbach.GmDirichletZeroCountAux.GammaSolution.rightHalfPlane := fun y => by
      rw [Conjectures.Goldbach.GmDirichletZeroCountAux.GammaSolution.mem_rightHalfPlane_iff]
      simp; linarith
    have hc' : Continuous (fun y : ℝ => Complex.digamma ((((c : ℝ) : ℂ) + (y : ℂ) * I) / 2)) :=
      Conjectures.Goldbach.GmDirichletZeroCountAux.GammaSolution.analyticOnNhd_digamma.continuousOn.comp_continuous
        hline hmem
    exact Complex.continuous_re.comp hc'
  have hdom : Integrable (fun y : ℝ => K * C1 * (1 + y ^ 2)⁻¹ + K * C2 * (Real.sqrt |y| / (1 + y ^ 2))) :=
    (integrable_inv_one_add_sq.const_mul (K * C1)).add
      (integrable_sqrt_abs_div_one_add_sq.const_mul (K * C2))
  refine hdom.mono' ((continuous_WTest A B T).mul hcont_dig).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hW := hbdW y
  have hD := hdig_bd y
  calc |WTest A B T y| * |(Complex.digamma (((c : ℝ) + (y : ℂ) * I) / 2)).re|
      ≤ (K / (1 + y ^ 2)) * (C1 + C2 * Real.sqrt |y|) :=
        mul_le_mul hW hD (abs_nonneg _) (by positivity)
    _ = K * C1 * (1 + y ^ 2)⁻¹ + K * C2 * (Real.sqrt |y| / (1 + y ^ 2)) := by ring

lemma integrable_gTest_mul_digamma (A B T : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => gTest A B T t * (Complex.digamma (((c : ℝ) + (t : ℂ) * I) / 2)).re) := by
  have hsum_bd : ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧ ∀ y : ℝ,
      |(Complex.digamma (((c : ℝ) + (y : ℂ) * I) / 2)).re| ≤ C1 + C2 * Real.sqrt |y| := by
    have hs1 : Summable (fun n : ℕ => c / (2 * ((n : ℝ) + 1) ^ 2)) := by
      have h := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
      refine ((summable_nat_add_iff 1).mpr h |>.mul_left (c / 2)).congr fun n => ?_
      push_cast; rw [Real.rpow_two]; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
    have hs2 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
      have h := (Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)
      refine ((summable_nat_add_iff 1).mpr h).congr fun n => ?_
      push_cast; rw [one_div]
    have hs1_nn : 0 ≤ ∑' n : ℕ, c / (2 * ((n : ℝ) + 1) ^ 2) := tsum_nonneg fun _ => by positivity
    refine ⟨|Real.eulerMascheroniConstant| + 2 / c + ∑' n : ℕ, c / (2 * ((n : ℝ) + 1) ^ 2),
      ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ),
      by positivity,
      tsum_nonneg (fun _ => by positivity), fun y => ?_⟩
    have h1 := digamma_re_hasSum (a := c / 2) (y := y / 2) (by positivity)
    have harg : ((c / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I = (((c : ℝ) : ℂ) + (y : ℂ) * I) / 2 := by
      apply Complex.ext <;> simp
    rw [harg] at h1
    have hterm : ∀ n : ℕ,
        1 / ((n : ℝ) + 1) - (c / 2 + n + 1) / ((c / 2 + n + 1) ^ 2 + (y / 2) ^ 2) =
        1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2) := fun n => by
      have hd1 : (c / 2 + n + 1) ^ 2 + (y / 2) ^ 2 ≠ 0 := by positivity
      have hd2 : (2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2 ≠ 0 := by positivity
      congr 1; field_simp [hd1, hd2]; ring
    have h0 : (c / 2) / ((c / 2) ^ 2 + (y / 2) ^ 2) = 2 * c / (c ^ 2 + y ^ 2) := by
      have hd1 : (c / 2) ^ 2 + (y / 2) ^ 2 ≠ 0 := by positivity
      have hd2 : c ^ 2 + y ^ 2 ≠ 0 := by positivity
      field_simp [hd1, hd2]
    have hts := h1.tsum_eq
    simp_rw [hterm] at hts
    rw [h0] at hts
    have hval : (Complex.digamma (((c : ℝ) + (y : ℂ) * I) / 2)).re =
        -Real.eulerMascheroniConstant - 2 * c / (c ^ 2 + y ^ 2) +
          ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2)) := by
      linarith
    rw [hval]
    have hdom : Summable (fun n : ℕ => c / (2 * ((n : ℝ) + 1) ^ 2) + Real.sqrt |y| / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) :=
      hs1.add ((hs2.mul_left (Real.sqrt |y|)).congr fun n => by ring)
    have hsf : Summable (fun n : ℕ => ‖1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => by rw [Real.norm_eq_abs]; exact digamma_series_term_bound hc n y) hdom
    have hle := (norm_tsum_le_tsum_norm hsf).trans
      (hsf.tsum_le_tsum (fun n => by rw [Real.norm_eq_abs]; exact digamma_series_term_bound hc n y) hdom)
    rw [Real.norm_eq_abs, hs1.tsum_add ((hs2.mul_left (Real.sqrt |y|)).congr fun n => by ring)] at hle
    have hpull : (∑' n : ℕ, Real.sqrt |y| / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) =
        (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) * Real.sqrt |y| := by
      have : (fun n : ℕ => Real.sqrt |y| / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) =
          fun n : ℕ => Real.sqrt |y| * ((1 : ℝ) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) := by ext n; ring
      rw [this, tsum_mul_left, mul_comm]
    rw [hpull] at hle
    have h0b : |2 * c / (c ^ 2 + y ^ 2)| ≤ 2 / c := by
      rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) hc]
      nlinarith [sq_nonneg y]
    have ht1 := abs_add_le (-Real.eulerMascheroniConstant - 2 * c / (c ^ 2 + y ^ 2))
      (∑' n : ℕ, (1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2)))
    have ht2 := abs_sub (-Real.eulerMascheroniConstant) (2 * c / (c ^ 2 + y ^ 2))
    rw [abs_neg] at ht2
    linarith
  obtain ⟨C1, C2, hC1, hC2, hdig_bd⟩ := hsum_bd
  have hcont_dig : Continuous (fun y : ℝ => (Complex.digamma (((c : ℝ) + (y : ℂ) * I) / 2)).re) := by
    have hline : Continuous (fun y : ℝ => (((c : ℝ) : ℂ) + (y : ℂ) * I) / 2) := by fun_prop
    have hmem : ∀ y : ℝ, (((c : ℝ) : ℂ) + (y : ℂ) * I) / 2 ∈
        Conjectures.Goldbach.GmDirichletZeroCountAux.GammaSolution.rightHalfPlane := fun y => by
      rw [Conjectures.Goldbach.GmDirichletZeroCountAux.GammaSolution.mem_rightHalfPlane_iff]
      simp; linarith
    exact Complex.continuous_re.comp
      (Conjectures.Goldbach.GmDirichletZeroCountAux.GammaSolution.analyticOnNhd_digamma.continuousOn.comp_continuous
        hline hmem)
  have hdom := (integrable_gTest_mul_abs A B T).const_mul (C1 + C2)
  refine hdom.mono' ((continuous_gTest A B T).mul hcont_dig).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hrt : Real.sqrt |t| ≤ 1 + |t| := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (|t| - 1), abs_nonneg t]
  have hD := hdig_bd t
  have hD2 : C1 + C2 * Real.sqrt |t| ≤ (C1 + C2) * (1 + |t|) := by nlinarith [abs_nonneg t]
  have hD3 : |(Complex.digamma (((c : ℝ) + (t : ℂ) * I) / 2)).re| ≤ (C1 + C2) * (1 + |t|) := hD.trans hD2
  have hmul := mul_le_mul_of_nonneg_left hD3 (abs_nonneg (gTest A B T t))
  linarith [show |gTest A B T t| * ((C1 + C2) * (1 + |t|)) = (C1 + C2) * (|gTest A B T t| * (1 + |t|)) by ring]

lemma integral_WTest_digamma_eq {A : ℝ} (hA : 0 ≤ A) (B T : ℝ) {c0 : ℝ} (hc0 : 0 < c0) :
    (1 / Real.pi) * ∫ y : ℝ, WTest A B T y *
        ((Complex.digamma ((((c0 + 1 : ℝ) : ℂ) + (y : ℂ) * I) / 2)).re / 2) =
      (1 / (2 * Real.pi)) * ∫ t : ℝ, gTest A B T t *
        (Complex.digamma (((c0 : ℝ) + (t : ℂ) * I) / 2)).re := by
  have hc1 : 0 < c0 + 1 := by linarith
  have hseries_eq : ∀ {c : ℝ}, 0 < c → ∀ y : ℝ,
      (Complex.digamma (((c : ℝ) + (y : ℂ) * I) / 2)).re =
        -Real.eulerMascheroniConstant - 2 * c / (c ^ 2 + y ^ 2) +
          ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2)) := by
    intro c hc y
    have h1 := digamma_re_hasSum (a := c / 2) (y := y / 2) (by positivity)
    have harg : ((c / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I = (((c : ℝ) : ℂ) + (y : ℂ) * I) / 2 := by
      apply Complex.ext <;> simp
    rw [harg] at h1
    have hterm : ∀ n : ℕ,
        1 / ((n : ℝ) + 1) - (c / 2 + n + 1) / ((c / 2 + n + 1) ^ 2 + (y / 2) ^ 2) =
        1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2) := fun n => by
      have hd1 : (c / 2 + n + 1) ^ 2 + (y / 2) ^ 2 ≠ 0 := by positivity
      have hd2 : (2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2 ≠ 0 := by positivity
      congr 1; field_simp [hd1, hd2]; ring
    have h0 : (c / 2) / ((c / 2) ^ 2 + (y / 2) ^ 2) = 2 * c / (c ^ 2 + y ^ 2) := by
      have hd1 : (c / 2) ^ 2 + (y / 2) ^ 2 ≠ 0 := by positivity
      have hd2 : c ^ 2 + y ^ 2 ≠ 0 := by positivity
      field_simp [hd1, hd2]
    have hts := h1.tsum_eq
    simp_rw [hterm] at hts
    rw [h0] at hts
    linarith
  have hfactor : (1 / Real.pi) * ∫ y : ℝ, WTest A B T y *
        ((Complex.digamma ((((c0 + 1 : ℝ) : ℂ) + (y : ℂ) * I) / 2)).re / 2) =
      (1 / (2 * Real.pi)) * ∫ y : ℝ, WTest A B T y *
        (Complex.digamma ((((c0 + 1 : ℝ) : ℂ) + (y : ℂ) * I) / 2)).re := by
    have hpull : (fun y : ℝ => WTest A B T y *
        ((Complex.digamma ((((c0 + 1 : ℝ) : ℂ) + (y : ℂ) * I) / 2)).re / 2)) =
        fun y => (1 / 2) * (WTest A B T y *
          (Complex.digamma ((((c0 + 1 : ℝ) : ℂ) + (y : ℂ) * I) / 2)).re) := by
      ext y; ring
    rw [hpull, MeasureTheory.integral_const_mul]; ring
  rw [hfactor]
  congr 1
  -- Swap integral and tsum on both sides using `MeasureTheory.integral_tsum`
  have hswap : ∀ (F : ℝ → ℝ), Continuous F → Integrable F →
      Integrable (fun y : ℝ => |F y| * Real.sqrt |y|) →
      ∀ {c : ℝ}, 0 < c →
      Integrable (fun y : ℝ => F y * (Complex.digamma (((c : ℝ) + (y : ℂ) * I) / 2)).re) →
      ∫ y : ℝ, F y * (Complex.digamma (((c : ℝ) + (y : ℂ) * I) / 2)).re =
        -Real.eulerMascheroniConstant * (∫ y : ℝ, F y) -
        2 * (∫ y : ℝ, F y * (c / (c ^ 2 + y ^ 2))) +
        ∑' n : ℕ, ((1 / ((n : ℝ) + 1)) * (∫ y : ℝ, F y) -
          2 * (∫ y : ℝ, F y * ((2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2)))) := by
    intro F hFc hFi hFrt c hc hFdig
    have hFi_abs : Integrable (fun y : ℝ => |F y|) :=
      hFi.norm.congr (Eventually.of_forall fun _ => Real.norm_eq_abs _)
    have hL_int : ∀ {d : ℝ}, 0 < d → Integrable (fun y : ℝ => F y * (d / (d ^ 2 + y ^ 2))) := fun {d} hd =>
      (hFi.norm.const_mul (1 / d)).mono'
        (hFc.mul (by simpa using continuous_lorentz hd 0)).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < d / (d ^ 2 + y ^ 2)), Real.norm_eq_abs]
          have hd_le : d / (d ^ 2 + y ^ 2) ≤ 1 / d := by
            rw [div_le_div_iff₀ (by positivity) hd]; nlinarith [sq_nonneg y]
          have := mul_le_mul_of_nonneg_left hd_le (abs_nonneg (F y))
          linarith [show |F y| * (1 / d) = 1 / d * |F y| by ring])
    let term : ℕ → ℝ → ℝ := fun n y =>
      F y * (1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2))
    have hterm_meas : ∀ n : ℕ, AEStronglyMeasurable (term n) volume := fun n =>
      (hFc.mul (continuous_const.sub (continuous_const.div
        (continuous_const.add (continuous_pow 2))
        fun y => (by positivity : (0 : ℝ) < (2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2).ne'))).aestronglyMeasurable
    have hterm_int : ∀ n : ℕ, Integrable (term n) := fun n => by
      have h1 := hFi.mul_const (1 / ((n : ℝ) + 1))
      have h2 := (hL_int (d := 2 * (n : ℝ) + 2 + c) (by positivity)).const_mul 2
      refine (h1.sub h2).congr (Eventually.of_forall fun y => ?_)
      simp only [Pi.sub_apply, term]; ring
    have hsum_lint : ∑' n : ℕ, ∫⁻ y : ℝ, ‖term n y‖ₑ ≠ ⊤ := by
      have hs1 : Summable (fun n : ℕ => (c / (2 * ((n : ℝ) + 1) ^ 2)) * ∫ y : ℝ, |F y|) := by
        have h := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
        refine (((summable_nat_add_iff 1).mpr h).mul_left (c / 2 * ∫ y : ℝ, |F y|)).congr fun n => ?_
        push_cast; rw [Real.rpow_two]; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
      have hs2 : Summable (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) *
          ∫ y : ℝ, |F y| * Real.sqrt |y|) := by
        have h := (Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)
        refine (((summable_nat_add_iff 1).mpr h).mul_right (∫ y : ℝ, |F y| * Real.sqrt |y|)).congr fun n => ?_
        push_cast; rw [one_div]
      have hdom_sum : Summable (fun n : ℕ => ∫ y : ℝ, ‖term n y‖) := by
        refine Summable.of_nonneg_of_le (fun n => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
          (fun n => ?_) (hs1.add hs2)
        have hmaj : Integrable (fun y : ℝ =>
            (c / (2 * ((n : ℝ) + 1) ^ 2)) * |F y| +
            ((1 : ℝ) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) * (|F y| * Real.sqrt |y|)) :=
          (hFi_abs.const_mul _).add (hFrt.const_mul _)
        have hle := MeasureTheory.integral_mono (hterm_int n).norm hmaj fun y => by
          dsimp [term]
          rw [abs_mul]
          have hb := digamma_series_term_bound hc n y
          calc |F y| * |1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2)|
              ≤ |F y| * (c / (2 * ((n : ℝ) + 1) ^ 2) + Real.sqrt |y| / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hb (abs_nonneg _)
            _ = (c / (2 * ((n : ℝ) + 1) ^ 2)) * |F y| +
                  ((1 : ℝ) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) * (|F y| * Real.sqrt |y|) := by ring
        refine hle.trans_eq ?_
        rw [MeasureTheory.integral_add (hFi_abs.const_mul _) (hFrt.const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      have heq_e : ∀ n : ℕ, ∫⁻ y : ℝ, ‖term n y‖ₑ = ENNReal.ofReal (∫ y : ℝ, ‖term n y‖) := fun n => by
        rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hterm_int n)]
      simp_rw [heq_e]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) hdom_sum]
      exact ENNReal.ofReal_ne_top
    have htsum_eq := MeasureTheory.integral_tsum hterm_meas hsum_lint
    have hrew_f : (fun y : ℝ => F y * (Complex.digamma (((c : ℝ) + (y : ℂ) * I) / 2)).re) =
        fun y => (-Real.eulerMascheroniConstant * F y - 2 * (F y * (c / (c ^ 2 + y ^ 2)))) +
          ∑' n : ℕ, term n y := by
      ext y
      rw [hseries_eq hc y, mul_add, mul_sub, ← tsum_mul_left]
      dsimp [term]; ring
    have hpart1 : Integrable (fun y : ℝ => -Real.eulerMascheroniConstant * F y -
        2 * (F y * (c / (c ^ 2 + y ^ 2)))) :=
      (hFi.const_mul (-Real.eulerMascheroniConstant)).sub ((hL_int hc).const_mul 2)
    have hpart2 : Integrable (fun y : ℝ => ∑' n : ℕ, term n y) :=
      (hFdig.sub hpart1).congr (Eventually.of_forall fun y => by
        have hy := congrFun hrew_f y
        dsimp only [Pi.sub_apply]
        linarith)
    rw [hrew_f, MeasureTheory.integral_add hpart1 hpart2,
      MeasureTheory.integral_sub (hFi.const_mul _) ((hL_int hc).const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, htsum_eq]
    congr 1
    refine tsum_congr fun n => ?_
    have h1 := hFi.const_mul (1 / ((n : ℝ) + 1))
    have h2 := (hL_int (d := 2 * (n : ℝ) + 2 + c) (by positivity)).const_mul 2
    have hsp : term n = fun y => (1 / ((n : ℝ) + 1)) * F y -
        2 * (F y * ((2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2))) := by
      ext y; dsimp [term]; ring
    rw [hsp, MeasureTheory.integral_sub h1 h2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
  have hW_rt : Integrable (fun y : ℝ => |WTest A B T y| * Real.sqrt |y|) := by
    obtain ⟨K, hK, hbd⟩ := WTest_decay A B T
    refine (integrable_sqrt_abs_div_one_add_sq.const_mul K).mono'
      ((continuous_WTest A B T).abs.mul (Real.continuous_sqrt.comp continuous_abs)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
    calc |WTest A B T y| * Real.sqrt |y| ≤ (K / (1 + y ^ 2)) * Real.sqrt |y| :=
          mul_le_mul_of_nonneg_right (hbd y) (Real.sqrt_nonneg _)
      _ = K * (Real.sqrt |y| / (1 + y ^ 2)) := by ring
  have hG_rt : Integrable (fun t : ℝ => |gTest A B T t| * Real.sqrt |t|) := by
    refine (integrable_gTest_mul_abs A B T).mono'
      ((continuous_gTest A B T).abs.mul (Real.continuous_sqrt.comp continuous_abs)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
    have hrt : Real.sqrt |t| ≤ 1 + |t| := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg (|t| - 1), abs_nonneg t]
    exact mul_le_mul_of_nonneg_left hrt (abs_nonneg _)
  rw [hswap (WTest A B T) (continuous_WTest A B T) (integrable_WTest A B T) hW_rt hc1
      (integrable_WTest_mul_digamma A B T hc1),
    hswap (gTest A B T) (continuous_gTest A B T) (integrable_gTest A B T) hG_rt hc0
      (integrable_gTest_mul_digamma A B T hc0),
    integral_WTest A B T, integral_gTest hA B T]
  have hp0 : ∫ y : ℝ, WTest A B T y * ((c0 + 1) / ((c0 + 1) ^ 2 + y ^ 2)) =
      ∫ t : ℝ, gTest A B T t * (c0 / (c0 ^ 2 + t ^ 2)) := by
    have h := poisson_WTest_shift_eq_gTest hA B T hc0
    exact mul_left_cancel₀ (by positivity : (1 / Real.pi) ≠ 0) h
  have hpn : ∀ n : ℕ,
      ∫ y : ℝ, WTest A B T y * ((2 * (n : ℝ) + 2 + (c0 + 1)) / ((2 * (n : ℝ) + 2 + (c0 + 1)) ^ 2 + y ^ 2)) =
      ∫ t : ℝ, gTest A B T t * ((2 * (n : ℝ) + 2 + c0) / ((2 * (n : ℝ) + 2 + c0) ^ 2 + t ^ 2)) := fun n => by
    have h := poisson_WTest_shift_eq_gTest hA B T (c0 := 2 * (n : ℝ) + 2 + c0) (by positivity)
    rw [show 2 * (n : ℝ) + 2 + c0 + 1 = 2 * (n : ℝ) + 2 + (c0 + 1) by ring] at h
    exact mul_left_cancel₀ (by positivity : (1 / Real.pi) ≠ 0) h
  rw [hp0]
  simp_rw [hpn]

-- Explicit Formula for `gTest A B T` directly from `AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity`!
lemma explicit_formula_gTest
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2)
    {q : ℕ} [NeZero q] (hq : 3 ≤ q) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    {A : ℝ} (hA : 0 ≤ A) (B T : ℝ) :
    let point := fun (u y : ℝ) => ((1 / 2 + u : ℝ) : ℂ) + (y : ℂ) * I
    let M := fun (γ : ℝ) => (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
    let aPar : ℝ := if χ (-1 : ZMod q) = 1 then 0 else 1
    Summable (fun γ : ℝ => (M γ : ℝ) * |gTest A B T γ|) ∧
    (∑' γ : ℝ, (M γ : ℝ) * gTest A B T γ) =
      -(1 / Real.pi) * (∑' n : ℕ,
        (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (χ n).re *
          phiTest A B T (Real.log (n : ℝ))) +
      (Real.log ((q : ℝ) / Real.pi) / (2 * Real.pi)) * (2 * A + 2 * B) +
      (1 / (2 * Real.pi)) * ∫ t : ℝ, gTest A B T t *
        (Complex.digamma ((((1 / 2 + aPar : ℝ) : ℂ) + (t : ℂ) * I) / 2)).re := by
  classical
  intro point M aPar
  have hhad := fun y : ℝ =>
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity hGRH q hq χ hχ 1 y zero_lt_one
  have hZ0 : Summable (fun γ : ℝ => (M γ : ℝ) * (1 / (1 + γ ^ 2))) := by
    have h := (hhad 0).2.2.1
    refine h.congr fun γ => ?_
    simp [M, point]; ring
  have hZ_sum_eq : ∀ y : ℝ,
      (∑' γ : ℝ, (M γ : ℝ) * (1 / (1 + (y - γ) ^ 2))) =
        (deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y)).re +
        Real.log ((q : ℝ) / Real.pi) / 2 +
        (Complex.digamma ((((3 / 2 + aPar : ℝ) : ℂ) + (y : ℂ) * I) / 2)).re / 2 := by
    intro y
    have h := (hhad y).2.2.2
    have hlhs : (∑' γ : ℝ, (M γ : ℝ) * 1 / (1 ^ 2 + (y - γ) ^ 2)) =
        ∑' γ : ℝ, (M γ : ℝ) * (1 / (1 + (y - γ) ^ 2)) :=
      tsum_congr fun γ => by ring
    have harg : (point 1 y + if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1) / 2 =
        ((((3 / 2 + aPar : ℝ) : ℂ) + (y : ℂ) * I) / 2) := by
      dsimp [point, aPar]
      split_ifs
      · apply Complex.ext
        · simp; norm_num
        · simp
      · apply Complex.ext
        · simp; norm_num
        · simp
    have hdig : deriv Complex.Gamma ((((3 / 2 + aPar : ℝ) : ℂ) + (y : ℂ) * I) / 2) /
        Complex.Gamma ((((3 / 2 + aPar : ℝ) : ℂ) + (y : ℂ) * I) / 2) =
        Complex.digamma ((((3 / 2 + aPar : ℝ) : ℂ) + (y : ℂ) * I) / 2) := by
      rw [Complex.digamma_def, logDeriv_apply]
    change (∑' γ : ℝ, (M γ : ℝ) * 1 / (1 ^ 2 + (y - γ) ^ 2)) =
      (deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y)).re +
      Real.log ((q : ℝ) / Real.pi) / 2 +
      (deriv Complex.Gamma ((point 1 y + if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1) / 2) /
        Complex.Gamma ((point 1 y + if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1) / 2)).re / 2 at h
    rw [← hlhs, h, harg, hdig]
  -- Part 1: Summability of M γ * |gTest A B T γ|
  have hgTest_decay : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ γ : ℝ, |gTest A B T γ| ≤ Kg / (1 + γ ^ 2) := by
    obtain ⟨K, hK, hbd⟩ := gaussK_mul_sq_bound
    have hsh : ∀ c γ : ℝ, gaussK (γ - c) ≤ (2 * K * (1 + c ^ 2)) / (1 + γ ^ 2) := fun c γ => by
      have hsq : 1 + γ ^ 2 ≤ 2 * (1 + c ^ 2) * (1 + (γ - c) ^ 2) := by
        have h1 : γ ^ 2 ≤ 2 * (γ - c) ^ 2 + 2 * c ^ 2 := by nlinarith [sq_nonneg (γ - 2 * c)]
        nlinarith [sq_nonneg c, sq_nonneg (γ - c)]
      refine (hbd (γ - c)).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hK]
    refine ⟨2 * A * (2 * K * (1 + A ^ 2)) + 2 * |B| * (2 * K * (1 + T ^ 2)), by positivity, fun γ => ?_⟩
    unfold gTest
    have h1 : |∫ t in (-A)..A, gaussK (γ - t)| ≤ (2 * A * (2 * K * (1 + A ^ 2))) / (1 + γ ^ 2) := by
      have hbd_t : ∀ t ∈ Set.uIoc (-A) A, ‖gaussK (γ - t)‖ ≤ (2 * K * (1 + A ^ 2)) / (1 + γ ^ 2) := by
        intro t ht
        rw [Real.norm_of_nonneg (gaussK_nonneg _)]
        have ht2 : t ^ 2 ≤ A ^ 2 := by
          have hm : t ∈ Set.Icc (-A) A := by
            rw [Set.uIoc_of_le (by linarith)] at ht; exact Set.Ioc_subset_Icc_self ht
          rw [sq_le_sq, abs_of_nonneg hA]; exact abs_le.mpr hm
        refine (hsh t γ).trans ?_
        exact div_le_div_of_nonneg_right (by nlinarith [hK]) (by positivity)
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbd_t
      rw [Real.norm_eq_abs, show A - -A = 2 * A by ring, abs_of_nonneg (by linarith : 0 ≤ 2 * A)] at hi
      exact hi.trans_eq (by ring)
    have h2 : |B * (gaussK (γ - T) + gaussK (γ + T))| ≤ (2 * |B| * (2 * K * (1 + T ^ 2))) / (1 + γ ^ 2) := by
      rw [abs_mul, abs_of_nonneg (add_nonneg (gaussK_nonneg _) (gaussK_nonneg _))]
      have ha := hsh T γ
      have hb : gaussK (γ + T) ≤ (2 * K * (1 + T ^ 2)) / (1 + γ ^ 2) := by
        simpa [sub_neg_eq_add, neg_sq] using hsh (-T) γ
      calc |B| * (gaussK (γ - T) + gaussK (γ + T))
          ≤ |B| * (2 * ((2 * K * (1 + T ^ 2)) / (1 + γ ^ 2))) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg B)
        _ = (2 * |B| * (2 * K * (1 + T ^ 2))) / (1 + γ ^ 2) := by ring
    exact (abs_add_le _ _).trans (by rw [add_div]; linarith)
  obtain ⟨Kg, hKg, hg_bd⟩ := hgTest_decay
  have hMg_sum : Summable (fun γ : ℝ => (M γ : ℝ) * |gTest A B T γ|) :=
    Summable.of_nonneg_of_le (fun γ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      (fun γ => by
        have := mul_le_mul_of_nonneg_left (hg_bd γ) (Nat.cast_nonneg (α := ℝ) (M γ))
        linarith [show (M γ : ℝ) * (Kg / (1 + γ ^ 2)) = Kg * ((M γ : ℝ) * (1 / (1 + γ ^ 2))) by ring])
      (hZ0.mul_left Kg)
  refine ⟨hMg_sum, ?_⟩
  -- Part 2: Zero-side Fubini swap (restrict tsum to countable support of M)
  have hsupp_cnt : (Function.support (fun γ : ℝ => (M γ : ℝ))).Countable := by
    have hsub : Function.support (fun γ : ℝ => (M γ : ℝ)) ⊆
        Function.support (fun γ : ℝ => (M γ : ℝ) * (1 / (1 + γ ^ 2))) := by
      intro γ hγ
      simp only [Function.mem_support] at hγ ⊢
      exact mul_ne_zero hγ (by positivity)
    exact hZ0.countable_support.mono hsub
  have : Countable (Function.support (fun γ : ℝ => (M γ : ℝ))) := hsupp_cnt.to_subtype
  obtain ⟨KW, hKW, hbdW⟩ := WTest_decay A B T
  have hzero_swap :
      (1 / Real.pi) * ∫ y : ℝ, WTest A B T y * (∑' γ : ℝ, (M γ : ℝ) * (1 / (1 + (y - γ) ^ 2))) =
        ∑' γ : ℝ, (M γ : ℝ) * gTest A B T γ := by
    let S := Function.support (fun γ : ℝ => (M γ : ℝ))
    let fz : S → ℝ → ℝ := fun γ y => WTest A B T y * ((M γ.1 : ℝ) * (1 / (1 + (y - γ.1) ^ 2)))
    have hfz_meas : ∀ γ : S, AEStronglyMeasurable (fz γ) volume := fun γ =>
      ((continuous_WTest A B T).mul
        (continuous_const.mul (by simpa [one_pow] using continuous_lorentz zero_lt_one γ.1))).aestronglyMeasurable
    have hconv_lorentz : ∀ γ : ℝ,
        ∫ y : ℝ, (1 / (1 + y ^ 2)) * (1 / (1 + (y - γ) ^ 2)) ≤ 8 * Real.pi / (1 + γ ^ 2) := fun γ => by
      have hdom : Integrable (fun y : ℝ =>
          (4 / (1 + γ ^ 2)) * ((1 + y ^ 2)⁻¹ + (1 + (y - γ) ^ 2)⁻¹)) :=
        (integrable_inv_one_add_sq.add (integrable_inv_one_add_sq.comp_sub_right γ)).const_mul _
      have hint_l : Integrable (fun y : ℝ => (1 / (1 + y ^ 2)) * (1 / (1 + (y - γ) ^ 2))) :=
        hdom.mono' (Continuous.aestronglyMeasurable (by
          exact (continuous_const.div (continuous_const.add (continuous_pow 2))
              fun y => (by positivity : (0 : ℝ) < 1 + y ^ 2).ne').mul
            (continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
              fun y => (by positivity : (0 : ℝ) < 1 + (y - γ) ^ 2).ne')))
          (Eventually.of_forall fun y => by
            rw [Real.norm_of_nonneg (by positivity)]
            have hcase : 1 + γ ^ 2 ≤ 4 * (1 + y ^ 2) ∨ 1 + γ ^ 2 ≤ 4 * (1 + (y - γ) ^ 2) := by
              by_cases hy : |γ| / 2 ≤ |y|
              · left; have : (|γ| / 2) ^ 2 ≤ |y| ^ 2 := by nlinarith [abs_nonneg γ, abs_nonneg y]
                rw [div_pow, sq_abs, sq_abs] at this; linarith
              · right; have htri : |γ| / 2 ≤ |y - γ| := by
                  have := abs_sub_abs_le_abs_sub γ y
                  rw [abs_sub_comm] at this; linarith
                have : (|γ| / 2) ^ 2 ≤ |y - γ| ^ 2 := by nlinarith [abs_nonneg γ, abs_nonneg (y - γ)]
                rw [div_pow, sq_abs, sq_abs] at this; linarith
            rcases hcase with h1 | h2
            · have ha : 1 / (1 + y ^ 2) ≤ 4 / (1 + γ ^ 2) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
              have hb : 0 ≤ (1 + y ^ 2)⁻¹ := by positivity
              have hc' : 0 ≤ 4 / (1 + γ ^ 2) := by positivity
              calc (1 / (1 + y ^ 2)) * (1 / (1 + (y - γ) ^ 2))
                  ≤ (4 / (1 + γ ^ 2)) * (1 / (1 + (y - γ) ^ 2)) :=
                    mul_le_mul_of_nonneg_right ha (by positivity)
                _ = (4 / (1 + γ ^ 2)) * (1 + (y - γ) ^ 2)⁻¹ := by rw [one_div]
                _ ≤ (4 / (1 + γ ^ 2)) * ((1 + y ^ 2)⁻¹ + (1 + (y - γ) ^ 2)⁻¹) := by nlinarith
            · have ha : 1 / (1 + (y - γ) ^ 2) ≤ 4 / (1 + γ ^ 2) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
              have hb : 0 ≤ (1 + (y - γ) ^ 2)⁻¹ := by positivity
              have hc' : 0 ≤ 4 / (1 + γ ^ 2) := by positivity
              calc (1 / (1 + y ^ 2)) * (1 / (1 + (y - γ) ^ 2))
                  ≤ (1 / (1 + y ^ 2)) * (4 / (1 + γ ^ 2)) :=
                    mul_le_mul_of_nonneg_left ha (by positivity)
                _ = (4 / (1 + γ ^ 2)) * (1 + y ^ 2)⁻¹ := by rw [one_div, mul_comm]
                _ ≤ (4 / (1 + γ ^ 2)) * ((1 + y ^ 2)⁻¹ + (1 + (y - γ) ^ 2)⁻¹) := by nlinarith)
      have hle := MeasureTheory.integral_mono hint_l hdom fun y => by
        have hcase : 1 + γ ^ 2 ≤ 4 * (1 + y ^ 2) ∨ 1 + γ ^ 2 ≤ 4 * (1 + (y - γ) ^ 2) := by
          by_cases hy : |γ| / 2 ≤ |y|
          · left; have : (|γ| / 2) ^ 2 ≤ |y| ^ 2 := by nlinarith [abs_nonneg γ, abs_nonneg y]
            rw [div_pow, sq_abs, sq_abs] at this; linarith
          · right; have htri : |γ| / 2 ≤ |y - γ| := by
              have := abs_sub_abs_le_abs_sub γ y
              rw [abs_sub_comm] at this; linarith
            have : (|γ| / 2) ^ 2 ≤ |y - γ| ^ 2 := by nlinarith [abs_nonneg γ, abs_nonneg (y - γ)]
            rw [div_pow, sq_abs, sq_abs] at this; linarith
        rcases hcase with h1 | h2
        · have ha : 1 / (1 + y ^ 2) ≤ 4 / (1 + γ ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
          have hb : 0 ≤ (1 + y ^ 2)⁻¹ := by positivity
          have hc' : 0 ≤ 4 / (1 + γ ^ 2) := by positivity
          calc (1 / (1 + y ^ 2)) * (1 / (1 + (y - γ) ^ 2))
              ≤ (4 / (1 + γ ^ 2)) * (1 / (1 + (y - γ) ^ 2)) :=
                mul_le_mul_of_nonneg_right ha (by positivity)
            _ = (4 / (1 + γ ^ 2)) * (1 + (y - γ) ^ 2)⁻¹ := by rw [one_div]
            _ ≤ (4 / (1 + γ ^ 2)) * ((1 + y ^ 2)⁻¹ + (1 + (y - γ) ^ 2)⁻¹) := by nlinarith
        · have ha : 1 / (1 + (y - γ) ^ 2) ≤ 4 / (1 + γ ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
          have hb : 0 ≤ (1 + (y - γ) ^ 2)⁻¹ := by positivity
          have hc' : 0 ≤ 4 / (1 + γ ^ 2) := by positivity
          calc (1 / (1 + y ^ 2)) * (1 / (1 + (y - γ) ^ 2))
              ≤ (1 / (1 + y ^ 2)) * (4 / (1 + γ ^ 2)) :=
                mul_le_mul_of_nonneg_left ha (by positivity)
            _ = (4 / (1 + γ ^ 2)) * (1 + y ^ 2)⁻¹ := by rw [one_div, mul_comm]
            _ ≤ (4 / (1 + γ ^ 2)) * ((1 + y ^ 2)⁻¹ + (1 + (y - γ) ^ 2)⁻¹) := by nlinarith
      refine hle.trans_eq ?_
      have h1i : Integrable (fun y : ℝ => (1 + y ^ 2)⁻¹) := integrable_inv_one_add_sq
      have h2i : Integrable (fun y : ℝ => (1 + (y - γ) ^ 2)⁻¹) := integrable_inv_one_add_sq.comp_sub_right γ
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add h1i h2i,
        MeasureTheory.integral_sub_right_eq_self (fun y : ℝ => (1 + y ^ 2)⁻¹) γ,
        integral_univ_inv_one_add_sq]
      ring
    have hfz_int : ∀ γ : S, Integrable (fz γ) := fun γ =>
      ((integrable_lorentz zero_lt_one γ.1).const_mul (KW * (M γ.1 : ℝ))).mono' (hfz_meas γ)
        (Eventually.of_forall fun y => by
          dsimp [fz]
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (M γ.1)),
            abs_of_pos (by positivity : 0 < 1 / (1 + (y - γ.1) ^ 2))]
          have hW : |WTest A B T y| ≤ KW := (hbdW y).trans (div_le_self hKW (by nlinarith [sq_nonneg y]))
          have hnn : 0 ≤ (M γ.1 : ℝ) * (1 / (1 + (y - γ.1) ^ 2)) := by positivity
          have := mul_le_mul_of_nonneg_right hW hnn
          simpa [one_pow, mul_assoc] using this)
    have hsum_lint : ∑' γ : S, ∫⁻ y : ℝ, ‖fz γ y‖ₑ ≠ ⊤ := by
      have hZ0_sub : Summable (fun γ : S => (8 * Real.pi * KW) * ((M γ.1 : ℝ) * (1 / (1 + γ.1 ^ 2)))) :=
        (hZ0.subtype (· ∈ S)).mul_left (8 * Real.pi * KW)
      have hdom_sum : Summable (fun γ : S => ∫ y : ℝ, ‖fz γ y‖) := by
        refine Summable.of_nonneg_of_le (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
          (fun γ => ?_) hZ0_sub
        have hdom_y : Integrable (fun y : ℝ =>
            (KW * (M γ.1 : ℝ)) * ((1 / (1 + y ^ 2)) * (1 / (1 + (y - γ.1) ^ 2)))) := by
          have h1 : Integrable (fun y : ℝ => 1 / (1 + (y - γ.1) ^ 2)) := by
            simpa [one_pow] using integrable_lorentz zero_lt_one γ.1
          exact (h1.const_mul (KW * (M γ.1 : ℝ))).mono'
            (Continuous.aestronglyMeasurable (by
              exact continuous_const.mul
                ((continuous_const.div (continuous_const.add (continuous_pow 2))
                    fun y => (by positivity : (0 : ℝ) < 1 + y ^ 2).ne').mul
                 (continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
                    fun y => (by positivity : (0 : ℝ) < 1 + (y - γ.1) ^ 2).ne'))))
            (Eventually.of_forall fun y => by
              rw [Real.norm_of_nonneg (by positivity)]
              have hle1 : 1 / (1 + y ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [sq_nonneg y]
              have hnn : 0 ≤ (KW * (M γ.1 : ℝ)) * (1 / (1 + (y - γ.1) ^ 2)) := by positivity
              calc (KW * (M γ.1 : ℝ)) * ((1 / (1 + y ^ 2)) * (1 / (1 + (y - γ.1) ^ 2)))
                  = ((KW * (M γ.1 : ℝ)) * (1 / (1 + (y - γ.1) ^ 2))) * (1 / (1 + y ^ 2)) := by ring
                _ ≤ ((KW * (M γ.1 : ℝ)) * (1 / (1 + (y - γ.1) ^ 2))) * 1 :=
                    mul_le_mul_of_nonneg_left hle1 hnn
                _ = (KW * (M γ.1 : ℝ)) * (1 / (1 + (y - γ.1) ^ 2)) := mul_one _)
        have hle := MeasureTheory.integral_mono (hfz_int γ).norm hdom_y fun y => by
          dsimp [fz]
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (M γ.1)),
            abs_of_pos (by positivity : 0 < 1 / (1 + (y - γ.1) ^ 2))]
          have := mul_le_mul_of_nonneg_right (hbdW y)
            (show 0 ≤ (M γ.1 : ℝ) * (1 / (1 + (y - γ.1) ^ 2)) by positivity)
          linarith [show (KW / (1 + y ^ 2)) * ((M γ.1 : ℝ) * (1 / (1 + (y - γ.1) ^ 2))) =
            (KW * (M γ.1 : ℝ)) * ((1 / (1 + y ^ 2)) * (1 / (1 + (y - γ.1) ^ 2))) by ring]
        refine hle.trans ?_
        rw [MeasureTheory.integral_const_mul]
        calc (KW * (M γ.1 : ℝ)) * ∫ y : ℝ, (1 / (1 + y ^ 2)) * (1 / (1 + (y - γ.1) ^ 2))
            ≤ (KW * (M γ.1 : ℝ)) * (8 * Real.pi / (1 + γ.1 ^ 2)) :=
              mul_le_mul_of_nonneg_left (hconv_lorentz γ.1) (by positivity)
          _ = (8 * Real.pi * KW) * ((M γ.1 : ℝ) * (1 / (1 + γ.1 ^ 2))) := by ring
      have heq_e : ∀ γ : S, ∫⁻ y : ℝ, ‖fz γ y‖ₑ = ENNReal.ofReal (∫ y : ℝ, ‖fz γ y‖) := fun γ => by
        rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hfz_int γ)]
      simp_rw [heq_e]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) hdom_sum]
      exact ENNReal.ofReal_ne_top
    have hsw := MeasureTheory.integral_tsum hfz_meas hsum_lint
    have hlhs_eq : (fun y : ℝ => WTest A B T y * (∑' γ : ℝ, (M γ : ℝ) * (1 / (1 + (y - γ) ^ 2)))) =
        fun y => ∑' γ : S, fz γ y := by
      ext y
      rw [← tsum_mul_left, ← tsum_subtype_eq_of_support_subset (s := S) (fun γ hγ => by
        simp only [Function.mem_support] at hγ ⊢
        intro h0; apply hγ; simp [h0])]
    rw [hlhs_eq, hsw, ← tsum_mul_left]
    have hsub_rhs : (∑' γ : ℝ, (M γ : ℝ) * gTest A B T γ) =
        ∑' γ : S, (M γ.1 : ℝ) * gTest A B T γ.1 :=
      (tsum_subtype_eq_of_support_subset (s := S) (fun γ hγ => by
        simp only [Function.mem_support] at hγ ⊢
        intro h0; apply hγ; simp [h0])).symm
    rw [hsub_rhs]
    refine tsum_congr fun γ => ?_
    dsimp [fz]
    have hpull : (fun y : ℝ => WTest A B T y * ((M γ.1 : ℝ) * (1 / (1 + (y - γ.1) ^ 2)))) =
        fun y => (M γ.1 : ℝ) * (WTest A B T y * (1 / (1 + (y - γ.1) ^ 2))) := by ext y; ring
    rw [hpull, MeasureTheory.integral_const_mul, ← mul_assoc, mul_comm (1 / Real.pi), mul_assoc,
      poisson_WTest_one hA B T γ.1]
  -- Part 3: Prime-side Fubini swap at Re(s) = 3/2 > 1
  have hprime_swap :
      (1 / Real.pi) * ∫ y : ℝ, WTest A B T y * (deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y)).re =
        -(1 / Real.pi) * ∑' n : ℕ,
          (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (χ n).re *
            phiTest A B T (Real.log (n : ℝ)) := by
    have hD_eq : ∀ y : ℝ,
        (deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y)).re =
          -(∑' n : ℕ, (LSeries.term ((fun k : ℕ => χ k) * fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))
            (point 1 y) n).re) := by
      intro y
      have hre1 : 1 < (point 1 y).re := by simp [point]
      have h1 := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre1
      rw [← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hre1,
        ← DirichletCharacter.LFunction_eq_LSeries χ hre1] at h1
      have h2 : deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y) =
          -LSeries ((fun k : ℕ => χ k) * fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (point 1 y) := by
        rw [h1, neg_div, neg_neg]
      rw [h2, Complex.neg_re, LSeries]
      have hs := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hre1
      have hre_sum := (Complex.reCLM.hasSum hs.hasSum).tsum_eq
      simp only [Complex.reCLM_apply] at hre_sum
      rw [hre_sum]
    have hLsum32 : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ)) := by
      have hs := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ 1)
        (s := (3 / 2 : ℂ)) (by norm_num)).norm
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
      rcases n with _ | k
      · simp [LSeries.term]
      · have h1u : (1 : DirichletCharacter ℂ 1) ((k + 1 : ℕ) : ZMod 1) = 1 := by
          rw [Subsingleton.elim ((k + 1 : ℕ) : ZMod 1) 1, map_one]
        simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, Pi.mul_apply, h1u, one_mul,
          norm_div, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.succ_pos k)]
        simp
    let fp : ℕ → ℝ → ℝ := fun n y =>
      WTest A B T y *
        (LSeries.term ((fun k : ℕ => χ k) * fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))
          (point 1 y) n).re
    have hfp_term_norm : ∀ n : ℕ, ∀ y : ℝ,
        ‖fp n y‖ ≤ |WTest A B T y| * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ)) := by
      intro n y
      dsimp [fp]
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rcases n with _ | k
      · simp [LSeries.term]
      · refine (Complex.abs_re_le_norm _).trans ?_
        simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, Pi.mul_apply, norm_div, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.succ_pos k)]
        have hre_pt : (point 1 y).re = 3 / 2 := by simp [point]; norm_num
        rw [hre_pt]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _))
          (by positivity)
    have hfp_meas : ∀ n : ℕ, AEStronglyMeasurable (fp n) volume := fun n => by
      dsimp [fp]
      rcases n with _ | k
      · simp [LSeries.term]; exact aestronglyMeasurable_const
      · have hcont : Continuous (fun y : ℝ =>
            LSeries.term ((fun m : ℕ => χ m) * fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ))
              (point 1 y) (k + 1)) := by
          simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, Pi.mul_apply]
          have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          refine continuous_const.div ?_ (fun y => Complex.cpow_ne_zero_iff.mpr (.inl hne))
          exact Continuous.const_cpow (by unfold point; fun_prop) (.inl hne)
        exact ((continuous_WTest A B T).mul (Complex.continuous_re.comp hcont)).aestronglyMeasurable
    have hfp_int : ∀ n : ℕ, Integrable (fp n) := fun n =>
      ((integrable_WTest A B T).norm.mul_const _).mono' (hfp_meas n)
        (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hfp_term_norm n y)
    have hsum_lint : ∑' n : ℕ, ∫⁻ y : ℝ, ‖fp n y‖ₑ ≠ ⊤ := by
      have hdom_sum : Summable (fun n : ℕ => ∫ y : ℝ, ‖fp n y‖) := by
        refine Summable.of_nonneg_of_le (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
          (fun n => ?_) (hLsum32.mul_left (∫ y : ℝ, |WTest A B T y|))
        have hle := MeasureTheory.integral_mono (hfp_int n).norm
          ((integrable_WTest A B T).norm.mul_const (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ)))
          (fun y => by simpa [Real.norm_eq_abs] using hfp_term_norm n y)
        refine hle.trans_eq ?_
        rw [MeasureTheory.integral_mul_const]; rfl
      have heq_e : ∀ n : ℕ, ∫⁻ y : ℝ, ‖fp n y‖ₑ = ENNReal.ofReal (∫ y : ℝ, ‖fp n y‖) := fun n => by
        rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hfp_int n)]
      simp_rw [heq_e]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) hdom_sum]
      exact ENNReal.ofReal_ne_top
    have hsw := MeasureTheory.integral_tsum hfp_meas hsum_lint
    have hrew : (fun y : ℝ => WTest A B T y * (deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y)).re) =
        fun y => -(∑' n : ℕ, fp n y) := by
      ext y; rw [hD_eq y, mul_neg, ← tsum_mul_left]
    rw [hrew, MeasureTheory.integral_neg, hsw, mul_neg, ← neg_mul]
    congr 1
    refine tsum_congr fun n => ?_
    rcases n with _ | k
    · simp [fp, LSeries.term]
    · have hk1 : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hlog_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
      have hterm_eq : ∀ y : ℝ,
          fp (k + 1) y =
            ((χ ((k + 1 : ℕ) : ZMod q) * (ArithmeticFunction.vonMangoldt (k + 1) : ℂ) *
              (((((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) : ℝ) : ℂ)) *
              ((WTest A B T y : ℂ) * Complex.exp (-I * Real.log ((k + 1 : ℕ) : ℝ) * y))).re := by
        intro y
        dsimp [fp]
        simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, Pi.mul_apply]
        have hcpow : (((k + 1 : ℕ) : ℂ) ^ (point 1 y))⁻¹ =
            ((((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
              Complex.exp (-I * Real.log ((k + 1 : ℕ) : ℝ) * y) := by
          rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)),
            ← Complex.ofReal_natCast, ← Complex.ofReal_log hk1.le,
            Real.rpow_def_of_pos hk1, Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; unfold point; push_cast; ring
        rw [div_eq_mul_inv, hcpow]
        have hpull : (WTest A B T y : ℝ) * (χ ((k + 1 : ℕ) : ZMod q) * (ArithmeticFunction.vonMangoldt (k + 1) : ℂ) *
            (((((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
              Complex.exp (-I * Real.log ((k + 1 : ℕ) : ℝ) * y))).re =
            ((WTest A B T y : ℂ) * (χ ((k + 1 : ℕ) : ZMod q) * (ArithmeticFunction.vonMangoldt (k + 1) : ℂ) *
            (((((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
              Complex.exp (-I * Real.log ((k + 1 : ℕ) : ℝ) * y)))).re := by
          rw [Complex.re_ofReal_mul]
        rw [hpull]
        congr 1; ring
      simp_rw [hterm_eq]
      have hint_cx : Integrable (fun y : ℝ =>
          (WTest A B T y : ℂ) * Complex.exp (-I * Real.log ((k + 1 : ℕ) : ℝ) * y)) :=
        (integrable_WTest A B T).norm.mono'
          ((Complex.continuous_ofReal.comp (continuous_WTest A B T)).mul (by fun_prop)).aestronglyMeasurable
          (Eventually.of_forall fun y => by
            rw [norm_mul, Complex.norm_real,
              show -I * (Real.log ((k + 1 : ℕ) : ℝ) : ℂ) * (y : ℂ) =
                ((-(Real.log ((k + 1 : ℕ) : ℝ) * y) : ℝ) : ℂ) * I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one])
      have hcomm := Complex.reCLM.integral_comp_comm
        (hint_cx.const_mul (χ ((k + 1 : ℕ) : ZMod q) * (ArithmeticFunction.vonMangoldt (k + 1) : ℂ) *
          ((((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)))
      simp only [Complex.reCLM_apply] at hcomm
      rw [hcomm, MeasureTheory.integral_const_mul, fourier_WTest A B T (Real.log ((k + 1 : ℕ) : ℝ)),
        abs_of_nonneg hlog_nn, Real.exp_log hk1]
      have hrat : ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((k + 1 : ℕ) : ℝ) =
          1 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        calc ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((k + 1 : ℕ) : ℝ)
            = ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ) + 1) := (Real.rpow_add hk1 _ _).symm
          _ = ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by norm_num
          _ = 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
            rw [Real.rpow_neg hk1.le, ← one_div, ← Real.sqrt_eq_rpow]
      have hre_all : (χ ((k + 1 : ℕ) : ZMod q) * (ArithmeticFunction.vonMangoldt (k + 1) : ℂ) *
          ((((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
          ((((k + 1 : ℕ) : ℝ) * phiTest A B T (Real.log ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ)).re =
          (ArithmeticFunction.vonMangoldt (k + 1) / Real.sqrt ((k + 1 : ℕ) : ℝ)) *
            (χ ((k + 1 : ℕ) : ZMod q)).re * phiTest A B T (Real.log ((k + 1 : ℕ) : ℝ)) := by
        have hrew : χ ((k + 1 : ℕ) : ZMod q) * (ArithmeticFunction.vonMangoldt (k + 1) : ℂ) *
            ((((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
            ((((k + 1 : ℕ) : ℝ) * phiTest A B T (Real.log ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) =
            (((ArithmeticFunction.vonMangoldt (k + 1) *
              (((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((k + 1 : ℕ) : ℝ)) *
              phiTest A B T (Real.log ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) * χ ((k + 1 : ℕ) : ZMod q) := by
          push_cast; ring
        rw [hrew, Complex.re_ofReal_mul, hrat]
        ring
      exact hre_all
  -- Part 4: Combine zero side = prime side + conductor side + digamma side!
  have hD_int : Integrable (fun y : ℝ =>
      WTest A B T y * (deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y)).re) := by
    have hL32 : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ)) := by
      have hs := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ 1)
        (s := (3 / 2 : ℂ)) (by norm_num)).norm
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hs
      rcases n with _ | k
      · simp [LSeries.term]
      · have h1u : (1 : DirichletCharacter ℂ 1) ((k + 1 : ℕ) : ZMod 1) = 1 := by
          rw [Subsingleton.elim ((k + 1 : ℕ) : ZMod 1) 1, map_one]
        simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, Pi.mul_apply, h1u, one_mul,
          norm_div, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.succ_pos k)]
        simp
    have hD_bd : ∀ y : ℝ,
        |(deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y)).re| ≤
          ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ) := fun y => by
      have hre1 : 1 < (point 1 y).re := by simp [point]
      have h1 := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre1
      rw [← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hre1,
        ← DirichletCharacter.LFunction_eq_LSeries χ hre1] at h1
      have h2 : deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y) =
          -LSeries ((fun k : ℕ => χ k) * fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (point 1 y) := by
        rw [h1, neg_div, neg_neg]
      rw [h2, Complex.neg_re, abs_neg]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [LSeries]
      have hs := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hre1).norm
      refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n => ?_) hL32)
      rcases n with _ | k
      · simp [LSeries.term]
      · simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, Pi.mul_apply, norm_div, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.succ_pos k)]
        have hre_pt : (point 1 y).re = 3 / 2 := by simp [point]; norm_num
        rw [hre_pt]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _))
          (by positivity)
    have hχ1 : χ ≠ 1 := by
      intro he; have := hχ; rw [he, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at this; omega
    have hD_cont : Continuous (fun y : ℝ => (deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y)).re) := by
      have hL_diff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ1
      have hL_ana : AnalyticOnNhd ℂ χ.LFunction Set.univ := fun z _ => hL_diff.analyticAt z
      have hpt : Continuous (fun y : ℝ => point 1 y) := by unfold point; fun_prop
      have hnz : ∀ y : ℝ, χ.LFunction (point 1 y) ≠ 0 := fun y =>
        χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ1) (by simp [point])
      exact Complex.continuous_re.comp
        (((continuousOn_univ.mp hL_ana.deriv.continuousOn).comp hpt).div (hL_diff.continuous.comp hpt) hnz)
    refine ((integrable_WTest A B T).norm.mul_const
      (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ))).mono'
      ((continuous_WTest A B T).mul hD_cont).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hD_bd y) (abs_nonneg _)
  have hC_int : Integrable (fun y : ℝ => WTest A B T y * (Real.log ((q : ℝ) / Real.pi) / 2)) :=
    (integrable_WTest A B T).mul_const _
  have hG_int : Integrable (fun y : ℝ => WTest A B T y *
      ((Complex.digamma ((((3 / 2 + aPar : ℝ) : ℂ) + (y : ℂ) * I) / 2)).re / 2)) := by
    have hc : (0 : ℝ) < 3 / 2 + aPar := by dsimp [aPar]; split_ifs <;> norm_num
    have hi := (integrable_WTest_mul_digamma A B T hc).mul_const (1 / 2)
    exact hi.congr (Eventually.of_forall fun y => by ring)
  have hDC_int : Integrable (fun y : ℝ =>
      WTest A B T y * (deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y)).re +
      WTest A B T y * (Real.log ((q : ℝ) / Real.pi) / 2)) := hD_int.add hC_int
  have hpt_eq : (fun y : ℝ => WTest A B T y * (∑' γ : ℝ, (M γ : ℝ) * (1 / (1 + (y - γ) ^ 2)))) =
      fun y => (WTest A B T y * (deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y)).re +
        WTest A B T y * (Real.log ((q : ℝ) / Real.pi) / 2)) +
        WTest A B T y * ((Complex.digamma ((((3 / 2 + aPar : ℝ) : ℂ) + (y : ℂ) * I) / 2)).re / 2) := by
    ext y; rw [hZ_sum_eq y]; ring
  rw [← hzero_swap, hpt_eq, MeasureTheory.integral_add hDC_int hG_int,
    MeasureTheory.integral_add hD_int hC_int, mul_add, mul_add, hprime_swap,
    MeasureTheory.integral_mul_const, integral_WTest A B T]
  have hc0_pos : (0 : ℝ) < 1 / 2 + aPar := by dsimp [aPar]; split_ifs <;> norm_num
  have hdig_sw := integral_WTest_digamma_eq hA B T hc0_pos
  have h32 : 1 / 2 + aPar + 1 = 3 / 2 + aPar := by ring
  rw [h32] at hdig_sw
  rw [hdig_sw]
  ring

end

end AlpogeSameConductorSymZeroCountAux
